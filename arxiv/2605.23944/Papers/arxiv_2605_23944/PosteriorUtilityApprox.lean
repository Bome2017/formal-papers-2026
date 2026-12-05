module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Dong, Prakirt Raj Jhunjhunwala, Yash
   Kanoria, "Right-Sizing Communication and Recommendation Set Size in AI-Assisted Search",
   arXiv:2605.23944 (v1), https://arxiv.org/abs/2605.23944v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23944.Concentration
public import Papers.arxiv_2605_23944.Decomposition
public import Papers.arxiv_2605_23944.RateFunction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.PiSystem
import TauCeti.Analysis.SpecialFunctions.Integrals.SqrtQuadratic

/-!
# High-Dimensional Posterior Product Utility Approximation

This module formalizes the high-dimensional product utility approximation and its large-deviations
tail analysis from Dong, Jhunjhunwala, and Kanoria, *Right-Sizing Communication and Recommendation
Set Size in AI-Assisted Search* (`arXiv:2605.23944v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23944.abs_sqrt_one_sub_sq_sub_le`,
  `Papers.arxiv_2605_23944.simplifiedMenuMax`,
  `Papers.arxiv_2605_23944.abs_scalarMenuMaxUtility_sub_simplified_le`,
  `Papers.arxiv_2605_23944.expectedMenuUtility_sub_simplified_max_le`: mode-replacement bounds
  replacing user message fidelity $W$ by its mode $\rho$.
* `Papers.arxiv_2605_23944.samplePairMeasure`, `Papers.arxiv_2605_23944.tailProbG`,
  `Papers.arxiv_2605_23944.normConstA`, `Papers.arxiv_2605_23944.fidelityPDF_mul_eq_normConstA`,
  `Papers.arxiv_2605_23944.tailProbG_eq_setIntegral`: single-item joint law, utility tail
  probability $G(t)$, normalization constant $A_{\rho, d}$, and rate-function integral formula.
* `Papers.arxiv_2605_23944.normConstA_five_ge`,
  `Papers.arxiv_2605_23944.tendsto_normConstA_five_atTop`,
  `Papers.arxiv_2605_23944.not_exists_universal_upper_bound_normConstA`,
  `Papers.arxiv_2605_23944.normConstA_bounds`, `Papers.arxiv_2605_23944.normConstA_le_four`:
  counterexample to a $\rho$-uniform upper bound on $A_{\rho, d}$ at $d = 5$ and sharp two-sided
  bounds on $A_{\rho, d}$.
* `Papers.arxiv_2605_23944.tailUpperConst`, `Papers.arxiv_2605_23944.tailProbG_le`: universal
  upper bound on $G(t)$.
* `Papers.arxiv_2605_23944.exists_tailProbG_lower_bound_uniform`,
  `Papers.arxiv_2605_23944.exists_tailProbG_lower_bound`: compact-box uniform and pointwise
  lower bounds on $G(t)$.

## Source correspondence

* Appendix E.1 (`sec:proof_prop_util_approx`), `eq:W_to_rho_max_util`, `eq:tail_prob_def`,
  `eq:pdf_G`: `abs_sqrt_one_sub_sq_sub_le`, `expectedMenuUtility_sub_simplified_max_le`,
  `fidelityPDF_mul_eq_normConstA`, `tailProbG_eq_setIntegral`.
* Claim 12 (`claim:A_rho_d_bound`), Claim 13 (`claim:g_upper_bound`), and Claim 14
  (`claim:g_lower_bound`): `normConstA_bounds`, `tailProbG_le`, `exists_tailProbG_lower_bound`.

## Formalization notes

* In Appendix E.1, Claim 12 (`claim:A_rho_d_bound`, `main.tex:887-915`, `arXiv:2605.23944v1`)
  states $A_{\rho, d} \le (d - 3) / K^2$ for a universal constant $K$, omitting the factor
  $(1 - \rho^2)$ from the Laplace lower bound of Lemma 11 (`lem:w_concentration`). At $d = 5$,
  $A_{5, \rho} \ge \rho^2 / (2 e (1 - \rho^2)) \to +\infty$ as $\rho \to 1^-$
  (`normConstA_five_ge`, `tendsto_normConstA_five_atTop`,
  `not_exists_universal_upper_bound_normConstA`). The sharp repaired bound is
  $A_{\rho, d} \le (d - 3) / (K^2 (1 - \rho^2))$ (`normConstA_bounds`). Claim 13
  (`claim:g_upper_bound`) remains valid with a truly universal constant (`tailProbG_le`) because on
  $\{V_\rho(w, x) \ge \rho^2\}$ the slice width satisfies $1 - w \le 18 (1 - \rho^2)$, canceling
  the $(1 - \rho^2)^{-1}$ factor in $A_{\rho, d}$.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_23944

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Mode-replacement error bounds -/

/-- Square-root perturbation bound $|\sqrt{1 - w^2} - \sqrt{1 - \rho^2}| \le
2 |w - \rho| / \sqrt{1 - \rho^2}$ for $|w| \le 1$ and $\rho \in [0, 1)$. -/
theorem abs_sqrt_one_sub_sq_sub_le {w ρ : ℝ} (hw : |w| ≤ 1) (hρ : ρ ∈ Ico 0 1) :
    |√(1 - w ^ 2) - √(1 - ρ ^ 2)| ≤ 2 * |w - ρ| / √(1 - ρ ^ 2) := by
  have h1w : 0 ≤ 1 - w ^ 2 := by nlinarith [abs_le.mp hw]
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hsρ : 0 < √(1 - ρ ^ 2) := sqrt_pos.mpr h1ρ
  rw [le_div_iff₀ hsρ]
  have hprod : (√(1 - w ^ 2) - √(1 - ρ ^ 2)) * (√(1 - w ^ 2) + √(1 - ρ ^ 2)) =
      -(w + ρ) * (w - ρ) := by nlinarith [sq_sqrt h1w, sq_sqrt h1ρ.le]
  have hsum_abs : |w + ρ| ≤ 2 := by
    linarith [abs_add_le w ρ, abs_le.mpr ⟨by linarith [hρ.1], hρ.2.le⟩]
  calc |√(1 - w ^ 2) - √(1 - ρ ^ 2)| * √(1 - ρ ^ 2)
      ≤ |√(1 - w ^ 2) - √(1 - ρ ^ 2)| * (√(1 - w ^ 2) + √(1 - ρ ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith [sqrt_nonneg (1 - w ^ 2)]) (abs_nonneg _)
    _ = |w + ρ| * |w - ρ| := by
        rw [← abs_of_pos (by positivity : 0 < √(1 - w ^ 2) + √(1 - ρ ^ 2)), ← abs_mul, hprod,
          abs_mul, abs_neg]
    _ ≤ 2 * |w - ρ| := mul_le_mul_of_nonneg_right hsum_abs (abs_nonneg _)

/-- Maximum simplified utility $\max_{i < n} V_\rho(w_i, x_i)$ over an $n$-item menu (`0` when
$n = 0$). -/
def simplifiedMenuMax (ρ : ℝ) (n : ℕ) (p : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  if hn : 0 < n then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      (fun i ↦ simplifiedUtil ρ (p.1 i) (p.2 i))
  else 0

theorem simplifiedMenuMax_def :
    simplifiedMenuMax = fun (ρ : ℝ) (n : ℕ) (p : (Fin n → ℝ) × (Fin n → ℝ)) ↦
      if hn : 0 < n then
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          (fun i ↦ simplifiedUtil ρ (p.1 i) (p.2 i))
      else 0 := by rfl

/-- For `0 < n`, `simplifiedMenuMax ρ n p` equals the `Finset.univ.sup'` over all $n$ items. -/
theorem simplifiedMenuMax_of_pos {n : ℕ} (hn : 0 < n) (ρ : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    simplifiedMenuMax ρ n p =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (fun i ↦ simplifiedUtil ρ (p.1 i) (p.2 i)) := by simp [simplifiedMenuMax, hn]

@[simp]
theorem simplifiedMenuMax_zero (ρ : ℝ) (p : (Fin 0 → ℝ) × (Fin 0 → ℝ)) :
    simplifiedMenuMax ρ 0 p = 0 := by simp [simplifiedMenuMax]

@[simp]
theorem simplifiedMenuMax_one (ρ : ℝ) (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    simplifiedMenuMax ρ 1 p = simplifiedUtil ρ (p.1 0) (p.2 0) := by
  rw [simplifiedMenuMax_of_pos zero_lt_one]
  exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i; rfl)
    (Finset.le_sup' (fun i : Fin 1 ↦ simplifiedUtil ρ (p.1 i) (p.2 i)) (Finset.mem_univ 0))

private lemma simplifiedMenuMax_eq_scalarMenuMaxUtility (ρ : ℝ) (n : ℕ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    simplifiedMenuMax ρ n p = scalarMenuMaxUtility n (ρ, p) := by
  by_cases hn : 0 < n
  · rw [simplifiedMenuMax_of_pos hn, scalarMenuMaxUtility_of_pos hn]
    exact Finset.sup'_congr _ rfl fun i _ ↦ by simp [simplifiedUtil_apply, scalarItemUtility_apply]
  · cases Nat.eq_zero_of_not_pos hn; simp

/-- Measurability of `simplifiedMenuMax ρ n` on `(Fin n → ℝ) × (Fin n → ℝ)`. -/
@[fun_prop]
theorem measurable_simplifiedMenuMax (ρ : ℝ) (n : ℕ) : Measurable (simplifiedMenuMax ρ n) := by
  rw [funext (simplifiedMenuMax_eq_scalarMenuMaxUtility ρ n)]
  exact measurable_scalarMenuMaxUtility.comp (measurable_const.prodMk measurable_id)

/-- Bound `|simplifiedMenuMax ρ n p| ≤ 1` when `ρ ∈ [0, 1)` and all coordinates lie in `[-1, 1]`. -/
theorem abs_simplifiedMenuMax_le_one {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Ico 0 1)
    {p : (Fin n → ℝ) × (Fin n → ℝ)} (hws : ∀ i, |p.1 i| ≤ 1) (hxs : ∀ i, |p.2 i| ≤ 1) :
    |simplifiedMenuMax ρ n p| ≤ 1 := by
  rw [simplifiedMenuMax_eq_scalarMenuMaxUtility]
  exact abs_scalarMenuMaxUtility_le_one (abs_le.mpr ⟨by linarith [hρ.1], hρ.2.le⟩) hws hxs

private lemma abs_scalarItemUtility_sub_simplifiedUtil_le {w wi xi ρ : ℝ} (hw : |w| ≤ 1)
    (hwi : |wi| ≤ 1) (hxi : |xi| ≤ 1) (hρ : ρ ∈ Ico 0 1) :
    |scalarItemUtility w wi xi - simplifiedUtil ρ wi xi| ≤ 3 * |w - ρ| / √(1 - ρ ^ 2) := by
  have hsρ : 0 < √(1 - ρ ^ 2) := sqrt_pos.mpr (by nlinarith [hρ.1, hρ.2])
  have hsρ_le : √(1 - ρ ^ 2) ≤ 1 := sqrt_le_one.mpr (by nlinarith [sq_nonneg ρ])
  have hswi_le : √(1 - wi ^ 2) ≤ 1 := sqrt_le_one.mpr (by nlinarith [sq_nonneg wi])
  have hprod_le : |√(1 - wi ^ 2) * xi| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg xi) hswi_le).trans hxi
  have hterm1 : |(w - ρ) * wi| ≤ |w - ρ| / √(1 - ρ ^ 2) := by
    rw [abs_mul, le_div_iff₀ hsρ]
    exact (mul_le_mul_of_nonneg_left hwi (abs_nonneg _)).trans_eq (mul_one _) |>
      (fun h ↦ (mul_le_mul_of_nonneg_left hsρ_le (by positivity)).trans (by linarith))
  have hterm2 : |(√(1 - w ^ 2) - √(1 - ρ ^ 2)) * (√(1 - wi ^ 2) * xi)| ≤
      2 * |w - ρ| / √(1 - ρ ^ 2) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hprod_le).trans (abs_sqrt_one_sub_sq_sub_le hw hρ)
  rw [show scalarItemUtility w wi xi - simplifiedUtil ρ wi xi =
      (w - ρ) * wi + (√(1 - w ^ 2) - √(1 - ρ ^ 2)) * (√(1 - wi ^ 2) * xi) by
    rw [scalarItemUtility_apply, simplifiedUtil_apply]; ring]
  exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- Pointwise mode-replacement bound comparing `scalarMenuMaxUtility` at $w$ against
`simplifiedMenuMax` at mode $\rho \in [0, 1)$. -/
theorem abs_scalarMenuMaxUtility_sub_simplified_le {n : ℕ} {w ρ : ℝ} {ws xs : Fin n → ℝ}
    (hw : |w| ≤ 1) (hws : ∀ i, |ws i| ≤ 1) (hxs : ∀ i, |xs i| ≤ 1) (hρ : ρ ∈ Ico 0 1) :
    |scalarMenuMaxUtility n (w, (ws, xs)) - simplifiedMenuMax ρ n (ws, xs)| ≤
      3 * |w - ρ| / √(1 - ρ ^ 2) := by
  have h1ρ : 0 < √(1 - ρ ^ 2) := sqrt_pos.mpr (by nlinarith [hρ.1, hρ.2])
  by_cases hn : 0 < n
  · rw [scalarMenuMaxUtility_of_pos hn, simplifiedMenuMax_of_pos hn, abs_sub_le_iff]
    refine ⟨sub_le_iff_le_add.mpr (Finset.sup'_le _ _ fun i _ ↦ ?_),
      sub_le_iff_le_add.mpr (Finset.sup'_le _ _ fun i _ ↦ ?_)⟩
    · linarith [(abs_sub_le_iff.mp
        (abs_scalarItemUtility_sub_simplifiedUtil_le hw (hws i) (hxs i) hρ)).1,
        Finset.le_sup' (fun j : Fin n ↦ simplifiedUtil ρ (ws j) (xs j)) (Finset.mem_univ i)]
    · linarith [(abs_sub_le_iff.mp
        (abs_scalarItemUtility_sub_simplifiedUtil_le hw (hws i) (hxs i) hρ)).2,
        Finset.le_sup' (fun j : Fin n ↦ scalarItemUtility w (ws j) (xs j)) (Finset.mem_univ i)]
  · cases Nat.eq_zero_of_not_pos hn
    simp only [scalarMenuMaxUtility_zero, simplifiedMenuMax_zero, sub_self, abs_zero]
    positivity

private lemma ae_mem_Ioo_fidelity (d : ℕ) (κ : ℝ) :
    ∀ᵐ w ∂fidelityMeasure d κ, w ∈ Ioo (-1 : ℝ) 1 := by
  rw [ae_iff, fidelityMeasure_def, show {w : ℝ | w ∉ Ioo (-1 : ℝ) 1} = (Ioo (-1) 1)ᶜ from rfl,
    withDensity_apply _ measurableSet_Ioo.compl, setLIntegral_congr_fun measurableSet_Ioo.compl
      (fun w hw ↦ by rw [fidelityPDF_of_notMem_Ioo hw, ENNReal.ofReal_zero])]; simp

private lemma ae_forall_abs_le_one_pi_fidelity {d n : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∀ᵐ xs ∂Measure.pi (fun _ : Fin n ↦ fidelityMeasure d κ), ∀ i, |xs i| ≤ 1 := by
  have := isProbabilityMeasure_fidelityMeasure hd hκ
  rw [eventually_all]; intro i
  filter_upwards [(measurePreserving_eval (fun _ : Fin n ↦ fidelityMeasure d κ)
    i).quasiMeasurePreserving.tendsto_ae.eventually (ae_mem_Ioo_fidelity d κ)] with xs hxs
  exact le_of_lt (abs_lt.mpr hxs)

/-- Expected menu utility approximation error from replacing $W$ by its mode $\rho \in [0, 1)$
for $d \ge 4$. -/
theorem expectedMenuUtility_sub_simplified_max_le {d : ℕ} (hd : 4 ≤ d) {ρ : ℝ}
    (hρ : ρ ∈ Ico 0 1) (n : ℕ) :
    |expectedMenuUtility d (kappaOfRho d ρ) n -
        ∫ p, simplifiedMenuMax ρ n p
          ∂((Measure.pi fun _ : Fin n ↦ fidelityMeasure d (kappaOfRho d ρ)).prod
            (Measure.pi fun _ : Fin n ↦ fidelityMeasure (d - 1) 0))| ≤
      3 * wDevConst / (√((d : ℝ) - 3) * (1 - ρ ^ 2)) := by
  let κ := kappaOfRho d ρ
  have hκ : 0 ≤ κ := kappaOfRho_nonneg (d := d) (by omega) hρ
  have hd_pos : (0 : ℝ) < (d : ℝ) - 3 := by linarith [show (4 : ℝ) ≤ d by exact_mod_cast hd]
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  let μW := fidelityMeasure d κ
  let μP := (Measure.pi fun _ : Fin n ↦ μW).prod
    (Measure.pi fun _ : Fin n ↦ fidelityMeasure (d - 1) 0)
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d) hκ
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  have : IsProbabilityMeasure μP := inferInstance
  have : IsProbabilityMeasure (μW.prod μP) := inferInstance
  rw [expectedMenuUtility_eq_integral_scalarDecompMeasure (by omega) hκ, scalarDecompMeasure_def]
  change |∫ s, scalarMenuMaxUtility n s ∂(μW.prod μP) - ∫ p, simplifiedMenuMax ρ n p ∂μP| ≤ _
  have hae_w : ∀ᵐ s : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ∂(μW.prod μP), |s.1| ≤ 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (ae_mem_Ioo_fidelity d κ)] with s hs using le_of_lt (abs_lt.mpr hs)
  have hae_p : ∀ᵐ p : (Fin n → ℝ) × (Fin n → ℝ) ∂μP,
      (∀ i, |p.1 i| ≤ 1) ∧ (∀ i, |p.2 i| ≤ 1) :=
    (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (ae_forall_abs_le_one_pi_fidelity (by omega) hκ)).and
      (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
        (ae_forall_abs_le_one_pi_fidelity (by omega : 2 ≤ d - 1) le_rfl))
  have hae_s2 : ∀ᵐ s : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ∂(μW.prod μP),
      (∀ i, |s.2.1 i| ≤ 1) ∧ (∀ i, |s.2.2 i| ≤ 1) :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hae_p
  have hint_P : Integrable (simplifiedMenuMax ρ n) μP :=
    Integrable.of_bound (measurable_simplifiedMenuMax ρ n).aestronglyMeasurable 1
      (by filter_upwards [hae_p] with p hp; rw [Real.norm_eq_abs]
          exact abs_simplifiedMenuMax_le_one hρ hp.1 hp.2)
  have hint_1 : Integrable (scalarMenuMaxUtility n) (μW.prod μP) :=
    Integrable.of_bound measurable_scalarMenuMaxUtility.aestronglyMeasurable 1
      (by filter_upwards [hae_w, hae_s2] with s hw hp; rw [Real.norm_eq_abs]
          exact abs_scalarMenuMaxUtility_le_one hw hp.1 hp.2)
  have hint_2 : Integrable (fun s : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ simplifiedMenuMax ρ n s.2)
      (μW.prod μP) := hint_P.comp_snd μW
  have hint_w : Integrable (fun w : ℝ ↦ |w - ρ|) μW := by
    refine Integrable.of_bound (by fun_prop) 2 ?_
    filter_upwards [ae_mem_Ioo_fidelity d κ] with w hw
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    exact ⟨by linarith [hw.1, hρ.2], by linarith [hw.2, hρ.1]⟩
  have hint_rhs : Integrable (fun s : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦
      3 * |s.1 - ρ| / √(1 - ρ ^ 2)) (μW.prod μP) :=
    ((hint_w.const_mul 3).div_const (√(1 - ρ ^ 2))).comp_fst μP
  have hprod_eq : ∫ p, simplifiedMenuMax ρ n p ∂μP =
      ∫ s, simplifiedMenuMax ρ n s.2 ∂(μW.prod μP) := by
    rw [integral_prod _ hint_2]; simp [integral_const, probReal_univ]
  rw [hprod_eq, ← integral_sub hint_1 hint_2]
  calc |∫ s, (scalarMenuMaxUtility n s - simplifiedMenuMax ρ n s.2) ∂(μW.prod μP)|
      ≤ ∫ s, |scalarMenuMaxUtility n s - simplifiedMenuMax ρ n s.2| ∂(μW.prod μP) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ s, (3 * |s.1 - ρ| / √(1 - ρ ^ 2)) ∂(μW.prod μP) := by
        refine integral_mono_ae (hint_1.sub hint_2).abs hint_rhs ?_
        filter_upwards [hae_w, hae_s2] with s hw hp
        exact abs_scalarMenuMaxUtility_sub_simplified_le hw hp.1 hp.2 hρ
    _ = (3 / √(1 - ρ ^ 2)) * ∫ w, |w - ρ| ∂μW := by
        rw [integral_prod _ hint_rhs]
        simp only [integral_const, probReal_univ, one_smul, div_eq_mul_inv]
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    _ ≤ (3 / √(1 - ρ ^ 2)) * (wDevConst / √(((d : ℝ) - 3) * (1 - ρ ^ 2))) :=
        mul_le_mul_of_nonneg_left (fidelity_abs_sub_rho_le hd hρ) (by positivity)
    _ = 3 * wDevConst / (√((d : ℝ) - 3) * (1 - ρ ^ 2)) := by
        rw [sqrt_mul hd_pos.le]
        have hsρ2 : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := sq_sqrt h1ρ.le
        field_simp [(sqrt_pos.mpr hd_pos).ne', (sqrt_pos.mpr h1ρ).ne', h1ρ.ne']
        rw [hsρ2]

/-! ### Single-sample joint law, utility tail probability, and normalization constant -/

/-- Joint probability measure of a single decomposed recommendation pair $(W_1, X_1)$ under
$\kappa = \frac{\rho}{1 - \rho^2}(d - 3)$. -/
def samplePairMeasure (d : ℕ) (ρ : ℝ) : Measure (ℝ × ℝ) :=
  (fidelityMeasure d (kappaOfRho d ρ)).prod (fidelityMeasure (d - 1) 0)

theorem samplePairMeasure_def (d : ℕ) (ρ : ℝ) :
    samplePairMeasure d ρ =
      (fidelityMeasure d (kappaOfRho d ρ)).prod (fidelityMeasure (d - 1) 0) := by rfl

/-- For `3 ≤ d` and `ρ ∈ [0, 1)`, `samplePairMeasure d ρ` is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_samplePairMeasure {d : ℕ} (hd : 3 ≤ d) {ρ : ℝ}
    (hρ : ρ ∈ Ico 0 1) : IsProbabilityMeasure (samplePairMeasure d ρ) := by
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d) (kappaOfRho_nonneg hd hρ)
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  rw [samplePairMeasure_def]; infer_instance

/-- Single-sample tail probability $G(t) = \mathbb{P}((W_1, X_1) \in \mathcal{A}_t)$ over
$\mathcal{A}_t = \{(w, x) \in (-1, 1)^2 \mid V_\rho(w, x) \ge t\}$. -/
def tailProbG (d : ℕ) (ρ t : ℝ) : ℝ :=
  (samplePairMeasure d ρ).real
    {p : ℝ × ℝ | p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧ t ≤ simplifiedUtil ρ p.1 p.2}

theorem tailProbG_def (d : ℕ) (ρ t : ℝ) :
    tailProbG d ρ t = (samplePairMeasure d ρ).real
      {p : ℝ × ℝ | p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧ t ≤ simplifiedUtil ρ p.1 p.2} := by rfl

/-- Because `samplePairMeasure d ρ` is supported on `(-1, 1) × (-1, 1)`, `tailProbG d ρ t`
coincides with the unrestricted tail probability `{p | t ≤ simplifiedUtil ρ p.1 p.2}`. -/
theorem tailProbG_eq_measureReal_ge (d : ℕ) (ρ t : ℝ) :
    tailProbG d ρ t =
      (samplePairMeasure d ρ).real {p : ℝ × ℝ | t ≤ simplifiedUtil ρ p.1 p.2} := by
  rw [tailProbG_def, samplePairMeasure_def]
  refine measureReal_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (ae_mem_Ioo_fidelity d (kappaOfRho d ρ)),
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      (ae_mem_Ioo_fidelity (d - 1) 0)] with p hp1 hp2
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hp1, hp2, h⟩⟩

/-- For thresholds `1 ≤ t`, `tailProbG d ρ t` vanishes since `simplifiedUtil ρ w x < 1` on
`(-1, 1)^2`. -/
@[simp]
theorem tailProbG_eq_zero_of_one_le (d : ℕ) {ρ t : ℝ} (hρ : ρ ∈ Ico 0 1) (ht : 1 ≤ t) :
    tailProbG d ρ t = 0 := by
  rw [tailProbG_def]
  have hemp : {p : ℝ × ℝ | p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧
      t ≤ simplifiedUtil ρ p.1 p.2} = ∅ := by
    ext ⟨w, x⟩; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    exact fun hw hx ↦ (abs_lt.mp (simplifiedUtil_abs_lt_one hρ hw hx)).2.trans_le ht
  rw [hemp, measureReal_empty]

/-- Joint density normalization constant $A_{\rho, d} = \left(\iint_{(-1, 1)^2}
\frac{1}{\sqrt{1 - x^2}} \exp(-(d - 3) I_\rho(w, x))\,dw\,dx\right)^{-1}$. -/
def normConstA (d : ℕ) (ρ : ℝ) : ℝ :=
  (∫ p in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
    (1 / √(1 - p.2 ^ 2)) * Real.exp (-(((d : ℝ) - 3) * rateFun ρ p.1 p.2)))⁻¹

theorem normConstA_def (d : ℕ) (ρ : ℝ) :
    normConstA d ρ = (∫ p in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
      (1 / √(1 - p.2 ^ 2)) * Real.exp (-(((d : ℝ) - 3) * rateFun ρ p.1 p.2)))⁻¹ := by rfl

private lemma exp_neg_rateFun1D_eq {d : ℕ} {ρ w : ℝ} (hρ : ρ ∈ Ico 0 1) (hw : w ∈ Ioo (-1) 1) :
    let dStar : ℝ := (d : ℝ) - 3
    let Eρ : ℝ := dStar * ρ ^ 2 / (1 - ρ ^ 2) + (dStar / 2) * Real.log (1 - ρ ^ 2)
    Real.exp (-(dStar * rateFun1D ρ w)) =
      Real.exp (-Eρ) * (Real.exp (kappaOfRho d ρ * w) * (1 - w ^ 2) ^ (dStar / 2)) := by
  intro dStar Eρ
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  rw [rpow_def_of_pos (by nlinarith [hw.1, hw.2]), ← Real.exp_add, ← Real.exp_add]
  congr 1; simp only [Eρ, dStar, rateFun1D_apply, kappaOfRho_apply]; field_simp [h1ρ.ne']; ring

private lemma inv_sqrt_mul_exp_neg_orthRateFun_eq {d : ℕ} (hd : 1 ≤ d) {x : ℝ}
    (hx : x ∈ Ioo (-1) 1) :
    (1 / √(1 - x ^ 2)) * Real.exp (-(((d : ℝ) - 3) * orthRateFun x)) =
      (1 - x ^ 2) ^ ((((d - 1 : ℕ) : ℝ) - 3) / 2) := by
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsx : √(1 - x ^ 2) = Real.exp ((1 / 2 : ℝ) * Real.log (1 - x ^ 2)) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos h1x]; ring_nf
  rw [hsx, one_div, ← Real.exp_neg, ← Real.exp_add, rpow_def_of_pos h1x]
  congr 1; rw [orthRateFun_apply, Nat.cast_sub hd]; ring

private lemma inv_normConstA_eq_prod_integrals (d : ℕ) (ρ : ℝ) :
    (normConstA d ρ)⁻¹ =
      (∫ w in Ioo (-1 : ℝ) 1, Real.exp (-(((d : ℝ) - 3) * rateFun1D ρ w))) *
        ∫ x in Ioo (-1 : ℝ) 1,
          (1 / √(1 - x ^ 2)) * Real.exp (-(((d : ℝ) - 3) * orthRateFun x)) := by
  rw [normConstA_def, inv_inv]
  have hcongr : EqOn
      (fun p : ℝ × ℝ ↦ (1 / √(1 - p.2 ^ 2)) * Real.exp (-(((d : ℝ) - 3) * rateFun ρ p.1 p.2)))
      (fun p : ℝ × ℝ ↦ Real.exp (-(((d : ℝ) - 3) * rateFun1D ρ p.1)) *
        ((1 / √(1 - p.2 ^ 2)) * Real.exp (-(((d : ℝ) - 3) * orthRateFun p.2))))
      (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := fun p _ ↦ by
    dsimp only; rw [rateFun_eq_add, mul_add, neg_add, Real.exp_add]; ring
  rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hcongr,
    Measure.volume_eq_prod ℝ ℝ]
  exact setIntegral_prod_mul
    (fun w : ℝ ↦ Real.exp (-(((d : ℝ) - 3) * rateFun1D ρ w)))
    (fun x : ℝ ↦ (1 / √(1 - x ^ 2)) * Real.exp (-(((d : ℝ) - 3) * orthRateFun x))) _ _

private lemma normConstA_eq_exp_mul_fidelityNormConst {d : ℕ} (hd : 4 ≤ d) {ρ : ℝ}
    (hρ : ρ ∈ Ico 0 1) :
    let dStar : ℝ := (d : ℝ) - 3
    let Eρ : ℝ := dStar * ρ ^ 2 / (1 - ρ ^ 2) + (dStar / 2) * Real.log (1 - ρ ^ 2)
    normConstA d ρ =
      Real.exp Eρ * fidelityNormConst d (kappaOfRho d ρ) * fidelityNormConst (d - 1) 0 := by
  intro dStar Eρ
  have h1 : ∫ w in Ioo (-1 : ℝ) 1, Real.exp (-(dStar * rateFun1D ρ w)) =
      Real.exp (-Eρ) * (fidelityNormConst d (kappaOfRho d ρ))⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ exp_neg_rateFun1D_eq hρ hw,
      integral_const_mul, fidelityNormConst_def, inv_inv]
  have h2 : ∫ x in Ioo (-1 : ℝ) 1, (1 / √(1 - x ^ 2)) * Real.exp (-(dStar * orthRateFun x)) =
      (fidelityNormConst (d - 1) 0)⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
        inv_sqrt_mul_exp_neg_orthRateFun_eq (by omega) hx, fidelityNormConst_def, inv_inv]
    exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by simp
  dsimp only [dStar] at h1 h2
  rw [← inv_inv (normConstA d ρ), inv_normConstA_eq_prod_integrals d ρ, h1, h2, Real.exp_neg]
  obtain ⟨hC1, _⟩ := fidelityPDF_eq_normConst_mul (d := d) (by omega)
    (kappaOfRho_nonneg (d := d) (by omega) hρ)
  obtain ⟨hC2, _⟩ := fidelityPDF_eq_normConst_mul (d := d - 1) (by omega) (κ := 0) le_rfl
  field_simp [(Real.exp_pos Eρ).ne', hC1.ne', hC2.ne']

/-- For `4 ≤ d` and `ρ ∈ [0, 1)`, the joint normalization constant `normConstA d ρ` is positive. -/
theorem normConstA_pos {d : ℕ} (hd : 4 ≤ d) {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    0 < normConstA d ρ := by
  rw [normConstA_eq_exp_mul_fidelityNormConst hd hρ]
  obtain ⟨hC1, _⟩ := fidelityPDF_eq_normConst_mul (d := d) (by omega)
    (kappaOfRho_nonneg (d := d) (by omega) hρ)
  obtain ⟨hC2, _⟩ := fidelityPDF_eq_normConst_mul (d := d - 1) (by omega) (κ := 0) le_rfl
  exact mul_pos (mul_pos (Real.exp_pos _) hC1) hC2

/-- Representation of the product marginal density $p_{\kappa, d}(w) p_{0, d - 1}(x)$ in terms of
`normConstA d ρ` and the rate function `rateFun ρ w x` on `(-1, 1)^2` for `4 ≤ d`. -/
theorem fidelityPDF_mul_eq_normConstA {d : ℕ} (hd : 4 ≤ d) {ρ w x : ℝ} (hρ : ρ ∈ Ico 0 1)
    (hw : w ∈ Ioo (-1) 1) (hx : x ∈ Ioo (-1) 1) :
    fidelityPDF d (kappaOfRho d ρ) w * fidelityPDF (d - 1) 0 x =
      (normConstA d ρ / √(1 - x ^ 2)) * Real.exp (-(((d : ℝ) - 3) * rateFun ρ w x)) := by
  obtain ⟨_, hpdf1⟩ := fidelityPDF_eq_normConst_mul (d := d) (by omega)
    (kappaOfRho_nonneg (d := d) (by omega) hρ)
  obtain ⟨_, hpdf2⟩ := fidelityPDF_eq_normConst_mul (d := d - 1) (by omega) (κ := 0) le_rfl
  let Eρ : ℝ := ((d : ℝ) - 3) * ρ ^ 2 / (1 - ρ ^ 2) + (((d : ℝ) - 3) / 2) * Real.log (1 - ρ ^ 2)
  have h1 : Real.exp (-(((d : ℝ) - 3) * rateFun1D ρ w)) =
      Real.exp (-Eρ) * (Real.exp (kappaOfRho d ρ * w) * (1 - w ^ 2) ^ (((d : ℝ) - 3) / 2)) :=
    exp_neg_rateFun1D_eq hρ hw
  have h2 := inv_sqrt_mul_exp_neg_orthRateFun_eq (d := d) (by omega) hx
  calc fidelityPDF d (kappaOfRho d ρ) w * fidelityPDF (d - 1) 0 x
      = fidelityNormConst d (kappaOfRho d ρ) * Real.exp (kappaOfRho d ρ * w) *
          (1 - w ^ 2) ^ (((d : ℝ) - 3) / 2) *
          (fidelityNormConst (d - 1) 0 * (1 - x ^ 2) ^ ((((d - 1 : ℕ) : ℝ) - 3) / 2)) := by
        rw [hpdf1 w hw, hpdf2 x hx]; simp
    _ = (Real.exp Eρ * fidelityNormConst d (kappaOfRho d ρ) * fidelityNormConst (d - 1) 0) *
          (Real.exp (-Eρ) *
            (Real.exp (kappaOfRho d ρ * w) * (1 - w ^ 2) ^ (((d : ℝ) - 3) / 2))) *
          ((1 / √(1 - x ^ 2)) * Real.exp (-(((d : ℝ) - 3) * orthRateFun x))) := by
        rw [h2, Real.exp_neg]; field_simp [(Real.exp_pos Eρ).ne']
    _ = (normConstA d ρ / √(1 - x ^ 2)) * Real.exp (-(((d : ℝ) - 3) * rateFun ρ w x)) := by
        rw [← h1, ← normConstA_eq_exp_mul_fidelityNormConst hd hρ, rateFun_eq_add, mul_add,
          neg_add, Real.exp_add]; ring

private lemma integral_fidelityMeasure_eq {d : ℕ} {κ : ℝ} (g : ℝ → ℝ) :
    ∫ w, g w ∂fidelityMeasure d κ = ∫ w, g w * fidelityPDF d κ w := by
  rw [fidelityMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_fidelityPDF d κ).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (fidelityPDF_nonneg d κ w), smul_eq_mul, mul_comm])

private lemma measurableSet_tailRegion (ρ t : ℝ) :
    MeasurableSet
      {p : ℝ × ℝ | p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧ t ≤ simplifiedUtil ρ p.1 p.2} := by
  have hmV : Measurable (fun p : ℝ × ℝ ↦ simplifiedUtil ρ p.1 p.2) := by
    simp only [simplifiedUtil_apply]; fun_prop
  exact (measurableSet_Ioo.preimage measurable_fst).inter
    ((measurableSet_Ioo.preimage measurable_snd).inter (measurableSet_Ici.preimage hmV))

/-- Rate-function integral representation of `tailProbG d ρ t` for `4 ≤ d` and `ρ ∈ [0, 1)`. -/
theorem tailProbG_eq_setIntegral {d : ℕ} (hd : 4 ≤ d) {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) (t : ℝ) :
    tailProbG d ρ t =
      normConstA d ρ *
        ∫ p in {p : ℝ × ℝ | p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧ t ≤ simplifiedUtil ρ p.1 p.2},
          (1 / √(1 - p.2 ^ 2)) * Real.exp (-(((d : ℝ) - 3) * rateFun ρ p.1 p.2)) := by
  let κ := kappaOfRho d ρ
  have hκ : 0 ≤ κ := kappaOfRho_nonneg (d := d) (by omega) hρ
  have := isProbabilityMeasure_samplePairMeasure (d := d) (by omega) hρ
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d) hκ
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  let A : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧ t ≤ simplifiedUtil ρ p.1 p.2}
  have hA_meas : MeasurableSet A := measurableSet_tailRegion ρ t
  have hind_int : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) (samplePairMeasure d ρ) :=
    (integrable_const (1 : ℝ)).indicator hA_meas
  have hint_pdf : ∀ (m : ℕ) (hm : 2 ≤ m) (c : ℝ) (hc : 0 ≤ c),
      Integrable (fidelityPDF m c) volume := fun m hm c hc ↦ by
    refine ⟨(measurable_fidelityPDF m c).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fidelityPDF_nonneg m c)),
      ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← fidelityMeasure_def]
    have := isProbabilityMeasure_fidelityMeasure hm hc; simp
  have hvol_int : Integrable (A.indicator (fun p : ℝ × ℝ ↦
      fidelityPDF d κ p.1 * fidelityPDF (d - 1) 0 p.2)) volume := by
    refine (?_ : Integrable (fun p : ℝ × ℝ ↦
      fidelityPDF d κ p.1 * fidelityPDF (d - 1) 0 p.2) volume).indicator hA_meas
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (hint_pdf d (by omega) κ hκ).mul_prod (hint_pdf (d - 1) (by omega) 0 le_rfl)
  calc tailProbG d ρ t
      = ∫ p, A.indicator (fun _ ↦ (1 : ℝ)) p ∂samplePairMeasure d ρ := by
        rw [tailProbG_def, integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ w, (∫ x, A.indicator (fun _ ↦ (1 : ℝ)) (w, x) * fidelityPDF (d - 1) 0 x) *
          fidelityPDF d κ w := by
        rw [samplePairMeasure_def] at hind_int ⊢
        rw [integral_prod _ hind_int, integral_fidelityMeasure_eq]
        exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
          dsimp only; rw [integral_fidelityMeasure_eq])
    _ = ∫ p in A, fidelityPDF d κ p.1 * fidelityPDF (d - 1) 0 p.2 := by
        rw [← integral_indicator hA_meas, Measure.volume_eq_prod ℝ ℝ]
        rw [Measure.volume_eq_prod ℝ ℝ] at hvol_int
        rw [integral_prod _ hvol_int]
        refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
        dsimp only
        rw [← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        by_cases hwx : (w, x) ∈ A <;> simp [hwx, mul_comm]
    _ = normConstA d ρ * ∫ p in A,
          (1 / √(1 - p.2 ^ 2)) * Real.exp (-(((d : ℝ) - 3) * rateFun ρ p.1 p.2)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hA_meas fun p hp ↦ ?_
        rw [fidelityPDF_mul_eq_normConstA hd hρ hp.1 hp.2.1]; ring

/-! ### Counterexample at $d = 5$ and sharp two-sided bounds on $A_{\rho, d}$ -/

/-- Explicit lower bound $A_{5, \rho} \ge \rho^2 / (2 e (1 - \rho^2))$ for $\rho \in (0, 1)$,
showing that $A_{5, \rho}$ diverges as $\rho \to 1^-$. -/
theorem normConstA_five_ge {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ρ ^ 2 / (2 * Real.exp 1 * (1 - ρ ^ 2)) ≤ normConstA 5 ρ := by
  have hρ_ico : ρ ∈ Ico 0 1 := ⟨hρ.1.le, hρ.2⟩
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hA_pos : 0 < normConstA 5 ρ := normConstA_pos (d := 5) (by decide) hρ_ico
  let a : ℝ := 2 * ρ / (1 - ρ ^ 2)
  have ha : 0 < a := div_pos (by linarith [hρ.1]) h1ρ
  let F : ℝ → ℝ := fun w ↦ ((1 - w) / a + 1 / a ^ 2) * Real.exp (-a * (1 - w))
  let f : ℝ → ℝ := fun w ↦ (1 - w) * Real.exp (-a * (1 - w))
  have hderiv : ∀ w ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (f w) w := fun w _ ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ (1 - u) / a + 1 / a ^ 2) (-1 / a) w := by
      simpa using (((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id w)).div_const a).add_const
        (1 / a ^ 2)
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * (1 - u)))
        (Real.exp (-a * (1 - w)) * a) w :=
      (by simpa using ((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id w)).const_mul (-a) :
        HasDerivAt (fun u : ℝ ↦ -a * (1 - u)) a w).exp
    exact (hd1.mul hd2).congr_deriv (by dsimp only [f]; field_simp [ha.ne']; ring)
  have hint_f : IntegrableOn f (Ioo (-1 : ℝ) 1) :=
    (show Continuous f by dsimp only [f]; fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hftc : ∫ w in Ioo (-1 : ℝ) 1, f w ≤ 1 / a ^ 2 := by
    have heq : ∫ w in Ioo (-1 : ℝ) 1, f w = F 1 - F (-1) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hint_f)]
    have hF1 : F 1 = 1 / a ^ 2 := by dsimp only [F]; simp
    have hFm1 : 0 ≤ F (-1) := by dsimp only [F]; positivity
    linarith
  let gW : ℝ → ℝ := fun w ↦ Real.exp (-(((5 : ℝ) - 3) * rateFun1D ρ w))
  have hgW_int : IntegrableOn gW (Ioo (-1 : ℝ) 1) := by
    have hcongr : EqOn gW (fun w ↦ Real.exp (-(((5 : ℝ) - 3) * ρ ^ 2 / (1 - ρ ^ 2) +
        (((5 : ℝ) - 3) / 2) * Real.log (1 - ρ ^ 2))) *
        (Real.exp (kappaOfRho 5 ρ * w) * (1 - w ^ 2) ^ (((5 : ℝ) - 3) / 2)))
        (Ioo (-1 : ℝ) 1) := fun w hw ↦ exp_neg_rateFun1D_eq hρ_ico hw
    rw [integrableOn_congr_fun hcongr measurableSet_Ioo]
    have hcont : Continuous (fun w : ℝ ↦ Real.exp (-(((5 : ℝ) - 3) * ρ ^ 2 / (1 - ρ ^ 2) +
        (((5 : ℝ) - 3) / 2) * Real.log (1 - ρ ^ 2))) *
        (Real.exp (kappaOfRho 5 ρ * w) * (1 - w ^ 2))) := by fun_prop
    exact (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun w _ ↦ by dsimp only; norm_num [rpow_one]) measurableSet_Ioo
  have hIW_le : ∫ w in Ioo (-1 : ℝ) 1, gW w ≤ Real.exp 1 * (1 - ρ ^ 2) / (2 * ρ ^ 2) := by
    have hpt : ∀ w ∈ Ioo (-1 : ℝ) 1, gW w ≤ (2 * Real.exp 1 / (1 - ρ ^ 2)) * f w := by
      intro w hw
      have h1w : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
      have hexp_le : 2 * ρ * (w - ρ) / (1 - ρ ^ 2) ≤ 1 - a * (1 - w) := by
        have hid : 2 * ρ * (w - ρ) / (1 - ρ ^ 2) = 2 * ρ / (1 + ρ) - a * (1 - w) := by
          dsimp only [a]; field_simp [h1ρ.ne', (by linarith [hρ.1] : 1 + ρ ≠ 0)]; ring
        have hdiv : 2 * ρ / (1 + ρ) ≤ 1 :=
          (div_le_one (by linarith [hρ.1])).mpr (by linarith [hρ.2])
        linarith
      have hg_eq : gW w = ((1 - w ^ 2) / (1 - ρ ^ 2)) *
          Real.exp (2 * ρ * (w - ρ) / (1 - ρ ^ 2)) := by
        dsimp only [gW]; rw [rateFun1D_apply]
        have halg : -(((5 : ℝ) - 3) * (-(ρ * (w - ρ)) / (1 - ρ ^ 2) -
            1 / 2 * Real.log (1 - w ^ 2) + 1 / 2 * Real.log (1 - ρ ^ 2))) =
            Real.log ((1 - w ^ 2) / (1 - ρ ^ 2)) + 2 * ρ * (w - ρ) / (1 - ρ ^ 2) := by
          rw [Real.log_div h1w.ne' h1ρ.ne']; ring
        rw [halg, Real.exp_add, Real.exp_log (div_pos h1w h1ρ)]
      rw [hg_eq]
      have h1 : (1 - w ^ 2) / (1 - ρ ^ 2) ≤ 2 * (1 - w) / (1 - ρ ^ 2) :=
        div_le_div_of_nonneg_right (by nlinarith [hw.1, hw.2]) h1ρ.le
      have h2 : Real.exp (2 * ρ * (w - ρ) / (1 - ρ ^ 2)) ≤ Real.exp 1 * Real.exp (-a * (1 - w)) :=
        (Real.exp_le_exp.mpr hexp_le).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
      calc ((1 - w ^ 2) / (1 - ρ ^ 2)) * Real.exp (2 * ρ * (w - ρ) / (1 - ρ ^ 2))
          ≤ (2 * (1 - w) / (1 - ρ ^ 2)) * (Real.exp 1 * Real.exp (-a * (1 - w))) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (div_nonneg (by linarith [hw.2]) h1ρ.le)
        _ = (2 * Real.exp 1 / (1 - ρ ^ 2)) * f w := by dsimp only [f]; ring
    calc ∫ w in Ioo (-1 : ℝ) 1, gW w
        ≤ ∫ w in Ioo (-1 : ℝ) 1, (2 * Real.exp 1 / (1 - ρ ^ 2)) * f w :=
          setIntegral_mono_on hgW_int (hint_f.const_mul _) measurableSet_Ioo hpt
      _ = (2 * Real.exp 1 / (1 - ρ ^ 2)) * ∫ w in Ioo (-1 : ℝ) 1, f w := integral_const_mul _ _
      _ ≤ (2 * Real.exp 1 / (1 - ρ ^ 2)) * (1 / a ^ 2) :=
          mul_le_mul_of_nonneg_left hftc (by positivity)
      _ = Real.exp 1 * (1 - ρ ^ 2) / (2 * ρ ^ 2) := by
          dsimp only [a]; field_simp [h1ρ.ne', hρ.1.ne']
  let gX : ℝ → ℝ := fun x ↦ (1 / √(1 - x ^ 2)) * Real.exp (-(((5 : ℝ) - 3) * orthRateFun x))
  have hIX_le : ∫ x in Ioo (-1 : ℝ) 1, gX x ≤ 2 := by
    have hcongr : EqOn gX (fun x ↦ √(1 - x ^ 2)) (Ioo (-1 : ℝ) 1) := fun x hx ↦ by
      have h := inv_sqrt_mul_exp_neg_orthRateFun_eq (d := 5) (by decide) hx
      rw [show (((5 - 1 : ℕ) : ℝ) - 3) / 2 = 1 / 2 by norm_num, ← sqrt_eq_rpow] at h
      exact h
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
    have hcont : Continuous (fun x : ℝ ↦ √(1 - x ^ 2)) := by fun_prop
    calc ∫ x in Ioo (-1 : ℝ) 1, √(1 - x ^ 2)
        ≤ ∫ _x in Ioo (-1 : ℝ) 1, (1 : ℝ) :=
          setIntegral_mono_on (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            (integrableOn_const (by simp)) measurableSet_Ioo
            (fun x _ ↦ sqrt_le_one.mpr (by nlinarith [sq_nonneg x]))
      _ = 2 := by
          rw [setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num), smul_eq_mul]; norm_num
  have hIX_nn : 0 ≤ ∫ x in Ioo (-1 : ℝ) 1, gX x :=
    setIntegral_nonneg measurableSet_Ioo fun x _ ↦ by dsimp only [gX]; positivity
  have hprod_le : (normConstA 5 ρ)⁻¹ ≤ Real.exp 1 * (1 - ρ ^ 2) / ρ ^ 2 := by
    rw [inv_normConstA_eq_prod_integrals]
    calc (∫ w in Ioo (-1 : ℝ) 1, gW w) * (∫ x in Ioo (-1 : ℝ) 1, gX x)
        ≤ (Real.exp 1 * (1 - ρ ^ 2) / (2 * ρ ^ 2)) * 2 :=
          mul_le_mul hIW_le hIX_le hIX_nn (by positivity)
      _ = Real.exp 1 * (1 - ρ ^ 2) / ρ ^ 2 := by field_simp [hρ.1.ne']
  have hinv_ge : ρ ^ 2 / (Real.exp 1 * (1 - ρ ^ 2)) ≤ normConstA 5 ρ := by
    have h := inv_anti₀ (inv_pos.mpr hA_pos) hprod_le
    rwa [inv_inv, inv_div] at h
  exact (div_le_div_of_nonneg_left (sq_nonneg ρ) (mul_pos (Real.exp_pos 1) h1ρ)
    (by linarith [mul_pos (Real.exp_pos 1) h1ρ])).trans hinv_ge

/-- At dimension $d = 5$, `normConstA 5 ρ` diverges to $+\infty$ as $\rho \to 1^-$. -/
theorem tendsto_normConstA_five_atTop : Tendsto (normConstA 5) (𝓝[<] 1) atTop := by
  rw [tendsto_atTop]; intro M
  let B : ℝ := max M 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let δ : ℝ := min (1 / 2) (1 / (16 * Real.exp 1 * B))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_B : δ ≤ 1 / (16 * Real.exp 1 * B) := min_le_right _ _
  filter_upwards [Ioo_mem_nhdsLT (show 1 - δ < 1 by linarith)] with ρ hρ
  have hρ_gt : 1 / 2 < ρ := by linarith [hρ.1, hδ_half]
  have hρ_ioo : ρ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hρ.2⟩
  have h1ρ_lt : 1 - ρ ^ 2 < 2 * δ := by nlinarith [hρ.1, hρ.2]
  have h1ρ_pos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ_ioo.1, hρ_ioo.2]
  have hM_le : B ≤ ρ ^ 2 / (2 * Real.exp 1 * (1 - ρ ^ 2)) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : δ * (16 * Real.exp 1 * B) ≤ 1 := (le_div_iff₀ (by positivity)).mp hδ_B
    have hρ2 : 1 / 4 < ρ ^ 2 := by nlinarith
    calc B * (2 * Real.exp 1 * (1 - ρ ^ 2))
        ≤ B * (2 * Real.exp 1 * (2 * δ)) := by gcongr
      _ = (1 / 4 : ℝ) * (δ * (16 * Real.exp 1 * B)) := by ring
      _ ≤ 1 / 4 := by linarith
      _ ≤ ρ ^ 2 := hρ2.le
  exact (le_max_left M 1).trans (hM_le.trans (normConstA_five_ge hρ_ioo))

/-- No universal constant $K \ne 0$ can satisfy $A_{\rho, d} \le (d - 3) / K^2$ across all
$\rho \in [0, 1)$, already failing at $d = 5$. -/
theorem not_exists_universal_upper_bound_normConstA :
    ¬ ∃ K : ℝ, K ≠ 0 ∧ ∀ (d : ℕ), 5 ≤ d → ∀ ρ ∈ Ico (0 : ℝ) 1,
      normConstA d ρ ≤ ((d : ℝ) - 3) / K ^ 2 := by
  rintro ⟨K, _, hbd⟩
  obtain ⟨ρ, hgt, hρ⟩ := ((tendsto_normConstA_five_atTop.eventually
    (eventually_gt_atTop (((5 : ℝ) - 3) / K ^ 2))).and
    (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))).exists
  exact not_le_of_gt hgt (hbd 5 le_rfl ρ ⟨hρ.1.le, hρ.2⟩)

/-- Repaired two-sided bounds on the joint normalization constant `normConstA d ρ` for `5 ≤ d` and
`ρ ∈ [0, 1)`. -/
theorem normConstA_bounds {d : ℕ} (hd : 5 ≤ d) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    ((d : ℝ) - 4) / (2 * Real.pi) ≤ normConstA d ρ ∧
      normConstA d ρ ≤ ((d : ℝ) - 3) / (laplaceLowerConst ^ 2 * (1 - ρ ^ 2)) := by
  let dStar : ℝ := (d : ℝ) - 3
  have hd_ge2 : 2 ≤ dStar := by dsimp only [dStar]; linarith [show (5 : ℝ) ≤ d by exact_mod_cast hd]
  have hd1 : 1 ≤ dStar := by linarith
  have hd_sub1 : 1 ≤ dStar - 1 := by linarith
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hK_pos : 0 < laplaceLowerConst := laplaceLowerConst_pos
  let Eρ : ℝ := dStar * ρ ^ 2 / (1 - ρ ^ 2) + (dStar / 2) * Real.log (1 - ρ ^ 2)
  obtain ⟨hlapW_lo, hlapW_hi⟩ := laplace_integral_bounds hd1 hρ
  obtain ⟨hlapX_lo, hlapX_hi⟩ :=
    laplace_integral_bounds hd_sub1 (ρ := (0 : ℝ)) ⟨le_rfl, zero_lt_one⟩
  simp only [mul_zero, zero_mul, zero_pow two_ne_zero, sub_zero, div_one, Real.log_one,
    add_zero, zero_add, Real.exp_zero, mul_one] at hlapX_lo hlapX_hi
  have hIW_eq : ∫ w in Ioo (-1 : ℝ) 1, Real.exp (-(dStar * rateFun1D ρ w)) =
      Real.exp (-Eρ) * ∫ w in Ioo (-1 : ℝ) 1,
        Real.exp (dStar * ρ * w / (1 - ρ ^ 2) + (dStar / 2) * Real.log (1 - w ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
    rw [exp_neg_rateFun1D_eq hρ hw, rpow_def_of_pos (by nlinarith [hw.1, hw.2]), ← Real.exp_add,
      kappaOfRho_apply]; congr 2; ring
  have hIX_eq : ∫ x in Ioo (-1 : ℝ) 1, (1 / √(1 - x ^ 2)) * Real.exp (-(dStar * orthRateFun x)) =
      ∫ x in Ioo (-1 : ℝ) 1, Real.exp (((dStar - 1) / 2) * Real.log (1 - x ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [inv_sqrt_mul_exp_neg_orthRateFun_eq (by omega) hx,
      rpow_def_of_pos (by nlinarith [hx.1, hx.2]), Nat.cast_sub (by omega : 1 ≤ d)]
    congr 1; dsimp only [dStar]; ring
  have hIW_lo : laplaceLowerConst * (1 - ρ ^ 2) / √dStar ≤
      ∫ w in Ioo (-1 : ℝ) 1, Real.exp (-(dStar * rateFun1D ρ w)) := by
    rw [hIW_eq]
    calc laplaceLowerConst * (1 - ρ ^ 2) / √dStar
        = Real.exp (-Eρ) * (laplaceLowerConst * (1 - ρ ^ 2) / √dStar * Real.exp Eρ) := by
          rw [Real.exp_neg]; field_simp [(Real.exp_pos Eρ).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlapW_lo (Real.exp_pos _).le
  have hIW_hi : ∫ w in Ioo (-1 : ℝ) 1, Real.exp (-(dStar * rateFun1D ρ w)) ≤
      √(2 * Real.pi / dStar) := by
    rw [hIW_eq]
    calc _ ≤ Real.exp (-Eρ) * (√(2 * Real.pi / dStar) * Real.exp Eρ) :=
          mul_le_mul_of_nonneg_left hlapW_hi (Real.exp_pos _).le
      _ = √(2 * Real.pi / dStar) := by rw [Real.exp_neg]; field_simp [(Real.exp_pos Eρ).ne']
  have hIX_lo : laplaceLowerConst / √dStar ≤
      ∫ x in Ioo (-1 : ℝ) 1, (1 / √(1 - x ^ 2)) * Real.exp (-(dStar * orthRateFun x)) := by
    rw [hIX_eq]
    exact (div_le_div_of_nonneg_left hK_pos.le (sqrt_pos.mpr (by linarith : 0 < dStar - 1))
      (sqrt_le_sqrt (by linarith : dStar - 1 ≤ dStar))).trans hlapX_lo
  have hIX_hi : ∫ x in Ioo (-1 : ℝ) 1, (1 / √(1 - x ^ 2)) * Real.exp (-(dStar * orthRateFun x)) ≤
      √(2 * Real.pi / (dStar - 1)) := by rwa [hIX_eq]
  have hinv_eq := inv_normConstA_eq_prod_integrals d ρ
  have hA_pos := normConstA_pos (d := d) (by omega) hρ
  have hprod_lo : laplaceLowerConst ^ 2 * (1 - ρ ^ 2) / dStar ≤ (normConstA d ρ)⁻¹ := by
    rw [hinv_eq]
    calc laplaceLowerConst ^ 2 * (1 - ρ ^ 2) / dStar
        = (laplaceLowerConst * (1 - ρ ^ 2) / √dStar) * (laplaceLowerConst / √dStar) := by
          have hs2 : √dStar ^ 2 = dStar := sq_sqrt (by linarith)
          field_simp [(sqrt_pos.mpr (by linarith : 0 < dStar)).ne', (by linarith : dStar ≠ 0)]
          rw [hs2]
      _ ≤ _ := mul_le_mul hIW_lo hIX_lo (by positivity)
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ (Real.exp_pos _).le)
  have hprod_hi : (normConstA d ρ)⁻¹ ≤ 2 * Real.pi / ((d : ℝ) - 4) := by
    rw [hinv_eq]
    have hle_sqrt : √(2 * Real.pi / dStar) ≤ √(2 * Real.pi / (dStar - 1)) :=
      sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith))
    calc _ ≤ √(2 * Real.pi / (dStar - 1)) * √(2 * Real.pi / (dStar - 1)) :=
          mul_le_mul (hIW_hi.trans hle_sqrt) hIX_hi
            (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity) (sqrt_nonneg _)
      _ = 2 * Real.pi / ((d : ℝ) - 4) := by
          rw [mul_self_sqrt (by positivity)]; dsimp only [dStar]; ring
  refine ⟨?_, ?_⟩
  · have h := inv_anti₀ (inv_pos.mpr hA_pos) hprod_hi; rwa [inv_inv, inv_div] at h
  · have h := inv_anti₀ (by positivity) hprod_lo; rwa [inv_inv, inv_div] at h

/-- Companion upper bound on `normConstA 4 ρ` at dimension `d = 4` for `ρ ∈ [0, 1)`. -/
theorem normConstA_le_four {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    normConstA 4 ρ ≤ 1 / (2 * laplaceLowerConst * (1 - ρ ^ 2)) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hK_pos : 0 < laplaceLowerConst := laplaceLowerConst_pos
  let Eρ : ℝ := ρ ^ 2 / (1 - ρ ^ 2) + (1 / 2 : ℝ) * Real.log (1 - ρ ^ 2)
  obtain ⟨hlapW_lo, _⟩ := laplace_integral_bounds (dStar := 1) le_rfl hρ
  simp only [one_mul, sqrt_one, div_one] at hlapW_lo
  have hIW_eq : ∫ w in Ioo (-1 : ℝ) 1, Real.exp (-((((4 : ℕ) : ℝ) - 3) * rateFun1D ρ w)) =
      Real.exp (-Eρ) * ∫ w in Ioo (-1 : ℝ) 1,
        Real.exp (ρ * w / (1 - ρ ^ 2) + (1 / 2 : ℝ) * Real.log (1 - w ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
    have h := exp_neg_rateFun1D_eq (d := 4) hρ hw
    dsimp only at h
    rw [show (((4 : ℕ) : ℝ) - 3) = 1 by norm_num, one_mul] at h ⊢
    rw [h, rpow_def_of_pos (by nlinarith [hw.1, hw.2]), ← Real.exp_add, kappaOfRho_apply]
    congr 1
    · congr 1; dsimp only [Eρ]; ring
    · congr 1; ring
  have hIW_lo : laplaceLowerConst * (1 - ρ ^ 2) ≤
      ∫ w in Ioo (-1 : ℝ) 1, Real.exp (-((((4 : ℕ) : ℝ) - 3) * rateFun1D ρ w)) := by
    rw [hIW_eq]
    calc laplaceLowerConst * (1 - ρ ^ 2)
        = Real.exp (-Eρ) * (laplaceLowerConst * (1 - ρ ^ 2) * Real.exp Eρ) := by
          rw [Real.exp_neg]; field_simp [(Real.exp_pos Eρ).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlapW_lo (Real.exp_pos _).le
  have hIX_eq : ∫ x in Ioo (-1 : ℝ) 1,
      (1 / √(1 - x ^ 2)) * Real.exp (-((((4 : ℕ) : ℝ) - 3) * orthRateFun x)) = 2 := by
    have hcongr : EqOn
        (fun x ↦ (1 / √(1 - x ^ 2)) * Real.exp (-((((4 : ℕ) : ℝ) - 3) * orthRateFun x)))
        (fun _ ↦ (1 : ℝ)) (Ioo (-1 : ℝ) 1) := fun x hx ↦ by
      have h := inv_sqrt_mul_exp_neg_orthRateFun_eq (d := 4) (by decide) hx
      rw [show (((4 - 1 : ℕ) : ℝ) - 3) / 2 = 0 by norm_num, rpow_zero] at h
      exact h
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const,
      Real.volume_real_Ioo_of_le (by norm_num), smul_eq_mul]; norm_num
  have hprod_lo : 2 * laplaceLowerConst * (1 - ρ ^ 2) ≤ (normConstA 4 ρ)⁻¹ := by
    rw [inv_normConstA_eq_prod_integrals, hIX_eq]; linarith
  have h := inv_anti₀ (by positivity) hprod_lo
  rwa [inv_inv, ← one_div] at h

private lemma normConstA_le_of_four_le {d : ℕ} (hd : 4 ≤ d) {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    normConstA d ρ ≤ ((d : ℝ) - 3) / (laplaceLowerConst ^ 2 * (1 - ρ ^ 2)) := by
  by_cases hd5 : 5 ≤ d
  · exact (normConstA_bounds hd5 hρ).2
  · obtain rfl : d = 4 := by omega
    have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    have hK_pos : 0 < laplaceLowerConst := laplaceLowerConst_pos
    have hK_le : laplaceLowerConst ≤ 2 := by
      rw [laplaceLowerConst_def]
      exact ((div_le_one (by positivity)).mpr (by linarith [add_one_le_exp (1 : ℝ)])).trans
        (by norm_num)
    refine (normConstA_le_four hρ).trans ?_
    rw [show ((4 : ℕ) : ℝ) - 3 = 1 by norm_num]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    calc laplaceLowerConst ^ 2 * (1 - ρ ^ 2)
        = (laplaceLowerConst * laplaceLowerConst) * (1 - ρ ^ 2) := by ring
      _ ≤ (2 * laplaceLowerConst) * (1 - ρ ^ 2) := by gcongr
      _ = 2 * laplaceLowerConst * (1 - ρ ^ 2) := by ring

/-! ### Universal upper bound on $G(t)$ -/

/-- Geometric width bound: on $\{(w, x) \in (-1, 1)^2 \mid V_\rho(w, x) \ge \rho^2\}$,
$1 - w \le 18 (1 - \rho^2)$. -/
theorem one_sub_le_eighteen_mul_one_sub_sq_of_simplifiedUtil_ge {ρ w x : ℝ} (hρ : ρ ∈ Ico 0 1)
    (hw : w ∈ Ioo (-1) 1) (hx : x ∈ Ioo (-1) 1) (hV : ρ ^ 2 ≤ simplifiedUtil ρ w x) :
    1 - w ≤ 18 * (1 - ρ ^ 2) := by
  rcases le_or_gt ρ (1 / 2) with hρ_half | hρ_half
  · nlinarith [hρ.1, hw.1]
  · rcases le_or_gt ρ w with hρw | hwρ
    · nlinarith [hρ.1, hρ.2]
    · have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
      have h1w : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
      have hdiff_le : ρ * (ρ - w) ≤ √(1 - ρ ^ 2) * √(1 - w ^ 2) := by
        rw [simplifiedUtil_apply] at hV
        linarith [mul_le_of_le_one_right (by positivity : 0 ≤ √(1 - ρ ^ 2) * √(1 - w ^ 2)) hx.2.le]
      have hsq : (ρ * (ρ - w)) ^ 2 ≤ (1 - ρ ^ 2) * (1 - w ^ 2) := by
        calc (ρ * (ρ - w)) ^ 2 ≤ (√(1 - ρ ^ 2) * √(1 - w ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (by nlinarith) hdiff_le 2
          _ = (1 - ρ ^ 2) * (1 - w ^ 2) := by rw [mul_pow, sq_sqrt h1ρ.le, sq_sqrt h1w.le]
      let s : ℝ := 1 - w
      let ε : ℝ := 1 - ρ
      have hquarter : (1 / 4 : ℝ) * (s - ε) ^ 2 ≤ (ρ * (ρ - w)) ^ 2 := by
        rw [mul_pow, show s - ε = ρ - w by dsimp only [s, ε]; ring]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have hrhs_le : (1 - ρ ^ 2) * (1 - w ^ 2) ≤ 4 * ε * s := by
        calc (1 - ρ ^ 2) * (1 - w ^ 2) ≤ (2 * ε) * (2 * s) :=
              mul_le_mul (by dsimp only [ε]; nlinarith [hρ.2])
                (by dsimp only [s]; nlinarith [hw.2]) h1w.le
                (by dsimp only [ε]; linarith [hρ.2])
          _ = 4 * ε * s := by ring
      have hs_pos : 0 < s := by dsimp only [s]; linarith [hw.2]
      have hs_le : s ≤ 18 * ε := by nlinarith [sq_nonneg ε]
      dsimp only [s, ε] at hs_le; nlinarith [hρ.1, hρ.2]

private lemma integrableOn_and_integral_inv_sqrt_one_sub_sq :
    IntegrableOn (fun x : ℝ ↦ 1 / √(1 - x ^ 2)) (Ioo (-1 : ℝ) 1) ∧
      ∫ x in Ioo (-1 : ℝ) 1, 1 / √(1 - x ^ 2) = Real.pi := by
  have heq : (fun x : ℝ ↦ 1 / √(1 - x ^ 2)) = fun x : ℝ ↦ 1 / √((x - (-1)) * (1 - x)) := by
    ext x; congr 2; ring
  rw [heq]
  have hint_ivl := TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub (a := (-1 : ℝ)) (b := 1)
  have hint_ioo := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hint_ivl
  have hval := TauCeti.integral_one_div_sqrt_mul_sub_mul_sub (a := (-1 : ℝ)) (b := 1) (by norm_num)
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at hval
  exact ⟨hint_ioo, hval⟩

private lemma integrableOn_tailKernel (dStar ρ t : ℝ) (hd : 0 ≤ dStar) (hρ : ρ ∈ Ico 0 1) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ (1 / √(1 - p.2 ^ 2)) * Real.exp (-(dStar * rateFun ρ p.1 p.2)))
      {p : ℝ × ℝ | p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧ t ≤ simplifiedUtil ρ p.1 p.2} := by
  let A : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧ t ≤ simplifiedUtil ρ p.1 p.2}
  let B : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  have hAB : A ⊆ B := fun p hp ↦ ⟨Ioo_subset_Icc_self hp.1, hp.2.1⟩
  obtain ⟨hint_x, _⟩ := integrableOn_and_integral_inv_sqrt_one_sub_sq
  let c : ℝ := Real.exp (-(dStar * minRate ρ t))
  have hB_int : IntegrableOn (fun p : ℝ × ℝ ↦ c * (1 / √(1 - p.2 ^ 2))) B := by
    dsimp only [B]
    rw [← integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Ioo)]
    have heq : B.indicator (fun p : ℝ × ℝ ↦ c * (1 / √(1 - p.2 ^ 2))) = fun p : ℝ × ℝ ↦
        (Icc (-1 : ℝ) 1).indicator (fun _ ↦ c) p.1 *
          (Ioo (-1 : ℝ) 1).indicator (fun x ↦ 1 / √(1 - x ^ 2)) p.2 := by
      ext p; by_cases h1 : p.1 ∈ Icc (-1 : ℝ) 1 <;> by_cases h2 : p.2 ∈ Ioo (-1 : ℝ) 1 <;>
        simp [B, h1, h2]
    rw [heq, Measure.volume_eq_prod ℝ ℝ]
    exact ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc).mul_prod
      (hint_x.integrable_indicator measurableSet_Ioo)
  have hA_meas : MeasurableSet A := measurableSet_tailRegion ρ t
  refine (hB_int.mono_set hAB).mono' ?_ ?_
  · have hm : Measurable (fun p : ℝ × ℝ ↦
        (1 / √(1 - p.2 ^ 2)) * Real.exp (-(dStar * rateFun ρ p.1 p.2))) := by
      have hmR : Measurable (fun p : ℝ × ℝ ↦ rateFun ρ p.1 p.2) := by
        simp only [rateFun_apply]; fun_prop
      have hm1 : Measurable (fun p : ℝ × ℝ ↦ 1 / √(1 - p.2 ^ 2)) := by fun_prop
      exact hm1.mul (Real.continuous_exp.measurable.comp (hmR.const_mul dStar).neg)
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hA_meas] with p hp
    rw [Real.norm_of_nonneg (by positivity)]
    have hJ_le : minRate ρ t ≤ rateFun ρ p.1 p.2 := by
      rw [minRate_def]
      exact csInf_le ⟨0, fun _ ⟨q, ⟨hq1, hq2, _⟩, hq⟩ ↦ hq ▸ rateFun_nonneg hρ hq1 hq2⟩
        ⟨p, hp, rfl⟩
    have hexp : Real.exp (-(dStar * rateFun ρ p.1 p.2)) ≤ c :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc (1 / √(1 - p.2 ^ 2)) * Real.exp (-(dStar * rateFun ρ p.1 p.2))
        ≤ (1 / √(1 - p.2 ^ 2)) * c := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = c * (1 / √(1 - p.2 ^ 2)) := mul_comm _ _

/-- Universal positive constant $18 \pi / K^2$ in the upper bound on `tailProbG`. -/
def tailUpperConst : ℝ := 18 * Real.pi / laplaceLowerConst ^ 2

theorem tailUpperConst_def : tailUpperConst = 18 * Real.pi / laplaceLowerConst ^ 2 := by rfl

/-- The constant `tailUpperConst` is strictly positive. -/
theorem tailUpperConst_pos : 0 < tailUpperConst := by
  rw [tailUpperConst_def]; have := laplaceLowerConst_pos; positivity

/-- Universal upper bound $G(t) \le K_1 (d - 3) \exp(-(d - 3) J_\rho(t))$ for `4 ≤ d`,
`ρ ∈ [0, 1)`, and any `t : ℝ`. -/
theorem tailProbG_le {d : ℕ} (hd : 4 ≤ d) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) (t : ℝ) :
    tailProbG d ρ t ≤
      tailUpperConst * ((d : ℝ) - 3) * Real.exp (-(((d : ℝ) - 3) * minRate ρ t)) := by
  let dStar : ℝ := (d : ℝ) - 3
  have hd1 : 1 ≤ dStar := by dsimp only [dStar]; linarith [show (4 : ℝ) ≤ d by exact_mod_cast hd]
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hK_pos : 0 < laplaceLowerConst := laplaceLowerConst_pos
  rcases lt_or_ge t (ρ ^ 2) with ht_lt | ht_ge
  · have := isProbabilityMeasure_samplePairMeasure (d := d) (by omega) hρ
    rw [minRate_eq_zero_of_le hρ ht_lt.le, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have hK_lt1 : laplaceLowerConst ≤ 1 := by
      rw [laplaceLowerConst_def]
      exact (div_le_one (by positivity)).mpr (by linarith [add_one_le_exp (1 : ℝ)])
    have h1_le_const : 1 ≤ tailUpperConst := by
      rw [tailUpperConst_def, one_le_div (by positivity)]
      linarith [(pow_le_one₀ hK_pos.le hK_lt1 : laplaceLowerConst ^ 2 ≤ 1), Real.two_le_pi]
    exact measureReal_le_one.trans (by nlinarith)
  · rw [tailProbG_eq_setIntegral hd hρ t]
    let A : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧ t ≤ simplifiedUtil ρ p.1 p.2}
    let B : Set (ℝ × ℝ) := Icc (1 - 18 * (1 - ρ ^ 2)) 1 ×ˢ Ioo (-1 : ℝ) 1
    have hAB : A ⊆ B := by
      rintro p ⟨hw, hx, hV⟩
      refine Set.mem_prod.mpr ⟨⟨?_, hw.2.le⟩, hx⟩
      linarith [one_sub_le_eighteen_mul_one_sub_sq_of_simplifiedUtil_ge hρ hw hx
        (ht_ge.trans hV)]
    obtain ⟨hint_x, hval_x⟩ := integrableOn_and_integral_inv_sqrt_one_sub_sq
    let c : ℝ := Real.exp (-(dStar * minRate ρ t))
    let dom : ℝ × ℝ → ℝ := fun p ↦ c * (1 / √(1 - p.2 ^ 2))
    have hdom_int : IntegrableOn dom B := by
      dsimp only [B]
      rw [← integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Ioo)]
      have heq : B.indicator dom = fun p : ℝ × ℝ ↦
          (Icc (1 - 18 * (1 - ρ ^ 2)) 1).indicator (fun _ ↦ c) p.1 *
            (Ioo (-1 : ℝ) 1).indicator (fun x ↦ 1 / √(1 - x ^ 2)) p.2 := by
        ext p; by_cases h1 : p.1 ∈ Icc (1 - 18 * (1 - ρ ^ 2)) 1 <;>
          by_cases h2 : p.2 ∈ Ioo (-1 : ℝ) 1 <;> simp [B, dom, h1, h2]
      rw [heq, Measure.volume_eq_prod ℝ ℝ]
      exact ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator
        measurableSet_Icc).mul_prod (hint_x.integrable_indicator measurableSet_Ioo)
    have hpt_le : ∀ p ∈ A,
        (1 / √(1 - p.2 ^ 2)) * Real.exp (-(dStar * rateFun ρ p.1 p.2)) ≤ dom p := fun p hp ↦ by
      have hJ_le : minRate ρ t ≤ rateFun ρ p.1 p.2 := by
        rw [minRate_def]
        exact csInf_le ⟨0, fun _ ⟨q, ⟨hq1, hq2, _⟩, hq⟩ ↦ hq ▸ rateFun_nonneg hρ hq1 hq2⟩
          ⟨p, hp, rfl⟩
      have hexp : Real.exp (-(dStar * rateFun ρ p.1 p.2)) ≤ c :=
        Real.exp_le_exp.mpr (by dsimp only [dStar] at *; nlinarith)
      exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_comm _ _)
    have hA_meas : MeasurableSet A := measurableSet_tailRegion ρ t
    have hint_le : ∫ p in A, (1 / √(1 - p.2 ^ 2)) * Real.exp (-(dStar * rateFun ρ p.1 p.2)) ≤
        18 * (1 - ρ ^ 2) * Real.pi * c := by
      calc ∫ p in A, (1 / √(1 - p.2 ^ 2)) * Real.exp (-(dStar * rateFun ρ p.1 p.2))
          ≤ ∫ p in A, dom p := setIntegral_mono_on (integrableOn_tailKernel dStar ρ t (by linarith)
              hρ) (hdom_int.mono_set hAB) hA_meas hpt_le
        _ ≤ ∫ p in B, dom p :=
            setIntegral_mono_set hdom_int
              (Filter.Eventually.of_forall fun _ ↦ by dsimp only [dom]; positivity)
              (Filter.Eventually.of_forall hAB)
        _ = (∫ _w in Icc (1 - 18 * (1 - ρ ^ 2)) 1, c) *
              ∫ x in Ioo (-1 : ℝ) 1, 1 / √(1 - x ^ 2) := by
            dsimp only [B, dom]; rw [Measure.volume_eq_prod ℝ ℝ]
            exact setIntegral_prod_mul (fun _ ↦ c) (fun x ↦ 1 / √(1 - x ^ 2)) _ _
        _ = 18 * (1 - ρ ^ 2) * Real.pi * c := by
            rw [hval_x, setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
            ring
    calc normConstA d ρ * ∫ p in A,
            (1 / √(1 - p.2 ^ 2)) * Real.exp (-(dStar * rateFun ρ p.1 p.2))
        ≤ (dStar / (laplaceLowerConst ^ 2 * (1 - ρ ^ 2))) *
            (18 * (1 - ρ ^ 2) * Real.pi * c) :=
          mul_le_mul (normConstA_le_of_four_le hd hρ) hint_le
            (setIntegral_nonneg hA_meas fun _ _ ↦ by positivity) (by positivity)
      _ = tailUpperConst * dStar * c := by
          rw [tailUpperConst_def]; field_simp [hK_pos.ne', h1ρ.ne']

/-! ### Uniform and pointwise lower bounds on $G(t)$ -/

private def xReq (ρ t w : ℝ) : ℝ := (t - ρ * w) / (√(1 - ρ ^ 2) * √(1 - w ^ 2))

private lemma rotated_sq_sum_any_x {ρ w : ℝ} (hρ : ρ ∈ Ico 0 1) (hw : w ∈ Ioo (-1) 1) (x : ℝ) :
    (simplifiedUtil ρ w x) ^ 2 + (√(1 - ρ ^ 2) * w - ρ * √(1 - w ^ 2) * x) ^ 2 +
      (1 - w ^ 2) * (1 - x ^ 2) = 1 := by
  have hsρ := sq_sqrt (by nlinarith [hρ.1, hρ.2] : 0 ≤ 1 - ρ ^ 2)
  have hsw := sq_sqrt (by nlinarith [hw.1, hw.2] : 0 ≤ 1 - w ^ 2)
  rw [simplifiedUtil_apply]
  linear_combination (w ^ 2 + √(1 - w ^ 2) ^ 2 * x ^ 2) * hsρ + x ^ 2 * hsw

private lemma optBoundaryPt_margin {ρ_max T ρ t : ℝ} (hρ_max : ρ_max ∈ Ico 0 1)
    (hT : T ∈ Ico 0 1) (hρ_icc : ρ ∈ Icc 0 ρ_max) (ht_icc : t ∈ Icc (ρ ^ 2) T) :
    let cρ := 1 - ρ_max ^ 2
    let γ₀ := 2 * (1 - T ^ 2) / (√(1 + 4 / cρ) + 1)
    γ₀ ≤ 1 - t ^ 2 - qOpt ρ t ^ 2 ∧
      1 - t ^ 2 - qOpt ρ t ^ 2 ≤ 1 - (optBoundaryPt ρ t).1 ^ 2 := by
  intro cρ γ₀
  have hρ : ρ ∈ Ico 0 1 := ⟨hρ_icc.1, hρ_icc.2.trans_lt hρ_max.2⟩
  have ht : t ∈ Ico (ρ ^ 2) 1 := ⟨ht_icc.1, ht_icc.2.trans_lt hT.2⟩
  have ht_ioo : t ∈ Ioo (-1) 1 := ⟨by nlinarith [sq_nonneg ρ, ht.1], ht.2⟩
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hcρ_pos : 0 < cρ := by dsimp only [cρ]; nlinarith [hρ_max.1, hρ_max.2]
  have hcρ_le : cρ ≤ 1 - ρ ^ 2 := by dsimp only [cρ]; nlinarith [hρ_icc.1, hρ_icc.2]
  set D : ℝ := √(1 + 4 * (ρ ^ 2 / (1 - ρ ^ 2)) * (1 - t ^ 2)) + 1
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hrad : 0 ≤ 1 + 4 * (ρ ^ 2 / (1 - ρ ^ 2)) * (1 - t ^ 2) := by
    have : 0 ≤ 1 - t ^ 2 := by nlinarith [ht_ioo.1, ht_ioo.2]
    positivity
  have hD_ident : D * (D - 2) = 4 * (ρ ^ 2 / (1 - ρ ^ 2)) * (1 - t ^ 2) := by
    have hsrad := sq_sqrt hrad; dsimp only [D]; linear_combination hsrad
  have hD_ident' : (1 - ρ ^ 2) * (D * (D - 2)) = 4 * ρ ^ 2 * (1 - t ^ 2) := by
    rw [hD_ident]; field_simp [h1ρ.ne']
  have hu₀_eq : 1 - t ^ 2 - qOpt ρ t ^ 2 = 2 * (1 - t ^ 2) / D := by
    have hq_def : qOpt ρ t = 2 * (1 - t ^ 2) * (ρ / √(1 - ρ ^ 2)) / D := by rw [qOpt_def]
    rw [hq_def, div_pow, mul_pow, div_pow, sq_sqrt h1ρ.le]
    field_simp [hD_pos.ne', h1ρ.ne']; linear_combination (1 - t ^ 2) * hD_ident'
  have hγ_le : γ₀ ≤ 1 - t ^ 2 - qOpt ρ t ^ 2 := by
    rw [hu₀_eq]; dsimp only [γ₀]
    have hnum : 2 * (1 - T ^ 2) ≤ 2 * (1 - t ^ 2) := by
      have : 0 ≤ t := (sq_nonneg ρ).trans ht_icc.1; nlinarith [ht_icc.2]
    have hden : D ≤ √(1 + 4 / cρ) + 1 := by
      dsimp only [D]; gcongr
      have h1 : ρ ^ 2 * (1 - t ^ 2) ≤ 1 := by nlinarith [sq_nonneg ρ, hρ.2, sq_nonneg t, ht.2]
      have h2 : ρ ^ 2 / (1 - ρ ^ 2) * (1 - t ^ 2) ≤ 1 / cρ := by
        rw [div_mul_eq_mul_div]
        exact (div_le_div_of_nonneg_right h1 h1ρ.le).trans
          (div_le_div_of_nonneg_left zero_le_one hcρ_pos hcρ_le)
      calc 4 * (ρ ^ 2 / (1 - ρ ^ 2)) * (1 - t ^ 2)
          = 4 * (ρ ^ 2 / (1 - ρ ^ 2) * (1 - t ^ 2)) := by ring
        _ ≤ 4 * (1 / cρ) := mul_le_mul_of_nonneg_left h2 zero_le_four
        _ = 4 / cρ := by ring
    exact (div_le_div_of_nonneg_left (by nlinarith [hT.1, hT.2]) hD_pos hden).trans
      (div_le_div_of_nonneg_right hnum hD_pos.le)
  set wt : ℝ := (optBoundaryPt ρ t).1
  set xt : ℝ := (optBoundaryPt ρ t).2
  have hwt_ioo : wt ∈ Ioo (-1) 1 := (optBoundaryPt_mem_Ioo hρ ht).1
  have hwt_eq : wt = ρ * t + √(1 - ρ ^ 2) * qOpt ρ t := by
    dsimp only [wt]; rw [optBoundaryPt_def]
  have hxt_eq : xt = (√(1 - ρ ^ 2) * t - ρ * qOpt ρ t) / √(1 - wt ^ 2) := by
    dsimp only [xt]; rw [optBoundaryPt_def]; dsimp only; rw [← hwt_eq]
  have hq_opt : √(1 - ρ ^ 2) * wt - ρ * √(1 - wt ^ 2) * xt = qOpt ρ t := by
    have hsw := (sqrt_pos.mpr (by nlinarith [hwt_ioo.1, hwt_ioo.2] : 0 < 1 - wt ^ 2)).ne'
    rw [hxt_eq, mul_assoc ρ, mul_div_cancel₀ _ hsw, hwt_eq]
    linear_combination qOpt ρ t * sq_sqrt h1ρ.le
  have hrot := rotated_sq_sum_any_x hρ hwt_ioo xt
  rw [show simplifiedUtil ρ wt xt = t from simplifiedUtil_optBoundaryPt hρ ht, hq_opt] at hrot
  have h1wt : 0 < 1 - wt ^ 2 := by nlinarith [hwt_ioo.1, hwt_ioo.2]
  have hrem_nn : 0 ≤ (1 - wt ^ 2) * xt ^ 2 := mul_nonneg h1wt.le (sq_nonneg xt)
  exact ⟨hγ_le, by linarith⟩

private lemma rateFun_xr_sub_minRate_le {γ₀ dStar ρ t w : ℝ} (hγ₀_pos : 0 < γ₀)
    (hd_pos : 0 < dStar) (hρ : ρ ∈ Ico 0 1) (ht : t ∈ Ico (ρ ^ 2) 1)
    (hw_ioo : w ∈ Ioo (-1) 1) (hxr_ioo : xReq ρ t w ∈ Ioo (-1) 1)
    (hu₀_ge : γ₀ ≤ 1 - t ^ 2 - qOpt ρ t ^ 2)
    (hqw_diff : |(w - ρ * t) / √(1 - ρ ^ 2) - qOpt ρ t| ≤ (γ₀ / 6) / √dStar)
    (hqw_diff0 : |(w - ρ * t) / √(1 - ρ ^ 2) - qOpt ρ t| ≤ γ₀ / 6) :
    rateFun ρ w (xReq ρ t w) - minRate ρ t ≤ (5 / 36 : ℝ) / dStar := by
  have ht_ioo : t ∈ Ioo (-1) 1 := ⟨by nlinarith [sq_nonneg ρ, ht.1], ht.2⟩
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  set xr : ℝ := xReq ρ t w
  set qw : ℝ := (w - ρ * t) / √(1 - ρ ^ 2)
  set u₀ : ℝ := 1 - t ^ 2 - qOpt ρ t ^ 2
  set u₁ : ℝ := 1 - t ^ 2 - qw ^ 2
  have hu₀_pos : 0 < u₀ := one_sub_sq_sub_qOpt_sq_pos hρ ht_ioo
  have hV_xr : simplifiedUtil ρ w xr = t := by
    rw [simplifiedUtil_apply, show xr = (t - ρ * w) / (√(1 - ρ ^ 2) * √(1 - w ^ 2)) from rfl]
    field_simp [(sqrt_pos.mpr h1ρ).ne',
      (sqrt_pos.mpr (by nlinarith [hw_ioo.1, hw_ioo.2] : 0 < 1 - w ^ 2)).ne']; ring
  have hq_xr : √(1 - ρ ^ 2) * w - ρ * √(1 - w ^ 2) * xr = qw := by
    rw [show xr = (t - ρ * w) / (√(1 - ρ ^ 2) * √(1 - w ^ 2)) from rfl,
      show qw = (w - ρ * t) / √(1 - ρ ^ 2) from rfl]
    have hsρ2 := sq_sqrt h1ρ.le
    field_simp [(sqrt_pos.mpr h1ρ).ne',
      (sqrt_pos.mpr (by nlinarith [hw_ioo.1, hw_ioo.2] : 0 < 1 - w ^ 2)).ne']
    rw [hsρ2]; ring
  have hrot := rotated_sq_sum_any_x hρ hw_ioo xr
  rw [hV_xr, hq_xr] at hrot
  have hu₁_pos : 0 < u₁ := by
    have h1w : 0 < 1 - w ^ 2 := by nlinarith [hw_ioo.1, hw_ioo.2]
    have h1xr : 0 < 1 - xr ^ 2 := by nlinarith [hxr_ioo.1, hxr_ioo.2]
    have : 0 < (1 - w ^ 2) * (1 - xr ^ 2) := mul_pos h1w h1xr
    dsimp only [u₁]; linarith
  have hq0_nn : 0 ≤ qOpt ρ t := qOpt_nonneg hρ ht_ioo
  have hq0_le1 : qOpt ρ t ≤ 1 := by
    have : qOpt ρ t ^ 2 ≤ 1 := by dsimp only [u₀] at hu₀_pos; nlinarith [sq_nonneg t]
    nlinarith
  have hqw_le1 : qw ≤ 1 := by
    have : qw ^ 2 ≤ 1 := by dsimp only [u₁] at hu₁_pos; nlinarith [sq_nonneg t]
    nlinarith
  have hu₀_le1 : u₀ ≤ 1 := by dsimp only [u₀]; nlinarith [sq_nonneg t, sq_nonneg (qOpt ρ t)]
  have hu₁_ge : u₀ / 2 ≤ u₁ := by
    have hq0_abs : |qOpt ρ t| ≤ 1 := abs_le.mpr ⟨by linarith, hq0_le1⟩
    have hqw_abs : |qw| ≤ 1 := abs_le.mpr ⟨by
      have : qw ^ 2 ≤ 1 := by dsimp only [u₁] at hu₁_pos; nlinarith [sq_nonneg t]
      nlinarith, hqw_le1⟩
    have hsum_q : |qw + qOpt ρ t| ≤ 3 := by
      linarith [abs_sub_abs_le_abs_sub qw (qOpt ρ t), abs_add_le qw (qOpt ρ t)]
    have hprod_q : |(qw - qOpt ρ t) * (qw + qOpt ρ t)| ≤ γ₀ / 2 := by
      rw [abs_mul]; exact (mul_le_mul hqw_diff0 hsum_q (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    have hid : u₁ = u₀ - (qw - qOpt ρ t) * (qw + qOpt ρ t) := by dsimp only [u₁, u₀]; ring
    linarith [(abs_le.mp hprod_q).2]
  have hnum_le : u₀ + 2 * qOpt ρ t * (qw + qOpt ρ t) ≤ 5 := by
    have hprod : 2 * qOpt ρ t * (qw + qOpt ρ t) ≤ 4 := by nlinarith
    linarith
  have hsq_q : (qw - qOpt ρ t) ^ 2 ≤ (γ₀ / 6) ^ 2 / dStar := by
    calc (qw - qOpt ρ t) ^ 2 = |qw - qOpt ρ t| ^ 2 := (sq_abs _).symm
      _ ≤ ((γ₀ / 6) / √dStar) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hqw_diff 2
      _ = (γ₀ / 6) ^ 2 / dStar := by rw [div_pow, sq_sqrt hd_pos.le]
  have hnum2 : (qw - qOpt ρ t) ^ 2 * (u₀ + 2 * qOpt ρ t * (qw + qOpt ρ t)) ≤
      ((γ₀ / 6) ^ 2 / dStar) * 5 := by
    rcases le_or_gt (u₀ + 2 * qOpt ρ t * (qw + qOpt ρ t)) 0 with hnp | hp
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hnp).trans (by positivity)
    · exact mul_le_mul hsq_q hnum_le hp.le (by positivity)
  have hden_ge : γ₀ ^ 2 ≤ 2 * u₀ * u₁ := by
    have h1 : γ₀ ^ 2 ≤ u₀ ^ 2 := pow_le_pow_left₀ hγ₀_pos.le hu₀_ge 2
    have h2 : u₀ ^ 2 ≤ 2 * u₀ * u₁ := by nlinarith [hu₀_pos]
    exact h1.trans h2
  rw [minRate_eq_explicit hρ ht, (rateFun_eq_rotated hρ hw_ioo hxr_ioo).2, hV_xr, hq_xr,
    minRateExplicit_def]; dsimp only
  have hfoc : ρ / √(1 - ρ ^ 2) = qOpt ρ t / u₀ :=
    (eq_div_iff hu₀_pos.ne').mpr (qOpt_foc hρ ht_ioo)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hu₀_pos hu₁_pos)
  rw [Real.log_div hu₀_pos.ne' hu₁_pos.ne'] at hlog
  have halg1 : (ρ ^ 2 / (1 - ρ ^ 2) * (1 - t) - ρ / √(1 - ρ ^ 2) * qw -
      1 / 2 * Real.log u₁ + 1 / 2 * Real.log (1 - ρ ^ 2)) -
      (ρ ^ 2 / (1 - ρ ^ 2) * (1 - t) - ρ / √(1 - ρ ^ 2) * qOpt ρ t -
        1 / 2 * Real.log u₀ + 1 / 2 * Real.log (1 - ρ ^ 2)) =
      -(qOpt ρ t / u₀) * (qw - qOpt ρ t) + (1 / 2 : ℝ) * (Real.log u₀ - Real.log u₁) := by
    rw [hfoc]; ring
  have halg2 : -(qOpt ρ t / u₀) * (qw - qOpt ρ t) + (1 / 2 : ℝ) * (u₀ / u₁ - 1) =
      (qw - qOpt ρ t) ^ 2 * (u₀ + 2 * qOpt ρ t * (qw + qOpt ρ t)) / (2 * u₀ * u₁) := by
    have hu_diff : u₀ - u₁ = qw ^ 2 - qOpt ρ t ^ 2 := by dsimp only [u₀, u₁]; ring
    field_simp [hu₀_pos.ne', hu₁_pos.ne']
    linear_combination -2 * qOpt ρ t * (qw - qOpt ρ t) * hu_diff
  have hstep1 : (ρ ^ 2 / (1 - ρ ^ 2) * (1 - t) - ρ / √(1 - ρ ^ 2) * qw -
      1 / 2 * Real.log (1 - t ^ 2 - qw ^ 2) + 1 / 2 * Real.log (1 - ρ ^ 2)) -
      (ρ ^ 2 / (1 - ρ ^ 2) * (1 - t) - ρ / √(1 - ρ ^ 2) * qOpt ρ t -
        1 / 2 * Real.log (1 - t ^ 2 - qOpt ρ t ^ 2) + 1 / 2 * Real.log (1 - ρ ^ 2)) ≤
      -(qOpt ρ t / u₀) * (qw - qOpt ρ t) + (1 / 2 : ℝ) * (u₀ / u₁ - 1) := by
    change (ρ ^ 2 / (1 - ρ ^ 2) * (1 - t) - ρ / √(1 - ρ ^ 2) * qw -
      1 / 2 * Real.log u₁ + 1 / 2 * Real.log (1 - ρ ^ 2)) -
      (ρ ^ 2 / (1 - ρ ^ 2) * (1 - t) - ρ / √(1 - ρ ^ 2) * qOpt ρ t -
        1 / 2 * Real.log u₀ + 1 / 2 * Real.log (1 - ρ ^ 2)) ≤ _
    rw [halg1]; linarith
  refine hstep1.trans (halg2.trans_le ?_)
  refine ((div_le_div_of_nonneg_right hnum2 (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)).trans_eq ?_
  field_simp [hd_pos.ne', hγ₀_pos.ne']; ring

private lemma tube_mem_and_rate_sub_le {cρ γ₀ dStar ρ t w x : ℝ} (hcρ_pos : 0 < cρ)
    (hcρ_le1 : cρ ≤ 1) (hγ₀_pos : 0 < γ₀) (_hγ₀_le1 : γ₀ ≤ 1) (hd1 : 1 ≤ dStar)
    (hρ : ρ ∈ Ico 0 1) (hcρ_le : cρ ≤ 1 - ρ ^ 2) (ht : t ∈ Ico (ρ ^ 2) 1)
    (hu₀_ge : γ₀ ≤ 1 - t ^ 2 - qOpt ρ t ^ 2)
    (hwt_u0 : 1 - t ^ 2 - qOpt ρ t ^ 2 ≤ 1 - (optBoundaryPt ρ t).1 ^ 2)
    (hw_diff : |w - (optBoundaryPt ρ t).1| ≤ (γ₀ * √cρ / 6) / √dStar)
    (hx_mem : x ∈ Icc (xReq ρ t w) (xReq ρ t w + (γ₀ / 12) / dStar)) :
    w ∈ Ioo (-1) 1 ∧ x ∈ Ioo (-1) 1 ∧ t ≤ simplifiedUtil ρ w x ∧
      dStar * (rateFun ρ w x - minRate ρ t) ≤ 1 := by
  have hd_pos : 0 < dStar := by linarith
  have h1_le_sqd : 1 ≤ √dStar := one_le_sqrt.mpr hd1
  have ht_ioo : t ∈ Ioo (-1) 1 := ⟨by nlinarith [sq_nonneg ρ, ht.1], ht.2⟩
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  set wt : ℝ := (optBoundaryPt ρ t).1
  set u₀ : ℝ := 1 - t ^ 2 - qOpt ρ t ^ 2
  have hu₀_pos : 0 < u₀ := one_sub_sq_sub_qOpt_sq_pos hρ ht_ioo
  have hwt_ioo : wt ∈ Ioo (-1) 1 := (optBoundaryPt_mem_Ioo hρ ht).1
  have hw_diff0 : |w - wt| ≤ γ₀ / 6 := by
    have hsc : √cρ ≤ 1 := sqrt_le_one.mpr hcρ_le1
    exact hw_diff.trans ((div_le_self (by positivity) h1_le_sqd).trans (by nlinarith))
  have h1w_ge : γ₀ / 2 ≤ 1 - w ^ 2 := by
    have hwt_abs : |wt| ≤ 1 := abs_le.mpr ⟨hwt_ioo.1.le, hwt_ioo.2.le⟩
    have hsum_abs : |w + wt| ≤ 3 := by linarith [abs_sub_abs_le_abs_sub w wt, abs_add_le w wt]
    have hprod_abs : |(w - wt) * (w + wt)| ≤ γ₀ / 2 := by
      rw [abs_mul]; exact (mul_le_mul hw_diff0 hsum_abs (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    have hid : 1 - w ^ 2 = (1 - wt ^ 2) - (w - wt) * (w + wt) := by ring
    linarith [(abs_le.mp hprod_abs).2]
  have hw_ioo : w ∈ Ioo (-1) 1 := by constructor <;> nlinarith
  set xr : ℝ := xReq ρ t w
  set qw : ℝ := (w - ρ * t) / √(1 - ρ ^ 2)
  have hV_xr : simplifiedUtil ρ w xr = t := by
    rw [simplifiedUtil_apply, show xr = (t - ρ * w) / (√(1 - ρ ^ 2) * √(1 - w ^ 2)) from rfl]
    field_simp [(sqrt_pos.mpr h1ρ).ne', (sqrt_pos.mpr (by linarith : 0 < 1 - w ^ 2)).ne']; ring
  have hq_xr : √(1 - ρ ^ 2) * w - ρ * √(1 - w ^ 2) * xr = qw := by
    rw [show xr = (t - ρ * w) / (√(1 - ρ ^ 2) * √(1 - w ^ 2)) from rfl,
      show qw = (w - ρ * t) / √(1 - ρ ^ 2) from rfl]
    have hsρ2 := sq_sqrt h1ρ.le
    field_simp [(sqrt_pos.mpr h1ρ).ne', (sqrt_pos.mpr (by linarith : 0 < 1 - w ^ 2)).ne']
    rw [hsρ2]; ring
  have hqw_diff : |qw - qOpt ρ t| ≤ (γ₀ / 6) / √dStar := by
    have hwt_eq : wt = ρ * t + √(1 - ρ ^ 2) * qOpt ρ t := by
      dsimp only [wt]; rw [optBoundaryPt_def]
    have hqw_sub : qw - qOpt ρ t = (w - wt) / √(1 - ρ ^ 2) := by
      rw [show qw = (w - ρ * t) / √(1 - ρ ^ 2) from rfl, hwt_eq]
      field_simp [(sqrt_pos.mpr h1ρ).ne']; ring
    rw [hqw_sub, abs_div, abs_of_pos (sqrt_pos.mpr h1ρ)]
    calc |w - wt| / √(1 - ρ ^ 2) ≤ ((γ₀ * √cρ / 6) / √dStar) / √(1 - ρ ^ 2) :=
          div_le_div_of_nonneg_right hw_diff (sqrt_nonneg _)
      _ ≤ ((γ₀ * √cρ / 6) / √dStar) / √cρ :=
          div_le_div_of_nonneg_left (by positivity) (sqrt_pos.mpr hcρ_pos) (sqrt_le_sqrt hcρ_le)
      _ = (γ₀ / 6) / √dStar := by
          field_simp [(sqrt_pos.mpr hcρ_pos).ne', (sqrt_pos.mpr hd_pos).ne']
  have hqw_diff0 : |qw - qOpt ρ t| ≤ γ₀ / 6 :=
    hqw_diff.trans (div_le_self (by positivity) h1_le_sqd)
  set u₁ : ℝ := 1 - t ^ 2 - qw ^ 2
  have hu₁_ge : u₀ / 2 ≤ u₁ := by
    have hq0_abs : |qOpt ρ t| ≤ 1 := abs_le.mpr ⟨by nlinarith [hu₀_pos, sq_nonneg t],
      by nlinarith [hu₀_pos, sq_nonneg t]⟩
    have hsum_q : |qw + qOpt ρ t| ≤ 3 := by
      linarith [abs_sub_abs_le_abs_sub qw (qOpt ρ t), abs_add_le qw (qOpt ρ t)]
    have hprod_q : |(qw - qOpt ρ t) * (qw + qOpt ρ t)| ≤ γ₀ / 2 := by
      rw [abs_mul]; exact (mul_le_mul hqw_diff0 hsum_q (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    have hid : u₁ = u₀ - (qw - qOpt ρ t) * (qw + qOpt ρ t) := by dsimp only [u₁, u₀]; ring
    linarith [(abs_le.mp hprod_q).2]
  have hu₁_pos : 0 < u₁ := by linarith
  have h1xr_ge : γ₀ / 2 ≤ 1 - xr ^ 2 := by
    have hrot := rotated_sq_sum_any_x hρ hw_ioo xr
    rw [hV_xr, hq_xr] at hrot
    have h1xr_nn : 0 ≤ 1 - xr ^ 2 :=
      nonneg_of_mul_nonneg_right (by dsimp only [u₁] at hu₁_pos; linarith)
        (by nlinarith [hw_ioo.1, hw_ioo.2] : 0 < 1 - w ^ 2)
    dsimp only [u₁] at hu₁_ge; nlinarith [sq_nonneg w]
  have hxr_ioo : xr ∈ Ioo (-1) 1 := by constructor <;> nlinarith
  have hx_diff_nn : 0 ≤ x - xr := by linarith [hx_mem.1]
  have hx_diff0 : x - xr ≤ γ₀ / 12 :=
    (by linarith [hx_mem.2] : x - xr ≤ (γ₀ / 12) / dStar).trans (div_le_self (by positivity) hd1)
  have h1x_ge : γ₀ / 4 ≤ 1 - x ^ 2 := by
    have hxr_abs : |xr| ≤ 1 := abs_le.mpr ⟨hxr_ioo.1.le, hxr_ioo.2.le⟩
    have hx_abs : |x - xr| ≤ γ₀ / 12 := by rwa [abs_of_nonneg hx_diff_nn]
    have hsum_x : |x + xr| ≤ 3 := by linarith [abs_sub_abs_le_abs_sub x xr, abs_add_le x xr]
    have hprod_x : |(x - xr) * (x + xr)| ≤ γ₀ / 4 := by
      rw [abs_mul, abs_of_nonneg hx_diff_nn]
      exact (mul_le_mul hx_diff0 hsum_x (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hid : 1 - x ^ 2 = (1 - xr ^ 2) - (x - xr) * (x + xr) := by ring
    linarith [(abs_le.mp hprod_x).2]
  have hx_ioo : x ∈ Ioo (-1) 1 := by constructor <;> nlinarith
  have hV_ge : t ≤ simplifiedUtil ρ w x := by
    rw [← hV_xr, simplifiedUtil_apply, simplifiedUtil_apply]
    linarith [mul_le_mul_of_nonneg_left hx_mem.1 (by positivity : 0 ≤ √(1 - ρ ^ 2) * √(1 - w ^ 2))]
  have hI_xr : rateFun ρ w xr - minRate ρ t ≤ (5 / 36 : ℝ) / dStar :=
    rateFun_xr_sub_minRate_le hγ₀_pos hd_pos hρ ht hw_ioo hxr_ioo hu₀_ge hqw_diff hqw_diff0
  have hI_orth : orthRateFun x - orthRateFun xr ≤ (1 / 3 : ℝ) / dStar := by
    have h1xr_pos : 0 < 1 - xr ^ 2 := by linarith
    have h1x_pos : 0 < 1 - x ^ 2 := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos h1xr_pos h1x_pos)
    rw [Real.log_div h1xr_pos.ne' h1x_pos.ne'] at hlog
    have halg : orthRateFun x - orthRateFun xr =
        (1 / 2 : ℝ) * (Real.log (1 - xr ^ 2) - Real.log (1 - x ^ 2)) := by
      rw [orthRateFun_apply, orthRateFun_apply]; ring
    have hprod_le : (x - xr) * (x + xr) ≤ 2 * ((γ₀ / 12) / dStar) := by
      rcases le_or_gt (x + xr) 0 with hnp | hp
      · exact (mul_nonpos_of_nonneg_of_nonpos hx_diff_nn hnp).trans (by positivity)
      · calc (x - xr) * (x + xr)
            ≤ ((γ₀ / 12) / dStar) * 2 :=
              mul_le_mul (by linarith [hx_mem.2]) (by linarith [hx_ioo.2, hxr_ioo.2])
                hp.le (by positivity)
          _ = 2 * ((γ₀ / 12) / dStar) := by ring
    calc orthRateFun x - orthRateFun xr
        ≤ (1 / 2 : ℝ) * ((1 - xr ^ 2) / (1 - x ^ 2) - 1) := by rw [halg]; linarith
      _ = ((x - xr) * (x + xr)) / (2 * (1 - x ^ 2)) := by field_simp [h1x_pos.ne']; ring
      _ ≤ (2 * ((γ₀ / 12) / dStar)) / (2 * (γ₀ / 4)) :=
          (div_le_div_of_nonneg_right hprod_le (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
      _ = (1 / 3 : ℝ) / dStar := by field_simp [hd_pos.ne', hγ₀_pos.ne']; ring
  have htot : rateFun ρ w x - minRate ρ t ≤ (17 / 36 : ℝ) / dStar := by
    rw [show rateFun ρ w x - minRate ρ t =
        (rateFun ρ w xr - minRate ρ t) + (orthRateFun x - orthRateFun xr) by
      rw [rateFun_eq_add ρ w x, rateFun_eq_add ρ w xr]; ring]
    exact (add_le_add hI_xr hI_orth).trans_eq (by ring)
  refine ⟨hw_ioo, hx_ioo, hV_ge, ?_⟩
  calc dStar * (rateFun ρ w x - minRate ρ t)
      ≤ dStar * ((17 / 36 : ℝ) / dStar) := mul_le_mul_of_nonneg_left htot hd_pos.le
    _ = 17 / 36 := mul_div_cancel₀ _ hd_pos.ne'
    _ ≤ 1 := by norm_num

/-- Uniform lower bound on `tailProbG d ρ t` over compact parameter boxes
`ρ ∈ [0, ρ_max]` and `t ≤ t_max` (`ρ_max, t_max ∈ [0, 1)`) for all `d ≥ 5`. -/
theorem exists_tailProbG_lower_bound_uniform {ρ_max t_max : ℝ}
    (hρ_max : ρ_max ∈ Ico (0 : ℝ) 1) (ht_max : t_max ∈ Ico (0 : ℝ) 1) :
    ∃ K₂ > 0, ∀ (d : ℕ), 5 ≤ d → ∀ ρ ∈ Icc 0 ρ_max, ∀ t ≤ t_max,
      K₂ / √((d : ℝ) - 3) * Real.exp (-(((d : ℝ) - 3) * minRate ρ t)) ≤ tailProbG d ρ t := by
  let T : ℝ := max t_max (ρ_max ^ 2)
  have hT : T ∈ Ico 0 1 := ⟨ht_max.1.trans (le_max_left _ _),
    max_lt ht_max.2 (by nlinarith [hρ_max.1, hρ_max.2])⟩
  let cρ : ℝ := 1 - ρ_max ^ 2
  have hcρ_pos : 0 < cρ := by dsimp only [cρ]; nlinarith [hρ_max.1, hρ_max.2]
  have hcρ_le1 : cρ ≤ 1 := by dsimp only [cρ]; nlinarith [sq_nonneg ρ_max]
  let γ₀ : ℝ := 2 * (1 - T ^ 2) / (√(1 + 4 / cρ) + 1)
  have h1T : 0 < 1 - T ^ 2 := by nlinarith [hT.1, hT.2]
  have hγ₀_pos : 0 < γ₀ := div_pos (by positivity) (by positivity)
  have hγ₀_le1 : γ₀ ≤ 1 := by
    dsimp only [γ₀]; rw [div_le_one (by positivity)]
    have h1 : 1 ≤ √(1 + 4 / cρ) :=
      one_le_sqrt.mpr (by linarith [div_nonneg zero_le_four hcρ_pos.le])
    nlinarith [sq_nonneg T]
  let δ₀ : ℝ := γ₀ * √cρ / 6
  let δ₁ : ℝ := γ₀ / 12
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hδ₁_pos : 0 < δ₁ := by dsimp only [δ₁]; positivity
  let K₂ : ℝ := δ₀ * δ₁ / (2 * Real.pi * Real.exp 1)
  refine ⟨K₂, by dsimp only [K₂]; positivity, ?_⟩
  have hmain : ∀ (d : ℕ), 5 ≤ d → ∀ ρ ∈ Icc 0 ρ_max, ∀ t ∈ Icc (ρ ^ 2) T,
      K₂ / √((d : ℝ) - 3) * Real.exp (-(((d : ℝ) - 3) * minRate ρ t)) ≤ tailProbG d ρ t := by
    intro d hd ρ hρ_icc t ht_icc
    have hρ : ρ ∈ Ico 0 1 := ⟨hρ_icc.1, hρ_icc.2.trans_lt hρ_max.2⟩
    have ht : t ∈ Ico (ρ ^ 2) 1 := ⟨ht_icc.1, ht_icc.2.trans_lt hT.2⟩
    have hcρ_le : cρ ≤ 1 - ρ ^ 2 := by dsimp only [cρ]; nlinarith [hρ_icc.1, hρ_icc.2]
    let dStar : ℝ := (d : ℝ) - 3
    have hd_ge2 : 2 ≤ dStar := by
      dsimp only [dStar]; linarith [show (5 : ℝ) ≤ d by exact_mod_cast hd]
    have hd_pos : 0 < dStar := by linarith
    obtain ⟨hu₀_ge, hwt_u0⟩ := optBoundaryPt_margin hρ_max hT hρ_icc ht_icc
    let wt : ℝ := (optBoundaryPt ρ t).1
    let Iw : Set ℝ := Icc (wt - δ₀ / √dStar) (wt + δ₀ / √dStar)
    let R : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | p.1 ∈ Iw ∧ p.2 ∈ Icc (xReq ρ t p.1) (xReq ρ t p.1 + δ₁ / dStar)}
    let A : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo (-1) 1 ∧ t ≤ simplifiedUtil ρ p.1 p.2}
    have htube : ∀ p ∈ R, p ∈ A ∧ dStar * (rateFun ρ p.1 p.2 - minRate ρ t) ≤ 1 := by
      rintro ⟨w, x⟩ ⟨hw_mem, hx_mem⟩
      have hw_diff : |w - wt| ≤ δ₀ / √dStar :=
        abs_le.mpr ⟨by linarith [hw_mem.1], by linarith [hw_mem.2]⟩
      obtain ⟨hw_ioo, hx_ioo, hV_ge, hrate⟩ := tube_mem_and_rate_sub_le hcρ_pos hcρ_le1 hγ₀_pos
        hγ₀_le1 (by linarith) hρ hcρ_le ht hu₀_ge hwt_u0 hw_diff hx_mem
      exact ⟨⟨hw_ioo, hx_ioo, hV_ge⟩, hrate⟩
    rw [tailProbG_eq_setIntegral (by omega) hρ t]
    have hR_meas : MeasurableSet R := by
      have hmx : Measurable (xReq ρ t) := by
        rw [show xReq ρ t = fun w ↦ (t - ρ * w) / (√(1 - ρ ^ 2) * √(1 - w ^ 2)) from rfl]
        fun_prop
      exact (measurableSet_Icc.preimage measurable_fst).inter
        ((measurableSet_le (hmx.comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd ((hmx.comp measurable_fst).add_const _)))
    have hR_sub_box : R ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun p hp ↦
      ⟨Ioo_subset_Icc_self (htube p hp).1.1, Ioo_subset_Icc_self (htube p hp).1.2.1⟩
    have hR_fin : volume R ≠ ⊤ :=
      ne_top_of_le_ne_top (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
        (measure_mono hR_sub_box)
    let cJ : ℝ := Real.exp (-(dStar * minRate ρ t))
    let cLow : ℝ := (Real.exp 1)⁻¹ * cJ
    have hpt_ge : ∀ p ∈ R, cLow ≤
        (1 / √(1 - p.2 ^ 2)) * Real.exp (-(dStar * rateFun ρ p.1 p.2)) := fun p hp ↦ by
      obtain ⟨hpA, hrate⟩ := htube p hp
      have h1x_pos : 0 < 1 - p.2 ^ 2 := by nlinarith [hpA.2.1.1, hpA.2.1.2]
      have h1_le_inv : 1 ≤ 1 / √(1 - p.2 ^ 2) :=
        (one_le_div (sqrt_pos.mpr h1x_pos)).mpr (sqrt_le_one.mpr (by nlinarith [sq_nonneg p.2]))
      have hexp_ge : cLow ≤ Real.exp (-(dStar * rateFun ρ p.1 p.2)) := by
        dsimp only [cLow, cJ]; rw [← Real.exp_neg, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      exact (one_mul cLow).symm.trans_le
        (mul_le_mul h1_le_inv hexp_ge (by dsimp only [cLow, cJ]; positivity) (by positivity))
    have hvol_R : volume.real R = (2 * δ₀ / √dStar) * (δ₁ / dStar) := by
      have hind_int : Integrable (R.indicator (fun _ ↦ (1 : ℝ))) volume :=
        ((integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne).mono_set
          hR_sub_box).integrable_indicator hR_meas
      rw [← integral_indicator_one hR_meas, Measure.volume_eq_prod ℝ ℝ]
      rw [Measure.volume_eq_prod ℝ ℝ] at hind_int
      change ∫ x : ℝ × ℝ, R.indicator (fun _ ↦ (1 : ℝ)) x ∂(volume.prod volume) = _
      rw [integral_prod _ hind_int]
      have hslice : (fun w : ℝ ↦ ∫ x : ℝ, R.indicator (fun _ ↦ (1 : ℝ)) (w, x)) =
          Iw.indicator (fun _ ↦ δ₁ / dStar) := by
        ext w; by_cases hw : w ∈ Iw
        · rw [indicator_of_mem hw]
          have h2 : (fun x : ℝ ↦ R.indicator (fun _ ↦ (1 : ℝ)) (w, x)) =
              (Icc (xReq ρ t w) (xReq ρ t w + δ₁ / dStar)).indicator (fun _ ↦ (1 : ℝ)) := by
            ext x; simp only [R, indicator, mem_ofPred_eq, hw, true_and]
          rw [h2, integral_indicator measurableSet_Icc, setIntegral_const,
            Real.volume_real_Icc_of_le (by linarith [div_nonneg hδ₁_pos.le hd_pos.le]),
            smul_eq_mul]; ring
        · rw [indicator_of_notMem hw]
          have h2 : (fun x : ℝ ↦ R.indicator (fun _ ↦ (1 : ℝ)) (w, x)) = 0 := by ext x; simp [R, hw]
          rw [h2, Pi.zero_def, integral_zero]
      rw [hslice, integral_indicator measurableSet_Icc, setIntegral_const,
        Real.volume_real_Icc_of_le (by linarith [div_nonneg hδ₀_pos.le (sqrt_nonneg dStar)]),
        smul_eq_mul]; ring
    have hA_int := integrableOn_tailKernel dStar ρ t hd_pos.le hρ
    have hint_ge : (2 * δ₀ * δ₁ / (dStar * √dStar)) * cLow ≤
        ∫ p in A, (1 / √(1 - p.2 ^ 2)) * Real.exp (-(dStar * rateFun ρ p.1 p.2)) := by
      calc (2 * δ₀ * δ₁ / (dStar * √dStar)) * cLow
          = ∫ _p in R, cLow := by rw [setIntegral_const, smul_eq_mul, hvol_R]; ring_nf
        _ ≤ ∫ p in R, (1 / √(1 - p.2 ^ 2)) * Real.exp (-(dStar * rateFun ρ p.1 p.2)) :=
            setIntegral_mono_on (integrableOn_const hR_fin)
              (hA_int.mono_set fun p hp ↦ (htube p hp).1) hR_meas hpt_ge
        _ ≤ ∫ p in A, (1 / √(1 - p.2 ^ 2)) * Real.exp (-(dStar * rateFun ρ p.1 p.2)) :=
            setIntegral_mono_set hA_int
              (Filter.Eventually.of_forall fun _ ↦ by positivity)
              (Filter.Eventually.of_forall fun p hp ↦ (htube p hp).1)
    have hA_ge : dStar / (4 * Real.pi) ≤ normConstA d ρ := by
      have h1 : dStar / (4 * Real.pi) ≤ ((d : ℝ) - 4) / (2 * Real.pi) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        dsimp only [dStar]; nlinarith [Real.pi_pos]
      exact h1.trans (normConstA_bounds hd hρ).1
    calc K₂ / √dStar * cJ
        = (dStar / (4 * Real.pi)) * ((2 * δ₀ * δ₁ / (dStar * √dStar)) * cLow) := by
          dsimp only [K₂, cLow]
          field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne', hd_pos.ne',
            (sqrt_pos.mpr hd_pos).ne']; ring
      _ ≤ normConstA d ρ * ∫ p in A,
            (1 / √(1 - p.2 ^ 2)) * Real.exp (-(dStar * rateFun ρ p.1 p.2)) :=
          mul_le_mul hA_ge hint_ge (by dsimp only [cLow, cJ]; positivity)
            (normConstA_pos (by omega) hρ).le
  intro d hd ρ hρ_icc t ht_le
  have hρ : ρ ∈ Ico 0 1 := ⟨hρ_icc.1, hρ_icc.2.trans_lt hρ_max.2⟩
  rcases le_or_gt (ρ ^ 2) t with ht_ge | ht_lt
  · exact hmain d hd ρ hρ_icc t ⟨ht_ge, ht_le.trans (le_max_left _ _)⟩
  · have := isProbabilityMeasure_samplePairMeasure (d := d) (by omega) hρ
    have hρ2_T : ρ ^ 2 ≤ T :=
      (pow_le_pow_left₀ hρ_icc.1 hρ_icc.2 2).trans (le_max_right _ _)
    have hmono : tailProbG d ρ (ρ ^ 2) ≤ tailProbG d ρ t := by
      rw [tailProbG_def, tailProbG_def]
      exact measureReal_mono fun p ⟨hp1, hp2, hV⟩ ↦ ⟨hp1, hp2, ht_lt.le.trans hV⟩
    rw [minRate_eq_zero_of_le hρ ht_lt.le, ← minRate_eq_zero_of_le hρ le_rfl]
    exact (hmain d hd ρ hρ_icc (ρ ^ 2) ⟨le_rfl, hρ2_T⟩).trans hmono

/-- Pointwise lower bound $G(t) \ge \frac{K_2}{\sqrt{d - 3}} \exp(-(d - 3) J_\rho(t))$ for fixed
`ρ ∈ [0, 1)`, `t < 1`, and all `d ≥ 5`. -/
theorem exists_tailProbG_lower_bound {ρ t : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) (ht : t < 1) :
    ∃ K₂ > 0, ∀ (d : ℕ), 5 ≤ d →
      K₂ / √((d : ℝ) - 3) * Real.exp (-(((d : ℝ) - 3) * minRate ρ t)) ≤ tailProbG d ρ t := by
  let t_max : ℝ := max t (ρ ^ 2)
  have ht_max : t_max ∈ Ico 0 1 :=
    ⟨(sq_nonneg ρ).trans (le_max_right _ _), max_lt ht (by nlinarith [hρ.1, hρ.2])⟩
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := exists_tailProbG_lower_bound_uniform hρ ht_max
  exact ⟨K₂, hK₂_pos, fun d hd ↦ hK₂ d hd ρ ⟨hρ.1, le_rfl⟩ t (le_max_left _ _)⟩

end Papers.arxiv_2605_23944
end
end
