module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Brutsche, Lukas Riepl, "Sharp
   adaptive nonparametric testing for constant volatility", arXiv:2604.25668,
   https://arxiv.org/abs/2604.25668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25668.Defs
public import Papers.arxiv_2604_25668.ModelLaw
public import Papers.arxiv_2604_25668.KernelAnalysis
public import Papers.arxiv_2604_25668.HolderBounds
public import Papers.arxiv_2604_25668.Calibration
public import Papers.arxiv_2604_25668.UpperBoundError

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Upper-Bound Deterministic Signal Excess Estimates

Establishes the deterministic signal lower bounds exceeding the calibration correction `corrTerm`:
for `0 < β ≤ 1` with the optimal recovery kernel `optKernel β` and sharp constant `optConst β L`
(`upperSignalTerm_sub_corrTerm_tendsto_sharp`), and for general `β > 0` and arbitrary admissible
kernels `ψ` (`upperSignalTerm_sub_corrTerm_tendsto_general`).

## Main declarations

* `Papers.«arxiv-2604.25668».rateSeq_pos`, `rateSeq_tendsto_zero`, `rateSeq_mono_beta`:
  positivity, zero convergence, and `β`-monotonicity of the minimax rate `rateSeq β n`.
* `Papers.«arxiv-2604.25668».upperSignalTerm_sub_corrTerm_tendsto_sharp`: uniform signal excess
  lower bound for `0 < β ≤ 1` with `ψ = optKernel β` and `optConst β L`.
* `Papers.«arxiv-2604.25668».upperSignalTerm_sub_corrTerm_tendsto_general`: uniform signal excess
  lower bound for general `(β, L) ∈ Icc β₁ β₂ ×ˢ Icc L₁ L₂` and any admissible kernel `ψ`.

## Source correspondence

* `arXiv:2604.25668` (`Volatility_testing.tex`): Section 4.3 (`Proof of Theorem 3.4` Item (1)
  for `β ≤ 1` and `β > 1`, L856–941, and `Proof of Theorem 3.5`, L994–997).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2604_25668

/-! ### Grid-cell and minimax-rate helpers -/

private lemma gridCell_len {n : ℕ} (k : Fin n) :
    gridPoint n (k + 1) - gridPoint n k = 1 / (n : ℝ) := by
  rw [gridPoint_def, gridPoint_def]; push_cast; ring

private lemma gridCell_volume_real {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    volume.real (Ioc (gridPoint n k) (gridPoint n (k + 1))) = 1 / (n : ℝ) := by
  rw [Real.volume_real_Ioc_of_le (by rw [gridPoint_def, gridPoint_def]; gcongr; omega),
    gridCell_len]

private lemma gridCell_subset_Ioc {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    Ioc (gridPoint n k) (gridPoint n (k + 1)) ⊆ Ioc (0 : ℝ) 1 := fun _ hs ↦
  ⟨lt_of_le_of_lt (by rw [gridPoint_def]; positivity) hs.1,
    hs.2.trans (by rw [gridPoint_def, div_le_one (Nat.cast_pos.mpr hn)]; exact_mod_cast k.isLt)⟩

private lemma gridCell_subset_Icc {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    Ioc (gridPoint n k) (gridPoint n (k + 1)) ⊆ Icc (0 : ℝ) 1 :=
  (gridCell_subset_Ioc hn k).trans Ioc_subset_Icc_self

private lemma bigLambda_sq (ψ : ℝ → ℝ) (n : ℕ) (t h : ℝ) :
    bigLambda ψ n t h ^ 2 = bigLambdaSq ψ n t h :=
  bigLambda_def ψ n t h ▸ Real.sq_sqrt (bigLambdaSq_nonneg _ _ _ _)

private lemma upperSignalTerm_eq_dev {ψ σ : ℝ → ℝ} (hσ : IsValidVolatility σ) {n : ℕ}
    (hn : 1 ≤ n) (p : ℝ × ℝ) :
    upperSignalTerm ψ σ n p = ((1 / √2) * ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k *
      ((n : ℝ) * ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)),
        ((σ s) ^ 2 / unitL2Sq σ - 1))) / bigLambda ψ n p.1 p.2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hSpos : 0 < unitL2Sq σ := hσ.unitL2Sq_pos
  have hcell (k : Fin n) :
      (n : ℝ) * ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), ((σ s) ^ 2 / unitL2Sq σ - 1) =
        (cellAvgSq σ n k - unitL2Sq σ) / unitL2Sq σ := by
    have hint := ((isValidVolatility_iff.mp hσ).2.2.mono_set (gridCell_subset_Ioc hn k)).div_const
      (unitL2Sq σ)
    rw [integral_sub hint (integrableOn_const (μ := volume) (C := (1 : ℝ)) measure_Ioc_lt_top.ne),
      integral_div, setIntegral_const, smul_eq_mul, gridCell_volume_real hn k, mul_one, mul_sub,
      ← mul_div_assoc, ← cellAvgSq_def, mul_one_div_cancel hn_pos.ne']
    field_simp [hSpos.ne']
  rw [upperSignalTerm_def]; simp_rw [hcell, mul_div_assoc', ← Finset.sum_div]
  field_simp [hSpos.ne']

private lemma upperSignalTerm_ge_of_sgn {ψ σ : ℝ → ℝ} (hσ : IsValidVolatility σ) {n : ℕ}
    (hn : 1 ≤ n) (p : ℝ × ℝ) (sgn : ℝ) (hsgn : |sgn| = 1) :
    ((1 / √2) * ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k *
        ((n : ℝ) * ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)),
          sgn * ((σ s) ^ 2 / unitL2Sq σ - 1))) / bigLambda ψ n p.1 p.2 ≤
      |upperSignalTerm ψ σ n p| := by
  rw [upperSignalTerm_eq_dev hσ hn p]
  have hsum_eq : ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k *
      ((n : ℝ) * ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)),
        sgn * ((σ s) ^ 2 / unitL2Sq σ - 1)) =
      sgn * ∑ k : Fin n, lambdaCoeff ψ n p.1 p.2 k *
        ((n : ℝ) * ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)),
          ((σ s) ^ 2 / unitL2Sq σ - 1)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul]; ring
  rw [hsum_eq, ← mul_assoc (1 / √2) sgn _, mul_comm (1 / √2) sgn, mul_assoc sgn (1 / √2) _,
    mul_div_assoc sgn]
  exact (le_abs_self _).trans_eq (by rw [abs_mul, hsgn, one_mul])

private lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) :=
  (Real.log_le_log (Real.exp_pos 1) ((Real.exp_one_lt_d9.trans (by norm_num)).le.trans
    (by exact_mod_cast hn : (3 : ℝ) ≤ n))).trans' (by rw [Real.log_exp])

private lemma log_div_nat_le_one {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.log (n : ℝ) / (n : ℝ) ∧ Real.log (n : ℝ) / (n : ℝ) ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact ⟨div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) hn_pos,
    (div_le_one hn_pos).mpr (by linarith [Real.log_le_sub_one_of_pos hn_pos])⟩

/-- Positivity of the minimax separation rate `rateSeq β n` for `2 ≤ n`. -/
lemma rateSeq_pos {β : ℝ} {n : ℕ} (hn : 2 ≤ n) : 0 < rateSeq β n :=
  rateSeq_def β n ▸ Real.rpow_pos_of_pos (log_div_nat_le_one hn).1 _

private lemma tendsto_log_rpow_div_rpow_nat (p : ℝ) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ p / (n : ℝ) ^ q) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_rpow_atTop p hq).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

private lemma tendsto_sqrt_mul_eps {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n)
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n ↦ ε n * √(Real.log (n : ℝ))) atTop atTop := by
  rw [tendsto_atTop]; intro M
  filter_upwards [eventually_ge_atTop 2, hε_log.eventually_ge_atTop ((max M 0) ^ 2)] with n hn hge
  refine (le_max_left M 0).trans ((Real.le_sqrt_of_sq_le ?_).trans_eq
    (Real.sqrt_sq (mul_nonneg (hε_pos n).le (Real.sqrt_nonneg _))))
  rwa [mul_pow, Real.sq_sqrt (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le]

/-- Convergence `rateSeq β n → 0` as `n → ∞` for `0 < β`. -/
lemma rateSeq_tendsto_zero {β : ℝ} (hβ : 0 < β) : Tendsto (rateSeq β) atTop (𝓝 0) := by
  have hpow := (by simpa using tendsto_log_rpow_div_rpow_nat 1 one_pos :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0)).rpow_const
    (p := β / (2 * β + 1)) (Or.inr (by positivity))
  rw [Real.zero_rpow (by positivity)] at hpow; exact hpow.congr fun n ↦ (rateSeq_def β n).symm

private lemma rpow_neg_le_rateSeq {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) ^ (-β / (2 * β + 1)) ≤ rateSeq β n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [rateSeq_def, show -β / (2 * β + 1) = -(β / (2 * β + 1)) by ring,
    Real.rpow_neg hn_pos.le, ← Real.inv_rpow hn_pos.le]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  simpa only [div_eq_mul_inv, one_div] using
    le_mul_of_one_le_left (inv_nonneg.mpr hn_pos.le) (one_le_log_of_three_le hn)

private lemma rpow_neg_inv_le_rateSeq_rpow {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) ^ (-1 / (2 * β + 1)) ≤ (rateSeq β n) ^ (1 / β) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) (rpow_neg_le_rateSeq hβ hn)
    (by positivity : 0 ≤ 1 / β)
  rwa [← Real.rpow_mul hn_pos.le,
    show (-β / (2 * β + 1)) * (1 / β) = -1 / (2 * β + 1) by field_simp [hβ.ne']] at h1

private lemma nat_rpow_le_mul_rateSeq_rpow {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) ^ (2 * β / (2 * β + 1)) ≤ (n : ℝ) * (rateSeq β n) ^ (1 / β) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine (mul_le_mul_of_nonneg_left (rpow_neg_inv_le_rateSeq_rpow hβ hn) hn_pos.le).trans_eq' ?_
  conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_add hn_pos]; congr 1; field_simp [show 2 * β + 1 ≠ 0 by linarith]; ring

/-- Antitonicity `rateSeq β₂ n ≤ rateSeq β₁ n` for `0 < β₁ ≤ β₂` and `2 ≤ n`. -/
lemma rateSeq_mono_beta {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) {n : ℕ}
    (hn : 2 ≤ n) : rateSeq β₂ n ≤ rateSeq β₁ n := by
  have hlog := log_div_nat_le_one hn; rw [rateSeq_def, rateSeq_def]
  exact Real.rpow_le_rpow_of_exponent_ge hlog.1 hlog.2
    ((div_le_div_iff₀ (by positivity) (by linarith)).mpr (by linarith))

private lemma rpow_ge_self_of_one_le {x p : ℝ} (hx : 1 ≤ x) (hp : 1 ≤ p) : x ≤ x ^ p :=
  (Real.rpow_one x).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hx hp)

private lemma rpow_two_add_inv {x β : ℝ} (hx : 0 < x) (hβ : 0 < β) :
    x ^ (2 : ℕ) * x ^ (1 / β) = x ^ ((2 * β + 1) / β) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hx]; congr 1; push_cast; field_simp [hβ.ne']

private lemma rpow_one_add_inv_two {x β : ℝ} (hx : 0 < x) (hβ : 0 < β) :
    x * x ^ (1 / (2 * β)) = x ^ ((2 * β + 1) / (2 * β)) := by
  conv_lhs => arg 1; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]; congr 1; field_simp [hβ.ne']

private lemma lambdaCoeff_nonneg_of_nonneg {ψ : ℝ → ℝ} (hψ : ∀ x, 0 ≤ ψ x) (n : ℕ)
    (t h : ℝ) (k : Fin n) : 0 ≤ lambdaCoeff ψ n t h k :=
  lambdaCoeff_def ψ n t h k ▸ mul_nonneg (Real.sqrt_nonneg _)
    (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ psiScale_def ψ t h s ▸ hψ _)

private lemma mul_setIntegral_gridCell_ge {g : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    (hg_int : IntegrableOn g (Ioc (gridPoint n k) (gridPoint n (k + 1)))) {c : ℝ}
    (hpt : ∀ s ∈ Ioc (gridPoint n k) (gridPoint n (k + 1)), c ≤ g s) :
    c ≤ (n : ℝ) * ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), g s := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hint := setIntegral_mono_on (integrableOn_const (μ := volume) (C := c)
    measure_Ioc_lt_top.ne) hg_int measurableSet_Ioc hpt
  rw [setIntegral_const, smul_eq_mul, gridCell_volume_real hn k] at hint
  exact (mul_le_mul_of_nonneg_left hint hn_pos.le).trans_eq' (by field_simp [hn_pos.ne'])

private lemma integral_pos_of_isAdmissibleKernel {ψ : ℝ → ℝ} (hψ : IsAdmissibleKernel ψ) :
    0 < ∫ x : ℝ, ψ x ∧ 0 < realL2Sq ψ := by
  have hψ' := isAdmissibleKernel_iff.mp hψ
  have hsupp2 : HasCompactSupport (fun x ↦ (ψ x) ^ 2) := hψ.hasCompactSupport.mono
    (Function.support_subset_iff'.mpr fun x hx ↦ by rw [Function.notMem_support.mp hx]; ring)
  exact ⟨(integral_pos_iff_support_of_nonneg hψ'.1
      (hψ.continuous.integrable_of_hasCompactSupport hψ.hasCompactSupport)).2
      (hψ.continuous.isOpen_support.measure_pos volume ⟨0, by simp [hψ'.2.1]⟩),
    realL2Sq_def ψ ▸ (integral_pos_iff_support_of_nonneg (fun x ↦ sq_nonneg (ψ x))
      ((hψ.continuous.pow 2).integrable_of_hasCompactSupport hsupp2)).2
      ((hψ.continuous.pow 2).isOpen_support.measure_pos volume ⟨0, by simp [hψ'.2.1]⟩)⟩

private lemma sum_integral_gridCells_eq_real {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : Function.support f ⊆ Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k : Fin n, ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), f s = ∫ s : ℝ, f s := by
  have hmono (k : ℕ) : gridPoint n k ≤ gridPoint n (k + 1) := by
    rw [gridPoint_def, gridPoint_def]; gcongr; omega
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), f s),
    Finset.sum_congr rfl fun k _ ↦ (intervalIntegral.integral_of_le (hmono k)).symm,
    intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hmono k)).mpr hf_cont.integrableOn_Ioc,
    show gridPoint n 0 = 0 by simp [gridPoint_def],
    show gridPoint n n = 1 by simp [gridPoint_def, (Nat.cast_pos.mpr hn).ne'],
    intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by_contra fun hne ↦
    hs (Ioo_subset_Ioc_self (hf_supp (Function.mem_support.mpr hne)))

private lemma integral_psiScale_eq (ψ : ℝ → ℝ) (t : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ s : ℝ, psiScale ψ t h s = h * ∫ u : ℝ, ψ u := by
  simp_rw [psiScale_def]; rw [integral_sub_right_eq_self (fun s ↦ ψ (s / h)) t,
    Measure.integral_comp_div ψ h, smul_eq_mul, abs_of_pos hh]

private lemma floor_mul_eq_of_Ioo {n : ℕ} (hn : 0 < (n : ℝ)) {x : ℝ} (hx : 0 ≤ x) {k : ℕ}
    (h1 : gridPoint n k < x) (h2 : x < gridPoint n (k + 1)) : Nat.floor ((n : ℝ) * x) = k :=
  (Nat.floor_eq_iff (mul_nonneg hn.le hx)).mpr
    ⟨by rw [gridPoint_def, div_lt_iff₀ hn] at h1; linarith,
     by rw [gridPoint_def, lt_div_iff₀ hn] at h2; push_cast at h2; linarith⟩

private lemma corrTerm_le_of_lower {C_lo β₀ : ℝ} (hClo : 0 < C_lo) (hβ₀ : 0 < β₀) :
    ∃ D ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ (ψ : ℝ → ℝ) (p : ℝ × ℝ),
      bigLambda ψ n p.1 p.2 ≤ 1 →
      C_lo * (n : ℝ) ^ (-1 / (2 * β₀ + 1)) ≤ bigLambdaSq ψ n p.1 p.2 →
      corrTerm n (2 * Real.log (1 / bigLambda ψ n p.1 p.2)) (bigLambda ψ n p.1 p.2) ≤
        √(2 / (2 * β₀ + 1)) * √(Real.log (n : ℝ)) + D := by
  let D₀ : ℝ := max 0 (Real.log (1 / C_lo)); let D : ℝ := √(2 * D₀) + 1
  have hD0 : 0 ≤ D₀ := le_max_left _ _; have hden_exp : 0 < β₀ / (2 * β₀ + 1) := by positivity
  have htend : Tendsto (fun n : ℕ ↦ ((2 / (2 * β₀ + 1)) * Real.log (n : ℝ) + 2 * D₀) /
        (√C_lo * (n : ℝ) ^ (β₀ / (2 * β₀ + 1)))) atTop (𝓝 0) := by
    have hsum := ((tendsto_log_rpow_div_rpow_nat 1 hden_exp).const_mul
      (2 / (2 * β₀ + 1) / √C_lo)).add ((tendsto_log_rpow_div_rpow_nat 0 hden_exp).const_mul
        (2 * D₀ / √C_lo))
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr' (eventually_ge_atTop 2 |>.mono fun n _ ↦ ?_)
    dsimp only; rw [Real.rpow_one, Real.rpow_zero]; field_simp [(Real.sqrt_pos.mpr hClo).ne']
  refine ⟨D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 3, htend.eventually_le_const zero_lt_one] with
    n hn3 hle1 ψ p hL_le1 hLsq_ge
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hLsq_pos : 0 < bigLambdaSq ψ n p.1 p.2 :=
    lt_of_lt_of_le (mul_pos hClo (Real.rpow_pos_of_pos hn_pos _)) hLsq_ge
  have hLpos : 0 < bigLambda ψ n p.1 p.2 := bigLambda_def ψ n p.1 p.2 ▸ Real.sqrt_pos.mpr hLsq_pos
  have hinv_le : 1 / bigLambdaSq ψ n p.1 p.2 ≤ (1 / C_lo) * (n : ℝ) ^ (1 / (2 * β₀ + 1)) :=
    (one_div_le_one_div_of_le (mul_pos hClo (Real.rpow_pos_of_pos hn_pos _)) hLsq_ge).trans_eq
      (by rw [one_div, mul_inv, ← Real.rpow_neg hn_pos.le, neg_div, neg_neg, ← one_div])
  have h2mul : 2 * (2 * Real.log (1 / bigLambda ψ n p.1 p.2)) ≤
      (2 / (2 * β₀ + 1)) * Real.log (n : ℝ) + 2 * D₀ := by
    have hlog : 2 * Real.log (1 / bigLambda ψ n p.1 p.2) ≤
        (1 / (2 * β₀ + 1)) * Real.log (n : ℝ) + D₀ := by
      rw [show (2 : ℝ) * Real.log (1 / bigLambda ψ n p.1 p.2) =
          ((2 : ℕ) : ℝ) * Real.log (1 / bigLambda ψ n p.1 p.2) by norm_num,
        ← Real.log_pow, div_pow, one_pow, bigLambda_sq]
      have hl := Real.log_le_log (one_div_pos.mpr hLsq_pos) hinv_le
      rw [Real.log_mul (one_div_pos.mpr hClo).ne' (Real.rpow_pos_of_pos hn_pos _).ne',
        Real.log_rpow hn_pos] at hl
      linarith [le_max_right (0 : ℝ) (Real.log (1 / C_lo))]
    linarith [hlog, (by ring :
      (2 / (2 * β₀ + 1)) * Real.log (n : ℝ) = 2 * ((1 / (2 * β₀ + 1)) * Real.log (n : ℝ)))]
  have hsqrt : √(2 * (2 * Real.log (1 / bigLambda ψ n p.1 p.2))) ≤
      √(2 / (2 * β₀ + 1)) * √(Real.log (n : ℝ)) + √(2 * D₀) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 / (2 * β₀ + 1))]
    refine (Real.sqrt_le_sqrt h2mul).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith [mul_nonneg (Real.sqrt_nonneg ((2 / (2 * β₀ + 1)) * Real.log (n : ℝ)))
      (Real.sqrt_nonneg (2 * D₀))]
  have hden_ge : √C_lo * (n : ℝ) ^ (β₀ / (2 * β₀ + 1)) ≤
      max 1 (√(n : ℝ) * bigLambda ψ n p.1 p.2) := by
    refine le_max_of_le_right <| (Real.le_sqrt_of_sq_le ?_).trans_eq
      (by rw [Real.sqrt_mul hn_pos.le, ← bigLambda_def])
    rw [mul_pow, Real.sq_sqrt hClo.le, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
      show (β₀ / (2 * β₀ + 1)) * ((2 : ℕ) : ℝ) = 1 + (-1 / (2 * β₀ + 1)) by
        field_simp [show 2 * β₀ + 1 ≠ 0 by linarith]; ring, Real.rpow_add hn_pos, Real.rpow_one]
    linarith [mul_le_mul_of_nonneg_left hLsq_ge hn_pos.le]
  have hlog_nn' : 0 ≤ 2 * (2 * Real.log (1 / bigLambda ψ n p.1 p.2)) := mul_nonneg (by norm_num)
    (mul_nonneg zero_le_two (Real.log_nonneg ((one_le_div hLpos).mpr hL_le1)))
  have hsecond := (div_le_div₀ (by positivity) h2mul (by positivity) hden_ge).trans hle1
  rw [corrTerm_def]; dsimp [D]; linarith

/-! ### Deterministic signal excess lower bounds (sharp and general) -/

private lemma sharp_main_signal_id {β L : ℝ} (hβ0 : 0 < β) (hL_pos : 0 < L) {n : ℕ}
    (hn3 : 3 ≤ n) {e : ℝ} (he_pos : 0 < 1 + e) :
    (1 + e) * optConst β L * rateSeq β n * √(n : ℝ) *
        √(((1 + e) * optConst β L * rateSeq β n / L) ^ (1 / β) * realL2Sq (optKernel β)) / √2 =
      (1 + e) ^ ((2 * β + 1) / (2 * β)) * √(2 / (2 * β + 1)) * √(Real.log (n : ℝ)) := by
  let ψ := optKernel β; let r := rateSeq β n
  let h := ((1 + e) * optConst β L * r / L) ^ (1 / β)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN2_pos : 0 < realL2Sq ψ := realL2Sq_optKernel_pos hβ0
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := (one_le_log_of_three_le hn3).trans' zero_le_one
  have hc_pos : 0 < optConst β L := optConst_pos hβ0 hL_pos
  have hr_pos : 0 < r := rateSeq_pos (by omega)
  have hinv_exp : (β / (2 * β + 1)) * ((2 * β + 1) / β) = 1 := by
    field_simp [hβ0.ne', show 2 * β + 1 ≠ 0 by linarith]
  have h_all : ((1 + e) * optConst β L * r) ^ 2 * h = (1 + e) ^ ((2 * β + 1) / β) *
      ((4 * L ^ (1 / β)) / ((2 * β + 1) * realL2Sq ψ) / L ^ (1 / β)) *
      (Real.log (n : ℝ) / (n : ℝ)) := by
    dsimp [h]; rw [Real.div_rpow (by positivity) hL_pos.le, Real.mul_rpow (by positivity) hr_pos.le,
      Real.mul_rpow he_pos.le hc_pos.le, mul_pow, mul_pow]
    have hopt_p : (optConst β L) ^ ((2 * β + 1) / β) =
        (4 * L ^ (1 / β)) / ((2 * β + 1) * realL2Sq ψ) := by
      rw [optConst_def, ← Real.rpow_mul (by positivity), hinv_exp, Real.rpow_one]
    have hrate_p : r ^ ((2 * β + 1) / β) = Real.log (n : ℝ) / (n : ℝ) := by
      dsimp [r]
      rw [rateSeq_def, ← Real.rpow_mul (div_nonneg hlog_nn hn_pos.le), hinv_exp, Real.rpow_one]
    calc _ = ((1 + e) ^ (2 : ℕ) * (1 + e) ^ (1 / β)) * ((optConst β L ^ (2 : ℕ) *
          optConst β L ^ (1 / β)) / L ^ (1 / β)) * (r ^ (2 : ℕ) * r ^ (1 / β)) := by ring
      _ = _ := by rw [rpow_two_add_inv he_pos hβ0, rpow_two_add_inv hc_pos hβ0,
          rpow_two_add_inv hr_pos hβ0, hopt_p, hrate_p]
  have hsq_eq : ((1 + e) * optConst β L * r * √(n : ℝ) * √(h * realL2Sq ψ) / √2) ^ 2 =
      ((1 + e) ^ ((2 * β + 1) / (2 * β)) * √(2 / (2 * β + 1)) * √(Real.log (n : ℝ))) ^ 2 := by
    simp only [div_pow, mul_pow]
    rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt hn_pos.le,
      Real.sq_sqrt (by positivity : 0 ≤ h * realL2Sq ψ), Real.sq_sqrt (by positivity),
      Real.sq_sqrt hlog_nn, ← Real.rpow_natCast ((1 + e) ^ _), ← Real.rpow_mul he_pos.le,
      show ((2 * β + 1) / (2 * β)) * ((2 : ℕ) : ℝ) = (2 * β + 1) / β by
        push_cast; field_simp [hβ0.ne']]
    calc (1 + e) ^ 2 * optConst β L ^ 2 * r ^ 2 * (n : ℝ) * (h * realL2Sq ψ) / 2
        = ((((1 + e) * optConst β L * r) ^ 2 * h) * (n : ℝ) * realL2Sq ψ) / 2 := by ring
      _ = _ := by rw [h_all]; field_simp [hL_pos.ne', hN2_pos.ne', hn_pos.ne',
          (Real.rpow_pos_of_pos hL_pos (1 / β)).ne']; ring
  have hres := congrArg Real.sqrt hsq_eq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hres

private lemma sharp_signal_lam_ge {β L : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL_pos : 0 < L)
    {σ : ℝ → ℝ} (hσ : IsValidVolatility σ) {n : ℕ} (hn : 1 ≤ n) {t_n e : ℝ} (he_nn : 0 ≤ 1 + e)
    (h_hold : (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClassOn β L (Icc (0 : ℝ) 1))
    (h_rate_nn : 0 ≤ rateSeq β n) :
    let ψ := optKernel β; let h := ((1 + e) * optConst β L * rateSeq β n / L) ^ (1 / β)
    0 < h → t_n ∈ Icc h (1 - h) → 1 / (n : ℝ) ≤ h →
    (1 + e) * optConst β L * rateSeq β n ≤ |(σ t_n) ^ 2 / unitL2Sq σ - 1| →
    0 < bigLambda ψ n t_n h →
    (1 + e) * optConst β L * rateSeq β n * √(n : ℝ) * bigLambda ψ n t_n h / √2 -
      4 * (1 + e) * optConst β L * rateSeq β n / (√2 * √(n : ℝ) * bigLambda ψ n t_n h) ≤
      |upperSignalTerm ψ σ n (t_n, h)| := by
  intro ψ h hh_pos ht_h hh_invn ht_dev hLpos
  have hψ := isAdmissibleKernel_optKernel hβ0 hβ1; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let A : ℝ := (1 + e) * optConst β L * rateSeq β n
  have hA_nn : 0 ≤ A := mul_nonneg (mul_nonneg he_nn (optConst_pos hβ0 hL_pos).le) h_rate_nn
  have hLh_eq : L * h ^ β = A := by
    dsimp [h, A]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one]
    field_simp [hL_pos.ne']
  let f : ℝ → ℝ := fun s ↦ (σ s) ^ 2 / unitL2Sq σ - 1
  let sgn : ℝ := if 0 ≤ f t_n then 1 else -1; let g : ℝ → ℝ := fun s ↦ sgn * f s
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hg_hold : g ∈ HolderClassOn β L (Icc (0 : ℝ) 1) := by
    have hf := holderClassOn_sub_const 1 h_hold; dsimp [g, sgn]; split_ifs
    · simpa only [one_mul] using hf
    · simpa only [neg_one_mul] using holderClassOn_neg hf
  have hg_tn : A ≤ g t_n := by
    refine ht_dev.trans_eq ?_; dsimp [g, sgn, f]; split_ifs with h0
    · rw [one_mul, abs_of_nonneg h0]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
  have hg_holder : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |g x - g y| ≤ L * |x - y| ^ β := by
    intro x hx y hy; have hmem := (mem_holderClassOn_iff.mp hg_hold).2
    rw [strictFloor_of_le_one hβ0 hβ1, Nat.cast_zero, sub_zero, iteratedDerivWithin_zero] at hmem
    simpa [Real.dist_eq, Real.coe_toNNReal L hL_pos.le, Real.coe_toNNReal β hβ0.le] using
      hmem.dist_le hx hy
  have hlam_nn := lambdaCoeff_nonneg_of_nonneg (fun x ↦ optKernel_nonneg (x := x) hβ0.le) n t_n h
  let kL := Nat.floor ((n : ℝ) * (t_n - h)); let kR := Nat.floor ((n : ℝ) * (t_n + h))
  let S_bd : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.1 = kL ∨ k.1 = kR
  have hS_bd_card : S_bd.card ≤ 2 := by
    have hsub : S_bd.image Fin.val ⊆ {kL, kR} := fun _ hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      rcases (Finset.mem_filter.mp hk).2 with h1 | h2 <;> [simp [h1]; simp [h2]]
    exact ((Finset.card_image_of_injective _ Fin.val_injective).symm.trans_le
      (Finset.card_le_card hsub)).trans Finset.card_le_two
  have hg_int (k : Fin n) : IntegrableOn g (Ioc (gridPoint n k) (gridPoint n (k + 1))) :=
    ((holderClassOn_continuousOn hβ0 hg_hold).integrableOn_Icc).mono_set (gridCell_subset_Icc hn k)
  have hpsi_cont : Continuous (psiScale ψ t_n h) := (funext (psiScale_def ψ t_n h)).symm ▸
    (continuous_optKernel hβ0).comp ((continuous_id.sub continuous_const).div_const h)
  have ht_01 : t_n ∈ Icc (0 : ℝ) 1 := ⟨ht_h.1.trans' hh_pos.le, by linarith [ht_h.2, hh_pos]⟩
  have hterm_ge (k : Fin n) : A * √(n : ℝ) * (lambdaCoeff ψ n t_n h k) ^ 2 -
      (if k ∈ S_bd then 2 * A / √(n : ℝ) else 0) ≤ lambdaCoeff ψ n t_n h k *
        ((n : ℝ) * ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), g s) := by
    have hsub0 (x : ℝ) : x - (if k ∈ S_bd then 2 * A / √(n : ℝ) else 0) ≤ x :=
      sub_le_self x (by split_ifs <;> positivity)
    by_cases hint_cell : t_n - h ≤ gridPoint n k ∧ gridPoint n (k + 1) ≤ t_n + h
    · have hpt : ∀ s ∈ Ioc (gridPoint n k) (gridPoint n (k + 1)),
          A * psiScale ψ t_n h s ≤ g s := fun s hs ↦ by
        have hdist : |s - t_n| ≤ h := abs_le.mpr ⟨by linarith [hint_cell.1, hs.1],
          by linarith [hint_cell.2, hs.2]⟩
        have hsub := abs_sub_comm (g s) (g t_n) ▸
          hg_holder s (gridCell_subset_Icc hn k hs) t_n ht_01
        have hrpow : L * |s - t_n| ^ β = A * |(s - t_n) / h| ^ β := by
          rw [← hLh_eq, abs_div, abs_of_pos hh_pos, Real.div_rpow (abs_nonneg _) hh_pos.le]
          field_simp [(Real.rpow_pos_of_pos hh_pos β).ne']
        have hdiv_le : |(s - t_n) / h| ≤ 1 := by rwa [abs_div, abs_of_pos hh_pos, div_le_one hh_pos]
        rw [show psiScale ψ t_n h s = 1 - |(s - t_n) / h| ^ β by
          simp [psiScale_def, ψ, optKernel_def, hdiv_le], mul_sub, mul_one, ← hrpow]
        linarith only [hg_tn, hsub, le_abs_self (g t_n - g s)]
      have hint_mono := setIntegral_mono_on (hpsi_cont.integrableOn_Ioc.const_mul A) (hg_int k)
        measurableSet_Ioc hpt
      rw [integral_const_mul] at hint_mono
      have hl_eq : lambdaCoeff ψ n t_n h k * ((n : ℝ) * (A *
          ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), psiScale ψ t_n h s)) =
          A * √(n : ℝ) * (lambdaCoeff ψ n t_n h k) ^ 2 := by
        rw [lambdaCoeff_def, mul_pow, Real.sq_sqrt hn_pos.le]; ring
      exact (hsub0 _).trans (hl_eq ▸ mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hint_mono hn_pos.le) (hlam_nn k))
    · by_cases hdisj : gridPoint n (k + 1) ≤ t_n - h ∨ t_n + h ≤ gridPoint n k
      · rw [lambdaCoeff_eq_zero_of_disjoint (support_optKernel_subset β) hh_pos k hdisj]
        simpa using hsub0 0
      · have hmem_bd : k ∈ S_bd := by
          rw [not_or, not_le, not_le] at hdisj; rw [not_and_or, not_le, not_le] at hint_cell
          simp only [S_bd, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hint_cell with hlt | hgt
          · exact Or.inl (floor_mul_eq_of_Ioo hn_pos (sub_nonneg.mpr ht_h.1) hlt hdisj.1).symm
          · exact Or.inr
              (floor_mul_eq_of_Ioo hn_pos (by linarith [ht_h.1, hh_pos]) hdisj.2 hgt).symm
        simp only [hmem_bd, ↓reduceIte]
        have hpt_bd : ∀ s ∈ Ioc (gridPoint n k) (gridPoint n (k + 1)), -A ≤ g s := fun s hs ↦ by
          rw [not_or, not_le, not_le] at hdisj
          have hdist : |s - t_n| ≤ h + 1 / (n : ℝ) := abs_le.mpr
            ⟨by linarith [hs.1, hdisj.1, gridCell_len k],
             by linarith [hs.2, hdisj.2, gridCell_len k]⟩
          have hrpow := (Real.rpow_le_rpow (abs_nonneg _) hdist hβ0.le).trans
            (Real.rpow_add_le_add_rpow hh_pos.le (by positivity) hβ0.le hβ1)
          have hL_le : L * |s - t_n| ^ β ≤ 2 * A := calc
            L * |s - t_n| ^ β ≤ L * (h ^ β + (1 / (n : ℝ)) ^ β) :=
              mul_le_mul_of_nonneg_left hrpow hL_pos.le
            _ ≤ L * (h ^ β + h ^ β) := by gcongr
            _ = 2 * A := by rw [← hLh_eq]; ring
          have hgs := abs_sub_comm (g s) (g t_n) ▸
            hg_holder s (gridCell_subset_Icc hn k hs) t_n ht_01
          linarith only [hg_tn, hL_le, hgs, le_abs_self (g t_n - g s)]
        have hlam_ub : lambdaCoeff ψ n t_n h k ≤ 1 / √(n : ℝ) := (le_abs_self _).trans
          (abs_lambdaCoeff_le hψ.continuous.measurable hψ.abs_le_one hn t_n h k)
        have h1 : A * √(n : ℝ) * (lambdaCoeff ψ n t_n h k) ^ 2 ≤ A / √(n : ℝ) :=
          (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (hlam_nn k) hlam_ub 2).trans_eq
            (by rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le])) (by positivity)).trans_eq <| by
              field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]
        have h2 : -(A / √(n : ℝ)) ≤ lambdaCoeff ψ n t_n h k *
            ((n : ℝ) * ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), g s) :=
          ((mul_le_mul_of_nonneg_right (neg_le_neg hlam_ub) hA_nn).trans_eq' (by ring)).trans
            ((by ring : -lambdaCoeff ψ n t_n h k * A = lambdaCoeff ψ n t_n h k * (-A)) ▸
              mul_le_mul_of_nonneg_left (mul_setIntegral_gridCell_ge hn k (hg_int k) hpt_bd)
                (hlam_nn k))
        linarith only [h1, h2, show 2 * A / √(n : ℝ) = 2 * (A / √(n : ℝ)) by ring]
  have hsum_ge := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm_ge k
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← bigLambdaSq_def, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at hsum_ge
  have hbd_sum : (S_bd.card : ℝ) * (2 * A / √(n : ℝ)) ≤ 4 * A / √(n : ℝ) :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hS_bd_card : (S_bd.card : ℝ) ≤ 2)
      (by positivity)).trans_eq (by ring)
  have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hsum_ge.trans' (sub_le_sub_left hbd_sum _)) (by positivity : (0 : ℝ) ≤ 1 / √2)) hLpos.le
  refine (upperSignalTerm_ge_of_sgn hσ hn (t_n, h) sgn hsgn_abs).trans' (hdiv.trans' (le_of_eq ?_))
  rw [← bigLambda_sq]; field_simp [hLpos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
    (Real.sqrt_pos.mpr hn_pos).ne']; dsimp [A]; ring

/-- Deterministic signal excess lower bound for `0 < β ≤ 1` with `ψ = optKernel β` and sharp
constant `optConst β L`, uniform over `L ∈ Icc L₁ L₂`. -/
theorem upperSignalTerm_sub_corrTerm_tendsto_sharp {β L₁ L₂ J₁ J₂ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL₁ : 0 < L₁) (hL₁₂ : L₁ ≤ L₂)
    (hJ₁ : 0 < J₁) (hJ₁₂ : J₁ ≤ J₂) (hJ₂ : J₂ < 1) {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) :
    ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, ∀ L ∈ Icc L₁ L₂, ∀ σ : ℝ → ℝ,
      IsValidVolatility σ →
      (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClassOn β L (Icc (0 : ℝ) 1) →
      (1 + ε n) * optConst β L * rateSeq β n ≤ devDist (Icc J₁ J₂) σ →
      ∃ p ∈ indexSet n (kernelScaleConst (optKernel β)),
        M < |upperSignalTerm (optKernel β) σ n p| -
          corrTerm n (2 * Real.log (1 / bigLambda (optKernel β) n p.1 p.2))
            (bigLambda (optKernel β) n p.1 p.2) := by
  let ψ := optKernel β; have hL₂_pos : 0 < L₂ := hL₁.trans_le hL₁₂
  have hψ := isAdmissibleKernel_optKernel hβ0 hβ1
  have hCψ_pos := kernelLowerConst_pos hψ; have hN2_pos := realL2Sq_optKernel_pos hβ0
  have hcont_c : ContinuousOn (fun L : ℝ ↦ optConst β L) (Icc L₁ L₂) :=
    continuousOn_optConst.comp (continuousOn_const.prodMk continuousOn_id)
      fun L hL ↦ ⟨⟨hβ0, hβ1⟩, hL₁.trans_le hL.1⟩
  obtain ⟨c_min, hc_min_mem, hc_min_is⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL₁₂) hcont_c
  obtain ⟨c_max, hc_max_mem, hc_max_is⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL₁₂) hcont_c
  let c_lo := optConst β c_min; let c_hi := optConst β c_max
  have hc_lo_pos : 0 < c_lo := optConst_pos hβ0 (hL₁.trans_le hc_min_mem.1)
  have hc_hi_pos : 0 < c_hi := optConst_pos hβ0 (hL₁.trans_le hc_max_mem.1)
  let a_lo : ℝ := (c_lo / L₂) ^ (1 / β); let a_hi : ℝ := (2 * c_hi / L₁) ^ (1 / β)
  have ha_lo_pos : 0 < a_lo := Real.rpow_pos_of_pos (div_pos hc_lo_pos hL₂_pos) _
  let δ_J : ℝ := min J₁ (1 - J₂); have hδJ_pos : 0 < δ_J := lt_min hJ₁ (sub_pos.mpr hJ₂)
  have hδJ_le_half : δ_J ≤ 1 / 2 := by linarith [min_le_left J₁ (1 - J₂), min_le_right J₁ (1 - J₂)]
  have h_nh_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (rateSeq β n) ^ (1 / β)) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop 3 |>.mono fun _ hn ↦
      nat_rpow_le_mul_rateSeq_rpow hβ0 hn) ((tendsto_rpow_atTop
        (by positivity : 0 < 2 * β / (2 * β + 1))).comp tendsto_natCast_atTop_atTop)
  have hriem_err : Tendsto (fun n : ℕ ↦
      (6 * 2 ^ (1 / (2 * β)) * √(2 / (2 * β + 1)) / (realL2Sq ψ * (c_lo / L₂))) *
        ((Real.log (n : ℝ)) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (2 * β ^ 2 / (2 * β + 1)))) atTop (𝓝 0) :=
    by simpa only [mul_zero] using (tendsto_log_rpow_div_rpow_nat (1 / 2)
      (by positivity : 0 < 2 * β ^ 2 / (2 * β + 1))).const_mul _
  have hbd_err : Tendsto (fun n : ℕ ↦ (4 * (2 * c_hi) / √(2 * kernelLowerConst ψ * a_lo)) *
      ((Real.log (n : ℝ)) ^ (β / (2 * β + 1)) / (n : ℝ) ^ (2 * β / (2 * β + 1)))) atTop (𝓝 0) :=
    by simpa only [mul_zero] using (tendsto_log_rpow_div_rpow_nat (β / (2 * β + 1))
      (by positivity : 0 < 2 * β / (2 * β + 1))).const_mul _
  obtain ⟨D, _, hcorr_ev⟩ := corrTerm_le_of_lower (mul_pos hCψ_pos ha_lo_pos) hβ0
  have hmain_lim : Tendsto (fun n ↦ √(2 / (2 * β + 1)) * (ε n * √(Real.log (n : ℝ)))) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by positivity))
      (tendsto_sqrt_mul_eps hε_pos hε_log)
  intro M
  filter_upwards [eventually_ge_atTop 3, hε_lim.eventually_le_const zero_lt_one,
    (((rateSeq_tendsto_zero hβ0).rpow_const (p := 1 / β) (Or.inr (by positivity))).const_mul
      a_hi).eventually_lt_const
      (by rw [Real.zero_rpow (by positivity : (1 / β : ℝ) ≠ 0), mul_zero]; exact hδJ_pos),
    h_nh_lim.eventually_ge_atTop ((max 1 (kernelScaleConst ψ)) / a_lo),
    hriem_err.eventually_le_const zero_lt_one, hbd_err.eventually_le_const zero_lt_one,
    hcorr_ev, hmain_lim.eventually_gt_atTop (M + D + 2)] with
    n hn3 hε1 h_hsmall h_nhbig hriem1 hbd1 hcorr hmain L hL σ hσ h_hold hdev
  have hL_pos : 0 < L := hL₁.trans_le hL.1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc_pos : 0 < optConst β L := optConst_pos hβ0 hL_pos
  have he1_pos : 0 < 1 + ε n := by linarith [hε_pos n]
  have h_rate_pos : 0 < rateSeq β n := rateSeq_pos (by omega)
  have hc_L : c_lo ≤ optConst β L ∧ optConst β L ≤ c_hi := ⟨hc_min_is hL, hc_max_is hL⟩
  let h : ℝ := ((1 + ε n) * optConst β L * rateSeq β n / L) ^ (1 / β)
  have hh_pos : 0 < h :=
    Real.rpow_pos_of_pos (div_pos (mul_pos (mul_pos he1_pos hc_pos) h_rate_pos) hL_pos) _
  have h_alo : a_lo * (rateSeq β n) ^ (1 / β) ≤ h := by
    rw [← Real.mul_rpow (by positivity) h_rate_pos.le]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have h1 : c_lo / L₂ ≤ (1 + ε n) * optConst β L / L :=
      (div_le_div₀ hc_pos.le hc_L.1 hL_pos hL.2).trans
        (div_le_div_of_nonneg_right (le_mul_of_one_le_left hc_pos.le (by linarith [hε_pos n]))
          hL_pos.le)
    exact (mul_le_mul_of_nonneg_right h1 h_rate_pos.le).trans_eq (div_mul_eq_mul_div _ _ _)
  have h_ahi : h ≤ a_hi * (rateSeq β n) ^ (1 / β) := by
    rw [← Real.mul_rpow (by positivity) h_rate_pos.le]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have h1 : (1 + ε n) * optConst β L / L ≤ 2 * c_hi / L₁ :=
      div_le_div₀ (by positivity) (mul_le_mul (by linarith) hc_L.2 hc_pos.le zero_le_two)
        hL₁ hL.1
    exact (mul_le_mul_of_nonneg_right h1 h_rate_pos.le).trans_eq' (div_mul_eq_mul_div _ _ _)
  have hh_lt_δJ : h < δ_J := lt_of_le_of_lt h_ahi h_hsmall
  have hnh_ge_max : max 1 (kernelScaleConst ψ) ≤ (n : ℝ) * h :=
    (show max 1 (kernelScaleConst ψ) = a_lo * ((max 1 (kernelScaleConst ψ)) / a_lo) by
      field_simp [ha_lo_pos.ne']).trans_le ((mul_le_mul_of_nonneg_left h_nhbig ha_lo_pos.le).trans
        ((by ring : a_lo * ((n : ℝ) * (rateSeq β n) ^ (1 / β)) =
          (n : ℝ) * (a_lo * (rateSeq β n) ^ (1 / β))).trans_le
          (mul_le_mul_of_nonneg_left h_alo hn_pos.le)))
  obtain ⟨t_n, ht_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hJ₁₂)
    ((holderClassOn_continuousOn hβ0 (holderClassOn_sub_const 1 h_hold)).mono
      (Icc_subset_Icc hJ₁.le hJ₂.le)).abs
  have ht_dev : (1 + ε n) * optConst β L * rateSeq β n ≤ |(σ t_n) ^ 2 / unitL2Sq σ - 1| :=
    hdev.trans (devDist_def _ _ ▸ csSup_le ((nonempty_Icc.mpr hJ₁₂).image _)
      (by rintro _ ⟨s, hs, rfl⟩; exact ht_max hs))
  have ht_h : t_n ∈ Icc h (1 - h) :=
    ⟨(hh_lt_δJ.le.trans (min_le_left _ _)).trans ht_mem.1,
      ht_mem.2.trans (by linarith [hh_lt_δJ.le.trans (min_le_right J₁ (1 - J₂))])⟩
  let p : ℝ × ℝ := (t_n, h)
  have hp_mem : p ∈ indexSet n (kernelScaleConst ψ) := mem_indexSet_iff.mpr
    ⟨by omega, ⟨(div_le_iff₀' hn_pos).mpr ((le_max_right 1 _).trans hnh_ge_max),
      lt_of_lt_of_le hh_lt_δJ hδJ_le_half⟩, ht_h⟩
  refine ⟨p, hp_mem, ?_⟩
  have hLpos : 0 < bigLambda ψ n t_n h := bigLambda_pos_of_mem_indexSet hψ hp_mem
  have hA_lam := sharp_signal_lam_ge hβ0 hβ1 hL_pos hσ (by omega) he1_pos.le h_hold
    h_rate_pos.le hh_pos ht_h ((div_le_iff₀' hn_pos).mpr ((le_max_left 1 _).trans hnh_ge_max))
    ht_dev hLpos
  change (1 + ε n) * optConst β L * rateSeq β n * √(n : ℝ) * bigLambda ψ n t_n h / √2 -
    4 * (1 + ε n) * optConst β L * rateSeq β n / (√2 * √(n : ℝ) * bigLambda ψ n t_n h) ≤
    |upperSignalTerm ψ σ n p| at hA_lam
  have h_bd_small : 4 * (1 + ε n) * optConst β L * rateSeq β n /
      (√2 * √(n : ℝ) * bigLambda ψ n t_n h) ≤ 1 := by
    have hnh_pow_lo : a_lo * (n : ℝ) ^ (2 * β / (2 * β + 1)) ≤ (n : ℝ) * h :=
      (mul_le_mul_of_nonneg_left (nat_rpow_le_mul_rateSeq_rpow hβ0 hn3) ha_lo_pos.le).trans
        (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h_alo hn_pos.le)
    have hden_ge : √(2 * kernelLowerConst ψ * a_lo) * (n : ℝ) ^ (β / (2 * β + 1)) ≤
        √2 * √(n : ℝ) * bigLambda ψ n t_n h := by
      refine (Real.le_sqrt_of_sq_le ?_).trans_eq (Real.sqrt_sq (by positivity))
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt zero_le_two,
        Real.sq_sqrt hn_pos.le, bigLambda_sq, ← Real.rpow_natCast ((n : ℝ) ^ _),
        ← Real.rpow_mul hn_pos.le,
        show (β / (2 * β + 1)) * ((2 : ℕ) : ℝ) = 2 * β / (2 * β + 1) by ring]
      calc 2 * kernelLowerConst ψ * a_lo * (n : ℝ) ^ (2 * β / (2 * β + 1))
          = 2 * kernelLowerConst ψ * (a_lo * (n : ℝ) ^ (2 * β / (2 * β + 1))) := by ring
        _ ≤ 2 * kernelLowerConst ψ * ((n : ℝ) * h) :=
            mul_le_mul_of_nonneg_left hnh_pow_lo (by positivity)
        _ = 2 * (n : ℝ) * (kernelLowerConst ψ * h) := by ring
        _ ≤ 2 * (n : ℝ) * bigLambdaSq ψ n t_n h :=
            mul_le_mul_of_nonneg_left (bigLambdaSq_ge_mul_h hψ hp_mem) (by positivity)
    have hnum_le : 4 * (1 + ε n) * optConst β L * rateSeq β n ≤ 4 * (2 * c_hi) * rateSeq β n := by
      have h1 : (1 + ε n) * optConst β L ≤ 2 * c_hi :=
        mul_le_mul (by linarith) hc_L.2 hc_pos.le (by norm_num)
      calc 4 * (1 + ε n) * optConst β L * rateSeq β n
          = 4 * ((1 + ε n) * optConst β L) * rateSeq β n := by ring
        _ ≤ 4 * (2 * c_hi) * rateSeq β n := by gcongr
    have hrat : 4 * (2 * c_hi) * rateSeq β n /
        (√(2 * kernelLowerConst ψ * a_lo) * (n : ℝ) ^ (β / (2 * β + 1))) =
        (4 * (2 * c_hi) / √(2 * kernelLowerConst ψ * a_lo)) *
          ((Real.log (n : ℝ)) ^ (β / (2 * β + 1)) / (n : ℝ) ^ (2 * β / (2 * β + 1))) := by
      have hn_add : (n : ℝ) ^ (β / (2 * β + 1)) * (n : ℝ) ^ (β / (2 * β + 1)) =
          (n : ℝ) ^ (2 * β / (2 * β + 1)) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
      rw [rateSeq_def, Real.div_rpow (by linarith [one_le_log_of_three_le hn3]) hn_pos.le, ← hn_add]
      field_simp [(Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two hCψ_pos) ha_lo_pos)).ne',
        (Real.rpow_pos_of_pos hn_pos _).ne']
    exact ((div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge).trans_eq hrat).trans hbd1
  let Λ₀ : ℝ := √(h * realL2Sq ψ)
  have hΛ₀_pos : 0 < Λ₀ := Real.sqrt_pos.mpr (mul_pos hh_pos hN2_pos)
  have hmain_id : (1 + ε n) * optConst β L * rateSeq β n * √(n : ℝ) * Λ₀ / √2 =
      (1 + ε n) ^ ((2 * β + 1) / (2 * β)) * √(2 / (2 * β + 1)) * √(Real.log (n : ℝ)) :=
    sharp_main_signal_id hβ0 hL_pos hn3 he1_pos
  have hriem_sub :
      (1 + ε n) * optConst β L * rateSeq β n * √(n : ℝ) * |bigLambda ψ n t_n h - Λ₀| / √2 ≤ 1 := by
    have hdiff_le : |bigLambda ψ n t_n h - Λ₀| ≤ (6 * h / ((n : ℝ) * h) ^ β) / Λ₀ := by
      have hid : |bigLambda ψ n t_n h - Λ₀| * (bigLambda ψ n t_n h + Λ₀) =
          |bigLambdaSq ψ n t_n h - h * realL2Sq ψ| := by
        rw [← abs_of_pos (add_pos hLpos hΛ₀_pos), ← abs_mul]; congr 1; ring_nf
        rw [bigLambda_sq, show Λ₀ ^ 2 = h * realL2Sq ψ from Real.sq_sqrt (by positivity)]
      exact (le_div_iff₀ hΛ₀_pos).mpr <|
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hLpos.le) (abs_nonneg _)).trans
          (hid ▸ abs_bigLambdaSq_optKernel_sub_le hβ0 hβ1 (by omega) ht_h hh_pos)
    have hnh_b : (1 + ε n) * (c_lo / L₂) * (n : ℝ) ^ (2 * β ^ 2 / (2 * β + 1)) ≤
        ((n : ℝ) * h) ^ β := by
      have hhb : h ^ β = ((1 + ε n) * optConst β L / L) * rateSeq β n := by
        dsimp [h]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one]
        ring
      have h1 : (1 + ε n) * (c_lo / L₂) ≤ (1 + ε n) * (optConst β L / L) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ hc_pos.le hc_L.1 hL_pos hL.2) he1_pos.le
      have h2 : (n : ℝ) ^ (2 * β ^ 2 / (2 * β + 1)) ≤ (n : ℝ) ^ β * rateSeq β n := by
        refine (mul_le_mul_of_nonneg_left (rpow_neg_le_rateSeq hβ0 hn3)
          (Real.rpow_nonneg hn_pos.le β)).trans' ?_
        rw [← Real.rpow_add hn_pos]; refine (congrArg ((n : ℝ) ^ ·) ?_).le
        field_simp [show 2 * β + 1 ≠ 0 by linarith]; ring
      rw [Real.mul_rpow hn_pos.le hh_pos.le, hhb]
      exact (mul_le_mul h1 h2 (Real.rpow_nonneg hn_pos.le _) (by positivity)).trans_eq (by ring)
    have hden_ne : ((n : ℝ) * h) ^ β ≠ 0 := (Real.rpow_pos_of_pos (mul_pos hn_pos hh_pos) β).ne'
    have hrat_le : (1 + ε n) ^ ((2 * β + 1) / (2 * β)) / ((n : ℝ) * h) ^ β ≤
        2 ^ (1 / (2 * β)) / ((c_lo / L₂) * (n : ℝ) ^ (2 * β ^ 2 / (2 * β + 1))) := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hnh_b).trans ?_
      rw [← rpow_one_add_inv_two he1_pos hβ0,
        show (1 + ε n) * (1 + ε n) ^ (1 / (2 * β)) /
            ((1 + ε n) * (c_lo / L₂) * (n : ℝ) ^ (2 * β ^ 2 / (2 * β + 1))) =
          (1 + ε n) ^ (1 / (2 * β)) / ((c_lo / L₂) * (n : ℝ) ^ (2 * β ^ 2 / (2 * β + 1))) by
            field_simp [he1_pos.ne']]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow he1_pos.le (by linarith) (by positivity))
        (by positivity)
    calc (1 + ε n) * optConst β L * rateSeq β n * √(n : ℝ) * |bigLambda ψ n t_n h - Λ₀| / √2
        ≤ ((1 + ε n) * optConst β L * rateSeq β n * √(n : ℝ) * Λ₀ / √2) *
            (6 * h / ((n : ℝ) * h) ^ β / Λ₀ ^ 2) := by
          refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_le
            (by positivity)) (by positivity)).trans_eq ?_
          field_simp [hΛ₀_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne', hden_ne]
      _ = (6 * √(2 / (2 * β + 1)) * √(Real.log (n : ℝ)) / realL2Sq ψ) *
            ((1 + ε n) ^ ((2 * β + 1) / (2 * β)) / ((n : ℝ) * h) ^ β) := by
          rw [hmain_id, Real.sq_sqrt (by positivity)]; field_simp [hh_pos.ne', hN2_pos.ne', hden_ne]
      _ ≤ (6 * 2 ^ (1 / (2 * β)) * √(2 / (2 * β + 1)) / (realL2Sq ψ * (c_lo / L₂))) *
            ((Real.log (n : ℝ)) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (2 * β ^ 2 / (2 * β + 1))) := by
          refine (mul_le_mul_of_nonneg_left hrat_le (by positivity)).trans_eq ?_
          rw [Real.sqrt_eq_rpow (Real.log (n : ℝ))]; ring
      _ ≤ 1 := hriem1
  have hstep1 : (1 + ε n) * optConst β L * rateSeq β n * √(n : ℝ) * Λ₀ / √2 - 1 ≤
      (1 + ε n) * optConst β L * rateSeq β n * √(n : ℝ) * bigLambda ψ n t_n h / √2 := by
    set C := (1 + ε n) * optConst β L * rateSeq β n * √(n : ℝ) / √2
    have hle : C * (Λ₀ - bigLambda ψ n t_n h) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (abs_sub_comm Λ₀ (bigLambda ψ n t_n h) ▸
        le_abs_self (Λ₀ - bigLambda ψ n t_n h)) (by positivity)).trans
        (by simpa only [C, div_mul_eq_mul_div] using hriem_sub)
    linarith [hle, (by ring : C * Λ₀ = (1 + ε n) * optConst β L * rateSeq β n * √(n : ℝ) * Λ₀ / √2),
      (by ring : C * bigLambda ψ n t_n h =
        (1 + ε n) * optConst β L * rateSeq β n * √(n : ℝ) * bigLambda ψ n t_n h / √2)]
  have hstep2 : √(2 / (2 * β + 1)) * √(Real.log (n : ℝ)) +
      √(2 / (2 * β + 1)) * (ε n * √(Real.log (n : ℝ))) ≤
      (1 + ε n) * optConst β L * rateSeq β n * √(n : ℝ) * Λ₀ / √2 := by
    rw [hmain_id, mul_assoc ((1 + ε n) ^ _)]
    exact (mul_le_mul_of_nonneg_right (rpow_ge_self_of_one_le (by linarith [hε_pos n])
      ((le_div_iff₀ (by positivity : 0 < 2 * β)).mpr (by linarith)))
      (by positivity : 0 ≤ √(2 / (2 * β + 1)) * √(Real.log (n : ℝ)))).trans_eq' (by ring)
  have hcorr_bound := hcorr ψ p (bigLambda_le_one hψ.continuous.measurable hψ.abs_le_one n t_n h)
    (((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (rpow_neg_inv_le_rateSeq_rpow hβ0 hn3) ha_lo_pos.le)
      hCψ_pos.le).trans (mul_le_mul_of_nonneg_left h_alo hCψ_pos.le)).trans
      (bigLambdaSq_ge_mul_h hψ hp_mem) |>.trans_eq' (by ring))
  linarith only [hA_lam, h_bd_small, hstep1, hstep2, hcorr_bound, hmain]

private lemma continuousOn_const_sign_of_ne_zero {f : ℝ → ℝ} {u v c : ℝ} (hc : 0 < c)
    (hf_cont : ContinuousOn f (Icc u v)) (hf_ge : ∀ x ∈ Icc u v, c ≤ |f x|) :
    let sgn := if 0 ≤ f u then (1 : ℝ) else -1
    |sgn| = 1 ∧ ∀ x ∈ Icc u v, c ≤ sgn * f x := by
  intro sgn; refine ⟨by dsimp [sgn]; split_ifs <;> norm_num, fun x hx ↦ ?_⟩
  have hf_nz : ∀ y ∈ Icc u v, f y ≠ 0 := fun y hy hy0 ↦ by
    have := hf_ge y hy; rw [hy0, abs_zero] at this; linarith
  dsimp [sgn]; split_ifs with h0
  · have hx_nn : 0 ≤ f x := by_contra fun hlt ↦ by
      obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx.1
        (hf_cont.mono (Icc_subset_Icc le_rfl hx.2)) ⟨(not_le.mp hlt).le, h0⟩
      exact hf_nz y ⟨hy.1, hy.2.trans hx.2⟩ hy0
    rw [one_mul, ← abs_of_nonneg hx_nn]; exact hf_ge x hx
  · have hx_np : f x ≤ 0 := by_contra fun hlt ↦ by
      obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hx.1
        (hf_cont.mono (Icc_subset_Icc le_rfl hx.2)) ⟨(not_le.mp h0).le, (not_le.mp hlt).le⟩
      exact hf_nz y ⟨hy.1, hy.2.trans hx.2⟩ hy0
    rw [neg_one_mul, ← abs_of_nonpos hx_np]; exact hf_ge x hx

/-- Deterministic signal excess lower bound for general `β > 0` and any admissible kernel `ψ`,
uniform over `(β, L) ∈ Icc β₁ β₂ ×ˢ Icc L₁ L₂` and compact `Icc J₁ J₂ ⊂ Ioo 0 1`. -/
theorem upperSignalTerm_sub_corrTerm_tendsto_general {β₁ β₂ L₁ L₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hL₁ : 0 < L₁) (hL₁₂ : L₁ ≤ L₂) {ψ : ℝ → ℝ}
    (hψ : IsAdmissibleKernel ψ) {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_log : Tendsto (fun n ↦ (ε n) ^ 2 * Real.log (n : ℝ)) atTop atTop) :
    ∃ c > 0, ∀ {J₁ J₂ : ℝ}, 0 < J₁ → J₁ ≤ J₂ → J₂ < 1 →
      ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (β L : ℝ),
        β ∈ Icc β₁ β₂ → L ∈ Icc L₁ L₂ → ∀ σ : ℝ → ℝ,
          IsValidVolatility σ →
          (fun s ↦ (σ s) ^ 2 / unitL2Sq σ) ∈ HolderClassOn β L (Icc (0 : ℝ) 1) →
          (1 + ε n) * c * rateSeq β n ≤ devDist (Icc J₁ J₂) σ →
          ∃ p ∈ indexSet n (kernelScaleConst ψ),
            M < |upperSignalTerm ψ σ n p| -
              corrTerm n (2 * Real.log (1 / bigLambda ψ n p.1 p.2)) (bigLambda ψ n p.1 p.2) := by
  have hε_tend : Tendsto ε atTop (𝓝 0) := hε_lim
  obtain ⟨M₀, hM₀_ge1, hM₀_bd⟩ := holder_density_sup_le_rect (β₂ := β₂) (L₂ := L₂) hβ₁ hL₁
  let M_bd : ℝ := M₀ ^ 2
  have hM_bd_ge1 : 1 ≤ M_bd := one_le_pow₀ hM₀_ge1
  have hM_bd_pos : 0 < M_bd := lt_of_lt_of_le zero_lt_one hM_bd_ge1
  let K_param : Set (ℝ × ℝ) := Icc β₁ β₂ ×ˢ Icc L₁ L₂
  obtain ⟨q_min, hq_min_mem, hq_min_is⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (⟨(β₁, L₁), ⟨le_rfl, hβ₁₂⟩, ⟨le_rfl, hL₁₂⟩⟩ : K_param.Nonempty)
    ((continuousOn_rohdeIntervalConst (by norm_num : (0 : ℝ) < 1 / 2) hM_bd_pos).mono
      fun q hq ↦ ⟨hβ₁.trans_le hq.1.1, hL₁.trans_le hq.2.1⟩)
  let c' : ℝ := min (1 / 2) (rohdeIntervalConst (1 / 2) M_bd q_min.1 q_min.2)
  have hc'_pos : 0 < c' := lt_min (by norm_num) (rohdeIntervalConst_pos (by norm_num) hM_bd_pos
    (hβ₁.trans_le hq_min_mem.1.1) (hL₁.trans_le hq_min_mem.2.1))
  obtain ⟨hIψ_pos, hN2_pos⟩ := integral_pos_of_isAdmissibleKernel hψ
  let κ_ψ : ℝ := (1 / (2 * √2)) * ((∫ x : ℝ, ψ x) / √(realL2Sq ψ)) * √(c' / 4)
  have hκ_pos : 0 < κ_ψ := by positivity
  let c : ℝ := max 1 (√(2 / (2 * β₁ + 1)) / κ_ψ)
  have hc_ge1 : 1 ≤ c := le_max_left _ _; have hc_pos : 0 < c := by linarith
  have hκc : √(2 / (2 * β₁ + 1)) ≤ κ_ψ * c := (div_le_iff₀' hκ_pos).mp (le_max_right _ _)
  refine ⟨c, hc_pos, fun {J₁ J₂} hJ₁ hJ₁₂ hJ₂ M ↦ ?_⟩
  have h_nh_lim : Tendsto (fun n : ℕ ↦ (c' / 4) * (n : ℝ) ^ (2 * β₁ / (2 * β₁ + 1)))
      atTop atTop := Filter.Tendsto.const_mul_atTop (by positivity)
    ((tendsto_rpow_atTop (by positivity : 0 < 2 * β₁ / (2 * β₁ + 1))).comp
      tendsto_natCast_atTop_atTop)
  obtain ⟨D, _, hcorr_ev⟩ := corrTerm_le_of_lower (mul_pos (kernelLowerConst_pos hψ)
    (by positivity : 0 < c' / 4)) hβ₁
  have hmain_lim : Tendsto (fun n ↦ √(2 / (2 * β₁ + 1)) * (ε n * √(Real.log (n : ℝ))))
      atTop atTop :=
    Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by positivity))
      (tendsto_sqrt_mul_eps hε_pos hε_log)
  filter_upwards [eventually_ge_atTop 3,
    h_nh_lim.eventually_ge_atTop (max 1 (kernelScaleConst ψ)), hcorr_ev,
    hmain_lim.eventually_gt_atTop (M + D)] with
    n hn3 hnh_min hcorr hmain β L hβ hL σ hσ h_hold hdev
  have hβ_pos : 0 < β := hβ₁.trans_le hβ.1; have hL_pos : 0 < L := hL₁.trans_le hL.1
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have he1_pos : 0 < 1 + ε n := by linarith [hε_pos n]
  have h_rate_pos : 0 < rateSeq β n := rateSeq_pos (by omega)
  let f : ℝ → ℝ := fun s ↦ (σ s) ^ 2 / unitL2Sq σ - 1
  have hf_hold : f ∈ HolderClassOn β L (Icc (0 : ℝ) 1) := holderClassOn_sub_const 1 h_hold
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := holderClassOn_continuousOn hβ_pos hf_hold
  obtain ⟨xStar, hxStar, hx_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hf_cont.abs
  have hdev_le : devDist (Icc J₁ J₂) σ ≤ |f xStar| := by
    rw [devDist_def]; exact csSup_le ((nonempty_Icc.mpr hJ₁₂).image _) fun _ ⟨s, hs, hs_eq⟩ ↦
      hs_eq ▸ hx_max ⟨hJ₁.le.trans hs.1, hs.2.trans hJ₂.le⟩
  have hfx_le_M : |f xStar| ≤ M_bd := by
    have hsq_le : (σ xStar) ^ 2 / unitL2Sq σ ≤ M_bd := by
      rw [div_le_iff₀ hσ.unitL2Sq_pos, ← sq_abs (σ xStar)]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hM₀_bd β L hβ hL σ hσ h_hold xStar hxStar)
        2).trans_eq (by rw [mul_pow, Real.sq_sqrt hσ.unitL2Sq_pos.le])
    have h0_le : 0 ≤ (σ xStar) ^ 2 / unitL2Sq σ := div_nonneg (sq_nonneg _) hσ.unitL2Sq_pos.le
    dsimp only [f]; exact abs_le.mpr ⟨by linarith [hM_bd_ge1], by linarith⟩
  obtain ⟨u, v, hu0, huv, hv1, hlen_rohde, hf_uv⟩ :=
    rohde1_unit hM_bd_pos hβ_pos hL_pos hf_hold hxStar hx_max hfx_le_M
  let h : ℝ := (1 / 4) * c' * ((1 + ε n) * c * rateSeq β n) ^ (1 / β)
  have hec_pos : 0 < (1 + ε n) * c * rateSeq β n := mul_pos (mul_pos he1_pos hc_pos) h_rate_pos
  have hh_pos : 0 < h := mul_pos (by positivity) (Real.rpow_pos_of_pos hec_pos _)
  have h4h_le : 4 * h ≤ v - u := by
    have hrpow : ((1 + ε n) * c * rateSeq β n) ^ (1 / β) ≤ |f xStar| ^ (1 / β) :=
      Real.rpow_le_rpow hec_pos.le (hdev.trans hdev_le) (by positivity)
    exact (by dsimp [h]; ring : 4 * h = c' * ((1 + ε n) * c * rateSeq β n) ^ (1 / β)).trans_le
      ((mul_le_mul ((min_le_right _ _).trans (hq_min_is (show (β, L) ∈ K_param from ⟨hβ, hL⟩)))
        hrpow (by positivity)
        (rohdeIntervalConst_pos (by norm_num) hM_bd_pos hβ_pos hL_pos).le).trans hlen_rohde)
  let t' : ℝ := (u + v) / 2
  have ht'_two : 2 * h ≤ t' - u ∧ 2 * h ≤ v - t' := by dsimp [t']; constructor <;> linarith
  have ht'_h : t' ∈ Icc h (1 - h) := ⟨by linarith, by linarith⟩
  have hh_ge_beta1 : (c' / 4) * (n : ℝ) ^ (-1 / (2 * β₁ + 1)) ≤ h := by
    have hpow_ge_beta1 : (n : ℝ) ^ (-1 / (2 * β₁ + 1)) ≤ (n : ℝ) ^ (-1 / (2 * β + 1)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [hβ.1])
    have h1c : 1 ≤ (1 + ε n) * c := one_le_mul_of_one_le_of_one_le (by linarith [hε_pos n]) hc_ge1
    exact (mul_le_mul_of_nonneg_left (hpow_ge_beta1.trans ((rpow_neg_inv_le_rateSeq_rpow hβ_pos
      hn3).trans (Real.rpow_le_rpow h_rate_pos.le (le_mul_of_one_le_left h_rate_pos.le h1c)
        (by positivity)))) (by positivity)).trans_eq (by dsimp [h]; ring)
  have hnh_ge_max : max 1 (kernelScaleConst ψ) ≤ (n : ℝ) * h := by
    refine hnh_min.trans ((mul_le_mul_of_nonneg_left hh_ge_beta1 hn_pos.le).trans_eq' ?_)
    rw [← mul_assoc, mul_comm (n : ℝ) (c' / 4), mul_assoc]
    conv_lhs => arg 2; arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; congr 2; field_simp [show 2 * β₁ + 1 ≠ 0 by linarith]; ring
  have hh_ge_invn : 1 / (n : ℝ) ≤ h :=
    (div_le_iff₀' hn_pos).mpr ((le_max_left 1 _).trans hnh_ge_max)
  let p : ℝ × ℝ := (t', h)
  have hp_mem : p ∈ indexSet n (kernelScaleConst ψ) := mem_indexSet_iff.mpr
    ⟨hn1, ⟨(div_le_iff₀' hn_pos).mpr ((le_max_right 1 _).trans hnh_ge_max), by linarith⟩, ht'_h⟩
  refine ⟨p, hp_mem, ?_⟩
  let sgn : ℝ := if 0 ≤ f u then 1 else -1; let g : ℝ → ℝ := fun s ↦ sgn * f s
  have h_uv_01 : Icc u v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu0 hv1
  have hfx_pos : 0 < |f xStar| :=
    lt_of_lt_of_le (mul_pos (mul_pos he1_pos hc_pos) h_rate_pos) (hdev.trans hdev_le)
  obtain ⟨hsgn_abs, hg_uv⟩ := continuousOn_const_sign_of_ne_zero
    (by positivity : 0 < (1 / 2 : ℝ) * |f xStar|) (hf_cont.mono h_uv_01) hf_uv
  have hlam_nn := lambdaCoeff_nonneg_of_nonneg (isAdmissibleKernel_iff.mp hψ).1 n t' h
  have hg_int_01 : IntegrableOn g (Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul hf_cont).integrableOn_Icc
  have hterm_ge (k : Fin n) :
      ((1 / 2 : ℝ) * (1 + ε n) * c * rateSeq β n) * lambdaCoeff ψ n t' h k ≤
        lambdaCoeff ψ n t' h k *
          ((n : ℝ) * ∫ s in Ioc (gridPoint n k) (gridPoint n (k + 1)), g s) := by
    by_cases hdisj : gridPoint n (k + 1) ≤ t' - h ∨ t' + h ≤ gridPoint n k
    · simp [lambdaCoeff_eq_zero_of_disjoint (isAdmissibleKernel_iff.mp hψ).2.2.2.1 hh_pos k hdisj]
    · rw [not_or, not_le, not_le] at hdisj
      have hcell_sub : Ioc (gridPoint n k) (gridPoint n (k + 1)) ⊆ Icc u v := fun s hs ↦
        ⟨by linarith [hs.1, hdisj.1, gridCell_len k, ht'_two.1, hh_ge_invn],
         by linarith [hs.2, hdisj.2, gridCell_len k, ht'_two.2, hh_ge_invn]⟩
      have hn_int := mul_setIntegral_gridCell_ge hn1 k
        (hg_int_01.mono_set (hcell_sub.trans h_uv_01)) fun s hs ↦
          ((by linarith [hdev.trans hdev_le] :
            (1 / 2 : ℝ) * (1 + ε n) * c * rateSeq β n ≤ (1 / 2 : ℝ) * |f xStar|).trans
            (hg_uv s (hcell_sub hs)))
      exact (mul_le_mul_of_nonneg_left hn_int (hlam_nn k)).trans_eq' (mul_comm _ _)
  have hsum_ge := (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm_ge k).trans_eq'
    (Finset.mul_sum _ _ _).symm
  have hpsi_supp : Function.support (psiScale ψ t' h) ⊆ Ioo (0 : ℝ) 1 := fun s hs ↦ by
    have hm := (isAdmissibleKernel_iff.mp hψ).2.2.2.1 (by simpa [psiScale_def] using hs)
    rw [mem_Icc, le_div_iff₀ hh_pos, div_le_iff₀ hh_pos] at hm
    exact ⟨by linarith [ht'_h.1, hm.1], by linarith [ht'_h.2, hm.2]⟩
  have hpsi_cont : Continuous (psiScale ψ t' h) := (funext (psiScale_def ψ t' h)).symm ▸
    hψ.continuous.comp ((continuous_id.sub continuous_const).div_const h)
  have hsum_lam : ∑ k : Fin n, lambdaCoeff ψ n t' h k = √(n : ℝ) * h * ∫ x : ℝ, ψ x := by
    simp_rw [lambdaCoeff_def, ← Finset.mul_sum]
    rw [sum_integral_gridCells_eq_real hpsi_cont hpsi_supp hn1, integral_psiScale_eq ψ t' hh_pos]
    dsimp [h]; ring
  have hL_le : bigLambda ψ n t' h ≤ √h * √(realL2Sq ψ) := by
    rw [bigLambda_def, ← Real.sqrt_mul hh_pos.le]
    exact Real.sqrt_le_sqrt
      (bigLambdaSq_le_mul_realL2Sq hψ.continuous hψ.hasCompactSupport hn1 t' hh_pos)
  have hmain_id : ((1 / √2) * (((1 / 2 : ℝ) * (1 + ε n) * c * rateSeq β n) *
        (√(n : ℝ) * h * ∫ x : ℝ, ψ x))) / (√h * √(realL2Sq ψ)) =
      κ_ψ * (1 + ε n) ^ ((2 * β + 1) / (2 * β)) * c ^ ((2 * β + 1) / (2 * β)) *
        √(Real.log (n : ℝ)) := by
    have hrpow_prod : (1 + ε n) * c * rateSeq β n * ((1 + ε n) * c * rateSeq β n) ^ (1 / (2 * β)) =
        (1 + ε n) ^ ((2 * β + 1) / (2 * β)) * c ^ ((2 * β + 1) / (2 * β)) *
          (rateSeq β n) ^ ((2 * β + 1) / (2 * β)) := by
      rw [Real.mul_rpow (by positivity) h_rate_pos.le, Real.mul_rpow he1_pos.le hc_pos.le]
      calc _ = ((1 + ε n) * (1 + ε n) ^ (1 / (2 * β))) * (c * c ^ (1 / (2 * β))) *
            (rateSeq β n * (rateSeq β n) ^ (1 / (2 * β))) := by ring
        _ = _ := by rw [rpow_one_add_inv_two he1_pos hβ_pos, rpow_one_add_inv_two hc_pos hβ_pos,
            rpow_one_add_inv_two h_rate_pos hβ_pos]
    have hrate_sqrt : (rateSeq β n) ^ ((2 * β + 1) / (2 * β)) * √(n : ℝ) = √(Real.log (n : ℝ)) := by
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := (one_le_log_of_three_le hn3).trans' zero_le_one
      rw [rateSeq_def, ← Real.rpow_mul (div_nonneg hlog_nn hn_pos.le),
        show (β / (2 * β + 1)) * ((2 * β + 1) / (2 * β)) = 1 / 2 by
          field_simp [hβ_pos.ne', show 2 * β + 1 ≠ 0 by linarith],
        ← Real.sqrt_eq_rpow, Real.sqrt_div hlog_nn]
      exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hn_pos).ne'
    have hsqrt_h : √h = √(c' / 4) * ((1 + ε n) * c * rateSeq β n) ^ (1 / (2 * β)) := by
      dsimp [h]; rw [show (1 / 4 : ℝ) * c' * ((1 + ε n) * c * rateSeq β n) ^ (1 / β) =
          (c' / 4) * ((1 + ε n) * c * rateSeq β n) ^ (1 / β) by ring, Real.sqrt_mul (by positivity)]
      simp_rw [Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul (by positivity), one_div_mul_one_div, mul_comm β 2]
    have hdiv_sqrt : h / √h = √h :=
      (div_eq_iff (Real.sqrt_pos.mpr hh_pos).ne').mpr (Real.mul_self_sqrt hh_pos.le).symm
    calc ((1 / √2) * (((1 / 2 : ℝ) * (1 + ε n) * c * rateSeq β n) *
            (√(n : ℝ) * h * ∫ x : ℝ, ψ x))) / (√h * √(realL2Sq ψ))
        = (1 / (2 * √2)) * ((∫ x : ℝ, ψ x) / √(realL2Sq ψ)) * (h / √h) *
            ((1 + ε n) * c * rateSeq β n * √(n : ℝ)) := by ring
      _ = κ_ψ * ((1 + ε n) * c * rateSeq β n * ((1 + ε n) * c * rateSeq β n) ^ (1 / (2 * β)) *
            √(n : ℝ)) := by dsimp [κ_ψ]; rw [hdiv_sqrt, hsqrt_h]; ring
      _ = κ_ψ * (1 + ε n) ^ ((2 * β + 1) / (2 * β)) * c ^ ((2 * β + 1) / (2 * β)) *
            ((rateSeq β n) ^ ((2 * β + 1) / (2 * β)) * √(n : ℝ)) := by rw [hrpow_prod]; ring
      _ = _ := by rw [hrate_sqrt]
  have hsig_ge : √(2 / (2 * β₁ + 1)) * (1 + ε n) * √(Real.log (n : ℝ)) ≤
      |upperSignalTerm ψ σ n p| := by
    have hpow_exp : 1 ≤ (2 * β + 1) / (2 * β) :=
      (le_div_iff₀ (by positivity : 0 < 2 * β)).mpr (by linarith)
    have hmain_ge : √(2 / (2 * β₁ + 1)) * (1 + ε n) * √(Real.log (n : ℝ)) ≤
        κ_ψ * (1 + ε n) ^ ((2 * β + 1) / (2 * β)) * c ^ ((2 * β + 1) / (2 * β)) *
          √(Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hκc he1_pos.le).trans
        ((by ring : κ_ψ * c * (1 + ε n) = κ_ψ * (1 + ε n) * c).trans_le
          (mul_le_mul (mul_le_mul_of_nonneg_left (rpow_ge_self_of_one_le (by linarith [hε_pos n])
            hpow_exp) hκ_pos.le) (rpow_ge_self_of_one_le hc_ge1 hpow_exp) hc_pos.le
            (mul_nonneg hκ_pos.le (Real.rpow_nonneg he1_pos.le _)))))
        (Real.sqrt_nonneg _)
    rw [hsum_lam] at hsum_ge
    have hdiv_ge := div_le_div_of_nonneg_left
      (by positivity : 0 ≤ (1 / √2) * (((1 / 2 : ℝ) * (1 + ε n) * c * rateSeq β n) *
        (√(n : ℝ) * h * ∫ x : ℝ, ψ x)))
      (bigLambda_pos_of_mem_indexSet hψ hp_mem) hL_le
    have hmul_ge := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ 1 / √2)
    have hquot_ge := hdiv_ge.trans (div_le_div_of_nonneg_right hmul_ge
      (bigLambda_pos_of_mem_indexSet hψ hp_mem).le)
    exact hmain_ge.trans
      ((hmain_id ▸ hquot_ge).trans (upperSignalTerm_ge_of_sgn hσ hn1 p sgn hsgn_abs))
  have hcorr_bound := hcorr ψ p (bigLambda_le_one hψ.continuous.measurable hψ.abs_le_one n t' h)
    ((mul_le_mul_of_nonneg_left hh_ge_beta1 (kernelLowerConst_pos hψ).le).trans
      (bigLambdaSq_ge_mul_h hψ hp_mem) |>.trans_eq' (by ring))
  linarith [hsig_ge, hcorr_bound, hmain,
    show √(2 / (2 * β₁ + 1)) * (1 + ε n) * √(Real.log (n : ℝ)) =
      √(2 / (2 * β₁ + 1)) * √(Real.log (n : ℝ)) +
        √(2 / (2 * β₁ + 1)) * (ε n * √(Real.log (n : ℝ))) by ring]

end Papers.arxiv_2604_25668

end
end
