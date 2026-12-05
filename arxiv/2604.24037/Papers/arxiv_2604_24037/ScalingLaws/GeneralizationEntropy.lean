module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Shu, Junxiong Jia, Deyu Meng, Zongben
   Xu, "A Limit Theory of Foundation Models: A Mathematical Approach to Understanding Emergent
   Intelligence and Scaling Laws", arXiv:2604.24037 (v1), https://arxiv.org/abs/2604.24037.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import Papers.arxiv_2604_24037.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Dudley Entropy Calculus, Lemma C.4, and Data-Size Scaling Law

Formalizes Section 7.3 (`\label{def-CoveringNumber}`, `\label{th9}`) and Appendix C.2.1
(`\label{generalizationLemma}`, `\label{notZeroRemark}`) of Shu, Jia, Meng, and Xu
(`arXiv:2604.24037v1`) under standard Lean axioms.

## Main declarations

- **Dudley & Covering Calculus**: `supCoveringNumber_range_le_grid`,
  `empiricalCoveringNumber_le_ofReal_of_isEmpiricalNet`,
  `supCoveringNumber_lossClass_le_of_lipschitz`, `dudley_integral_inv_sq_bound`,
  `dudley_truncated_inv_sq_bound`, `dudley_truncated_inv_sq_bound_optimal`.
- **Lemma C.4 (`\label{generalizationLemma}`)**: `pac_generalization_inv_sq_entropy` and
  `counterexample_lemma_c4_parenthesis`.
- **Theorem 7 (`\label{th9}`) & Remark C.1 (`\label{notZeroRemark}`)**:
  `excessRisk_le_two_mul_empiricalSupDiscrepancy_add`, `data_size_scaling_law_realizable`,
  `data_size_scaling_law_realizable_log_entropy`, `data_size_scaling_law_agnostic`, and
  `counterexample_thm7_nonrealizable_interpolator`.

## Source correspondence

- Appendix C.2.1 (`LLMlimit.tex`, lines 3571–3628):
  - `\label{generalizationLemma}` (lines 3574–3582): `pac_generalization_inv_sq_entropy`.
  - Equations `(\ref{red1})`–`(\ref{formula-ScalingLawOfDataSize})` (lines 3593–3614):
    `dudley_integral_inv_sq_bound`, `dudley_truncated_inv_sq_bound`,
    `dudley_truncated_inv_sq_bound_optimal`, `data_size_scaling_law_realizable`,
    `data_size_scaling_law_realizable_log_entropy`.
  - Remark C.1 `\label{notZeroRemark}` (lines 3616–3628):
    `excessRisk_le_two_mul_empiricalSupDiscrepancy_add`, `data_size_scaling_law_agnostic`,
    `counterexample_thm7_nonrealizable_interpolator`.
- Section 7.3 (`LLMlimit.tex`, lines 1393–1427): Definition 4 (`\label{def-CoveringNumber}`)
  gives `supCoveringNumber_lossClass_le_of_lipschitz`; Theorem 7 (`\label{th9}`) gives
  `data_size_scaling_law_realizable`, `data_size_scaling_law_realizable_log_entropy`.

## Formalization notes

1. **Misplaced closing parenthesis in Lemma C.4 and Theorem 7 (`LLMlimit.tex`, lines 1421 and
   3579)**: the text writes
   $4c L_0 \sqrt{C_{\mathcal{F}}/N}(1 + \log(A\sqrt{N/C_{\mathcal{F}}}) +
   2G\sqrt{\log(1/\delta)/(2N)})$, multiplying the McDiarmid confidence term by
   $\sqrt{C_{\mathcal{F}}/N}$. For a singleton class $\mathcal{F} = \{f_0\}$
   ($C_{\mathcal{F}} \to 0$) with $G > 0$, this product vanishes while $|R(f_0) - \hat{R}(f_0)|$ has
   $\Theta(G\sqrt{\log(1/\delta)/N})$ fluctuations (`counterexample_lemma_c4_parenthesis`).
2. **Logarithmic exponent under $N$-dependent entropy (`LLMlimit.tex`, lines 3609–3612)**: when
   $C_{\mathcal{F}} = \Theta(\log N)$, $\sqrt{C_{\mathcal{F}}/N}\log(A\sqrt{N/C_{\mathcal{F}}})$
   scales as $N^{-1/2}(\log N)^{3/2}$ (`data_size_scaling_law_realizable_log_entropy`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2604_24037

/-! ### 1. Sample-Grid Covering, Lipschitz Loss Transfer, and Dudley Integration -/

section DudleyEntropyCalculus

private lemma supCoveringNumber_le_ofReal_of_isSupNet {α : Type*} {s : Set α} {ε : ℝ}
    {ℱ : Set (α → ℝ)} {𝒩 : Finset (α → ℝ)} {M : ℝ}
    (hnet : ProbabilityTheory.IsSupNet s ε ℱ 𝒩) (hcard : (𝒩.card : ℝ) ≤ M) :
    ProbabilityTheory.supCoveringNumber s ε ℱ ≤ ENNReal.ofReal M := by
  refine (ENat.toENNReal_mono hnet.supCoveringNumber_le_card).trans ?_
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hcard

/-- If `C` is an empirical `ε`-net for `ℱ` on `x` of size `≤ M`, then
`empiricalCoveringNumber ℱ ε x ≤ ENNReal.ofReal M`. -/
theorem empiricalCoveringNumber_le_ofReal_of_isEmpiricalNet {𝒳 Y : Type*}
    [SeminormedAddCommGroup Y] {ℱ : Set (𝒳 → Y)} {ε : ℝ} {N : ℕ} {x : Fin N → 𝒳}
    {C : Finset (𝒳 → Y)} {M : ℝ} (hnet : IsEmpiricalNet ℱ ε x C) (hcard : (C.card : ℝ) ≤ M) :
    empiricalCoveringNumber ℱ ε x ≤ ENNReal.ofReal M := by
  refine (ENat.toENNReal_mono (iInf₂_le C hnet)).trans ?_
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hcard

/-- Any class of functions bounded by `M` in absolute value on `Set.range x` (`x : Fin N → α`)
admits a uniform `ε`-net on `Set.range x` of size at most `(2 * ⌈M / ε⌉₊ + 1) ^ N`. -/
theorem supCoveringNumber_range_le_grid {α : Type*} {N : ℕ} (x : Fin N → α)
    {ℱ : Set (α → ℝ)} {M ε : ℝ} (hε : 0 < ε)
    (hbdd : ∀ f ∈ ℱ, ∀ y ∈ range x, |f y| ≤ M) :
    ProbabilityTheory.supCoveringNumber (range x) ε ℱ ≤
      ENNReal.ofReal ((2 * (Nat.ceil (M / ε) : ℝ) + 1) ^ N) := by
  classical
  let K : ℕ := Nat.ceil (M / ε)
  have hMK : M ≤ (K : ℝ) * ε := (div_le_iff₀ hε).mp (Nat.le_ceil (M / ε))
  let gridVal : Fin (2 * K + 1) → ℝ := fun k ↦ ((k : ℝ) - (K : ℝ)) * ε
  let step : (Fin N → Fin (2 * K + 1)) → α → ℝ := fun q z ↦
    if h : ∃ i : Fin N, x i = z then gridVal (q (Classical.choose h)) else 0
  let 𝒩 : Finset (α → ℝ) := Finset.univ.image step
  have hnet : ProbabilityTheory.IsSupNet (range x) ε ℱ 𝒩 := by
    intro f hf
    have hidx : ∀ i : Fin N, ∃ k : Fin (2 * K + 1), |f (x i) - gridVal k| ≤ ε := fun i ↦ by
      have hfi : |f (x i)| ≤ M := hbdd f hf (x i) ⟨i, rfl⟩
      have habs := abs_le.mp hfi
      have hnonneg : 0 ≤ (f (x i) + (K : ℝ) * ε) / ε := div_nonneg (by linarith) hε.le
      let k₀ : ℕ := Nat.floor ((f (x i) + (K : ℝ) * ε) / ε)
      have hk₀_le : k₀ ≤ 2 * K := by
        have h1 : (f (x i) + (K : ℝ) * ε) / ε ≤ ((2 * K : ℕ) : ℝ) := by
          push_cast; rw [div_le_iff₀ hε]; linarith
        exact Nat.floor_le_of_le h1
      refine ⟨⟨k₀, Nat.lt_succ_of_le hk₀_le⟩, ?_⟩
      have hlo : (k₀ : ℝ) * ε ≤ f (x i) + (K : ℝ) * ε := (le_div_iff₀ hε).mp (Nat.floor_le hnonneg)
      have hhi : f (x i) + (K : ℝ) * ε < ((k₀ : ℝ) + 1) * ε :=
        (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one _)
      dsimp [gridVal]; rw [abs_le]; constructor <;> linarith
    choose q hq using hidx
    refine ⟨step q, Finset.mem_image_of_mem step (Finset.mem_univ q), ?_⟩
    rintro _ ⟨i, rfl⟩
    have hex : ∃ j : Fin N, x j = x i := ⟨i, rfl⟩
    have hch : x (Classical.choose hex) = x i := Classical.choose_spec hex
    have hstep : step q (x i) = gridVal (q (Classical.choose hex)) := by
      dsimp [step]; exact dite_eq_left hex
    have hq' := hq (Classical.choose hex)
    rw [hstep]; rwa [hch] at hq'
  have hcard : (𝒩.card : ℝ) ≤ (2 * (K : ℝ) + 1) ^ N := by
    have hle : 𝒩.card ≤ (2 * K + 1) ^ N :=
      Finset.card_image_le.trans_eq (by simp [Fintype.card_pi])
    exact_mod_cast hle
  exact supCoveringNumber_le_ofReal_of_isSupNet hnet hcard

private lemma exists_empiricalNet_card_le {𝒳 Y : Type*} [SeminormedAddCommGroup Y]
    {ℱ : Set (𝒳 → Y)} {ε M : ℝ} {N : ℕ} {x : Fin N → 𝒳} (hM : 0 ≤ M)
    (hcov : empiricalCoveringNumber ℱ ε x ≤ ENNReal.ofReal M) :
    ∃ C : Finset (𝒳 → Y), IsEmpiricalNet ℱ ε x C ∧ (C.card : ℝ) ≤ M := by
  have hlt : empiricalCoveringNumber ℱ ε x < ⊤ :=
    ENat.toENNReal_lt_top.mp (hcov.trans_lt ENNReal.ofReal_lt_top)
  rw [empiricalCoveringNumber_def] at hlt
  have hex : ∃ C : Finset (𝒳 → Y), IsEmpiricalNet ℱ ε x C := by
    by_contra hnone; push Not at hnone
    exact hlt.ne (iInf_eq_top.mpr fun C ↦ iInf_eq_top.mpr fun hC ↦ False.elim (hnone C hC))
  have : Nonempty {C : Finset (𝒳 → Y) // IsEmpiricalNet ℱ ε x C} :=
    ⟨⟨hex.choose, hex.choose_spec⟩⟩
  obtain ⟨⟨C₀, hC₀⟩, hmin⟩ := ENat.exists_eq_iInf
    (fun C : {C : Finset (𝒳 → Y) // IsEmpiricalNet ℱ ε x C} ↦ (C.1.card : ℕ∞))
  refine ⟨C₀, hC₀, ?_⟩
  have hmin' : (C₀.card : ℕ∞) = empiricalCoveringNumber ℱ ε x := by
    rw [hmin, empiricalCoveringNumber_def, iInf_subtype]
  have hle' : ((C₀.card : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    rw [← ENat.toENNReal_coe, hmin']; exact hcov
  rwa [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hM] at hle'

/-- If `ℓ` is `L₀`-Lipschitz in its prediction argument (`L₀ > 0`) and `ℱ` has an empirical
`(ε / L₀)`-net of size `≤ M` on `fun i ↦ (D i).1`, then the shifted loss class
`𝒢_shift = (fun f z ↦ ℓ (f z.1) z.2 - ℓ (f₀ z.1) z.2) '' ℱ` satisfies
`supCoveringNumber (range D) ε 𝒢_shift ≤ ofReal M`. -/
theorem supCoveringNumber_lossClass_le_of_lipschitz {𝒳 𝒴 Ŷ : Type*} [SeminormedAddCommGroup Ŷ]
    {ℓ : Ŷ → 𝒴 → ℝ} {L₀ : ℝ≥0} (hL₀ : 0 < (L₀ : ℝ))
    (hℓ : ∀ y, LipschitzWith L₀ (fun yhat ↦ ℓ yhat y))
    {ℱ : Set (𝒳 → Ŷ)} (f₀ : 𝒳 → Ŷ) {N : ℕ} (D : Fin N → 𝒳 × 𝒴) {ε M : ℝ} (hM : 0 ≤ M)
    (hcov : empiricalCoveringNumber ℱ (ε / (L₀ : ℝ)) (fun i ↦ (D i).1) ≤ ENNReal.ofReal M) :
    ProbabilityTheory.supCoveringNumber (range D) ε
        ((fun f (z : 𝒳 × 𝒴) ↦ ℓ (f z.1) z.2 - ℓ (f₀ z.1) z.2) '' ℱ) ≤
      ENNReal.ofReal M := by
  classical
  let 𝒢 : Set (𝒳 × 𝒴 → ℝ) := (fun f (z : 𝒳 × 𝒴) ↦ ℓ (f z.1) z.2 - ℓ (f₀ z.1) z.2) '' ℱ
  obtain ⟨C₀, hC₀, hcard⟩ := exists_empiricalNet_card_le hM hcov
  let 𝒩 : Finset (𝒳 × 𝒴 → ℝ) := C₀.image (fun g (z : 𝒳 × 𝒴) ↦ ℓ (g z.1) z.2 - ℓ (f₀ z.1) z.2)
  have hnet : ProbabilityTheory.IsSupNet (range D) ε 𝒢 𝒩 := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hgC, hfg⟩ := hC₀.2 f hf
    refine ⟨fun z ↦ ℓ (g z.1) z.2 - ℓ (f₀ z.1) z.2, Finset.mem_image_of_mem _ hgC, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hsub : (ℓ (f (D i).1) (D i).2 - ℓ (f₀ (D i).1) (D i).2) -
        (ℓ (g (D i).1) (D i).2 - ℓ (f₀ (D i).1) (D i).2) =
        ℓ (f (D i).1) (D i).2 - ℓ (g (D i).1) (D i).2 := by ring
    rw [hsub]
    have h1 := (hℓ (D i).2).dist_le_mul (f (D i).1) (g (D i).1)
    rw [Real.dist_eq, dist_eq_norm] at h1
    exact h1.trans (((mul_le_mul_of_nonneg_left (hfg i) L₀.coe_nonneg)).trans_eq
      (mul_div_cancel₀ ε hL₀.ne'))
  exact supCoveringNumber_le_ofReal_of_isSupNet hnet
    ((Nat.cast_le.mpr Finset.card_image_le).trans hcard)

/-- Exact calculus bound for the Dudley entropy integral under `log N_cov ε ≤ B_log + A_cov / ε ^ 2`
on `Ioo α M`:
$\int_\alpha^M \sqrt{\log N_{\mathrm{cov}}(\varepsilon)}\,d\varepsilon \le
\sqrt{B_{\log}}(M - \alpha) + \sqrt{A_{\mathrm{cov}}} \log(M / \alpha)$. -/
theorem dudley_integral_inv_sq_bound {N_cov : ℝ → ℝ} {α M B_log A_cov : ℝ}
    (hα : 0 < α) (hαM : α ≤ M) (hB : 0 ≤ B_log) (hA : 0 ≤ A_cov)
    (hlog : ∀ ε ∈ Ioo α M, Real.log (N_cov ε) ≤ B_log + A_cov / ε ^ 2)
    (hint : IntervalIntegrable (fun ε ↦ √(Real.log (N_cov ε))) volume α M) :
    ∫ ε in α..M, √(Real.log (N_cov ε)) ≤
      √B_log * (M - α) + √A_cov * Real.log (M / α) := by
  have hne0 : ∀ x ∈ uIcc α M, x ≠ 0 := fun x hx h0 ↦
    (notMem_uIcc_of_lt hα (hα.trans_le hαM)) (h0 ▸ hx)
  have hint_inv : IntervalIntegrable (fun ε : ℝ ↦ √A_cov * ε⁻¹) volume α M :=
    (intervalIntegral.intervalIntegrable_inv hne0 continuousOn_id).const_mul _
  have hint_rhs : IntervalIntegrable (fun ε : ℝ ↦ √B_log + √A_cov * ε⁻¹) volume α M :=
    IntervalIntegrable.add intervalIntegrable_const hint_inv
  have hae : ∀ᵐ ε ∂volume.restrict (uIoc α M),
      √(Real.log (N_cov ε)) ≤ √B_log + √A_cov * ε⁻¹ := by
    rw [uIoc_of_le hαM, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
    have hε_pos : 0 < ε := hα.trans hε.1
    have h1 : √(Real.log (N_cov ε)) ≤ √(B_log + A_cov / ε ^ 2) :=
      Real.sqrt_le_sqrt (hlog ε hε)
    have h2 : √(B_log + A_cov / ε ^ 2) ≤ √B_log + √(A_cov / ε ^ 2) := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
      rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt hB,
        Real.sq_sqrt (div_nonneg hA (sq_nonneg ε))]
      linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg B_log))
        (Real.sqrt_nonneg (A_cov / ε ^ 2))]
    have h3 : √(A_cov / ε ^ 2) = √A_cov * ε⁻¹ := by
      rw [Real.sqrt_div hA, Real.sqrt_sq hε_pos.le, div_eq_mul_inv]
    linarith
  have hmono : ∫ ε in α..M, √(Real.log (N_cov ε)) ≤
      ∫ ε in α..M, (√B_log + √A_cov * ε⁻¹) := by
    rw [intervalIntegral.integral_of_le hαM, intervalIntegral.integral_of_le hαM]
    rw [uIoc_of_le hαM] at hae
    exact MeasureTheory.integral_mono_ae hint.1 hint_rhs.1 hae
  have heval : ∫ ε in α..M, (√B_log + √A_cov * ε⁻¹) =
      √B_log * (M - α) + √A_cov * Real.log (M / α) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hint_inv,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (M - α),
      intervalIntegral.integral_const_mul, integral_inv_of_pos hα (hα.trans_le hαM)]
  exact hmono.trans_eq heval

private lemma bddBelow_dudley_obj (N_cov : ℝ → ℝ) (M : ℝ) (N : ℕ) :
    BddBelow
      ((fun δ ↦ 4 * δ + (24 / √(N : ℝ)) * ∫ ε in δ..M, √(Real.log (N_cov ε))) '' Icc 0 M) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩
  have hint_nn : 0 ≤ ∫ ε in δ..M, √(Real.log (N_cov ε)) :=
    intervalIntegral.integral_nonneg hδ.2 fun _ _ ↦ Real.sqrt_nonneg _
  have h24_nn : 0 ≤ 24 / √(N : ℝ) := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  linarith [hδ.1, mul_nonneg h24_nn hint_nn]

/-- Truncated Dudley bound at $\alpha = M / \sqrt{N}$ under `log N_cov ε ≤ A_cov / ε ^ 2`
(`0 ≤ A_cov`, `0 < M`, `1 ≤ N`):
$\inf_{\delta \in [0, M]} (4\delta + \frac{24}{\sqrt{N}} \int_\delta^M \sqrt{\log N_{\mathrm{cov}}})
\le \frac{4M + 12\sqrt{A_{\mathrm{cov}}} \log N}{\sqrt{N}}$. -/
theorem dudley_truncated_inv_sq_bound {N_cov : ℝ → ℝ} {M A_cov : ℝ} {N : ℕ}
    (hM : 0 < M) (hA : 0 ≤ A_cov) (hN : 1 ≤ N)
    (hlog : ∀ ε ∈ Ioo 0 M, Real.log (N_cov ε) ≤ A_cov / ε ^ 2)
    (hint : ∀ t ∈ Icc 0 M, IntervalIntegrable (fun ε ↦ √(Real.log (N_cov ε))) volume t M) :
    sInf ((fun δ ↦ 4 * δ + (24 / √(N : ℝ)) * ∫ ε in δ..M, √(Real.log (N_cov ε))) '' Icc 0 M) ≤
      (4 * M + 12 * √A_cov * Real.log (N : ℝ)) / √(N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hsqrtN_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqrtN_ge1 : 1 ≤ √(N : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1
  let α : ℝ := M / √(N : ℝ)
  have hα_pos : 0 < α := div_pos hM hsqrtN_pos
  have hαM : α ≤ M := div_le_self hM.le hsqrtN_ge1
  have hint_α : ∫ ε in α..M, √(Real.log (N_cov ε)) ≤ √A_cov * Real.log (M / α) := by
    have h := dudley_integral_inv_sq_bound hα_pos hαM le_rfl hA
      (fun ε hε ↦ by simpa using hlog ε ⟨hα_pos.trans hε.1, hε.2⟩)
      (hint α ⟨hα_pos.le, hαM⟩)
    simpa using h
  have hlog_eq : Real.log (M / α) = (1 / 2 : ℝ) * Real.log (N : ℝ) := by
    have hdiv : M / α = √(N : ℝ) := by dsimp [α]; field_simp
    rw [hdiv, Real.log_sqrt hN_pos.le]; ring
  have hcs := csInf_le (bddBelow_dudley_obj N_cov M N)
    (mem_image_of_mem (fun δ ↦ 4 * δ + (24 / √(N : ℝ)) * ∫ ε in δ..M, √(Real.log (N_cov ε)))
      ⟨hα_pos.le, hαM⟩)
  refine hcs.trans ?_
  calc 4 * α + (24 / √(N : ℝ)) * ∫ ε in α..M, √(Real.log (N_cov ε))
      ≤ 4 * α + (24 / √(N : ℝ)) * (√A_cov * Real.log (M / α)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_α (by positivity))
    _ = (4 * M + 12 * √A_cov * Real.log (N : ℝ)) / √(N : ℝ) := by
        rw [hlog_eq]; dsimp [α]; ring

/-- Optimal-truncation Dudley bound at $\alpha = \min(M, \sqrt{A_{\mathrm{cov}} / N})$ (`0 < A_cov`,
`0 < M`, `1 ≤ N`), recovering the paper's logarithmic factor
$1 + \max(0, \log(M\sqrt{N / A_{\mathrm{cov}}}))$:
$\inf_{\delta \in [0, M]} (4\delta + \frac{24}{\sqrt{N}} \int_\delta^M \sqrt{\log N_{\mathrm{cov}}})
\le 24 \sqrt{A_{\mathrm{cov}} / N} (1 + \max(0, \log(M \sqrt{N / A_{\mathrm{cov}}})))$. -/
theorem dudley_truncated_inv_sq_bound_optimal {N_cov : ℝ → ℝ} {M A_cov : ℝ} {N : ℕ}
    (hM : 0 < M) (hA : 0 < A_cov) (hN : 1 ≤ N)
    (hlog : ∀ ε ∈ Ioo 0 M, Real.log (N_cov ε) ≤ A_cov / ε ^ 2)
    (hint : ∀ t ∈ Icc 0 M, IntervalIntegrable (fun ε ↦ √(Real.log (N_cov ε))) volume t M) :
    sInf ((fun δ ↦ 4 * δ + (24 / √(N : ℝ)) * ∫ ε in δ..M, √(Real.log (N_cov ε))) '' Icc 0 M) ≤
      24 * √(A_cov / (N : ℝ)) *
        (1 + max 0 (Real.log (M * √((N : ℝ) / A_cov)))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let r : ℝ := √(A_cov / (N : ℝ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hA hN_pos)
  let α : ℝ := min M r
  have hα_pos : 0 < α := lt_min hM hr_pos
  have hαM : α ≤ M := min_le_left M r
  have hcs := csInf_le (bddBelow_dudley_obj N_cov M N)
    (mem_image_of_mem (fun δ ↦ 4 * δ + (24 / √(N : ℝ)) * ∫ ε in δ..M, √(Real.log (N_cov ε)))
      ⟨hα_pos.le, hαM⟩)
  refine hcs.trans ?_
  have hmax_ge1 : (1 : ℝ) ≤ 1 + max 0 (Real.log (M * √((N : ℝ) / A_cov))) :=
    le_add_of_nonneg_right (le_max_left _ _)
  rcases le_or_gt r M with hrM | hMr
  · have hα_eq : α = r := min_eq_right hrM
    have hint_α : ∫ ε in r..M, √(Real.log (N_cov ε)) ≤ √A_cov * Real.log (M / r) := by
      rw [← hα_eq]
      have h := dudley_integral_inv_sq_bound hα_pos hαM le_rfl hA.le
        (fun ε hε ↦ by simpa using hlog ε ⟨hα_pos.trans hε.1, hε.2⟩)
        (hint α ⟨hα_pos.le, hαM⟩)
      simpa using h
    have hdiv_eq : M / r = M * √((N : ℝ) / A_cov) := by
      dsimp [r]
      rw [Real.sqrt_div hA.le, Real.sqrt_div hN_pos.le, div_div_eq_mul_div, mul_div_assoc]
    have hprod_eq : (24 / √(N : ℝ)) * √A_cov = 24 * r := by
      dsimp [r]; rw [Real.sqrt_div hA.le]; ring
    have hlog_le : Real.log (M / r) ≤ max 0 (Real.log (M * √((N : ℝ) / A_cov))) := by
      rw [hdiv_eq]; exact le_max_right _ _
    rw [hα_eq]
    calc 4 * r + (24 / √(N : ℝ)) * ∫ ε in r..M, √(Real.log (N_cov ε))
        ≤ 4 * r + (24 / √(N : ℝ)) * (√A_cov * Real.log (M / r)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_α (by positivity))
      _ = 4 * r + (24 * r) * Real.log (M / r) := by rw [← mul_assoc, hprod_eq]
      _ ≤ 24 * r + (24 * r) * max 0 (Real.log (M * √((N : ℝ) / A_cov))) := by
          nlinarith [hr_pos, hlog_le]
      _ = 24 * r * (1 + max 0 (Real.log (M * √((N : ℝ) / A_cov)))) := by ring
  · have hα_eq : α = M := min_eq_left hMr.le
    rw [hα_eq, intervalIntegral.integral_same, mul_zero, add_zero]
    calc 4 * M ≤ 24 * r := by linarith [hMr, hr_pos]
      _ ≤ 24 * r * (1 + max 0 (Real.log (M * √((N : ℝ) / A_cov)))) :=
          le_mul_of_one_le_right (by positivity) hmax_ge1

private lemma absEmpiricalRademacherComplexity_le_inv_sq_dudley {α : Type*} {N : ℕ}
    (hN : 1 ≤ N) (x : Fin N → α) {𝒢 : Set (α → ℝ)} (h0 : (0 : α → ℝ) ∈ 𝒢)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense 𝒢)
    {M A_cov : ℝ} (hM : 0 < M) (hA : 0 < A_cov)
    (hbdd : ∀ g ∈ 𝒢, ∀ y ∈ range x, |g y| ≤ M)
    (hcov : ∀ ε ∈ Ioo 0 M,
      ProbabilityTheory.supCoveringNumber (range x) ε 𝒢 ≤
        ENNReal.ofReal (Real.exp (A_cov / ε ^ 2))) :
    ProbabilityTheory.absEmpiricalRademacherComplexity 𝒢 x ≤
      24 * √(A_cov / (N : ℝ)) *
        (1 + max 0 (Real.log (M * √((N : ℝ) / A_cov)))) := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (by omega)
  let N_env : ℝ → ℝ := fun ε ↦
    min ((2 * (Nat.ceil (M / ε) : ℝ) + 1) ^ N) (Real.exp (A_cov / ε ^ 2))
  have hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < M → N_env b ≤ N_env a := by
    intro a b ha hab _
    refine min_le_min (pow_le_pow_left₀ (by positivity) ?_ N)
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hA.le (sq_pos_of_pos ha)
        (pow_le_pow_left₀ ha.le hab 2)))
    have hceil : Nat.ceil (M / b) ≤ Nat.ceil (M / a) :=
      Nat.ceil_le_ceil (div_le_div_of_nonneg_left hM.le ha hab)
    have hceil' : (Nat.ceil (M / b) : ℝ) ≤ Nat.ceil (M / a) := Nat.cast_le.mpr hceil
    linarith
  have hN_ge : ∀ ε ∈ Ioo 0 M, 1 ≤ N_env ε := fun ε hε ↦
    le_min (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (M / ε))]))
      (Real.one_le_exp (div_nonneg hA.le (sq_nonneg ε)))
  have hN_cov : ∀ ε ∈ Ioo 0 M,
      ProbabilityTheory.supCoveringNumber (range x) ε 𝒢 ≤ ENNReal.ofReal (N_env ε) := by
    intro ε hε
    dsimp [N_env]; rw [ENNReal.ofReal_min]
    exact le_min (supCoveringNumber_range_le_grid x hε.1 hbdd) (hcov ε hε)
  have hint_env : ∀ t ∈ Icc 0 M,
      IntervalIntegrable (fun ε ↦ √(Real.log (N_env ε))) volume t M := by
    intro t ht
    have hmeas_env : Measurable (fun ε ↦ √(Real.log (N_env ε))) := by
      refine Measurable.sqrt (Real.measurable_log.comp ?_)
      have hceil_m : Measurable (fun ε : ℝ ↦ (Nat.ceil (M / ε) : ℝ)) :=
        measurable_from_nat.comp (measurable_const.div measurable_id).nat_ceil
      exact (((measurable_const.mul hceil_m).add measurable_const).pow_const N).min
        (Real.measurable_exp.comp (measurable_const.div (measurable_id.pow_const 2)))
    let C_dom : ℝ := √(4 * (N : ℝ) * M)
    have hdom_int : IntervalIntegrable (fun ε : ℝ ↦ C_dom * ε ^ (-(1 / 2 : ℝ))) volume t M :=
      (intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2] at hdom_int ⊢
    refine hdom_int.mono' hmeas_env.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
    have hε_pos : 0 < ε := ht.1.trans_lt hε.1
    have hge1 : 1 ≤ N_env ε :=
      le_min (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (M / ε))]))
        (Real.one_le_exp (div_nonneg hA.le (sq_nonneg ε)))
    have hle_grid : N_env ε ≤ (2 * (M / ε) + 3) ^ N :=
      (min_le_left _ _).trans (pow_le_pow_left₀ (by positivity)
        (by linarith [(Nat.ceil_lt_add_one (div_nonneg hM.le hε_pos.le)).le]) N)
    have hlog_le : Real.log (N_env ε) ≤ 4 * (N : ℝ) * M * ε⁻¹ := by
      have h1 : Real.log (N_env ε) ≤ (N : ℝ) * Real.log (2 * (M / ε) + 3) := by
        simpa [Real.log_pow] using Real.log_le_log (by linarith) hle_grid
      have h3 : 1 ≤ M * ε⁻¹ := by rw [← div_eq_mul_inv]; exact (one_le_div hε_pos).mpr hε.2
      rw [div_eq_mul_inv] at h1
      set y : ℝ := M * ε⁻¹
      have h2 : Real.log (2 * y + 3) ≤ 2 * y + 2 := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * y + 3)]
      have h23 : Real.log (2 * y + 3) ≤ 4 * y := by linarith
      have h4 : (N : ℝ) * Real.log (2 * y + 3) ≤ (N : ℝ) * (4 * y) :=
        mul_le_mul_of_nonneg_left h23 (Nat.cast_nonneg N)
      linarith [show (N : ℝ) * (4 * y) = 4 * (N : ℝ) * M * ε⁻¹ by dsimp [y]; ring]
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hinv : (√ε)⁻¹ = ε ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hε_pos.le]
    calc √(Real.log (N_env ε)) ≤ √(4 * (N : ℝ) * M * ε⁻¹) := Real.sqrt_le_sqrt hlog_le
      _ = C_dom * ε ^ (-(1 / 2 : ℝ)) := by
          dsimp [C_dom]; rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, hinv]
  have hdud := ProbabilityTheory.absEmpiricalRademacherComplexity_le_dudley_inf_of_zero_mem
    hN_pos (x := x) (fun i ↦ mem_range_self i) h0 hsep hM hbdd hN_anti hN_ge hN_cov hint_env
  exact hdud.trans (dudley_truncated_inv_sq_bound_optimal hM hA hN
    (fun ε hε ↦ (Real.log_le_log (by linarith [hN_ge ε hε]) (min_le_right _ _)).trans_eq
      (Real.log_exp _))
    hint_env)

end DudleyEntropyCalculus

/-! ### 2. Lemma C.4 (`\label{generalizationLemma}`) and Parenthesis Counterexample -/

section GeneralizationLemmaC4

private lemma bddAbove_abs_empiricalExpectation_sub_integral {𝒳 𝒴 : Type*}
    [MeasurableSpace (𝒳 × 𝒴)] (μ : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ]
    {𝒢 : Set (𝒳 × 𝒴 → ℝ)} {B : ℝ} (hB : 0 ≤ B)
    (hG_bdd : ∀ g ∈ 𝒢, ∀ z : 𝒳 × 𝒴, |g z| ≤ B)
    (hG_meas : ∀ g ∈ 𝒢, Measurable g)
    {N : ℕ} (D : Fin N → 𝒳 × 𝒴) :
    BddAbove ((fun h : 𝒳 × 𝒴 → ℝ ↦
      |ProbabilityTheory.empiricalExpectation D h - ∫ z, h z ∂μ|) '' 𝒢) := by
  refine ⟨2 * B, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have hemp : |ProbabilityTheory.empiricalExpectation D g| ≤ B := by
    rcases eq_or_ne N 0 with rfl | hN0
    · simp only [ProbabilityTheory.empiricalExpectation_of_isEmpty, abs_zero]; exact hB
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin, abs_mul,
        abs_of_pos (inv_pos.mpr hN_pos)]
      have hsum := (Finset.abs_sum_le_sum_abs (fun i : Fin N ↦ g (D i)) Finset.univ).trans
        (Finset.sum_le_sum fun i _ ↦ hG_bdd g hg (D i))
      calc (N : ℝ)⁻¹ * |∑ i : Fin N, g (D i)|
          ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, B := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = B := by simp [hN_pos.ne']
  have hint : |∫ z, g z ∂μ| ≤ B := by
    have hint_g : Integrable g μ :=
      Integrable.of_bound (hG_meas g hg).aestronglyMeasurable B
        (ae_of_all μ fun z ↦ (Real.norm_eq_abs _).trans_le (hG_bdd g hg z))
    have hni := norm_integral_le_integral_norm (μ := μ) g
    simp only [Real.norm_eq_abs] at hni
    exact hni.trans ((integral_mono hint_g.abs (integrable_const B)
      fun z ↦ hG_bdd g hg z).trans_eq (by simp))
  exact (abs_sub _ _).trans (by linarith)

private lemma empiricalSupDiscrepancy_le_shift_add {𝒳 𝒴 Ŷ : Type*} [MeasurableSpace (𝒳 × 𝒴)]
    (μ : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ] (ℓ : Ŷ → 𝒴 → ℝ)
    {ℱ : Set (𝒳 → Ŷ)} {f₀ : 𝒳 → Ŷ} (hf₀ : f₀ ∈ ℱ)
    {G : ℝ} (hG : 0 ≤ G) (hℓ_bdd : ∀ yhat y, |ℓ yhat y| ≤ G)
    (hmeas : ∀ f ∈ ℱ, Measurable (fun z : 𝒳 × 𝒴 ↦ ℓ (f z.1) z.2))
    {N : ℕ} (D : Fin N → 𝒳 × 𝒴) :
    ProbabilityTheory.empiricalSupDiscrepancy μ
        ((fun f (z : 𝒳 × 𝒴) ↦ ℓ (f z.1) z.2) '' ℱ) D ≤
      ProbabilityTheory.empiricalSupDiscrepancy μ
        ((fun f (z : 𝒳 × 𝒴) ↦ ℓ (f z.1) z.2 - ℓ (f₀ z.1) z.2) '' ℱ) D +
      |ProbabilityTheory.empiricalExpectation D (fun z ↦ ℓ (f₀ z.1) z.2) -
        ∫ z, ℓ (f₀ z.1) z.2 ∂μ| := by
  let 𝒢_s : Set (𝒳 × 𝒴 → ℝ) := (fun f z ↦ ℓ (f z.1) z.2 - ℓ (f₀ z.1) z.2) '' ℱ
  have hint_f : ∀ f ∈ ℱ, Integrable (fun z : 𝒳 × 𝒴 ↦ ℓ (f z.1) z.2) μ := fun f hf ↦
    Integrable.of_bound (hmeas f hf).aestronglyMeasurable G
      (ae_of_all μ fun z ↦ (Real.norm_eq_abs _).trans_le (hℓ_bdd _ _))
  have hbdd_s : BddAbove ((fun h : 𝒳 × 𝒴 → ℝ ↦
      |ProbabilityTheory.empiricalExpectation D h - ∫ z, h z ∂μ|) '' 𝒢_s) :=
    bddAbove_abs_empiricalExpectation_sub_integral μ (by positivity : 0 ≤ 2 * G)
      (fun _ hg z ↦ by
        rcases hg with ⟨f, _, rfl⟩
        exact (abs_sub _ _).trans (by linarith [hℓ_bdd (f z.1) z.2, hℓ_bdd (f₀ z.1) z.2]))
      (fun _ hg ↦ by rcases hg with ⟨f, hf, rfl⟩; exact (hmeas f hf).sub (hmeas f₀ hf₀)) D
  rw [ProbabilityTheory.empiricalSupDiscrepancy_def]
  refine csSup_le ⟨|ProbabilityTheory.empiricalExpectation D (fun z ↦ ℓ (f₀ z.1) z.2) -
      ∫ z, ℓ (f₀ z.1) z.2 ∂μ|, ⟨_, ⟨f₀, hf₀, rfl⟩, rfl⟩⟩ ?_
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  have heq : (ProbabilityTheory.empiricalExpectation D (fun z ↦ ℓ (f z.1) z.2) -
      ∫ z, ℓ (f z.1) z.2 ∂μ) -
      (ProbabilityTheory.empiricalExpectation D (fun z ↦ ℓ (f₀ z.1) z.2) -
        ∫ z, ℓ (f₀ z.1) z.2 ∂μ) =
      ProbabilityTheory.empiricalExpectation D (fun z ↦ ℓ (f z.1) z.2 - ℓ (f₀ z.1) z.2) -
        ∫ z, (ℓ (f z.1) z.2 - ℓ (f₀ z.1) z.2) ∂μ := by
    rw [ProbabilityTheory.empiricalExpectation_def, ProbabilityTheory.empiricalExpectation_def,
      ProbabilityTheory.empiricalExpectation_def, integral_sub (hint_f f hf) (hint_f f₀ hf₀)]
    simp only [Finset.sum_sub_distrib]; ring
  have hle_s : |ProbabilityTheory.empiricalExpectation D
        (fun z ↦ ℓ (f z.1) z.2 - ℓ (f₀ z.1) z.2) -
        ∫ z, (ℓ (f z.1) z.2 - ℓ (f₀ z.1) z.2) ∂μ| ≤
      ProbabilityTheory.empiricalSupDiscrepancy μ 𝒢_s D :=
    le_csSup hbdd_s ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  have htri := abs_sub_le
    (ProbabilityTheory.empiricalExpectation D (fun z ↦ ℓ (f z.1) z.2) - ∫ z, ℓ (f z.1) z.2 ∂μ)
    (ProbabilityTheory.empiricalExpectation D (fun z ↦ ℓ (f₀ z.1) z.2) - ∫ z, ℓ (f₀ z.1) z.2 ∂μ)
    0
  simp only [sub_zero] at htri
  rw [heq] at htri
  exact htri.trans (add_le_add hle_s le_rfl)

private lemma hasCountablePointwiseDense_shift_loss {𝒳 𝒴 Ŷ : Type*}
    (ℓ : Ŷ → 𝒴 → ℝ) {ℱ : Set (𝒳 → Ŷ)} (f₀ : 𝒳 → Ŷ)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense
      ((fun f (z : 𝒳 × 𝒴) ↦ ℓ (f z.1) z.2) '' ℱ)) :
    ProbabilityTheory.HasCountablePointwiseDense
      ((fun f (z : 𝒳 × 𝒴) ↦ ℓ (f z.1) z.2 - ℓ (f₀ z.1) z.2) '' ℱ) := by
  obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hsep
  let shift : (𝒳 × 𝒴 → ℝ) → (𝒳 × 𝒴 → ℝ) := fun g z ↦ g z - ℓ (f₀ z.1) z.2
  refine ⟨shift '' 𝒢₀, ?_, hcnt.image shift, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨f, hf, rfl⟩ := hsub hg
    exact ⟨f, hf, rfl⟩
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨u, hu_mem, hu_lim⟩ := hlim (fun z ↦ ℓ (f z.1) z.2) ⟨f, hf, rfl⟩
    exact ⟨fun k ↦ shift (u k), fun k ↦ mem_image_of_mem shift (hu_mem k),
      fun z ↦ (hu_lim z).sub tendsto_const_nhds⟩

/-- **Lemma C.4 (`\label{generalizationLemma}`, `LLMlimit.tex`, lines 3574–3582)**:
for a $G$-bounded, $L_0$-Lipschitz loss $\ell$ and a function class $\mathcal{F}$ bounded by $A$
on the support $\Omega_X$ of $\mu$ with empirical log-covering bound
$\log \mathcal{N}_\infty(\mathcal{F}; \varepsilon; x) \le C_{\mathcal{F}} / \varepsilon^2$, with
probability at least $1 - \delta$ over i.i.d. $\mathcal{D} \sim \mu^N$ ($N \ge 1$), simultaneously
for all $f \in \mathcal{F}$,
$$|R(f) - \hat{R}(f)| \le 48 L_0 \sqrt{\frac{C_{\mathcal{F}}}{N}}
\Bigl(1 + \max\bigl(0, \log\bigl(2A\sqrt{N / C_{\mathcal{F}}}\bigr)\bigr)\Bigr)
+ 5 G \sqrt{\frac{\log(4/\delta)}{N}}.$$ -/
theorem pac_generalization_inv_sq_entropy {𝒳 𝒴 Ŷ : Type*} [MeasurableSpace (𝒳 × 𝒴)]
    [NormedAddCommGroup Ŷ] (μ : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ]
    {Ω_X : Set 𝒳} (hΩ_X : ∀ᵐ z ∂μ, z.1 ∈ Ω_X)
    {ℓ : Ŷ → 𝒴 → ℝ} {L₀ : ℝ≥0} (hL₀ : 0 < (L₀ : ℝ))
    (hℓ_lip : ∀ y, LipschitzWith L₀ (fun yhat ↦ ℓ yhat y))
    {G : ℝ} (hG : 0 ≤ G) (hℓ_bdd : ∀ yhat y, |ℓ yhat y| ≤ G)
    {ℱ : Set (𝒳 → Ŷ)} (hne : ℱ.Nonempty)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense
      ((fun f (z : 𝒳 × 𝒴) ↦ ℓ (f z.1) z.2) '' ℱ))
    (hmeas : ∀ f ∈ ℱ, Measurable (fun z : 𝒳 × 𝒴 ↦ ℓ (f z.1) z.2))
    {A C_ℱ : ℝ} (hA : 0 < A) (hCF : 0 < C_ℱ) (hf_bdd : ∀ f ∈ ℱ, ∀ x ∈ Ω_X, ‖f x‖ ≤ A)
    {N : ℕ} (hN : 1 ≤ N)
    (hcov : ∀ (x : Fin N → 𝒳), (∀ i, x i ∈ Ω_X) → ∀ {ε : ℝ}, 0 < ε →
      empiricalCoveringNumber ℱ ε x ≤ ENNReal.ofReal (Real.exp (C_ℱ / ε ^ 2)))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
      {D : Fin N → 𝒳 × 𝒴 | ∀ f ∈ ℱ,
        |populationRisk μ ℓ f - empiricalRisk ℓ f D| ≤
          48 * (L₀ : ℝ) * √(C_ℱ / (N : ℝ)) *
            (1 + max 0 (Real.log (2 * A * √((N : ℝ) / C_ℱ)))) +
          5 * G * √(Real.log (4 / δ) / (N : ℝ))} := by
  obtain ⟨f₀, hf₀⟩ := hne
  let Pn : Measure (Fin N → 𝒳 × 𝒴) := Measure.pi fun _ : Fin N ↦ μ
  let 𝒢 : Set (𝒳 × 𝒴 → ℝ) := (fun f z ↦ ℓ (f z.1) z.2) '' ℱ
  let 𝒢_s : Set (𝒳 × 𝒴 → ℝ) := (fun f z ↦ ℓ (f z.1) z.2 - ℓ (f₀ z.1) z.2) '' ℱ
  let M : ℝ := 2 * (L₀ : ℝ) * A
  let A_cov : ℝ := C_ℱ * (L₀ : ℝ) ^ 2
  have hM_pos : 0 < M := by positivity
  have hA_cov_pos : 0 < A_cov := by positivity
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (by omega)
  have h0_s : (0 : 𝒳 × 𝒴 → ℝ) ∈ 𝒢_s := ⟨f₀, hf₀, funext fun z ↦ sub_self _⟩
  have hsep_s : ProbabilityTheory.HasCountablePointwiseDense 𝒢_s :=
    hasCountablePointwiseDense_shift_loss ℓ f₀ hsep
  have hmeas_s : ∀ g ∈ 𝒢_s, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩; exact (hmeas f hf).sub (hmeas f₀ hf₀)
  have hbdd_s_on : ∀ g ∈ 𝒢_s, ∀ z : 𝒳 × 𝒴, z.1 ∈ Ω_X → |g z| ≤ M := by
    rintro _ ⟨f, hf, rfl⟩ z hz
    have h1 := (hℓ_lip z.2).dist_le_mul (f z.1) (f₀ z.1)
    rw [Real.dist_eq, dist_eq_norm] at h1
    have hnorm : ‖f z.1 - f₀ z.1‖ ≤ 2 * A :=
      (norm_sub_le _ _).trans (by linarith [hf_bdd f hf z.1 hz, hf_bdd f₀ hf₀ z.1 hz])
    exact h1.trans ((mul_le_mul_of_nonneg_left hnorm L₀.coe_nonneg).trans_eq (by dsimp [M]; ring))
  have hbdd_s_2G : ∀ g ∈ 𝒢_s, ∀ z : 𝒳 × 𝒴, |g z| ≤ 2 * G := by
    rintro _ ⟨f, _, rfl⟩ z
    exact (abs_sub _ _).trans (by linarith [hℓ_bdd (f z.1) z.2, hℓ_bdd (f₀ z.1) z.2])
  have hrad_pt : ∀ D : Fin N → 𝒳 × 𝒴, (∀ i, (D i).1 ∈ Ω_X) →
      ProbabilityTheory.absEmpiricalRademacherComplexity 𝒢_s D ≤
        24 * (L₀ : ℝ) * √(C_ℱ / (N : ℝ)) *
          (1 + max 0 (Real.log (2 * A * √((N : ℝ) / C_ℱ)))) := by
    intro D hDΩ
    have hd := absEmpiricalRademacherComplexity_le_inv_sq_dudley hN D h0_s hsep_s hM_pos hA_cov_pos
      (fun g hg _ hy ↦ by rcases hy with ⟨i, rfl⟩; exact hbdd_s_on g hg (D i) (hDΩ i))
      (fun ε hε ↦ by
        have hc := supCoveringNumber_lossClass_le_of_lipschitz hL₀ hℓ_lip f₀ D
          (Real.exp_nonneg _) (hcov (fun i ↦ (D i).1) hDΩ (div_pos hε.1 hL₀))
        have heq : Real.exp (C_ℱ / (ε / (L₀ : ℝ)) ^ 2) = Real.exp (A_cov / ε ^ 2) := by
          dsimp [A_cov]; congr 1; field_simp
        rwa [heq] at hc)
    have hA_eq : √(A_cov / (N : ℝ)) = (L₀ : ℝ) * √(C_ℱ / (N : ℝ)) := by
      dsimp [A_cov]
      rw [mul_comm, mul_div_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq L₀.coe_nonneg]
    have hM_eq : M * √((N : ℝ) / A_cov) = 2 * A * √((N : ℝ) / C_ℱ) := by
      dsimp [M, A_cov]
      rw [← div_div, Real.sqrt_div (div_nonneg (Nat.cast_nonneg N) hCF.le),
        Real.sqrt_sq L₀.coe_nonneg]
      field_simp
    rw [hA_eq, hM_eq] at hd
    exact hd.trans_eq (by ring)
  obtain ⟨𝒢₀, hsub₀, hcnt₀, hlim₀⟩ := id hsep_s
  have hPnae : ∀ᵐ D ∂Pn, ∀ i : Fin N, (D i).1 ∈ Ω_X := ae_all_iff.mpr fun i ↦
    ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq.symm ▸ hΩ_X)
  have hrad_pop : ProbabilityTheory.absPopulationRademacherComplexity (Fin N) μ 𝒢_s ≤
      24 * (L₀ : ℝ) * √(C_ℱ / (N : ℝ)) *
        (1 + max 0 (Real.log (2 * A * √((N : ℝ) / C_ℱ)))) := by
    rw [ProbabilityTheory.absPopulationRademacherComplexity_eq_of_pointwiseDense μ (Fin N)
          (ℱ := 𝒢_s) hsub₀ hbdd_s_2G hlim₀,
      ProbabilityTheory.absPopulationRademacherComplexity_def]
    refine (integral_mono_ae
      (ProbabilityTheory.integrable_absEmpiricalRademacherComplexity_of_bdd μ hcnt₀
        (fun g hg ↦ hmeas_s g (hsub₀ hg)) (by positivity) (fun g hg ↦ hbdd_s_2G g (hsub₀ hg)))
      (integrable_const (24 * (L₀ : ℝ) * √(C_ℱ / (N : ℝ)) *
        (1 + max 0 (Real.log (2 * A * √((N : ℝ) / C_ℱ))))))
      (hPnae.mono fun D hDΩ ↦ ?_)).trans_eq ?_
    · rw [← ProbabilityTheory.absEmpiricalRademacherComplexity_eq_of_pointwiseDense
        (ℱ := 𝒢_s) hsub₀ hbdd_s_2G hlim₀ D]
      exact hrad_pt D hDΩ
    · rw [MeasureTheory.integral_const, probReal_univ, one_smul]
  have hpac1 := ProbabilityTheory.measureReal_empiricalSupDiscrepancy_le_two_mul_absRad_add_ge
    μ hN_pos hsep_s hmeas_s (by positivity : 0 ≤ 2 * G) hbdd_s_2G (half_pos hδ) (by linarith)
  have hhoef := ProbabilityTheory.measureReal_abs_empiricalExpectation_sub_integral_le_ge_hoeffding
    (P := μ) hN_pos (hmeas f₀ hf₀) (by linarith : -G ≤ G)
    (ae_of_all μ fun z ↦ abs_le.mp (hℓ_bdd (f₀ z.1) z.2)) (half_pos hδ) (by linarith)
  let radB : ℝ := 48 * (L₀ : ℝ) * √(C_ℱ / (N : ℝ)) *
    (1 + max 0 (Real.log (2 * A * √((N : ℝ) / C_ℱ))))
  let t₁ : ℝ := radB + (2 * G) * √(2 * Real.log (1 / (δ / 2)) / (N : ℝ))
  let t₂ : ℝ := (G - -G) * √(Real.log (2 / (δ / 2)) / (2 * (N : ℝ)))
  have hsum_le : t₁ + t₂ ≤ radB + 5 * G * √(Real.log (4 / δ) / (N : ℝ)) := by
    have hN_pos' : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hlog1 : Real.log (1 / (δ / 2)) ≤ Real.log (4 / δ) := by
      refine Real.log_le_log (one_div_pos.mpr (half_pos hδ)) ?_
      rw [one_div_div, div_le_div_iff₀ (by positivity) hδ]; linarith
    have hlog2 : Real.log (2 / (δ / 2)) = Real.log (4 / δ) := by
      congr 1; field_simp; norm_num
    have h1 : (2 * G) * √(2 * Real.log (1 / (δ / 2)) / (N : ℝ)) ≤
        (2 * √2) * G * √(Real.log (4 / δ) / (N : ℝ)) := by
      have hs : √(2 * Real.log (1 / (δ / 2)) / (N : ℝ)) ≤
          √2 * √(Real.log (4 / δ) / (N : ℝ)) := by
        rw [show 2 * Real.log (1 / (δ / 2)) / (N : ℝ) =
              2 * (Real.log (1 / (δ / 2)) / (N : ℝ)) by ring,
          Real.sqrt_mul zero_le_two]
        exact mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog1 hN_pos'.le)) (Real.sqrt_nonneg _)
      calc (2 * G) * √(2 * Real.log (1 / (δ / 2)) / (N : ℝ))
          ≤ (2 * G) * (√2 * √(Real.log (4 / δ) / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = (2 * √2) * G * √(Real.log (4 / δ) / (N : ℝ)) := by ring
    have h2 : t₂ = √2 * G * √(Real.log (4 / δ) / (N : ℝ)) := by
      dsimp [t₂]; rw [hlog2, show G - -G = 2 * G by ring,
        show Real.log (4 / δ) / (2 * (N : ℝ)) = (1 / 2) * (Real.log (4 / δ) / (N : ℝ)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_div zero_le_one, Real.sqrt_one]
      have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
      calc (2 * G) * ((1 / √2) * √(Real.log (4 / δ) / (N : ℝ)))
          = ((√2 * √2) * G) * ((1 / √2) * √(Real.log (4 / δ) / (N : ℝ))) := by rw [hsq2]
        _ = √2 * G * √(Real.log (4 / δ) / (N : ℝ)) := by field_simp
    have h32 : 3 * √2 ≤ 5 := by
      have hsq : (3 * √2) ^ 2 ≤ 5 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
      exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq
    dsimp [t₁]
    have h3 : (3 * √2) * (G * √(Real.log (4 / δ) / (N : ℝ))) ≤
        5 * (G * √(Real.log (4 / δ) / (N : ℝ))) :=
      mul_le_mul_of_nonneg_right h32 (mul_nonneg hG (Real.sqrt_nonneg _))
    linarith
  let E₁ : Set (Fin N → 𝒳 × 𝒴) :=
    {D | ProbabilityTheory.empiricalSupDiscrepancy μ 𝒢_s D ≤ t₁}
  let E₂ : Set (Fin N → 𝒳 × 𝒴) :=
    {D | |ProbabilityTheory.empiricalExpectation D (fun z ↦ ℓ (f₀ z.1) z.2) -
      ∫ z, ℓ (f₀ z.1) z.2 ∂μ| ≤ t₂}
  let E_good : Set (Fin N → 𝒳 × 𝒴) :=
    {D | ∀ f ∈ ℱ, |populationRisk μ ℓ f - empiricalRisk ℓ f D| ≤
      radB + 5 * G * √(Real.log (4 / δ) / (N : ℝ))}
  have hsub_inter : E₁ ∩ E₂ ⊆ E_good := by
    intro D ⟨hD₁, hD₂⟩ f hf
    have hbdd_G := bddAbove_abs_empiricalExpectation_sub_integral μ (𝒢 := 𝒢) hG
      (by rintro _ ⟨g, _, rfl⟩ z; exact hℓ_bdd _ _)
      (by rintro _ ⟨g, hg, rfl⟩; exact hmeas g hg) D
    have h1 := abs_empiricalRisk_sub_populationRisk_le_empiricalSupDiscrepancy μ ℓ hf D hbdd_G
    have h2 := empiricalSupDiscrepancy_le_shift_add μ ℓ hf₀ hG hℓ_bdd hmeas D
    have hD₁' : ProbabilityTheory.empiricalSupDiscrepancy μ 𝒢_s D ≤ t₁ := hD₁
    have hD₂' : |ProbabilityTheory.empiricalExpectation D (fun z ↦ ℓ (f₀ z.1) z.2) -
        ∫ z, ℓ (f₀ z.1) z.2 ∂μ| ≤ t₂ := hD₂
    rw [abs_sub_comm]
    calc |empiricalRisk ℓ f D - populationRisk μ ℓ f|
        ≤ ProbabilityTheory.empiricalSupDiscrepancy μ 𝒢 D := h1
      _ ≤ ProbabilityTheory.empiricalSupDiscrepancy μ 𝒢_s D +
          |ProbabilityTheory.empiricalExpectation D (fun z ↦ ℓ (f₀ z.1) z.2) -
            ∫ z, ℓ (f₀ z.1) z.2 ∂μ| := h2
      _ ≤ t₁ + t₂ := add_le_add hD₁' hD₂'
      _ ≤ radB + 5 * G * √(Real.log (4 / δ) / (N : ℝ)) := hsum_le
  rcases eq_or_lt_of_le hG with rfl | hG_pos
  · have hzero : ∀ yhat y, ℓ yhat y = 0 := fun yhat y ↦ abs_nonpos_iff.mp (hℓ_bdd yhat y)
    have hE : E_good = univ := by
      ext D; simp only [E_good, mem_ofPred_eq, mem_univ, iff_true]
      intro f _
      have hr1 : populationRisk μ ℓ f = 0 := by simp [populationRisk_def, hzero]
      have hr2 : empiricalRisk ℓ f D = 0 := by simp [empiricalRisk_def, hzero]
      rw [hr1, hr2, sub_zero, abs_zero]
      have hrad_nn : 0 ≤ radB := by
        dsimp [radB]
        positivity
      have hs_nn : 0 ≤ 5 * (0 : ℝ) * √(Real.log (4 / δ) / (N : ℝ)) := by positivity
      linarith
    change 1 - δ ≤ Pn.real E_good
    rw [hE, probReal_univ]; linarith
  · have huniv : univ ⊆ E_good ∪ (E₁ᶜ ∪ E₂ᶜ) := fun D _ ↦ by
      by_cases h1 : D ∈ E₁
      · by_cases h2 : D ∈ E₂
        · exact Or.inl (hsub_inter ⟨h1, h2⟩)
        · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h1)
    have hlog1_nn : 0 ≤ Real.log (1 / (δ / 2)) :=
      Real.log_nonneg ((one_le_div (half_pos hδ)).mpr (by linarith))
    have hlog2_nn : 0 ≤ Real.log (2 / (δ / 2)) :=
      Real.log_nonneg ((one_le_div (half_pos hδ)).mpr (by linarith))
    have hcompl1 : Pn.real E₁ᶜ ≤ δ / 2 := by
      let u₁ : ℝ := 2 * G * √(2 * Real.log (1 / (δ / 2)) / (N : ℝ))
      have hu₁_nn : 0 ≤ u₁ := by positivity
      have hbad := ProbabilityTheory.measureReal_empiricalSupDiscrepancy_ge_two_mul_absRad_add_le
        μ hN_pos hsep_s hmeas_s (by positivity : 0 < 2 * G) hbdd_s_2G hu₁_nn
      have hsub : E₁ᶜ ⊆ {D : Fin N → 𝒳 × 𝒴 |
          2 * ProbabilityTheory.absPopulationRademacherComplexity (Fin N) μ 𝒢_s + u₁ ≤
            ProbabilityTheory.empiricalSupDiscrepancy μ 𝒢_s D} := by
        intro D hD
        rw [mem_compl_iff] at hD
        change ¬ (ProbabilityTheory.empiricalSupDiscrepancy μ 𝒢_s D ≤ t₁) at hD
        have hlt : t₁ < ProbabilityTheory.empiricalSupDiscrepancy μ 𝒢_s D := lt_of_not_ge hD
        have hrad2 :
            2 * ProbabilityTheory.absPopulationRademacherComplexity (Fin N) μ 𝒢_s ≤ radB := by
          dsimp [radB]; linarith
        change 2 * ProbabilityTheory.absPopulationRademacherComplexity (Fin N) μ 𝒢_s + u₁ ≤
          ProbabilityTheory.empiricalSupDiscrepancy μ 𝒢_s D
        dsimp [t₁, u₁] at hlt ⊢
        linarith
      have hexp : Real.exp (-(N : ℝ) * u₁ ^ 2 / (2 * (2 * G) ^ 2)) = δ / 2 := by
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
        have hG_ne : G ≠ 0 := hG_pos.ne'
        have harg : -(N : ℝ) * u₁ ^ 2 / (2 * (2 * G) ^ 2) = -Real.log (1 / (δ / 2)) := by
          dsimp [u₁]
          rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hlog1_nn) (by positivity))]
          field_simp
        rw [harg, Real.exp_neg, Real.exp_log (one_div_pos.mpr (half_pos hδ))]; field_simp
      exact (measureReal_mono hsub).trans (hbad.trans_eq hexp)
    have hcompl2 : Pn.real E₂ᶜ ≤ δ / 2 := by
      have ht₂_nn : 0 ≤ t₂ := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      have hbad :=
        ProbabilityTheory.measureReal_abs_empiricalExpectation_sub_integral_ge_le_hoeffding
          (P := μ) hN_pos (hmeas f₀ hf₀) (by linarith : -G < G)
          (ae_of_all μ fun z ↦ abs_le.mp (hℓ_bdd (f₀ z.1) z.2)) ht₂_nn
      have hsub : E₂ᶜ ⊆ {D : Fin N → 𝒳 × 𝒴 |
          t₂ ≤ |ProbabilityTheory.empiricalExpectation D (fun z ↦ ℓ (f₀ z.1) z.2) -
            ∫ z, ℓ (f₀ z.1) z.2 ∂μ|} := fun D hD ↦ by
        rw [mem_compl_iff] at hD
        change ¬ (|ProbabilityTheory.empiricalExpectation D (fun z ↦ ℓ (f₀ z.1) z.2) -
          ∫ z, ℓ (f₀ z.1) z.2 ∂μ| ≤ t₂) at hD
        exact (lt_of_not_ge hD).le
      have hexp : 2 * Real.exp (-2 * (N : ℝ) * t₂ ^ 2 / (G - -G) ^ 2) = δ / 2 := by
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
        have hG_ne : G - -G ≠ 0 := by linarith
        have harg : -2 * (N : ℝ) * t₂ ^ 2 / (G - -G) ^ 2 = -Real.log (2 / (δ / 2)) := by
          dsimp [t₂]
          rw [mul_pow, Real.sq_sqrt (div_nonneg hlog2_nn (by positivity))]
          field_simp
        rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_two (half_pos hδ))]
        field_simp
      exact (measureReal_mono hsub).trans (hbad.trans_eq hexp)
    have htot := (probReal_univ (μ := Pn)).symm.le.trans
      ((measureReal_mono (μ := Pn) huniv).trans
        ((measureReal_union_le (μ := Pn) E_good (E₁ᶜ ∪ E₂ᶜ)).trans
          (add_le_add le_rfl (measureReal_union_le (μ := Pn) E₁ᶜ E₂ᶜ))))
    change 1 - δ ≤ Pn.real E_good
    linarith

/-- **Counterexample to the misplaced parenthesis in Lemma C.4 and Theorem 7 (`LLMlimit.tex`,
lines 1421 and 3579)**: on `Unit × ℝ` with
$\mu = \frac{1}{2}\delta_{((), 0)} + \frac{1}{2}\delta_{((), 1)}$, $1$-bounded $1$-Lipschitz loss
$\ell(\hat{y}, y) = \max(-1, \min(1, y))$, and singleton class $\mathcal{F} = \{\lambda \_.\, 1\}$,
we have $\log \mathcal{N}_\infty(\mathcal{F}; \varepsilon; x) = 0 \le C_{\mathcal{F}}/\varepsilon^2$
for every $C_{\mathcal{F}} > 0$ and $|R(f_0) - \hat{R}(f_0)| = 1/2$ on every binary sample at
$N = 1$, whereas $4 c L_0 \sqrt{C_{\mathcal{F}}/N}(1 + \log(A\sqrt{N/C_{\mathcal{F}}}) +
2 G \sqrt{\log(1/\delta)/(2N)}) \to 0$ as $C_{\mathcal{F}} \to 0^+$. -/
theorem counterexample_lemma_c4_parenthesis {c : ℝ} (hc : 0 < c) :
    let μ : Measure (Unit × ℝ) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((), 0) + (1 / 2 : ℝ≥0∞) • Measure.dirac ((), 1)
    let ℓ : ℝ → ℝ → ℝ := fun _ y ↦ max (-1 : ℝ) (min 1 y)
    let f₀ : Unit → ℝ := fun _ ↦ 1
    let ℱ : Set (Unit → ℝ) := {f₀}
    IsProbabilityMeasure μ ∧
      (∀ y, LipschitzWith 1 (fun yhat ↦ ℓ yhat y)) ∧
      (∀ yhat y, |ℓ yhat y| ≤ 1) ∧
      (∀ x : Fin 1 → Unit, ∀ ε > 0, ∀ C_ℱ > 0,
        empiricalCoveringNumber ℱ ε x ≤ ENNReal.ofReal (Real.exp (C_ℱ / ε ^ 2))) ∧
      (∀ D : Fin 1 → Unit × ℝ, D 0 ∈ ({((), 0), ((), 1)} : Set (Unit × ℝ)) →
        |populationRisk μ ℓ f₀ - empiricalRisk ℓ f₀ D| = 1 / 2) ∧
      ∃ C_ℱ > 0,
        4 * c * 1 * √(C_ℱ / 1) *
          (1 + Real.log (1 * √(1 / C_ℱ)) + 2 * 1 * √(Real.log (1 / (1 / 2)) / 2)) < 1 / 2 := by
  intro μ ℓ f₀ ℱ
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp [μ]; rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply, Measure.dirac_apply]
    simp only [one_div, mem_univ, indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two
  have hlip : ∀ y, LipschitzWith 1 (fun yhat ↦ ℓ yhat y) := fun y ↦
    LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp [ℓ]
  have hbdd : ∀ yhat y, |ℓ yhat y| ≤ 1 := fun _ y ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hcov : ∀ x : Fin 1 → Unit, ∀ ε > 0, ∀ C_ℱ > 0,
      empiricalCoveringNumber ℱ ε x ≤ ENNReal.ofReal (Real.exp (C_ℱ / ε ^ 2)) := by
    intro x ε hε C_ℱ hCF
    rw [empiricalCoveringNumber_singleton f₀ hε.le x]
    calc ((1 : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (Real.exp (C_ℱ / ε ^ 2)) :=
          ENNReal.ofReal_le_ofReal (Real.one_le_exp (div_nonneg hCF.le (sq_nonneg ε)))
  have hpop : populationRisk μ ℓ f₀ = 1 / 2 := by
    rw [populationRisk_def]; dsimp only [μ]
    rw [integral_add_measure
        (Integrable.smul_measure (integrable_dirac (by simp)) (by simp))
        (Integrable.smul_measure (integrable_dirac (by simp)) (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
    dsimp [ℓ]; norm_num
  have hdev : ∀ D : Fin 1 → Unit × ℝ, D 0 ∈ ({((), 0), ((), 1)} : Set (Unit × ℝ)) →
      |populationRisk μ ℓ f₀ - empiricalRisk ℓ f₀ D| = 1 / 2 := by
    intro D hD
    rw [hpop, empiricalRisk_def]
    simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
    rcases hD with h0 | h1
    · rw [h0]; dsimp [ℓ]; norm_num
    · rw [h1]; dsimp [ℓ]; norm_num
  have htend : Tendsto (fun t : ℝ ↦
      4 * 1 * √(t / 1) *
        (1 + Real.log (1 * √(1 / t)) + 2 * 1 * √(Real.log (1 / (1 / 2)) / 2)))
      (𝓝[>] 0) (𝓝 0) := by
    let B : ℝ := 1 + 2 * 1 * √(Real.log (1 / (1 / 2)) / 2)
    have h1 : Tendsto (fun t : ℝ ↦ 4 * B * √t) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul
        (4 * B)
    have h2 : Tendsto (fun t : ℝ ↦ (-4 : ℝ) * (√t * Real.log (√t))) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ √t * Real.log (√t)) (𝓝[>] 0) (𝓝 0) := by
        have hsqrt : Tendsto (fun t : ℝ ↦ √t) (𝓝[>] 0) (𝓝 0) := by
          simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
        have hmul : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝 0) (𝓝 0) := by
          simpa using Real.continuous_mul_log.tendsto 0
        exact hmul.comp hsqrt
      simpa using h0.const_mul (-4 : ℝ)
    have hlim := h1.add h2
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hlog_eq : Real.log (1 * √(1 / t)) = -Real.log (√t) := by
      rw [one_mul, one_div, Real.sqrt_inv, Real.log_inv]
    dsimp [B]; rw [hlog_eq, div_one]; ring
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      4 * 1 * √(t / 1) *
        (1 + Real.log (1 * √(1 / t)) + 2 * 1 * √(Real.log (1 / (1 / 2)) / 2)) < (1 / 2) / c :=
    (tendsto_order.mp htend).2 ((1 / 2) / c) (div_pos (by norm_num) hc)
  obtain ⟨C_ℱ, hCF_pos, hlt⟩ :=
    (nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))).nonempty_of_mem
      (Filter.inter_mem self_mem_nhdsWithin hev)
  have hlt_c :
      4 * c * 1 * √(C_ℱ / 1) *
        (1 + Real.log (1 * √(1 / C_ℱ)) + 2 * 1 * √(Real.log (1 / (1 / 2)) / 2)) < 1 / 2 := by
    calc 4 * c * 1 * √(C_ℱ / 1) *
          (1 + Real.log (1 * √(1 / C_ℱ)) + 2 * 1 * √(Real.log (1 / (1 / 2)) / 2))
        = c * (4 * 1 * √(C_ℱ / 1) *
            (1 + Real.log (1 * √(1 / C_ℱ)) + 2 * 1 * √(Real.log (1 / (1 / 2)) / 2))) := by ring
      _ < c * ((1 / 2) / c) := mul_lt_mul_of_pos_left hlt hc
      _ = 1 / 2 := mul_div_cancel₀ _ hc.ne'
  exact ⟨hprob, hlip, hbdd, hcov, hdev, C_ℱ, hCF_pos, hlt_c⟩

end GeneralizationLemmaC4

/-! ### 3. Theorem 7 (`\label{th9}`), Remark C.1 (`\label{notZeroRemark}`), and Witness -/

section DataSizeScalingLaw

/-- **Two-sided ERM excess-risk bound (`LLMlimit.tex`, Remark C.1 lines 3616–3628)**:
if $\hat{f} \in \mathcal{F}$ is an $\varepsilon_{\mathrm{opt}}$-approximate empirical risk
minimizer ($\hat{R}(\hat{f}) \le \hat{R}(f) + \varepsilon_{\mathrm{opt}}$ for all
$f \in \mathcal{F}$), then
$$\mathrm{excessRisk}(\hat{f}) \le 2 \sup_{f \in \mathcal{F}} |R(f) - \hat{R}(f)| +
\varepsilon_{\mathrm{opt}}.$$ -/
theorem excessRisk_le_two_mul_empiricalSupDiscrepancy_add {𝒳 𝒴 Ŷ : Type*}
    [MeasurableSpace (𝒳 × 𝒴)] (μ : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ]
    (ℓ : Ŷ → 𝒴 → ℝ) {ℱ : Set (𝒳 → Ŷ)} (hne : ℱ.Nonempty)
    {G : ℝ} (hG : 0 ≤ G) (hℓ_bdd : ∀ yhat y, |ℓ yhat y| ≤ G)
    (hmeas : ∀ f ∈ ℱ, Measurable (fun z : 𝒳 × 𝒴 ↦ ℓ (f z.1) z.2))
    {N : ℕ} (D : Fin N → 𝒳 × 𝒴) {f_hat : 𝒳 → Ŷ} (hf_hat : f_hat ∈ ℱ)
    {ε_opt : ℝ} (herm : ∀ f ∈ ℱ, empiricalRisk ℓ f_hat D ≤ empiricalRisk ℓ f D + ε_opt) :
    excessRisk μ ℓ ℱ f_hat ≤
      2 * ProbabilityTheory.empiricalSupDiscrepancy μ
        ((fun f (z : 𝒳 × 𝒴) ↦ ℓ (f z.1) z.2) '' ℱ) D + ε_opt := by
  let 𝒢 : Set (𝒳 × 𝒴 → ℝ) := (fun f z ↦ ℓ (f z.1) z.2) '' ℱ
  have hbdd_G := bddAbove_abs_empiricalExpectation_sub_integral μ (𝒢 := 𝒢) hG
    (by rintro _ ⟨g, _, rfl⟩ z; exact hℓ_bdd _ _)
    (by rintro _ ⟨g, hg, rfl⟩; exact hmeas g hg) D
  have hdev : ∀ f ∈ ℱ, |empiricalRisk ℓ f D - populationRisk μ ℓ f| ≤
      ProbabilityTheory.empiricalSupDiscrepancy μ 𝒢 D := fun f hf ↦
    abs_empiricalRisk_sub_populationRisk_le_empiricalSupDiscrepancy μ ℓ hf D hbdd_G
  rw [excessRisk_def]
  have hinf_le : populationRisk μ ℓ f_hat -
      (2 * ProbabilityTheory.empiricalSupDiscrepancy μ 𝒢 D + ε_opt) ≤
      sInf (populationRisk μ ℓ '' ℱ) := by
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    set S : ℝ := ProbabilityTheory.empiricalSupDiscrepancy μ 𝒢 D
    have h1 : -S ≤ empiricalRisk ℓ f_hat D - populationRisk μ ℓ f_hat :=
      (abs_le.mp (hdev f_hat hf_hat)).1
    have h2 : empiricalRisk ℓ f D - populationRisk μ ℓ f ≤ S :=
      (abs_le.mp (hdev f hf)).2
    have h3 := herm f hf
    change populationRisk μ ℓ f_hat - (2 * S + ε_opt) ≤ populationRisk μ ℓ f
    linarith
  exact sub_le_comm.mp hinf_le

private lemma bddBelow_populationRisk {𝒳 𝒴 Ŷ : Type*} [MeasurableSpace (𝒳 × 𝒴)]
    (μ : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ] (ℓ : Ŷ → 𝒴 → ℝ)
    (ℱ : Set (𝒳 → Ŷ)) {G : ℝ} (hℓ_bdd : ∀ yhat y, |ℓ yhat y| ≤ G)
    (hmeas : ∀ f ∈ ℱ, Measurable (fun z : 𝒳 × 𝒴 ↦ ℓ (f z.1) z.2)) :
    BddBelow (populationRisk μ ℓ '' ℱ) := by
  refine ⟨-G, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  rw [populationRisk_def]
  have hint_f : Integrable (fun z : 𝒳 × 𝒴 ↦ ℓ (f z.1) z.2) μ :=
    Integrable.of_bound (hmeas f hf).aestronglyMeasurable G
      (ae_of_all μ fun z ↦ (Real.norm_eq_abs _).trans_le (hℓ_bdd _ _))
  simpa using integral_mono (integrable_const (-G)) hint_f fun z ↦ (abs_le.mp (hℓ_bdd _ _)).1

/-- **Theorem 7 (`\label{th9}`, Realizable Zero-Empirical-Risk Regime, `LLMlimit.tex`,
lines 1413–1427 and 3592–3614)**: under realizability ($\inf_{f \in \mathcal{F}} R(f) = 0$) and
zero empirical risk ($\hat{R}(\hat{f}_{\mathcal{D}}) = 0$) with an $L_g$-Lipschitz performance
link $g$ on $[0, \infty)$ ($g(0) = 0$), with probability at least $1 - \delta$ over
$\mathcal{D} \sim \mu^N$ ($N \ge 1$),
$$g\bigl(\mathrm{excessRisk}(\hat{f}_{\mathcal{D}})\bigr) \le
L_g \Bigl(48 L_0 \sqrt{\frac{C_{\mathcal{F}}}{N}}
\Bigl(1 + \max\bigl(0, \log\bigl(2A\sqrt{N / C_{\mathcal{F}}}\bigr)\bigr)\Bigr)
+ 5 G \sqrt{\frac{\log(4/\delta)}{N}}\Bigr).$$ -/
theorem data_size_scaling_law_realizable {𝒳 𝒴 Ŷ : Type*} [MeasurableSpace (𝒳 × 𝒴)]
    [NormedAddCommGroup Ŷ] (μ : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ]
    {Ω_X : Set 𝒳} (hΩ_X : ∀ᵐ z ∂μ, z.1 ∈ Ω_X)
    {ℓ : Ŷ → 𝒴 → ℝ} {L₀ L_g : ℝ≥0} (hL₀ : 0 < (L₀ : ℝ))
    (hℓ_lip : ∀ y, LipschitzWith L₀ (fun yhat ↦ ℓ yhat y))
    {G : ℝ} (hG : 0 ≤ G) (hℓ_bdd : ∀ yhat y, |ℓ yhat y| ≤ G)
    {ℱ : Set (𝒳 → Ŷ)} (hne : ℱ.Nonempty)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense
      ((fun f (z : 𝒳 × 𝒴) ↦ ℓ (f z.1) z.2) '' ℱ))
    (hmeas : ∀ f ∈ ℱ, Measurable (fun z : 𝒳 × 𝒴 ↦ ℓ (f z.1) z.2))
    {A C_ℱ : ℝ} (hA : 0 < A) (hCF : 0 < C_ℱ) (hf_bdd : ∀ f ∈ ℱ, ∀ x ∈ Ω_X, ‖f x‖ ≤ A)
    {N : ℕ} (hN : 1 ≤ N)
    (hcov : ∀ (x : Fin N → 𝒳), (∀ i, x i ∈ Ω_X) → ∀ {ε : ℝ}, 0 < ε →
      empiricalCoveringNumber ℱ ε x ≤ ENNReal.ofReal (Real.exp (C_ℱ / ε ^ 2)))
    (hreal : sInf (populationRisk μ ℓ '' ℱ) = 0)
    (f_hat : (Fin N → 𝒳 × 𝒴) → 𝒳 → Ŷ)
    (hf_hat_mem : ∀ D, f_hat D ∈ ℱ)
    (hf_hat_zero : ∀ D, empiricalRisk ℓ (f_hat D) D = 0)
    {g : ℝ → ℝ} (hg : LipschitzOnWith L_g g (Ici 0)) (hg0 : g 0 = 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
      {D : Fin N → 𝒳 × 𝒴 |
        |g (excessRisk μ ℓ ℱ (f_hat D))| ≤
          (L_g : ℝ) * (48 * (L₀ : ℝ) * √(C_ℱ / (N : ℝ)) *
            (1 + max 0 (Real.log (2 * A * √((N : ℝ) / C_ℱ)))) +
          5 * G * √(Real.log (4 / δ) / (N : ℝ)))} := by
  have hpac := pac_generalization_inv_sq_entropy μ hΩ_X hL₀ hℓ_lip hG hℓ_bdd hne hsep hmeas
    hA hCF hf_bdd hN hcov hδ hδ1
  have hbdd_pop := bddBelow_populationRisk μ ℓ ℱ hℓ_bdd hmeas
  refine hpac.trans (measureReal_mono fun D hD ↦ ?_)
  have hD' : ∀ f ∈ ℱ, |populationRisk μ ℓ f - empiricalRisk ℓ f D| ≤
      48 * (L₀ : ℝ) * √(C_ℱ / (N : ℝ)) *
        (1 + max 0 (Real.log (2 * A * √((N : ℝ) / C_ℱ)))) +
      5 * G * √(Real.log (4 / δ) / (N : ℝ)) := hD
  have hex_eq : excessRisk μ ℓ ℱ (f_hat D) = populationRisk μ ℓ (f_hat D) := by
    rw [excessRisk_def, hreal, sub_zero]
  have hex_nn : 0 ≤ excessRisk μ ℓ ℱ (f_hat D) := excessRisk_nonneg (hf_hat_mem D) hbdd_pop
  have hglip := hg.dist_le_mul _ (mem_Ici.mpr hex_nn) 0 (mem_Ici.mpr le_rfl)
  simp only [Real.dist_eq, hg0, sub_zero, abs_of_nonneg hex_nn] at hglip
  have hpop_le : excessRisk μ ℓ ℱ (f_hat D) ≤
      48 * (L₀ : ℝ) * √(C_ℱ / (N : ℝ)) *
        (1 + max 0 (Real.log (2 * A * √((N : ℝ) / C_ℱ)))) +
      5 * G * √(Real.log (4 / δ) / (N : ℝ)) := by
    have h1 := hD' (f_hat D) (hf_hat_mem D)
    rw [← hex_eq, hf_hat_zero D, sub_zero] at h1
    exact (le_abs_self _).trans h1
  exact hglip.trans (mul_le_mul_of_nonneg_left hpop_le L_g.coe_nonneg)

/-- **Theorem 7 with $N$-dependent Logarithmic Entropy (`LLMlimit.tex`, lines 3609–3612)**:
when $C_{\mathcal{F}} = C_{\mathrm{cov}} \log(C_{\mathrm{dim}} N)$ ($C_{\mathrm{cov}} > 0$,
$1 \le C_{\mathrm{dim}}$, $2 \le N$), the realizable sample-size scaling rate is explicitly
$O(N^{-1/2} (\log(C_{\mathrm{dim}} N))^{3/2} + N^{-1/2} \sqrt{\log(4/\delta)})$. -/
theorem data_size_scaling_law_realizable_log_entropy {𝒳 𝒴 Ŷ : Type*} [MeasurableSpace (𝒳 × 𝒴)]
    [NormedAddCommGroup Ŷ] (μ : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ]
    {Ω_X : Set 𝒳} (hΩ_X : ∀ᵐ z ∂μ, z.1 ∈ Ω_X)
    {ℓ : Ŷ → 𝒴 → ℝ} {L₀ L_g : ℝ≥0} (hL₀ : 0 < (L₀ : ℝ))
    (hℓ_lip : ∀ y, LipschitzWith L₀ (fun yhat ↦ ℓ yhat y))
    {G : ℝ} (hG : 0 ≤ G) (hℓ_bdd : ∀ yhat y, |ℓ yhat y| ≤ G)
    {ℱ : Set (𝒳 → Ŷ)} (hne : ℱ.Nonempty)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense
      ((fun f (z : 𝒳 × 𝒴) ↦ ℓ (f z.1) z.2) '' ℱ))
    (hmeas : ∀ f ∈ ℱ, Measurable (fun z : 𝒳 × 𝒴 ↦ ℓ (f z.1) z.2))
    {A C_cov C_dim : ℝ} (hA : 0 < A) (hCcov : 0 < C_cov) (hCdim : 1 ≤ C_dim)
    (hf_bdd : ∀ f ∈ ℱ, ∀ x ∈ Ω_X, ‖f x‖ ≤ A)
    {N : ℕ} (hN : 2 ≤ N)
    (hcov : ∀ (x : Fin N → 𝒳), (∀ i, x i ∈ Ω_X) → ∀ {ε : ℝ}, 0 < ε →
      empiricalCoveringNumber ℱ ε x ≤
        ENNReal.ofReal (Real.exp (C_cov * Real.log (C_dim * (N : ℝ)) / ε ^ 2)))
    (hreal : sInf (populationRisk μ ℓ '' ℱ) = 0)
    (f_hat : (Fin N → 𝒳 × 𝒴) → 𝒳 → Ŷ)
    (hf_hat_mem : ∀ D, f_hat D ∈ ℱ)
    (hf_hat_zero : ∀ D, empiricalRisk ℓ (f_hat D) D = 0)
    {g : ℝ → ℝ} (hg : LipschitzOnWith L_g g (Ici 0)) (hg0 : g 0 = 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let L_N : ℝ := Real.log (C_dim * (N : ℝ))
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
      {D : Fin N → 𝒳 × 𝒴 |
        |g (excessRisk μ ℓ ℱ (f_hat D))| ≤
          (L_g : ℝ) * (48 * (L₀ : ℝ) * √(C_cov * L_N / (N : ℝ)) *
            (1 + max 0 (Real.log (2 * A * √((N : ℝ) / (C_cov * L_N))))) +
          5 * G * √(Real.log (4 / δ) / (N : ℝ)))} := by
  intro L_N
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hLN_pos : 0 < L_N := Real.log_pos (by nlinarith)
  exact data_size_scaling_law_realizable μ hΩ_X hL₀ hℓ_lip hG hℓ_bdd hne hsep hmeas
    hA (mul_pos hCcov hLN_pos) hf_bdd (by omega) hcov hreal f_hat hf_hat_mem hf_hat_zero
    hg hg0 hδ hδ1

/-- **Remark C.1 (`\label{notZeroRemark}`, Agnostic ERM Regime, `LLMlimit.tex`, lines 3616–3628)**:
without assuming $\inf_{f \in \mathcal{F}} R(f) = 0$ or $\hat{R}(\hat{f}_{\mathcal{D}}) = 0$, for
any $\varepsilon_{\mathrm{opt}}$-approximate empirical risk minimizer $\hat{f}_{\mathcal{D}} \in
\mathcal{F}$ and $L_g$-Lipschitz link $g$ on $[0, \infty)$, with probability at least $1 - \delta$
over $\mathcal{D} \sim \mu^N$ ($N \ge 1$),
$$|g(\mathrm{excessRisk}(\hat{f}_{\mathcal{D}})) - g(0)| \le
L_g \Bigl(\varepsilon_{\mathrm{opt}} + 96 L_0 \sqrt{\frac{C_{\mathcal{F}}}{N}}
\Bigl(1 + \max\bigl(0, \log\bigl(2A\sqrt{N / C_{\mathcal{F}}}\bigr)\bigr)\Bigr)
+ 10 G \sqrt{\frac{\log(4/\delta)}{N}}\Bigr).$$ -/
theorem data_size_scaling_law_agnostic {𝒳 𝒴 Ŷ : Type*} [MeasurableSpace (𝒳 × 𝒴)]
    [NormedAddCommGroup Ŷ] (μ : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ]
    {Ω_X : Set 𝒳} (hΩ_X : ∀ᵐ z ∂μ, z.1 ∈ Ω_X)
    {ℓ : Ŷ → 𝒴 → ℝ} {L₀ L_g : ℝ≥0} (hL₀ : 0 < (L₀ : ℝ))
    (hℓ_lip : ∀ y, LipschitzWith L₀ (fun yhat ↦ ℓ yhat y))
    {G : ℝ} (hG : 0 ≤ G) (hℓ_bdd : ∀ yhat y, |ℓ yhat y| ≤ G)
    {ℱ : Set (𝒳 → Ŷ)} (hne : ℱ.Nonempty)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense
      ((fun f (z : 𝒳 × 𝒴) ↦ ℓ (f z.1) z.2) '' ℱ))
    (hmeas : ∀ f ∈ ℱ, Measurable (fun z : 𝒳 × 𝒴 ↦ ℓ (f z.1) z.2))
    {A C_ℱ : ℝ} (hA : 0 < A) (hCF : 0 < C_ℱ) (hf_bdd : ∀ f ∈ ℱ, ∀ x ∈ Ω_X, ‖f x‖ ≤ A)
    {N : ℕ} (hN : 1 ≤ N)
    (hcov : ∀ (x : Fin N → 𝒳), (∀ i, x i ∈ Ω_X) → ∀ {ε : ℝ}, 0 < ε →
      empiricalCoveringNumber ℱ ε x ≤ ENNReal.ofReal (Real.exp (C_ℱ / ε ^ 2)))
    (f_hat : (Fin N → 𝒳 × 𝒴) → 𝒳 → Ŷ)
    (hf_hat_mem : ∀ D, f_hat D ∈ ℱ)
    {ε_opt : ℝ}
    (herm : ∀ D, ∀ f ∈ ℱ, empiricalRisk ℓ (f_hat D) D ≤ empiricalRisk ℓ f D + ε_opt)
    {g : ℝ → ℝ} (hg : LipschitzOnWith L_g g (Ici 0))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
      {D : Fin N → 𝒳 × 𝒴 |
        |g (excessRisk μ ℓ ℱ (f_hat D)) - g 0| ≤
          (L_g : ℝ) * (ε_opt + 96 * (L₀ : ℝ) * √(C_ℱ / (N : ℝ)) *
            (1 + max 0 (Real.log (2 * A * √((N : ℝ) / C_ℱ)))) +
          10 * G * √(Real.log (4 / δ) / (N : ℝ)))} := by
  have hpac := pac_generalization_inv_sq_entropy μ hΩ_X hL₀ hℓ_lip hG hℓ_bdd hne hsep hmeas
    hA hCF hf_bdd hN hcov hδ hδ1
  have hbdd_pop := bddBelow_populationRisk μ ℓ ℱ hℓ_bdd hmeas
  refine hpac.trans (measureReal_mono fun D hD ↦ ?_)
  have hD' : ∀ f ∈ ℱ, |populationRisk μ ℓ f - empiricalRisk ℓ f D| ≤
      48 * (L₀ : ℝ) * √(C_ℱ / (N : ℝ)) *
        (1 + max 0 (Real.log (2 * A * √((N : ℝ) / C_ℱ)))) +
      5 * G * √(Real.log (4 / δ) / (N : ℝ)) := hD
  have hdisc : ProbabilityTheory.empiricalSupDiscrepancy μ
      ((fun f z ↦ ℓ (f z.1) z.2) '' ℱ) D ≤
      48 * (L₀ : ℝ) * √(C_ℱ / (N : ℝ)) *
        (1 + max 0 (Real.log (2 * A * √((N : ℝ) / C_ℱ)))) +
      5 * G * √(Real.log (4 / δ) / (N : ℝ)) := by
    rw [ProbabilityTheory.empiricalSupDiscrepancy_def]
    refine csSup_le (Set.Nonempty.image _ (hne.image _)) ?_
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    dsimp; rw [← empiricalRisk_eq_empiricalExpectation, ← populationRisk_def, abs_sub_comm]
    exact hD' f hf
  have hex_nn : 0 ≤ excessRisk μ ℓ ℱ (f_hat D) := excessRisk_nonneg (hf_hat_mem D) hbdd_pop
  have hex_le : excessRisk μ ℓ ℱ (f_hat D) ≤
      ε_opt + 96 * (L₀ : ℝ) * √(C_ℱ / (N : ℝ)) *
        (1 + max 0 (Real.log (2 * A * √((N : ℝ) / C_ℱ)))) +
      10 * G * √(Real.log (4 / δ) / (N : ℝ)) :=
    (excessRisk_le_two_mul_empiricalSupDiscrepancy_add μ ℓ hne hG hℓ_bdd hmeas
      D (hf_hat_mem D) (herm D)).trans (by linarith)
  have hglip := hg.dist_le_mul _ (mem_Ici.mpr hex_nn) 0 (mem_Ici.mpr le_rfl)
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg hex_nn] at hglip
  exact hglip.trans ((mul_le_mul_of_nonneg_left hex_le L_g.coe_nonneg).trans_eq (by ring))

/-- **Sharpness Witness for Remark C.1 (`\label{notZeroRemark}`)**: on `Unit × Bool` with biased
Bernoulli labels ($\mathbb{P}(Y = \mathrm{true}) = 3/4$), hypothesis class
$\mathcal{F} = \{\lambda \_.\, 0, \lambda \_.\, 1\}$, and loss $\ell(\hat{y}, y) =
|\hat{y} - \mathbf{1}_y|$, the non-minimizing candidate $f_0 \equiv 0 \in \mathcal{F}$ has
$\mathrm{excessRisk}(f_0) = 1/2$ for every sample size $N$. -/
theorem counterexample_thm7_nonrealizable_interpolator :
    let μ : Measure (Unit × Bool) :=
      (1 / 4 : ℝ≥0∞) • Measure.dirac ((), false) + (3 / 4 : ℝ≥0∞) • Measure.dirac ((), true)
    let ℓ : ℝ → Bool → ℝ := fun yhat y ↦ |yhat - if y then 1 else 0|
    let f₀ : Unit → ℝ := fun _ ↦ 0
    let f₁ : Unit → ℝ := fun _ ↦ 1
    let ℱ : Set (Unit → ℝ) := {f₀, f₁}
    IsProbabilityMeasure μ ∧ f₀ ∈ ℱ ∧ f₁ ∈ ℱ ∧
      populationRisk μ ℓ f₁ = 1 / 4 ∧ populationRisk μ ℓ f₀ = 3 / 4 ∧
      excessRisk μ ℓ ℱ f₀ = 1 / 2 := by
  intro μ ℓ f₀ f₁ ℱ
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp [μ]
    rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.add_div, show (1 : ℝ≥0∞) + 3 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  have hrisk : ∀ c : ℝ, populationRisk μ ℓ (fun _ ↦ c) =
      (1 / 4) * |c| + (3 / 4) * |c - 1| := fun c ↦ by
    rw [populationRisk_def]; dsimp only [μ, ℓ]
    rw [integral_add_measure
        (Integrable.smul_measure (integrable_dirac (by simp)) (by simp))
        (Integrable.smul_measure (integrable_dirac (by simp))
          (ENNReal.div_ne_top (by norm_num) (by norm_num))),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, show (3 : ℝ≥0∞).toReal = 3 by simp,
      show (4 : ℝ≥0∞).toReal = 4 by simp, smul_eq_mul]
    simp
  have hr1 : populationRisk μ ℓ f₁ = 1 / 4 := by
    have h := hrisk 1; dsimp [f₁] at h ⊢
    linarith [abs_of_pos (zero_lt_one : (0 : ℝ) < 1), sub_self (1 : ℝ)]
  have hr0 : populationRisk μ ℓ f₀ = 3 / 4 := by
    have h := hrisk 0; dsimp [f₀] at h ⊢
    norm_num [abs_zero, show |(0 : ℝ) - 1| = 1 by norm_num] at h; exact h
  have hinf : sInf (populationRisk μ ℓ '' ℱ) = 1 / 4 := by
    have himg : populationRisk μ ℓ '' ℱ = {3 / 4, 1 / 4} := by
      ext r; simp only [ℱ, mem_image, mem_insert_iff, mem_singleton_iff]
      exact ⟨by rintro ⟨_, rfl | rfl, rfl⟩; exacts [Or.inl hr0, Or.inr hr1],
        by rintro (rfl | rfl); exacts [⟨f₀, Or.inl rfl, hr0⟩, ⟨f₁, Or.inr rfl, hr1⟩]⟩
    rw [himg]
    exact le_antisymm (csInf_le ⟨0, by rintro _ (rfl | rfl) <;> norm_num⟩ (Or.inr rfl))
      (le_csInf ⟨3 / 4, Or.inl rfl⟩ (by rintro _ (rfl | rfl) <;> norm_num))
  refine ⟨hprob, Or.inl rfl, Or.inr rfl, hr1, hr0, ?_⟩
  rw [excessRisk_def, hr0, hinf]; norm_num

end DataSizeScalingLaw

end Papers.arxiv_2604_24037
