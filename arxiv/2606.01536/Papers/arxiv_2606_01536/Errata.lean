module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Boris S. Mordukhovich, Michel
   A. Thera, "Inexact Proximal Point and Tseng Algorithms with Nonsummable Errors to Solve
   Monotone Inclusions", arXiv:2606.01536v2, https://arxiv.org/abs/2606.01536v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01536.IPPA
public import Papers.arxiv_2606_01536.ITA

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Counterexamples for Formalization Notes (`arXiv:2606.01536v2`)

This module formalizes compiling Lean 4 counterexamples on the real line `ℝ` (satisfying every
standing and local assumption of `LMT2026.tex`,
`arXiv:2606.01536v2`) demonstrating the necessity of the statement repairs documented in
`README.md#formalization-notes`:

1. **`Papers.arxiv_2606_01536.erratum_thm_prox_fixed_eps_counterexample`**:
   The fixed-$\varepsilon$ inequality in Theorem 3 requires the
   radius constraint $\varepsilon a \le \sigma$ (or global $R$-continuity at $0$). A strictly
   increasing piecewise-linear operator $A$ on $\mathbb{R}$ with $S = \{1\}$, $a = 1$, $R$-Lipschitz
   inverse at $0$ on $[-0.005, 0.005]$ ($\rho(r) = r$), $\gamma = 1$, $\varepsilon = 0.03$,
   $\delta = \varepsilon^2 = 0.0009$, and exact steps ($y_k = 0$) violates the claimed bound.
2. **`Papers.arxiv_2606_01536.erratum_lemma_ab_not_lipschitz`**:
   Lemma 4 claims that $x \mapsto \|T x - x^*\|$ is globally
   $\kappa$-Lipschitz ($\kappa = \sqrt{1 - \gamma\varepsilon}$), whereas the proof establishes
   the star-contraction $\|T x - x^*\| \le \kappa \|x - x^*\|$. Taking $A = 0$,
   $B(x) = \frac{1}{2}\max(x - 10, 0)$, $\gamma = 1$, $\varepsilon = \frac{1}{4}$, $L = \frac{1}{2}$
   on $\mathbb{R}$ satisfies $\gamma^2 L^2 \le 1 - 2\gamma\varepsilon$ and has $x^* = 0$, yet
   $|\|T(12)\| - \|T(10)\|| = \frac{9}{5} > \sqrt{3} = \kappa |12 - 10|$.
3. **`Papers.arxiv_2606_01536.erratum_thm_ita_no_limsup_counterexample`**:
   Theorem 5 omits $\limsup_{k \to \infty}$ on $d(x_k, S)$,
   causing failure at $k = 0$ even for $A = 0$, $B = \mathrm{id}$, $x_0 = 10$.
4. **`Papers.arxiv_2606_01536.erratum_thm_ita_fixed_eps_counterexample`**:
   Even after restoring $\limsup_{k \to \infty}$, the fixed-$\varepsilon$ inequality in Theorem 5
   fails without $\varepsilon a \le \sigma$ (or global $R$-continuity), via the
   same piecewise-linear monotone operator on $\mathbb{R}$ split as $A = \mathrm{ofFun}\,0$ and
   $B = f$ with Lipschitz constant $L = 1$ and $\gamma = \frac{1}{2}$.

## Main declarations

- `Papers.arxiv_2606_01536.erratum_thm_prox_fixed_eps_counterexample`
- `Papers.arxiv_2606_01536.erratum_lemma_ab_not_lipschitz`
- `Papers.arxiv_2606_01536.erratum_thm_ita_no_limsup_counterexample`
- `Papers.arxiv_2606_01536.erratum_thm_ita_fixed_eps_counterexample`

## Source correspondence

Anchored to `LMT2026.tex` (`arXiv:2606.01536v2`):
- Theorem 3 (Section 3)
- Lemma 4 (Section 4)
- Theorem 5 (Section 4).

## Formalization notes

All four declarations witness the mathematical discrepancies repaired in `IPPA.lean` and
`ITA.lean`; see `README.md#formalization-notes`.
-/

@[expose] public section

open Filter PaperLib Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2606_01536

section PiecewiseLinearWitness

private noncomputable def pwMap (x : ℝ) : ℝ :=
  if x ≤ (99 : ℝ) / 100 then (1 : ℝ) / 99 * x - (2 : ℝ) / 100 else x - 1

private lemma pwMap_le {x : ℝ} (hx : x ≤ 99 / 100) :
    pwMap x = 1 / 99 * x - 2 / 100 := by
  dsimp only [pwMap]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

private lemma pwMap_gt {x : ℝ} (hx : 99 / 100 < x) :
    pwMap x = x - 1 := by
  dsimp only [pwMap]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hx))]

private lemma pwMap_ge_sub {x y : ℝ} (hxy : y ≤ x) :
    (1 / 99 : ℝ) * (x - y) ≤ pwMap x - pwMap y := by
  rcases le_or_gt x (99 / 100) with hx | hx
  · have hy : y ≤ 99 / 100 := hxy.trans hx
    rw [pwMap_le hx, pwMap_le hy]
    linarith
  · rcases le_or_gt y (99 / 100) with hy | hy
    · rw [pwMap_gt hx, pwMap_le hy]
      linarith
    · rw [pwMap_gt hx, pwMap_gt hy]
      linarith

private lemma pwMap_sub_le {x y : ℝ} (hxy : y ≤ x) :
    pwMap x - pwMap y ≤ x - y := by
  rcases le_or_gt x (99 / 100) with hx | hx
  · have hy : y ≤ 99 / 100 := hxy.trans hx
    rw [pwMap_le hx, pwMap_le hy]
    linarith
  · rcases le_or_gt y (99 / 100) with hy | hy
    · rw [pwMap_gt hx, pwMap_le hy]
      linarith
    · rw [pwMap_gt hx, pwMap_gt hy]
      linarith

private lemma pwMap_isMonotone : IsMonotoneOperator pwMap := by
  intro x y
  rcases le_total y x with h | h
  · have hdiff := pwMap_ge_sub h
    have hxy : 0 ≤ x - y := sub_nonneg.mpr h
    have hp : 0 ≤ pwMap x - pwMap y := (mul_nonneg (by norm_num) hxy).trans hdiff
    change 0 ≤ (x - y) * (pwMap x - pwMap y)
    exact mul_nonneg hxy hp
  · have hdiff := pwMap_ge_sub h
    have hyx : 0 ≤ y - x := sub_nonneg.mpr h
    have hp : 0 ≤ pwMap y - pwMap x := (mul_nonneg (by norm_num) hyx).trans hdiff
    change 0 ≤ (x - y) * (pwMap x - pwMap y)
    have heq : (x - y) * (pwMap x - pwMap y) = (y - x) * (pwMap y - pwMap x) := by ring
    rw [heq]
    exact mul_nonneg hyx hp

private lemma pwMap_lipschitz_one : LipschitzWith 1 pwMap := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total y x with h | h
  · have hge : 0 ≤ pwMap x - pwMap y := (mul_nonneg (by norm_num) (sub_nonneg.mpr h)).trans
      (pwMap_ge_sub h)
    rw [abs_of_nonneg hge, abs_of_nonneg (sub_nonneg.mpr h)]
    exact pwMap_sub_le h
  · have hge : 0 ≤ pwMap y - pwMap x := (mul_nonneg (by norm_num) (sub_nonneg.mpr h)).trans
      (pwMap_ge_sub h)
    rw [abs_sub_comm (pwMap x), abs_sub_comm x, abs_of_nonneg hge, abs_of_nonneg (sub_nonneg.mpr h)]
    exact pwMap_sub_le h

private lemma pwMap_zero_iff {x : ℝ} : pwMap x = 0 ↔ x = 1 := by
  rcases le_or_gt x (99 / 100) with hx | hx
  · rw [pwMap_le hx]
    constructor <;> intro h <;> linarith
  · rw [pwMap_gt hx]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma pwMap_opInv_rLipschitz :
    MonotoneOperator.IsRContinuousAtWith
      (MonotoneOperator.opInv (MonotoneOperator.ofFun pwMap)) 0 (1 / 200) (fun r ↦ r) := by
  have hdom : (0 : ℝ) ∈
      MonotoneOperator.effectiveDomain (MonotoneOperator.opInv (MonotoneOperator.ofFun pwMap)) :=
    ⟨1, by simpa [eq_comm] using pwMap_zero_iff.mpr rfl⟩
  refine ⟨hdom, by norm_num, fun _ _ _ _ hle ↦ hle, rfl, ?_, ?_⟩
  · have hid : Continuous (fun r : ℝ ↦ r) := continuous_id
    simpa using (hid.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · intro u hu x hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hu
    rw [MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_ofFun_iff] at hx
    have hx_gt : 99 / 100 < x := by
      by_contra hle
      push Not at hle
      rw [pwMap_le hle] at hx
      linarith [hu.1]
    have hux : pwMap x = x - 1 := pwMap_gt hx_gt
    have hu_eq : x - 1 = u := by linarith
    refine ⟨1, by simpa [eq_comm] using pwMap_zero_iff.mpr rfl, ?_⟩
    rw [sub_zero, hu_eq]

private lemma pwMap_proj_zero :
    Metric.nearestPointProj (MonotoneOperator.zeroSet (MonotoneOperator.ofFun pwMap)) 0 = 1 := by
  have hS_eq : MonotoneOperator.zeroSet (MonotoneOperator.ofFun pwMap) = {1} := by
    ext x
    simp [pwMap_zero_iff]
  rw [hS_eq]
  have hmax := MonotoneOperator.isMaximalMonotone_ofFun_of_continuous pwMap_isMonotone
    pwMap_lipschitz_one.continuous
  have hmem := hmax.nearestPointProj_zeroSet_mem ⟨1, by simp [pwMap_zero_iff]⟩ 0
  simp only [MonotoneOperator.zeroSet_ofFun, pwMap_zero_iff, Set.mem_ofPred_eq] at hmem
  exact hmem

end PiecewiseLinearWitness

section Counterexamples

/-- **Counterexample 1 (Theorem 3, fixed-$\varepsilon$ inequality)**:
On `ℝ`, `A = ofFun pwMap` is maximally monotone, `S = {1}` gives `a = ‖P_S 0‖ = 1`, `A⁻¹` is
$R$-Lipschitz at `0` with radius `σ = 1 / 200` and modulus `ρ(r) = r`, and exact regularized
iterations (`y_k = 0`) with `γ = 1`, `ε = 3 / 100`, `δ = ε ^ 2` converge to `xstar = tikhonovZero
A ε`, which has `infDist xstar S > δ * (1 + γ⁻¹ * ε⁻¹) + ρ (ε * a)`. Thus Theorem 3
requires `ε * a ≤ σ` (or global $R$-continuity) for fixed `ε > 0`. -/
theorem erratum_thm_prox_fixed_eps_counterexample :
    ∃ (A : ℝ → Set ℝ) (γ ε δ σ : ℝ) (ρ : ℝ → ℝ) (x y : ℕ → ℝ),
      MonotoneOperator.IsMaximalMonotone A ∧
      (MonotoneOperator.zeroSet A).Nonempty ∧
      0 < γ ∧ 0 < ε ∧ δ = ε ^ 2 ∧
      MonotoneOperator.IsRContinuousAtWith (MonotoneOperator.opInv A) 0 σ ρ ∧
      IsIPPASequence A γ ε δ x y ∧
      Filter.Tendsto (fun k ↦ Metric.infDist (x k) (MonotoneOperator.zeroSet A))
        Filter.atTop (𝓝 (Metric.infDist (tikhonovZero A ε) (MonotoneOperator.zeroSet A))) ∧
      δ * (1 + γ⁻¹ * ε⁻¹) + ρ (ε * ‖Metric.nearestPointProj (MonotoneOperator.zeroSet A) 0‖) <
        Filter.limsup (fun k ↦ Metric.infDist (x k) (MonotoneOperator.zeroSet A))
          Filter.atTop := by
  let A : ℝ → Set ℝ := MonotoneOperator.ofFun pwMap
  have hA : MonotoneOperator.IsMaximalMonotone A :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous pwMap_isMonotone
      pwMap_lipschitz_one.continuous
  have hS_eq : MonotoneOperator.zeroSet A = {1} := by
    ext z; simp [A, pwMap_zero_iff]
  have hS : (MonotoneOperator.zeroSet A).Nonempty := ⟨1, by simp [hS_eq]⟩
  let γ : ℝ := 1
  let ε : ℝ := 3 / 100
  let δ : ℝ := ε ^ 2
  let σ : ℝ := 1 / 200
  let ρ : ℝ → ℝ := fun r ↦ r
  let xstar : ℝ := tikhonovZero A ε
  let x : ℕ → ℝ := fun _ ↦ xstar
  let y : ℕ → ℝ := fun _ ↦ 0
  have hfix : MonotoneOperator.resolvent (tikhonovOp A ε) γ xstar = xstar :=
    (isFixedPt_resolvent_tikhonovOp_iff hA (by norm_num [γ]) (by norm_num [ε])).mpr rfl
  have hseq : IsIPPASequence A γ ε δ x y := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simp only [x, y, hfix, add_zero]
    · simp only [y, norm_zero]
      positivity
  have hxstar_mem : -(ε • xstar) ∈ A xstar := neg_smul_tikhonovZero_mem hA (by norm_num [ε])
  have hxstar_eq : pwMap xstar = -(ε * xstar) := by
    rw [MonotoneOperator.mem_ofFun_iff] at hxstar_mem
    simpa [smul_eq_mul] using hxstar_mem.symm
  have hxstar_le : xstar < 1 / 2 := by
    by_contra hge
    push Not at hge
    rcases le_or_gt xstar (99 / 100) with hx | hx
    · rw [pwMap_le hx] at hxstar_eq
      dsimp only [ε] at hxstar_eq
      linarith
    · rw [pwMap_gt hx] at hxstar_eq
      dsimp only [ε] at hxstar_eq
      linarith
  have hinf_xstar : 1 / 2 < Metric.infDist xstar (MonotoneOperator.zeroSet A) := by
    rw [hS_eq, Metric.infDist_singleton, Real.dist_eq, abs_sub_comm,
      abs_of_pos (by linarith : 0 < 1 - xstar)]
    linarith
  have hproj : ‖Metric.nearestPointProj (MonotoneOperator.zeroSet A) 0‖ = 1 := by
    rw [pwMap_proj_zero, norm_one]
  have hlim : Filter.Tendsto (fun k ↦ Metric.infDist (x k) (MonotoneOperator.zeroSet A))
      Filter.atTop (𝓝 (Metric.infDist xstar (MonotoneOperator.zeroSet A))) :=
    tendsto_const_nhds
  have hlimsup : Filter.limsup (fun k ↦ Metric.infDist (x k) (MonotoneOperator.zeroSet A))
      Filter.atTop = Metric.infDist xstar (MonotoneOperator.zeroSet A) :=
    hlim.limsup_eq
  have hrhs_lt : δ * (1 + γ⁻¹ * ε⁻¹) + ρ (ε * 1) < 1 / 2 := by
    dsimp only [δ, γ, ε, ρ]
    norm_num
  refine ⟨A, γ, ε, δ, σ, ρ, x, y, hA, hS, by norm_num, by norm_num, rfl, pwMap_opInv_rLipschitz,
    hseq, hlim, ?_⟩
  rw [hlimsup, hproj]
  exact hrhs_lt.trans hinf_xstar

/-- **Counterexample 2 (Lemma 4, Lipschitz vs. star-contraction)**:
On `ℝ`, taking `A = ofFun 0`, `B x = (1 / 2) * max (x - 10) 0`, `γ = 1`, `ε = 1 / 4`, and
`L = 1 / 2`, we have `γ ^ 2 * L ^ 2 ≤ 1 - 2 * γ * ε`, `tikhonovSumZero A B ε = 0` is the unique
fixed point of `T = tsengOp A B γ ε`, and `‖T x - x^*‖ ≤ κ * ‖x - x^*‖` holds everywhere
(`κ = Real.sqrt (1 - γ * ε)`), yet `x ↦ ‖T x - x^*‖` fails to be `κ`-Lipschitz on `(10, 12)`:
`|‖T 12 - 0‖ - ‖T 10 - 0‖| = 9 / 5 > Real.sqrt 3 = κ * |12 - 10|`. -/
theorem erratum_lemma_ab_not_lipschitz :
    ∃ (A : ℝ → Set ℝ) (B : ℝ → ℝ) (L : ℝ≥0) (γ ε : ℝ),
      MonotoneOperator.IsMaximalMonotone A ∧
      IsMonotoneOperator B ∧
      LipschitzWith L B ∧
      0 < γ ∧ 0 < ε ∧ (γ * (L : ℝ)) ^ 2 ≤ 1 - 2 * γ * ε ∧
      let T := tsengOp A B γ ε
      let xstar := tikhonovSumZero A B ε
      let κ := Real.sqrt (1 - γ * ε)
      T xstar = xstar ∧
      (∀ x : ℝ, T x = x ↔ x = xstar) ∧
      ¬ LipschitzWith ⟨κ, Real.sqrt_nonneg _⟩ (fun x : ℝ ↦ ‖T x - xstar‖) := by
  let A : ℝ → Set ℝ := MonotoneOperator.ofFun (fun _ ↦ (0 : ℝ))
  let B : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * max (x - 10) 0
  let L : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  let γ : ℝ := 1
  let ε : ℝ := 1 / 4
  have hA : MonotoneOperator.IsMaximalMonotone A :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by simp) continuous_const
  have hB_mono : IsMonotoneOperator B := by
    intro x y
    change 0 ≤ (x - y) * (B x - B y)
    rcases le_total x y with hxy | hyx
    · have hB : B x ≤ B y := by
        dsimp only [B]
        exact mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right hxy 10) le_rfl) (by norm_num)
      have heq : (x - y) * (B x - B y) = (y - x) * (B y - B x) := by ring
      rw [heq]
      exact mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hB)
    · have hB : B y ≤ B x := by
        dsimp only [B]
        exact mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right hyx 10) le_rfl) (by norm_num)
      exact mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr hB)
  have hB_lip : LipschitzWith L B := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have hmax : |max (x - 10) 0 - max (y - 10) 0| ≤ |x - y| := by
      rw [abs_le]
      rcases le_total (x - 10) 0 with hx | hx <;> rcases le_total (y - 10) 0 with hy | hy
      · simp only [max_eq_right hx, max_eq_right hy, sub_self]
        exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
      · rw [max_eq_right hx, max_eq_left hy, zero_sub]
        have h1 : y - x ≤ |x - y| := by
          rw [abs_sub_comm]; exact le_abs_self _
        have h2 : -(x - y) ≤ |x - y| := neg_le_abs _
        constructor <;> linarith
      · rw [max_eq_left hx, max_eq_right hy, sub_zero]
        have h1 : x - y ≤ |x - y| := le_abs_self _
        have h2 : -(y - x) ≤ |x - y| := by
          rw [abs_sub_comm]; exact neg_le_abs _
        constructor <;> linarith
      · rw [max_eq_left hx, max_eq_left hy]
        have heq : (x - 10) - (y - 10) = x - y := by ring
        rw [heq]
        exact ⟨neg_abs_le _, le_abs_self _⟩
    have hL_eq : (L : ℝ) = 1 / 2 := rfl
    rw [hL_eq]
    calc |B x - B y|
        = (1 / 2 : ℝ) * |max (x - 10) 0 - max (y - 10) 0| := by
          dsimp only [B]
          rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * |x - y| := mul_le_mul_of_nonneg_left hmax (by norm_num)
  have hstep : (γ * (L : ℝ)) ^ 2 ≤ 1 - 2 * γ * ε := by
    change (1 * ((⟨1 / 2, _⟩ : ℝ≥0) : ℝ)) ^ 2 ≤ 1 - 2 * 1 * (1 / 4)
    norm_num
  have hγL : γ * (L : ℝ) < 1 := by
    change 1 * ((⟨1 / 2, _⟩ : ℝ≥0) : ℝ) < 1
    norm_num
  have hres_formula :
      ∀ w : ℝ, MonotoneOperator.resolvent (tikhonovOp A ε) γ w = (4 / 5 : ℝ) * w := by
    intro w
    symm
    rw [(isMaximalMonotone_tikhonovOp hA (by norm_num [ε])).eq_resolvent_iff_mem (by norm_num [γ])]
    rw [mem_tikhonovOp_iff]
    refine ⟨0, rfl, ?_⟩
    dsimp only [γ, ε]
    rw [smul_eq_mul, smul_eq_mul]
    ring
  have hxstar0 : tikhonovSumZero A B ε = 0 := by
    symm
    refine eq_tikhonovSumZero_of_mem_zeroSet hA hB_mono hB_lip (by norm_num [ε]) ?_
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
    refine ⟨0, ⟨0, rfl, by simp⟩, B 0, rfl, ?_⟩
    have hB0 : B 0 = 0 := by dsimp only [B]; norm_num
    rw [hB0, zero_add]
  have hfix : tsengOp A B γ ε (tikhonovSumZero A B ε) = tikhonovSumZero A B ε :=
    (isFixedPt_tsengOp_iff hA hB_mono hB_lip (by norm_num [γ]) (by norm_num [ε]) hγL).mpr rfl
  have hfix_iff : ∀ x : ℝ, tsengOp A B γ ε x = x ↔ x = tikhonovSumZero A B ε := fun x ↦
    isFixedPt_tsengOp_iff hA hB_mono hB_lip (by norm_num [γ]) (by norm_num [ε]) hγL
  have hnot_lip : ¬ LipschitzWith ⟨Real.sqrt (1 - γ * ε), Real.sqrt_nonneg _⟩
      (fun x : ℝ ↦ ‖tsengOp A B γ ε x - tikhonovSumZero A B ε‖) := by
    intro hlip
    have h10 : tsengOp A B γ ε 10 = 8 := by
      dsimp only [tsengOp_apply]
      have hB10 : B 10 = 0 := by dsimp only [B]; norm_num
      have hBy : B 8 = 0 := by dsimp only [B]; norm_num
      rw [hB10, smul_zero, sub_zero, hres_formula, one_smul]
      norm_num [γ] at *
      linarith [hBy]
    have h12 : tsengOp A B γ ε 12 = 49 / 5 := by
      dsimp only [tsengOp_apply]
      have hB12 : B 12 = 1 := by dsimp only [B]; norm_num
      have hy : (4 / 5 : ℝ) * (12 - 1 * (1 : ℝ)) = 44 / 5 := by norm_num
      have hBy : B (44 / 5) = 0 := by dsimp only [B]; norm_num
      dsimp only [γ]
      rw [hB12, one_smul, hres_formula]
      norm_num [hy, hBy]
    have hdist : |‖tsengOp A B γ ε 12 - tikhonovSumZero A B ε‖ -
          ‖tsengOp A B γ ε 10 - tikhonovSumZero A B ε‖| ≤
        Real.sqrt (1 - γ * ε) * |12 - 10| := by
      have hraw := hlip.dist_le_mul 12 10
      rw [Real.dist_eq, Real.dist_eq] at hraw
      exact hraw
    rw [hxstar0, sub_zero, sub_zero, h10, h12] at hdist
    have hlhs : |‖(49 / 5 : ℝ)‖ - ‖(8 : ℝ)‖| = 9 / 5 := by norm_num
    have hrhs : Real.sqrt (1 - γ * ε) * |(12 : ℝ) - 10| = Real.sqrt 3 := by
      dsimp only [γ, ε]
      have hsq : Real.sqrt (1 - 1 * (1 / 4 : ℝ)) * |(12 : ℝ) - 10| =
          Real.sqrt (3 / 4) * 2 := by norm_num
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq, Real.sqrt_div (by norm_num), hsqrt4]
      ring
    rw [hlhs, hrhs] at hdist
    have hsq : (9 / 5 : ℝ) ^ 2 ≤ (Real.sqrt 3) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hdist 2
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact ⟨A, B, L, γ, ε, hA, hB_mono, hB_lip, by norm_num, by norm_num, hstep,
    hfix, hfix_iff, hnot_lip⟩

/-- **Counterexample 3 (Theorem 5, missing $\limsup$ on $d(x_k, S)$)**:
On `ℝ`, taking `A = ofFun 0`, `B = id` (`L = 1`, globally $R$-continuous inverse `(A + B)⁻¹ = id`
at `0`), `S = {0}`, `γ = 1 / 2`, `ε = 1 / 4`, `δ = ε ^ 2`, `t_k = 0`, and `x_0 = 10`, every
hypothesis of Theorem 5 holds, yet at `k = 0` we have
`d(x_0, S) = 10 > δ(1 + 2γ⁻¹ε⁻¹) + ρ(ε a)`. -/
theorem erratum_thm_ita_no_limsup_counterexample :
    ∃ (A : ℝ → Set ℝ) (B : ℝ → ℝ) (L : ℝ≥0) (γ ε δ : ℝ) (ρ : ℝ → ℝ) (x t : ℕ → ℝ),
      MonotoneOperator.IsMaximalMonotone A ∧
      IsMonotoneOperator B ∧
      LipschitzWith L B ∧
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))).Nonempty ∧
      0 < γ ∧ 0 < ε ∧ δ = ε ^ 2 ∧
      (γ * (L : ℝ)) ^ 2 ≤ 1 - 2 * γ * ε ∧
      MonotoneOperator.IsGloballyRContinuousAtWith
        (MonotoneOperator.opInv (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) 0 ρ ∧
      IsITASequenceWithError A B γ ε δ x t ∧
      δ * (1 + 2 * γ⁻¹ * ε⁻¹) + ρ (ε * ‖Metric.nearestPointProj
        (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) 0‖) <
        Metric.infDist (x 0)
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) := by
  let A : ℝ → Set ℝ := MonotoneOperator.ofFun (fun _ ↦ (0 : ℝ))
  let B : ℝ → ℝ := id
  let L : ℝ≥0 := 1
  let γ : ℝ := 1 / 2
  let ε : ℝ := 1 / 4
  let δ : ℝ := ε ^ 2
  let ρ : ℝ → ℝ := fun r ↦ r
  let x : ℕ → ℝ := Nat.rec 10 (fun _ prev ↦ tsengOp A B γ ε prev)
  let t : ℕ → ℝ := fun _ ↦ 0
  have hA : MonotoneOperator.IsMaximalMonotone A :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by simp) continuous_const
  have hB_mono : IsMonotoneOperator B := fun x y ↦ by
    change 0 ≤ (x - y) * (x - y)
    exact mul_self_nonneg (x - y)
  have hB_lip : LipschitzWith L B := LipschitzWith.id
  have hS_eq :
      MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)) = {0} := by
    ext z
    simp [A, B]
  have hS : (MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))).Nonempty := ⟨0, by simp [hS_eq]⟩
  have hstep : (γ * (L : ℝ)) ^ 2 ≤ 1 - 2 * γ * ε := by
    dsimp only [γ, L, ε]
    norm_num
  have hR : MonotoneOperator.IsGloballyRContinuousAtWith
      (MonotoneOperator.opInv (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) 0 ρ := by
    have hdom : (0 : ℝ) ∈ MonotoneOperator.effectiveDomain
        (MonotoneOperator.opInv (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) :=
      ⟨0, by simp [A, B]⟩
    refine ⟨hdom, fun _ _ _ _ hle ↦ hle, rfl, ?_, ?_⟩
    · have hid : Continuous (fun r : ℝ ↦ r) := continuous_id
      simpa using (hid.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · intro u w0 hw
      rw [MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_opAdd_iff] at hw
      rcases hw with ⟨v1, hv1, v2, hv2, hu⟩
      have hv1' : v1 = 0 := by simpa [A] using hv1
      have hv2' : v2 = w0 := by simpa [B] using hv2
      have hwu : w0 = u := by linarith [hv1', hv2', hu]
      refine ⟨0, by simp [A, B], ?_⟩
      dsimp only [ρ]
      rw [hwu, sub_zero]
  have hseq : IsITASequenceWithError A B γ ε δ x t := by
    refine ⟨fun _ ↦ by simp [x, t], fun _ ↦ ?_⟩
    simp only [t, norm_zero]
    positivity
  have hproj : ‖Metric.nearestPointProj
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) 0‖ = 0 := by
    rw [hS_eq]
    have hmem := (hA.add_ofFun_of_lipschitzWith hB_mono hB_lip).nearestPointProj_zeroSet_mem hS 0
    rw [hS_eq] at hmem
    simp only [Set.mem_singleton_iff] at hmem
    simp [hmem]
  have hd0 : Metric.infDist (x 0)
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) = 10 := by
    rw [hS_eq, Metric.infDist_singleton]
    simp [x]
  refine ⟨A, B, L, γ, ε, δ, ρ, x, t, hA, hB_mono, hB_lip, hS, by norm_num, by norm_num, rfl,
    hstep, hR, hseq, ?_⟩
  rw [hproj, hd0, mul_zero]
  dsimp only [δ, γ, ε, ρ]
  norm_num

/-- **Counterexample 4 (Theorem 5, fixed-$\varepsilon$ inequality without `ε * a ≤ σ`)**:
Even after restoring $\limsup_{k \to \infty}$, Theorem 5 fails for fixed `ε > 0`
without `ε * a ≤ σ` (or global $R$-continuity), on `ℝ` with `A = ofFun 0`, `B = pwMap` (`L = 1`),
`S = {1}`, `a = 1`, `σ = 1 / 200`, `ρ(r) = r`, `γ = 1 / 2`, `ε = 3 / 100`, `δ = ε ^ 2`, and
exact steps `t_k = 0`. -/
theorem erratum_thm_ita_fixed_eps_counterexample :
    ∃ (A : ℝ → Set ℝ) (B : ℝ → ℝ) (L : ℝ≥0) (γ ε δ σ : ℝ) (ρ : ℝ → ℝ) (x t : ℕ → ℝ),
      MonotoneOperator.IsMaximalMonotone A ∧
      IsMonotoneOperator B ∧
      LipschitzWith L B ∧
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))).Nonempty ∧
      0 < γ ∧ 0 < ε ∧ δ = ε ^ 2 ∧
      (γ * (L : ℝ)) ^ 2 ≤ 1 - 2 * γ * ε ∧
      MonotoneOperator.IsRContinuousAtWith
        (MonotoneOperator.opInv (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) 0 σ ρ ∧
      IsITASequenceWithError A B γ ε δ x t ∧
      Filter.Tendsto (fun k ↦ Metric.infDist (x k)
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))))
        Filter.atTop (𝓝 (Metric.infDist (tikhonovSumZero A B ε)
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))))) ∧
      δ * (1 + 2 * γ⁻¹ * ε⁻¹) + ρ (ε * ‖Metric.nearestPointProj
        (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) 0‖) <
        Filter.limsup (fun k ↦ Metric.infDist (x k)
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))))
          Filter.atTop := by
  let A : ℝ → Set ℝ := MonotoneOperator.ofFun (fun _ ↦ (0 : ℝ))
  let B : ℝ → ℝ := pwMap
  let L : ℝ≥0 := 1
  let γ : ℝ := 1 / 2
  let ε : ℝ := 3 / 100
  let δ : ℝ := ε ^ 2
  let σ : ℝ := 1 / 200
  let ρ : ℝ → ℝ := fun r ↦ r
  have hA : MonotoneOperator.IsMaximalMonotone A :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by simp) continuous_const
  have hB_mono : IsMonotoneOperator B := pwMap_isMonotone
  have hB_lip : LipschitzWith L B := pwMap_lipschitz_one
  have hop_eq :
      MonotoneOperator.opAdd A (MonotoneOperator.ofFun B) = MonotoneOperator.ofFun pwMap := by
    funext z; ext w
    simp only [MonotoneOperator.mem_opAdd_iff, A, B, MonotoneOperator.mem_ofFun_iff]
    constructor
    · rintro ⟨_, rfl, _, rfl, rfl⟩
      ring
    · rintro rfl
      exact ⟨0, rfl, pwMap z, rfl, zero_add _⟩
  have hS_eq :
      MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)) = {1} := by
    rw [hop_eq]
    ext z; simp [pwMap_zero_iff]
  have hS : (MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))).Nonempty := ⟨1, by simp [hS_eq]⟩
  let xstar : ℝ := tikhonovSumZero A B ε
  let x : ℕ → ℝ := fun _ ↦ xstar
  let t : ℕ → ℝ := fun _ ↦ 0
  have hstep : (γ * (L : ℝ)) ^ 2 ≤ 1 - 2 * γ * ε := by
    dsimp only [γ, L, ε]
    norm_num
  have hγL : γ * (L : ℝ) < 1 := by
    dsimp only [γ, L]
    norm_num
  have hfix : tsengOp A B γ ε xstar = xstar :=
    (isFixedPt_tsengOp_iff hA hB_mono hB_lip (by norm_num [γ]) (by norm_num [ε]) hγL).mpr rfl
  have hseq : IsITASequenceWithError A B γ ε δ x t := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · change xstar = tsengOp A B γ ε xstar + 0
      rw [hfix, add_zero]
    · simp only [t, norm_zero]
      positivity
  have hxstar_mem : -(ε • xstar) ∈ MonotoneOperator.ofFun pwMap xstar := by
    rw [← hop_eq]
    exact neg_smul_tikhonovZero_mem (hA.add_ofFun_of_lipschitzWith hB_mono hB_lip)
      (by norm_num [ε])
  have hxstar_eq : pwMap xstar = -(ε * xstar) := by
    rw [MonotoneOperator.mem_ofFun_iff] at hxstar_mem
    simpa [smul_eq_mul] using hxstar_mem.symm
  have hxstar_le : xstar < 1 / 2 := by
    by_contra hge
    push Not at hge
    rcases le_or_gt xstar (99 / 100) with hx | hx
    · rw [pwMap_le hx] at hxstar_eq
      dsimp only [ε] at hxstar_eq
      linarith
    · rw [pwMap_gt hx] at hxstar_eq
      dsimp only [ε] at hxstar_eq
      linarith
  have hinf_xstar : 1 / 2 < Metric.infDist xstar
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) := by
    rw [hS_eq, Metric.infDist_singleton, Real.dist_eq, abs_sub_comm,
      abs_of_pos (by linarith : 0 < 1 - xstar)]
    linarith
  have hproj : ‖Metric.nearestPointProj
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) 0‖ = 1 := by
    rw [hop_eq, pwMap_proj_zero, norm_one]
  have hlim : Filter.Tendsto (fun k ↦ Metric.infDist (x k)
        (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))))
      Filter.atTop (𝓝 (Metric.infDist xstar
        (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))))) :=
    tendsto_const_nhds
  have hlimsup : Filter.limsup (fun k ↦ Metric.infDist (x k)
        (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))))
      Filter.atTop = Metric.infDist xstar
        (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) :=
    hlim.limsup_eq
  have hrhs_lt : δ * (1 + 2 * γ⁻¹ * ε⁻¹) + ρ (ε * 1) < 1 / 2 := by
    dsimp only [δ, γ, ε, ρ]
    norm_num
  have hR : MonotoneOperator.IsRContinuousAtWith
      (MonotoneOperator.opInv (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) 0 σ ρ := by
    rw [hop_eq]
    exact pwMap_opInv_rLipschitz
  refine ⟨A, B, L, γ, ε, δ, σ, ρ, x, t, hA, hB_mono, hB_lip, hS, by norm_num, by norm_num, rfl,
    hstep, hR, hseq, hlim, ?_⟩
  rw [hlimsup, hproj]
  exact hrhs_lt.trans hinf_xstar

end Counterexamples

end Papers.arxiv_2606_01536
