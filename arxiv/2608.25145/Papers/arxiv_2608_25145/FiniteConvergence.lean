module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Mroueh, "Barycentric Weak
   Inner-Product Gromov-Wasserstein", arXiv:2608.25145v1, https://arxiv.org/abs/2608.25145v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25145.OuterOperator

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite Projected Contraction and Inexact Oracle Control

This module formalizes the projected outer contraction theorem and inexact inner oracle error
conversion in Subsection 11.2 (`\label{subsec:convergence-inexact-oracle}`) of `arXiv:2608.25145`
(*Barycentric Weak Inner-Product Gromov–Wasserstein* by Youssef Mroueh), proved under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2608.25145».thm_convergence`: projected contraction with inexact inner oracles
  (`\label{thm:convergence}`), including exact geometric decay, vanishing-error convergence, and
  uniform error-floor bounds.
- `Papers.«arxiv-2608.25145».prop_inner_gap_oracle_error`: conversion from fixed-matrix inner
  objective suboptimality $\delta$ to barycentric map error and outer operator error
  (`\label{prop:inner-gap-oracle-error}`).
- `Papers.«arxiv-2608.25145».finite_convergence_and_zero_wigw_witness`: concrete non-vacuity
  witness on a $2 \times 4$ one-to-two refinement in $\mathbb{R}^2$.

## Source correspondence

- `main.tex`: Subsection 11.2 (`\label{thm:convergence}`,
  `\label{prop:inner-gap-oracle-error}`, lines 2795–3056).
- `proofs_appendix_v_4.tex`: Appendix D.1 (`\label{proof:11.3}`,
  lines 1211–1371; `\label{proof:11.4}`, lines 1372–1411).

-/

public section

noncomputable section

namespace Papers.arxiv_2608_25145

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Projected Contraction with Inexact Oracles (`\label{thm:convergence}`) -/

private lemma tendsto_matrixProd_of_norm_sub {dx dy : ℕ} {z : ℕ → MatrixProd dx dy}
    {zStar : MatrixProd dx dy} (hnorm : Tendsto (fun k ↦ ‖z k - zStar‖) atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 zStar) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

private lemma norm_projOuterBallSet_sub_le_step {n p dx dy : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} {b : Fin p → ℝ} (ha_pos : ∀ i, 0 < a i)
    (hb_pos : ∀ j, 0 < b j) (ha : IsWeightVec a) (hb : IsWeightVec b) (y : Fin p → Eucl dy)
    {zStar : MatrixProd dx dy}
    (hzStar : GameTheory.IsVariationalInequalitySol
      (outerBallSet (finiteProbMeasure x a) (finiteProbMeasure y b)) (finiteSaddleOp ε x a y b)
      zStar)
    {η : ℝ} (hη : 0 < η) {w : MatrixProd dx dy}
    (hw : w ∈ outerBallSet (finiteProbMeasure x a) (finiteProbMeasure y b))
    (err : MatrixProd dx dy) :
    let μ := finiteProbMeasure x a
    let ν := finiteProbMeasure y b
    let α := finiteMonotoneModulus ε x a
    let L := finiteLipConst ε x a y b
    ‖projOuterBallSet μ ν (w - η • (finiteSaddleOp ε x a y b w + err)) - zStar‖ ≤
      Real.sqrt (1 - 2 * η * α + η ^ 2 * L ^ 2) * ‖w - zStar‖ + η * ‖err‖ := by
  intro μ ν α L
  let G := finiteSaddleOp ε x a y b
  have hzStar_fix : projOuterBallSet μ ν (zStar - η • G zStar) = zStar :=
    (isVariationalInequalitySol_iff_projOuterBallSet_eq μ ν hη).mp hzStar
  have hnonexp :
      ‖projOuterBallSet μ ν (w - η • (G w + err)) - zStar‖ ≤
        ‖(w - zStar) - η • (G w - G zStar)‖ + η * ‖err‖ := by
    have h1 := (lipschitzWith_one_projOuterBallSet μ ν).dist_le_mul
      (w - η • (G w + err)) (zStar - η • G zStar)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
    rw [hzStar_fix] at h1
    have hrew : (w - η • (G w + err)) - (zStar - η • G zStar) =
        ((w - zStar) - η • (G w - G zStar)) - η • err := by
      rw [smul_add, smul_sub]; abel
    have htri := norm_sub_le ((w - zStar) - η • (G w - G zStar)) (η • err)
    rw [hrew] at h1
    rw [norm_smul, Real.norm_of_nonneg hη.le] at htri
    exact h1.trans htri
  have hstrong := stronglyMonotone_finiteSaddleOp hε x ha_pos ha hb y w hw zStar hzStar.1
  have hlip := lipschitzOn_finiteSaddleOp hε x ha_pos hb_pos ha hb y w hw zStar hzStar.1
  have hG_sq : ‖G w - G zStar‖ ^ 2 ≤ L ^ 2 * ‖w - zStar‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg (G w - G zStar)) hlip 2
    rwa [mul_pow] at h
  have hinner_smul : ⟪w - zStar, η • (G w - G zStar)⟫ = η * ⟪w - zStar, G w - G zStar⟫ := by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪(w - zStar).fst, (η • (G w - G zStar)).fst⟫ +
        ⟪(w - zStar).snd, (η • (G w - G zStar)).snd⟫ =
      η * (⟪(w - zStar).fst, (G w - G zStar).fst⟫ + ⟪(w - zStar).snd, (G w - G zStar).snd⟫)
    rw [WithLp.smul_fst, WithLp.smul_snd,
      real_inner_comm (η • (G w - G zStar).fst) (w - zStar).fst,
      Matrix.frobenius_inner_smul_left,
      real_inner_comm (η • (G w - G zStar).snd) (w - zStar).snd,
      Matrix.frobenius_inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    rw [real_inner_comm (w - zStar).fst (G w - G zStar).fst,
      real_inner_comm (w - zStar).snd (G w - G zStar).snd]
    ring
  have hsq_step : ‖(w - zStar) - η • (G w - G zStar)‖ ^ 2 ≤
      (1 - 2 * η * α + η ^ 2 * L ^ 2) * ‖w - zStar‖ ^ 2 := by
    rw [norm_sub_sq_real, hinner_smul, real_inner_comm (G w - G zStar) (w - zStar), norm_smul,
      Real.norm_of_nonneg hη.le, mul_pow]
    nlinarith [sq_nonneg η]
  have hsqrt := Real.sqrt_le_sqrt hsq_step
  have hrad_nn : 0 ≤ 1 - 2 * η * α + η ^ 2 * L ^ 2 := by
    have hprod_nn : 0 ≤ ‖(w - zStar) - η • (G w - G zStar)‖ ^ 2 := sq_nonneg _
    by_cases h0 : ‖w - zStar‖ = 0
    · have hα_le_two : α ≤ 2 := by
        dsimp only [α]
        rw [finiteMonotoneModulus_def]
        exact min_le_right _ _
      have hαL : α ≤ L := hα_le_two.trans (by linarith [four_le_finiteLipConst hε x a y b])
      have h1 : (1 - η * L) ^ 2 ≤ 1 - 2 * η * α + η ^ 2 * L ^ 2 := by nlinarith [hη.le]
      exact (sq_nonneg _).trans h1
    · exact nonneg_of_mul_nonneg_left (hprod_nn.trans hsq_step) (lt_of_le_of_ne (sq_nonneg _)
        (pow_ne_zero 2 h0).symm)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hrad_nn, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact hnonexp.trans (add_le_add hsqrt le_rfl)

private lemma iter_linear_rec {d e : ℕ → ℝ} {q η : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ k, d (k + 1) ≤ q * d k + η * e k) :
    ∀ k, d k ≤ q ^ k * d 0 + η * ∑ j ∈ Finset.range k, q ^ (k - 1 - j) * e j := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
      have h1 := (hstep k).trans (add_le_add (mul_le_mul_of_nonneg_left ih hq) le_rfl)
      have hsum : ∑ j ∈ Finset.range (k + 1), q ^ (k - j) * e j =
          (∑ j ∈ Finset.range k, q * (q ^ (k - 1 - j) * e j)) + e k := by
        rw [Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j < k := Finset.mem_range.mp hj
          have hexp : k - j = (k - 1 - j) + 1 := by omega
          rw [hexp, pow_succ']; ring
        · simp
      have hrew : q * (q ^ k * d 0 + η * ∑ j ∈ Finset.range k, q ^ (k - 1 - j) * e j) + η * e k =
          q ^ (k + 1) * d 0 + η * ((∑ j ∈ Finset.range k, q * (q ^ (k - 1 - j) * e j)) + e k) := by
        rw [mul_add, mul_add, ← mul_assoc, ← pow_succ', mul_left_comm q η, Finset.mul_sum]
        ring
      have hrew2 : (∑ j ∈ Finset.range (k + 1), q ^ (k + 1 - 1 - j) * e j) =
          (∑ j ∈ Finset.range k, q * (q ^ (k - 1 - j) * e j)) + e k := by
        simpa only [Nat.add_sub_cancel] using hsum
      rw [hrew2, ← hrew]; exact h1

private lemma sum_geom_rev_eq {q : ℝ} (hq : q ≠ 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, q ^ (k - 1 - j) = (1 - q ^ k) / (1 - q) := by
  have hrev : (∑ j ∈ Finset.range k, q ^ (k - 1 - j)) = ∑ j ∈ Finset.range k, q ^ j := by
    rw [← Finset.sum_range_reflect (fun j ↦ q ^ j) k]
  rw [hrev, geom_sum_eq hq]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  field_simp [h1q, hq1]; ring

/-- Projected contraction with inexact inner oracles: under $\varepsilon > 2 \lambda_X$, the outer
saddle operator $G = (\nabla_A F_\varepsilon, -\nabla_B F_\varepsilon)$ is strongly monotone with
modulus $\alpha = \min\{4 - 8\lambda_X / \varepsilon, 2\} > 0$ and globally $L$-Lipschitz on
$\mathcal{Z} = \mathcal{A}_2(\mu, \nu) \times \mathcal{B}_2(\nu)$ with
$L = \lVert K \rVert_{\mathrm{op}} \le 4 + 8(\lambda_X + M_2(\nu)) / \varepsilon$. Consequently
`VI(Z, G)` has a unique solution $z^\star$, and for any step size
$0 < \eta < 2\alpha / L^2$, the projected outer iteration $z_{k+1} = \mathrm{Proj}_{\mathcal{Z}}
(z_k - \eta (G(z_k) + e_k))$ contracts with factor $q = \sqrt{1 - 2\eta\alpha + \eta^2 L^2} < 1$,
giving (i) exact geometric convergence when $e_k = 0$, (ii) $z_k \to z^\star$ when
$\lVert e_k \rVert \to 0$, and (iii) the geometric-series bound and asymptotic error floor
$\limsup_{k \to \infty} \lVert z_k - z^\star \rVert \le \eta \bar{e} / (1 - q)$ when
$\lVert e_k \rVert \le \bar{e}$. -/
theorem thm_convergence {n p dx dy : ℕ} {ε : ℝ}
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} {b : Fin p → ℝ}
    (ha_pos : ∀ i, 0 < a i) (hb_pos : ∀ j, 0 < b j) (ha : IsWeightVec a) (hb : IsWeightVec b)
    (y : Fin p → Eucl dy)
    (hε_gt : 2 * maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)) < ε) :
    let μ := finiteProbMeasure x a
    let ν := finiteProbMeasure y b
    let Z := outerBallSet μ ν
    let G := finiteSaddleOp ε x a y b
    let α := finiteMonotoneModulus ε x a
    let L := finiteLipConst ε x a y b
    (∀ (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ),
      WithLp.toLp 2 (A, B) ∈ Z →
      HasGradientAt (fun A' ↦ finiteRidgeEnvelope ε x a y b A' B)
        (G (WithLp.toLp 2 (A, B))).fst A ∧
      HasGradientAt (fun B' ↦ finiteRidgeEnvelope ε x a y b A B')
        (-(G (WithLp.toLp 2 (A, B))).snd) B) ∧
    4 ≤ L ∧
    L ≤ 4 + 8 * (maxEigenvalue (secondMomentMatrix μ) + secondMoment ν) / ε ∧
    0 < α ∧ α ≤ L ∧
    GameTheory.IsStronglyMonotoneOperatorOn Z α G ∧
    (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, ‖G z₁ - G z₂‖ ≤ L * ‖z₁ - z₂‖) ∧
    (∃ zStar : MatrixProd dx dy,
      GameTheory.IsVariationalInequalitySol Z G zStar ∧
      (∀ w, GameTheory.IsVariationalInequalitySol Z G w → w = zStar) ∧
      ∀ {η : ℝ}, 0 < η → η < 2 * α / L ^ 2 →
        let q := Real.sqrt (1 - 2 * η * α + η ^ 2 * L ^ 2)
        0 ≤ q ∧ q < 1 ∧
        (∀ w ∈ Z, ∀ err : MatrixProd dx dy,
          ‖projOuterBallSet μ ν (w - η • (G w + err)) - zStar‖ ≤
            q * ‖w - zStar‖ + η * ‖err‖) ∧
        ∀ {z e : ℕ → MatrixProd dx dy}, z 0 ∈ Z →
          (∀ k, z (k + 1) = projOuterBallSet μ ν (z k - η • (G (z k) + e k))) →
          (∀ k, ‖z k - zStar‖ ≤ q ^ k * ‖z 0 - zStar‖ +
              η * ∑ j ∈ Finset.range k, q ^ (k - 1 - j) * ‖e j‖) ∧
          ((∀ k, e k = 0) → ∀ k, ‖z k - zStar‖ ≤ q ^ k * ‖z 0 - zStar‖) ∧
          (Tendsto (fun k ↦ ‖e k‖) atTop (𝓝 0) → Tendsto z atTop (𝓝 zStar)) ∧
          ∀ {eBar : ℝ}, (∀ k, ‖e k‖ ≤ eBar) →
            (∀ k, ‖z k - zStar‖ ≤
              q ^ k * ‖z 0 - zStar‖ + η * ((1 - q ^ k) / (1 - q)) * eBar) ∧
            Filter.limsup (fun k ↦ ‖z k - zStar‖) atTop ≤ η * eBar / (1 - q)) := by
  intro μ ν Z G α L
  have hε : 0 < ε := lt_of_le_of_lt (mul_nonneg zero_le_two (maxEigenvalue_nonneg _)) hε_gt
  have hgrad : ∀ (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ),
      WithLp.toLp 2 (A, B) ∈ Z →
      HasGradientAt (fun A' ↦ finiteRidgeEnvelope ε x a y b A' B)
        (G (WithLp.toLp 2 (A, B))).fst A ∧
      HasGradientAt (fun B' ↦ finiteRidgeEnvelope ε x a y b A B')
        (-(G (WithLp.toLp 2 (A, B))).snd) B := fun A B hAB ↦
    finiteSaddleOp_eq_grad hε x ha_pos ha hb y A
      (mem_outerBallB_iff.mp (mem_outerBallSet_iff.mp hAB).2).1
  have h4L : 4 ≤ L := four_le_finiteLipConst hε x a y b
  have hL_bd : L ≤ 4 + 8 * (maxEigenvalue (secondMomentMatrix μ) + secondMoment ν) / ε :=
    finiteLipConst_le hε x a y b
  have hα_pos : 0 < α := finiteMonotoneModulus_pos x a hε_gt
  have hα_le_L : α ≤ L :=
    (le_trans (finiteMonotoneModulus_def ε x a ▸ min_le_right _ _) (by linarith))
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn Z α G :=
    stronglyMonotone_finiteSaddleOp hε x ha_pos ha hb y
  have hlip : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, ‖G z₁ - G z₂‖ ≤ L * ‖z₁ - z₂‖ :=
    lipschitzOn_finiteSaddleOp hε x ha_pos hb_pos ha hb y
  obtain ⟨zStar, hzStar_vi, hzStar_uniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      (nonempty_outerBallSet μ ν) (isComplete_outerBallSet μ ν)
      (convex_outerBallSet_hilbert μ ν) hα_pos hα_le_L hstrong hlip
  refine ⟨hgrad, h4L, hL_bd, hα_pos, hα_le_L, hstrong, hlip, zStar, hzStar_vi,
    fun w hw ↦ hzStar_uniq w hw, fun {η} hη_pos hη_lt ↦ ?_⟩
  intro q
  have hL_pos : 0 < L := lt_of_lt_of_le hα_pos hα_le_L
  have hrad_nn : 0 ≤ 1 - 2 * η * α + η ^ 2 * L ^ 2 := by
    have h1 : (1 - η * L) ^ 2 ≤ 1 - 2 * η * α + η ^ 2 * L ^ 2 := by nlinarith [hη_pos.le]
    exact (sq_nonneg _).trans h1
  have hrad_lt : 1 - 2 * η * α + η ^ 2 * L ^ 2 < 1 := by
    have h1 : η * L ^ 2 < 2 * α := (lt_div_iff₀ (sq_pos_of_pos hL_pos)).mp hη_lt
    nlinarith
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  have hq_lt : q < 1 := by
    have h := Real.sqrt_lt_sqrt hrad_nn hrad_lt
    rwa [Real.sqrt_one] at h
  have hstep_gen : ∀ w ∈ Z, ∀ err : MatrixProd dx dy,
      ‖projOuterBallSet μ ν (w - η • (G w + err)) - zStar‖ ≤
        q * ‖w - zStar‖ + η * ‖err‖ :=
    fun w hw err ↦
      norm_projOuterBallSet_sub_le_step hε x ha_pos hb_pos ha hb y hzStar_vi hη_pos hw err
  refine ⟨hq_nn, hq_lt, hstep_gen, fun {z e} hz0 hz_rec ↦ ?_⟩
  have hz_mem : ∀ k, z k ∈ Z := fun k ↦ by
    induction k with
    | zero => exact hz0
    | succ k _ =>
        rw [hz_rec k]
        exact projOuterBallSet_mem μ ν _
  have hstep_k : ∀ k, ‖z (k + 1) - zStar‖ ≤ q * ‖z k - zStar‖ + η * ‖e k‖ := fun k ↦ by
    rw [hz_rec k]; exact hstep_gen (z k) (hz_mem k) (e k)
  have hconv_sum :=
    iter_linear_rec (d := fun k ↦ ‖z k - zStar‖) (e := fun k ↦ ‖e k‖) hq_nn hstep_k
  refine ⟨hconv_sum, ?_, ?_, ?_⟩
  · intro he0 k
    have h := hconv_sum k
    have hsum0 : ∑ j ∈ Finset.range k, q ^ (k - 1 - j) * ‖e j‖ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [he0 j]
    rw [hsum0, mul_zero, add_zero] at h
    exact h
  · intro he_tend
    refine tendsto_matrixProd_of_norm_sub ?_
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hq_pow : Tendsto (fun k : ℕ ↦ q ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp he_tend (δ * (1 - q) / (4 * η + 1)) (by
      have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
      positivity)
    let E₀ : ℝ := Finset.sum (Finset.range N) (fun j ↦ ‖e j‖)
    let C₀ : ℝ := ‖z 0 - zStar‖ + η * (E₀ + 1)
    have hC₀_pos : 0 < C₀ := by
      have hE : 0 ≤ E₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      positivity
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hq_pow (δ / (4 * C₀)) (by positivity)
    have hq_kN : Tendsto (fun k : ℕ ↦ q ^ (k - N)) atTop (𝓝 0) := by
      simpa only [Function.comp_def] using hq_pow.comp (tendsto_sub_atTop_nat N)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hq_kN (δ / (4 * C₀)) (by positivity)
    refine ⟨max N (max K₁ K₂), fun k hk ↦ ?_⟩
    have hkN : N ≤ k := le_trans (le_max_left _ _) hk
    have hk₁ : K₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    have hk₂ : K₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    have h1 := hconv_sum k
    have hsplit : (∑ j ∈ Finset.range k, q ^ (k - 1 - j) * ‖e j‖) =
        (∑ j ∈ Finset.range N, q ^ (k - 1 - j) * ‖e j‖) +
          ∑ j ∈ Finset.Ico N k, q ^ (k - 1 - j) * ‖e j‖ := by
      have hU : Finset.range k = Finset.range N ∪ Finset.Ico N k := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hU, Finset.sum_union (Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hj₁ hj₂; omega)]
    have hhead : (∑ j ∈ Finset.range N, q ^ (k - 1 - j) * ‖e j‖) ≤ q ^ (k - N) * E₀ := by
      have hterm : ∀ j ∈ Finset.range N, q ^ (k - 1 - j) * ‖e j‖ ≤ q ^ (k - N) * ‖e j‖ := by
        intro j hj
        have hjN : j < N := Finset.mem_range.mp hj
        have hexp : k - N ≤ k - 1 - j := by omega
        have hpow : q ^ (k - 1 - j) ≤ q ^ (k - N) := by
          rcases eq_or_lt_of_le hq_nn with hq0 | hqp
          · rw [← hq0]
            rcases Nat.eq_zero_or_pos (k - N) with h0 | hpos
            · rw [h0, pow_zero]; exact pow_le_one₀ le_rfl zero_le_one
            · have hpos2 : 0 < k - 1 - j := lt_of_lt_of_le hpos hexp
              rw [zero_pow hpos.ne', zero_pow hpos2.ne']
          · exact pow_le_pow_of_le_one hq_nn hq_lt.le hexp
        exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      exact (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    have htail : (∑ j ∈ Finset.Ico N k, q ^ (k - 1 - j) * ‖e j‖) ≤
        (δ * (1 - q) / (4 * η + 1)) * (1 / (1 - q)) := by
      have hterm : ∀ j ∈ Finset.Ico N k,
          q ^ (k - 1 - j) * ‖e j‖ ≤ q ^ (k - 1 - j) * (δ * (1 - q) / (4 * η + 1)) := by
        intro j hj
        have hjN : N ≤ j := (Finset.mem_Ico.mp hj).1
        have hej : ‖e j‖ < δ * (1 - q) / (4 * η + 1) := by
          simpa [Real.dist_eq] using hN j hjN
        exact mul_le_mul_of_nonneg_left hej.le (pow_nonneg hq_nn _)
      have hsum_Ico : (∑ j ∈ Finset.Ico N k, q ^ (k - 1 - j)) ≤
          ∑ j ∈ Finset.range k, q ^ (k - 1 - j) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
          (fun _ _ _ ↦ pow_nonneg hq_nn _)
      have hgeom : (∑ j ∈ Finset.range k, q ^ (k - 1 - j)) ≤ 1 / (1 - q) := by
        rw [sum_geom_rev_eq hq_lt.ne k]
        exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq_nn k)) (sub_pos.mpr hq_lt).le
      calc (∑ j ∈ Finset.Ico N k, q ^ (k - 1 - j) * ‖e j‖)
          ≤ ∑ j ∈ Finset.Ico N k, q ^ (k - 1 - j) * (δ * (1 - q) / (4 * η + 1)) :=
            Finset.sum_le_sum hterm
        _ = (∑ j ∈ Finset.Ico N k, q ^ (k - 1 - j)) * (δ * (1 - q) / (4 * η + 1)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (1 / (1 - q)) * (δ * (1 - q) / (4 * η + 1)) :=
            mul_le_mul_of_nonneg_right (hsum_Ico.trans hgeom) (by
              have h1q : 0 < 1 - q := sub_pos.mpr hq_lt; positivity)
        _ = (δ * (1 - q) / (4 * η + 1)) * (1 / (1 - q)) := mul_comm _ _
    have hq_1 : q ^ k < δ / (4 * C₀) := by
      have h := hK₁ k hk₁
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq_nn k)] at h
    have hq_2 : q ^ (k - N) < δ / (4 * C₀) := by
      have h := hK₂ k hk₂
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq_nn (k - N))] at h
    have hE₀_nn : 0 ≤ E₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have ht1 : q ^ k * ‖z 0 - zStar‖ ≤ δ / 4 := by
      calc q ^ k * ‖z 0 - zStar‖
          ≤ (δ / (4 * C₀)) * C₀ :=
            mul_le_mul hq_1.le
              (by dsimp only [C₀]; linarith [mul_nonneg hη_pos.le (by linarith : 0 ≤ E₀ + 1)])
              (norm_nonneg _) (by positivity)
        _ = δ / 4 := by field_simp [hC₀_pos.ne']
    have ht2 : η * (q ^ (k - N) * E₀) ≤ δ / 4 := by
      calc η * (q ^ (k - N) * E₀)
          = q ^ (k - N) * (η * E₀) := by ring
        _ ≤ (δ / (4 * C₀)) * C₀ :=
            mul_le_mul hq_2.le (by
              have hE : 0 ≤ E₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
              dsimp only [C₀]; linarith [norm_nonneg (z 0 - zStar), hη_pos])
              (mul_nonneg hη_pos.le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (by positivity)
        _ = δ / 4 := by field_simp [hC₀_pos.ne']
    have ht3 : η * ((δ * (1 - q) / (4 * η + 1)) * (1 / (1 - q))) ≤ δ / 4 := by
      have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq_lt).ne'
      have hrew : η * ((δ * (1 - q) / (4 * η + 1)) * (1 / (1 - q))) =
          (η / (4 * η + 1)) * δ := by
        field_simp [h1q]
      rw [hrew]
      have hfrac : η / (4 * η + 1) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact (mul_le_mul_of_nonneg_right hfrac hδ.le).trans_eq (by ring)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hsum_all := add_le_add hhead htail
    rw [← hsplit] at hsum_all
    have hmul_sum := mul_le_mul_of_nonneg_left hsum_all hη_pos.le
    rw [mul_add] at hmul_sum
    linarith
  · intro eBar he_bd
    have heBar_nn : 0 ≤ eBar := (norm_nonneg (e 0)).trans (he_bd 0)
    have hbd_k : ∀ k, ‖z k - zStar‖ ≤
        q ^ k * ‖z 0 - zStar‖ + η * ((1 - q ^ k) / (1 - q)) * eBar := fun k ↦ by
      have h := hconv_sum k
      have hsum : (∑ j ∈ Finset.range k, q ^ (k - 1 - j) * ‖e j‖) ≤
          ((1 - q ^ k) / (1 - q)) * eBar := by
        calc (∑ j ∈ Finset.range k, q ^ (k - 1 - j) * ‖e j‖)
            ≤ ∑ j ∈ Finset.range k, q ^ (k - 1 - j) * eBar :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (he_bd j) (pow_nonneg hq_nn _)
          _ = (∑ j ∈ Finset.range k, q ^ (k - 1 - j)) * eBar := (Finset.sum_mul _ _ _).symm
          _ = ((1 - q ^ k) / (1 - q)) * eBar := by rw [sum_geom_rev_eq hq_lt.ne k]
      have hmul := mul_le_mul_of_nonneg_left hsum hη_pos.le
      linarith
    refine ⟨hbd_k, ?_⟩
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
    have hlim_seq : Tendsto (fun k : ℕ ↦
        q ^ k * ‖z 0 - zStar‖ + η * ((1 - q ^ k) / (1 - q)) * eBar)
        atTop (𝓝 (η * eBar / (1 - q))) := by
      have hq_pow : Tendsto (fun k : ℕ ↦ q ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
      have h1 : Tendsto (fun k : ℕ ↦ q ^ k * ‖z 0 - zStar‖) atTop (𝓝 0) := by
        simpa only [zero_mul] using hq_pow.mul_const ‖z 0 - zStar‖
      have h2 : Tendsto (fun k : ℕ ↦ η * ((1 - q ^ k) / (1 - q)) * eBar)
          atTop (𝓝 (η * ((1 - 0) / (1 - q)) * eBar)) :=
        (((tendsto_const_nhds.sub hq_pow).div_const (1 - q)).const_mul η).mul_const eBar
      have hlim_eq : (0 : ℝ) + η * ((1 - 0) / (1 - q)) * eBar = η * eBar / (1 - q) := by ring
      simpa only [hlim_eq] using h1.add h2
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    have hev_g : ∀ᶠ k in atTop,
        q ^ k * ‖z 0 - zStar‖ + η * ((1 - q ^ k) / (1 - q)) * eBar ≤
          η * eBar / (1 - q) + δ / 2 := by
      rw [Metric.tendsto_atTop] at hlim_seq
      obtain ⟨N₀, hN₀⟩ := hlim_seq (δ / 2) (half_pos hδ)
      filter_upwards [Filter.eventually_ge_atTop N₀] with k hk
      have hk' := hN₀ k hk
      rw [Real.dist_eq] at hk'
      linarith [(abs_lt.mp hk').2]
    have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ‖z k - zStar‖) :=
      Filter.isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) fun k ↦ norm_nonneg _
    have hls : Filter.limsup (fun k ↦ ‖z k - zStar‖) atTop ≤ η * eBar / (1 - q) + δ / 2 :=
      Filter.limsup_le_of_le hcob (hev_g.mono fun k hk ↦ (hbd_k k).trans hk)
    linarith

/-! ### 2. Inexact Inner Suboptimality to Outer Error (`\label{prop:inner-gap-oracle-error}`) -/

private lemma inner_sub_nonneg_of_isMinOn_transport {n p : ℕ} {a : Fin n → ℝ} {b : Fin p → ℝ}
    {f : Matrix (Fin n) (Fin p) ℝ → ℝ} {u g v : Matrix (Fin n) (Fin p) ℝ}
    (hmin : IsMinOn f (Matrix.transportPolytope a b) u) (hu : u ∈ Matrix.transportPolytope a b)
    (hv : v ∈ Matrix.transportPolytope a b) (hg : HasGradientAt f g u) :
    0 ≤ ⟪g, v - u⟫ := by
  by_contra hneg
  push Not at hneg
  have hne : v - u ≠ 0 := fun h0 ↦ by simp [h0] at hneg
  have hnorm_pos : 0 < ‖v - u‖ := norm_pos_iff.mpr hne
  let w : ℝ → Matrix (Fin n) (Fin p) ℝ := fun t ↦ (1 - t) • u + t • v
  have hconv : Convex ℝ (Matrix.transportPolytope a b) :=
    (show Matrix.transportPolytope a b = { P | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P a b }
      from Set.ext fun _ ↦ Matrix.mem_transportPolytope) ▸
      Matrix.convex_setOf_nonneg_hasMarginals a b
  have hw_sub : ∀ t : ℝ, w t - u = t • (v - u) := fun t ↦ by
    ext i j
    simp only [w, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hw_tend : Tendsto w (𝓝[>] (0 : ℝ))
      (@nhds _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace u) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hlim0 : Tendsto (fun t : ℝ ↦ |t| * ‖v - u‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ |t| * ‖v - u‖) (𝓝 (0 : ℝ)) (𝓝 (|0| * ‖v - u‖)) :=
        (continuous_abs.mul continuous_const).tendsto 0
      simpa only [abs_zero, zero_mul] using h0.mono_left nhdsWithin_le_nhds
    filter_upwards [hlim0 (Metric.ball_mem_nhds 0 hδ)] with t ht
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (abs_nonneg t) (norm_nonneg (v - u)))] at ht
    simpa only [dist_eq_norm, hw_sub t, norm_smul, Real.norm_eq_abs] using ht
  have hlim : Tendsto (fun t : ℝ ↦ ‖w t - u‖⁻¹ * ‖f (w t) - f u - ⟪g, w t - u⟫‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (hasGradientAt_iff_tendsto.mp hg).comp hw_tend
  let c : ℝ := -⟪g, v - u⟫ / ‖v - u‖
  have hc_pos : 0 < c := div_pos (neg_pos.mpr hneg) hnorm_pos
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c ≤ ‖w t - u‖⁻¹ * ‖f (w t) - f u - ⟪g, w t - u⟫‖ := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have hw_mem : w t ∈ Matrix.transportPolytope a b :=
      hconv hu hv (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have hf_le : f u ≤ f (w t) := isMinOn_iff.mp hmin (w t) hw_mem
    have hinner : ⟪g, w t - u⟫ = t * ⟪g, v - u⟫ := by
      simp only [hw_sub t, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have habs_ge : -(t * ⟪g, v - u⟫) ≤ ‖f (w t) - f u - ⟪g, w t - u⟫‖ := by
      rw [Real.norm_eq_abs]
      exact le_trans (by linarith) (le_abs_self _)
    have hnorm_t : ‖w t - u‖ = t * ‖v - u‖ := by
      rw [hw_sub t, norm_smul, Real.norm_of_nonneg ht.1.le]
    have ht_pos : 0 < t := ht.1
    calc c = (t * ‖v - u‖)⁻¹ * (-(t * ⟪g, v - u⟫)) := by
          dsimp only [c]; field_simp [ht_pos.ne', hnorm_pos.ne']
      _ ≤ ‖w t - u‖⁻¹ * ‖f (w t) - f u - ⟪g, w t - u⟫‖ := by
          rw [hnorm_t]
          exact mul_le_mul_of_nonneg_left habs_ge (inv_nonneg.mpr (by positivity))
  have hc_le_zero : c ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev
  linarith

/-- Inexact inner suboptimality to outer error bound: given an exact inner minimizer
$P^\star \in \Pi(a, b)$ of `finiteOracleObj` and an inner feasible
coupling $\widehat{P} \in \Pi(a, b)$ with unregularized suboptimality
$\delta = f_{A, B}(\widehat{P}) - f_{A, B}(P^\star) \ge 0$, the row-barycenter error and outer
operator error $e = \widehat{G} - G$ satisfy
$\lVert m(\widehat{P}) - m(P^\star) \rVert_{L^2(\mu)} \le \sqrt{\delta / \alpha_B}$ and
$\lVert e \rVert \le 4 \sqrt{(\lambda_X + M_2(\nu)) \delta / \alpha_B}$,
where $\alpha_B = \lambda_{\min}(2B + \varepsilon I_{d_y}) \ge \varepsilon$. -/
theorem prop_inner_gap_oracle_error {n p dx dy : ℕ} [NeZero dy] {ε : ℝ} (hε : 0 < ε)
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} {b : Fin p → ℝ}
    (ha_pos : ∀ i, 0 < a i) (hb_pos : ∀ j, 0 < b j) (ha : IsWeightVec a) (hb : IsWeightVec b)
    (y : Fin p → Eucl dy) (A : Matrix (Fin dx) (Fin dy) ℝ)
    {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef)
    {PStar PHat : Matrix (Fin n) (Fin p) ℝ}
    (hPStar_mem : PStar ∈ Matrix.transportPolytope a b)
    (hPStar_min : IsMinOn (finiteOracleObj ε A B x a y) (Matrix.transportPolytope a b) PStar)
    (hPHat_mem : PHat ∈ Matrix.transportPolytope a b) :
    let α_B := minEigenvalue (ridgeMatrix B ε)
    let δ := finiteOracleObj ε A B x a y PHat - finiteOracleObj ε A B x a y PStar
    let G := WithLp.toLp 2
      ((4 : ℝ) • (A - finiteCrossMoment x a y PStar),
        (2 : ℝ) • (B - finiteSecondMoment a y PStar))
    let GHat := WithLp.toLp 2
      ((4 : ℝ) • (A - finiteCrossMoment x a y PHat),
        (2 : ℝ) • (B - finiteSecondMoment a y PHat))
    ε ≤ α_B ∧ 0 < α_B ∧ 0 ≤ δ ∧
    G = finiteSaddleOp ε x a y b (WithLp.toLp 2 (A, B)) ∧
    Real.sqrt (∑ i : Fin n, a i * ‖finiteRowMean a y PHat i - finiteRowMean a y PStar i‖ ^ 2) ≤
      Real.sqrt (δ / α_B) ∧
    ‖GHat - G‖ ≤ 4 * Real.sqrt
      ((maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)) +
        secondMoment (finiteProbMeasure y b)) * δ / α_B) := by
  intro α_B δ G GHat
  have hε_le_αB : ε ≤ α_B := by
    let _ : Nonempty (Fin dy) := Fin.pos_iff_nonempty.mp (NeZero.pos dy)
    have hC : (ridgeMatrix B ε).IsHermitian := isHermitian_ridgeMatrix hB.isHermitian ε
    rw [show α_B = minEigenvalue (ridgeMatrix B ε) by rfl, minEigenvalue_def,
      hC.spectrum_real_eq_range_eigenvalues]
    refine le_csInf (Set.range_nonempty hC.eigenvalues) ?_
    rintro _ ⟨k, rfl⟩
    let q := hC.eigenvectorBasis k
    have hCq : (ridgeMatrix B ε).toEuclideanLin q = hC.eigenvalues k • q := by
      simp [q, Matrix.toLpLin_apply, hC.mulVec_eigenvectorBasis, WithLp.toLp_smul]
    have hnorm : ‖q‖ ^ 2 = 1 := by simp [q]
    have h1 : ⟪q, (ridgeMatrix B ε).toEuclideanLin q⟫ = hC.eigenvalues k := by
      rw [hCq, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm, mul_one]
    have hone : (1 : Matrix (Fin dy) (Fin dy) ℝ).toEuclideanLin q = q := by simp
    have h2 : ⟪q, (ridgeMatrix B ε).toEuclideanLin q⟫ =
        2 * ⟪q, B.toEuclideanLin q⟫ + ε * ‖q‖ ^ 2 := by
      rw [ridgeMatrix_def, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, hone, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    rw [h1, hnorm, mul_one] at h2
    linarith [inner_toEuclideanLin_nonneg_of_posSemidef hB q]
  have hαB_pos : 0 < α_B := hε.trans_le hε_le_αB
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr (isMinOn_iff.mp hPStar_min PHat hPHat_mem)
  have hm_eq := finiteOptMean_eq_ridgeOptMap hε x ha_pos ha hb y A hB
  have hrow_eq : finiteRowMean a y PStar = finiteOptMean ε x a y b A B :=
    hm_eq.2.2.2 hPStar_mem hPStar_min
  have hG_eq : G = finiteSaddleOp ε x a y b (WithLp.toLp 2 (A, B)) := by
    have hM : finiteCrossMoment x a y PStar = finiteOptCrossMoment ε x a y b A B := by
      rw [finiteOptCrossMoment_def]
      ext r s
      simp only [finiteCrossMoment_apply, hrow_eq, finiteOptMean_def]
    have hS : finiteSecondMoment a y PStar = finiteOptSecondMoment ε x a y b A B := by
      rw [finiteOptSecondMoment_def]
      ext r s
      simp only [finiteSecondMoment_apply, hrow_eq, finiteOptMean_def]
    simp only [G, finiteSaddleOp_def, WithLp.toLp_fst, WithLp.toLp_snd, hM, hS]
  have hgrad := hasGradientAt_finiteOracleObj ε A hB.isHermitian x (fun i ↦ (ha_pos i).ne') y PStar
  have hvi := inner_sub_nonneg_of_isMinOn_transport hPStar_min hPStar_mem hPHat_mem hgrad
  have hstrong := finiteOracleObj_barycentric_strong_convexity ε A hB x ha_pos y PStar PHat
  let dsq := ∑ i : Fin n, a i * ‖finiteRowMean a y PHat i - finiteRowMean a y PStar i‖ ^ 2
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ (ha_pos i).le
  have hdsq_nn : 0 ≤ dsq := Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn i) (sq_nonneg _)
  have hdsq_le : α_B * dsq ≤ δ := by dsimp only [α_B, δ, dsq]; linarith
  have hdm_le : Real.sqrt dsq ≤ Real.sqrt (δ / α_B) :=
    Real.sqrt_le_sqrt ((le_div_iff₀' hαB_pos).mpr hdsq_le)
  have hM_bd : ‖finiteCrossMoment x a y PHat - finiteCrossMoment x a y PStar‖ ^ 2 ≤
      maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)) * dsq := by
    have h := norm_finiteCrossMoment_sub_le x ha_nn y PHat PStar
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    rwa [Real.sq_sqrt (mul_nonneg (maxEigenvalue_nonneg _) hdsq_nn)] at hsq
  have hS_bd : ‖finiteSecondMoment a y PHat - finiteSecondMoment a y PStar‖ ^ 2 ≤
      4 * secondMoment (finiteProbMeasure y b) * dsq := by
    have h := norm_finiteSecondMoment_sub_le ha_pos hb_pos y hPHat_mem hPStar_mem
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    have hrew : (2 * Real.sqrt (secondMoment (finiteProbMeasure y b)) * Real.sqrt dsq) ^ 2 =
        4 * secondMoment (finiteProbMeasure y b) * dsq := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (secondMoment_nonneg _), Real.sq_sqrt hdsq_nn]; ring
    exact hsq.trans_eq hrew
  have heA : (GHat - G).fst = (4 : ℝ) •
      (finiteCrossMoment x a y PStar - finiteCrossMoment x a y PHat) := by
    ext r s; simp [GHat, G, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have heB : (GHat - G).snd = (2 : ℝ) •
      (finiteSecondMoment a y PStar - finiteSecondMoment a y PHat) := by
    ext r s; simp [GHat, G, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have he_sq : ‖GHat - G‖ ^ 2 ≤
      16 * ((maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)) +
        secondMoment (finiteProbMeasure y b)) * δ / α_B) := by
    rw [WithLp.prod_norm_sq_eq_of_L2, heA, heB, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 4),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2), mul_pow, mul_pow,
      norm_sub_rev (finiteCrossMoment x a y PStar),
      norm_sub_rev (finiteSecondMoment a y PStar)]
    have hcomb : 16 * ‖finiteCrossMoment x a y PHat - finiteCrossMoment x a y PStar‖ ^ 2 +
        4 * ‖finiteSecondMoment a y PHat - finiteSecondMoment a y PStar‖ ^ 2 ≤
        16 * ((maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)) +
          secondMoment (finiteProbMeasure y b)) * dsq) := by
      linarith
    have hmul_div : dsq ≤ δ / α_B := (le_div_iff₀' hαB_pos).mpr hdsq_le
    have hmom_nn : 0 ≤ maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)) +
        secondMoment (finiteProbMeasure y b) :=
      add_nonneg (maxEigenvalue_nonneg _) (secondMoment_nonneg _)
    calc 4 ^ 2 * ‖finiteCrossMoment x a y PHat - finiteCrossMoment x a y PStar‖ ^ 2 +
          2 ^ 2 * ‖finiteSecondMoment a y PHat - finiteSecondMoment a y PStar‖ ^ 2
        ≤ 16 * ((maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)) +
            secondMoment (finiteProbMeasure y b)) * dsq) := by linarith
      _ ≤ 16 * ((maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)) +
            secondMoment (finiteProbMeasure y b)) * (δ / α_B)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul_div hmom_nn) (by norm_num)
      _ = 16 * ((maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)) +
            secondMoment (finiteProbMeasure y b)) * δ / α_B) := by ring
  have he_bd : ‖GHat - G‖ ≤ 4 * Real.sqrt
      ((maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)) +
        secondMoment (finiteProbMeasure y b)) * δ / α_B) := by
    have hsqrt := Real.sqrt_le_sqrt he_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num),
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsqrt
  exact ⟨hε_le_αB, hαB_pos, hδ_nn, hG_eq, hdm_le, he_bd⟩

/-! ### 3. Concrete Non-Vacuity Witness in $\mathbb{R}^2$ ($n = 2, p = 4$) -/

/-- Non-degenerate $2 \times 4$ witness in $\mathbb{R}^2$ jointly verifying `thm_convergence`,
`prop_inner_gap_oracle_error`, and zero barycentric weak IGW cost $\mathrm{wIGW}_{\mathrm{bar}}(\mu,
\nu) = 0$ on a strict 1-to-2 mean-preserving refinement. -/
theorem finite_convergence_and_zero_wigw_witness :
    let x : Fin 2 → Eucl 2 := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let a : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let y : Fin 4 → Eucl 2 :=
      ![WithLp.toLp 2 ![1, 1 / 2], WithLp.toLp 2 ![1, -(1 / 2)],
        WithLp.toLp 2 ![1 / 2, 1], WithLp.toLp 2 ![-(1 / 2), 1]]
    let b : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    let μ := finiteProbMeasure x a
    let ν := finiteProbMeasure y b
    let ε : ℝ := 2
    let α := finiteMonotoneModulus ε x a
    let L := finiteLipConst ε x a y b
    let η := α / L ^ 2
    let q := Real.sqrt (1 - 2 * η * α + η ^ 2 * L ^ 2)
    secondMomentMatrix μ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    maxEigenvalue (secondMomentMatrix μ) = 1 / 2 ∧
    2 * maxEigenvalue (secondMomentMatrix μ) < ε ∧
    wigw μ ν = 0 ∧
    0 < α ∧ α ≤ L ∧ 0 < η ∧ η < 2 * α / L ^ 2 ∧ 0 ≤ q ∧ q < 1 ∧
    (∃ zStar : MatrixProd 2 2,
      GameTheory.IsVariationalInequalitySol (outerBallSet μ ν) (finiteSaddleOp ε x a y b) zStar ∧
      (∀ k : ℕ, ‖(projOuterBallSet μ ν ∘ fun w ↦ w - η • finiteSaddleOp ε x a y b w)^[k] 0 -
        zStar‖ ≤ q ^ k * ‖(0 : MatrixProd 2 2) - zStar‖)) ∧
    (∃ (PStar PHat : Matrix (Fin 2) (Fin 4) ℝ),
      PStar ∈ Matrix.transportPolytope a b ∧
      IsMinOn (finiteOracleObj ε 1 0 x a y) (Matrix.transportPolytope a b) PStar ∧
      PHat ∈ Matrix.transportPolytope a b ∧
      finiteOracleObj ε 1 0 x a y PStar < finiteOracleObj ε 1 0 x a y PHat) := by
  intro x a y b μ ν ε α L η q
  have ha_pos : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hb_pos : ∀ j, 0 < b j := fun j ↦ by fin_cases j <;> norm_num [b]
  have ha : IsWeightVec a :=
    ⟨fun i ↦ (ha_pos i).le, by rw [Fin.sum_univ_two]; norm_num [a]⟩
  have hb : IsWeightVec b :=
    ⟨fun j ↦ (hb_pos j).le, by rw [Fin.sum_univ_four]; norm_num [b]⟩
  let _ := isProbabilityMeasure_finiteProbMeasure x ha
  let _ := isProbabilityMeasure_finiteProbMeasure y hb
  have hS_eq : secondMomentMatrix μ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [secondMomentMatrix_finiteProbMeasure x (fun i ↦ (ha_pos i).le)]
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecOuter_apply, Matrix.one_apply, smul_eq_mul,
      Fin.sum_univ_two]
    fin_cases r <;> fin_cases s <;> norm_num [x, a]
  have hlam_eq : maxEigenvalue (secondMomentMatrix μ) = 1 / 2 := by
    rw [hS_eq, maxEigenvalue_def]
    have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Eucl 2) := by
      ext v r
      rw [toEuclideanCLM_apply_eq_toEuclideanLin]
      fin_cases r <;> simp
    have hid_norm : ‖ContinuousLinearMap.id ℝ (Eucl 2)‖ = 1 :=
      ContinuousLinearMap.norm_id
    rw [hclm, norm_smul, hid_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hε_gt : 2 * maxEigenvalue (secondMomentMatrix μ) < ε := by
    rw [hlam_eq]; norm_num [ε]
  let P₀ : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1 / 4, 1 / 4, 0, 0], ![0, 0, 1 / 4, 1 / 4]]
  have hP₀_mem : P₀ ∈ Matrix.transportPolytope a b := by
    rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [P₀]
    · fin_cases i <;> simp [Fin.sum_univ_four, P₀, a] <;> norm_num
    · fin_cases j <;> simp [Fin.sum_univ_two, P₀, b]
  have hm₀_eq : ∀ i, finiteRowMean a y P₀ i = x i := fun i ↦ by
    ext s; fin_cases i <;> fin_cases s <;>
    simp [finiteRowMean_apply, Fin.sum_univ_four, P₀, a, y, x] <;> norm_num
  have hwigw_zero : wigw μ ν = 0 := by
    let π₀ := discreteCouplingMeasure x y (fun i j ↦ P₀ i j)
    have hP₀_cpl : IsDiscreteCoupling a b (fun i j ↦ P₀ i j) := by
      rwa [isDiscreteCoupling_iff, ← Matrix.hasMarginals_def, ← Matrix.mem_transportPolytope]
    have hπ₀_cpl := isCoupling_discreteCouplingMeasure x y hP₀_cpl
    have hcond : ∀ i, condMeanMap π₀ (x i) = x i := fun i ↦ by
      have hinj : Function.Injective x := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · rfl
        · have h0 := congrArg (fun v : Eucl 2 ↦ v 0) hij; norm_num [x] at h0
        · have h0 := congrArg (fun v : Eucl 2 ↦ v 0) hij; norm_num [x] at h0
        · rfl
      rw [(condMeanMap_discreteCouplingMeasure_eq x ha_pos ha hb y hP₀_mem).2 hinj i, hm₀_eq i]
    have hsq_zero : wigwSq μ ν = 0 := by
      have hμ2 := memLp_id_two_finiteProbMeasure x ha
      have hν2 := memLp_id_two_finiteProbMeasure y hb
      have hnonneg : 0 ≤ wigwSq μ ν := wigwSq_nonneg μ ν
      have hle0 : wigwSq μ ν ≤ 0 := by
        rw [wigwSq_def]
        obtain ⟨_, m₀, _, hm₀_ae, _⟩ := condMeanMap_mem_admissibleMapSet hν2 hπ₀_cpl
        have hint_cond : Integrable (fun p : Eucl 2 × Eucl 2 ↦
            (⟪p.1, p.2⟫ - ⟪condMeanMap π₀ p.1, condMeanMap π₀ p.2⟫) ^ 2) (μ.prod μ) := by
          refine (integrable_wigwLpObj hμ2 m₀).congr ?_
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm₀_ae,
            Measure.quasiMeasurePreserving_snd.ae hm₀_ae] with p hp1 hp2
          simp only [hp1, hp2]
          rfl
        have hcost0 : wigwMapObj μ (condMeanMap π₀) = 0 := by
          rw [wigwMapObj_def, integral_prod _ hint_cond]
          have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ (ha_pos i).le
          rw [integral_finiteProbMeasure x ha_nn]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [integral_finiteProbMeasure x ha_nn]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i' _ ↦ ?_)
          rw [smul_eq_mul, hcond i, hcond i', sub_self, sq_eq_zero_iff.mpr rfl, mul_zero]
        have hbdd : BddBelow ((fun π : Measure (Eucl 2 × Eucl 2) ↦
            wigwMapObj μ (condMeanMap π)) '' { π | TauCeti.IsCoupling π μ ν }) := by
          refine ⟨0, ?_⟩
          rintro _ ⟨π, _, rfl⟩
          dsimp only
          rw [wigwMapObj_def]
          exact integral_nonneg fun _ ↦ sq_nonneg _
        exact csInf_le hbdd ⟨π₀, hπ₀_cpl, hcost0⟩
      exact le_antisymm hle0 hnonneg
    rw [wigw_def, hsq_zero, Real.sqrt_zero]
  obtain ⟨_, _, _, hα_pos, hα_le_L, _, _, zStar, hzStar_vi, _, hconv_thm⟩ :=
    thm_convergence x ha_pos hb_pos ha hb y hε_gt
  have hη_pos : 0 < η := div_pos hα_pos (sq_pos_of_pos (lt_of_lt_of_le hα_pos hα_le_L))
  have hη_lt : η < 2 * α / L ^ 2 := by
    have hL2 : 0 < L ^ 2 := sq_pos_of_pos (lt_of_lt_of_le hα_pos hα_le_L)
    exact div_lt_div_of_pos_right (by linarith) hL2
  obtain ⟨_, _, _, htraj⟩ := hconv_thm hη_pos hη_lt
  let T : MatrixProd 2 2 → MatrixProd 2 2 :=
    projOuterBallSet μ ν ∘ fun w ↦ w - η • finiteSaddleOp ε x a y b w
  have hT_rec : ∀ k : ℕ, T^[k + 1] 0 =
      projOuterBallSet μ ν (T^[k] 0 - η • (finiteSaddleOp ε x a y b (T^[k] 0) +
        (0 : MatrixProd 2 2))) := fun k ↦ by
    rw [Function.iterate_succ_apply', add_zero]; rfl
  obtain ⟨_, hzero_err, _, _⟩ :=
    htraj (z := fun k ↦ T^[k] 0) (e := fun _ ↦ (0 : MatrixProd 2 2))
      (zero_mem_outerBallSet μ ν) hT_rec
  obtain ⟨PStar, hPStar_mem, hPStar_min, _⟩ :=
    exists_isMinOn_finiteOracleObj ε 1 0 x ha hb y
  let P_prod : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j ↦ a i * b j
  have hP_prod_mem : P_prod ∈ Matrix.transportPolytope a b := by
    rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def]
    exact ⟨fun i j ↦ mul_nonneg (ha.nonneg i) (hb.nonneg j),
      fun i ↦ by simp [P_prod, ← Finset.mul_sum, hb.sum_eq_one],
      fun j ↦ by simp [P_prod, ← Finset.sum_mul, ha.sum_eq_one]⟩
  have hstrict : finiteOracleObj ε 1 0 x a y PStar < finiteOracleObj ε 1 0 x a y P_prod := by
    have hle : finiteOracleObj ε 1 0 x a y PStar ≤ finiteOracleObj ε 1 0 x a y P₀ :=
      isMinOn_iff.mp hPStar_min P₀ hP₀_mem
    have hcost_simp : ∀ m x₀ : Eucl 2,
        ⟪m, (ridgeMatrix 0 ε).toEuclideanLin m⟫ -
          4 * ⟪m, (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ.toEuclideanLin x₀⟫ =
        ε * ‖m‖ ^ 2 - 4 * ⟪m, x₀⟫ := fun m x₀ ↦ by
      have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin m = m := by simp
      have honeT : ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).toEuclideanLin x₀ = x₀ := by simp
      rw [ridgeMatrix_def, smul_zero, zero_add, map_smul, LinearMap.smul_apply,
        hone, real_inner_smul_right, real_inner_self_eq_norm_sq, honeT]
    have hP₀_val : finiteOracleObj ε 1 0 x a y P₀ = -2 := by
      rw [finiteOracleObj_eq_sum, Fin.sum_univ_two, hm₀_eq 0, hm₀_eq 1, hcost_simp, hcost_simp]
      have hx0 : ‖x 0‖ ^ 2 = 1 := by
        rw [eucl_norm_sq_eq_sum, Fin.sum_univ_two]; norm_num [x]
      have hx1 : ‖x 1‖ ^ 2 = 1 := by
        rw [eucl_norm_sq_eq_sum, Fin.sum_univ_two]; norm_num [x]
      rw [hx0, hx1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx0, hx1]
      norm_num [a, ε]
    let m_mid : Eucl 2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
    have hprod_mean : ∀ i, finiteRowMean a y P_prod i = m_mid := fun i ↦ by
      ext s; fin_cases i <;> fin_cases s <;>
      simp [finiteRowMean_apply, Fin.sum_univ_four, P_prod, a, b, y, m_mid] <;> norm_num
    have hprod_val : finiteOracleObj ε 1 0 x a y P_prod = -1 := by
      rw [finiteOracleObj_eq_sum, Fin.sum_univ_two, hprod_mean 0, hprod_mean 1,
        hcost_simp, hcost_simp]
      have hm_sq : ‖m_mid‖ ^ 2 = 1 / 2 := by
        rw [eucl_norm_sq_eq_sum, Fin.sum_univ_two]; norm_num [m_mid]
      have hip0 : ⟪m_mid, x 0⟫ = 1 / 2 := by
        rw [eucl_inner_eq_sum, Fin.sum_univ_two]; norm_num [m_mid, x]
      have hip1 : ⟪m_mid, x 1⟫ = 1 / 2 := by
        rw [eucl_inner_eq_sum, Fin.sum_univ_two]; norm_num [m_mid, x]
      rw [hm_sq, hip0, hip1]
      norm_num [a, ε]
    linarith
  exact ⟨hS_eq, hlam_eq, hε_gt, hwigw_zero, hα_pos, hα_le_L, hη_pos, hη_lt,
    Real.sqrt_nonneg _, (hconv_thm hη_pos hη_lt).2.1,
    ⟨zStar, hzStar_vi, fun k ↦ hzero_err (fun _ ↦ rfl) k⟩,
    ⟨PStar, P_prod, hPStar_mem, hPStar_min, hP_prod_mem, hstrict⟩⟩

end Papers.arxiv_2608_25145

end
