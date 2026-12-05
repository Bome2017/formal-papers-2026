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

public import Papers.arxiv_2604_24037.CoveringNumbers.Core

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Sharpness Counterexamples for Appendix C.2.2–C.2.4 Covering Bounds

This module formalizes compiled counterexamples on genuine carriers documenting five
mathematical discrepancies in Appendix C.2.2–C.2.4 of arXiv:2604.24037v1, in Lean with
standard Lean axioms:

1. **Lagrangian exponents and outer cube (`LLMlimit.tex`, lines 3696, 3824, 3828):**
   `counterexample_uncubed_exponent_bound` disproves any bound of the uncubed
   $R^{1/3}/\varepsilon^2$ form at $K = 1, B = 1$.
2. **Literal infinite tail product collapse (`LLMlimit.tex`, lines 3694, 3976):**
   `counterexample_literal_infinite_product_collapses` shows $\prod_{j=k+1}^\infty \gamma = 0$
   for $\gamma \in (0, 1)$, whereas the union MLP class has strictly positive covering entropy
   at $\varepsilon = \gamma / 3$.
3. **Union class without tail decay (`LLMlimit.tex`, line 3841):**
   `counterexample_union_without_tail_decay_sign_flip` (isometric sign-flip layers) and
   `counterexample_union_without_tail_decay_dyadic` ($M_{3k} = 0$ layers achieving arbitrarily
   large covering numbers) show uniform tail control is necessary to cover $\bigcup_{K \ge 1}
   \mathcal{F}_K$.
4. **MLP spectral norm vs. $(2,\infty)$-norm (`LLMlimit.tex`, lines 3909–3915):**
   `counterexample_mlp_identity_without_sqrt_n` shows $\|D\|_2 = n > \sqrt{n} =
   \|D^\top I_n^\top\|_{2,\infty}$ for $D = \mathbf{1}_n \mathbf{1}_n^\top$, $n \ge 2$.
5. **Transformer normalization (`LLMlimit.tex`, lines 4034, 4075, 4150):**
   `counterexample_transformer_id_normOp_unbounded` and
   `counterexample_transformer_discontinuous_normOp` show that sublinearity
   $\|\Pi_{\mathrm{norm}}(A)\|_* \le \|A\|_*$ alone ensures neither unit-ball boundedness nor
   $1$-Lipschitzness.

## Main declarations

- `Papers.«arxiv-2604.24037».counterexample_uncubed_exponent_bound`
- `Papers.«arxiv-2604.24037».counterexample_literal_infinite_product_collapses`
- `Papers.«arxiv-2604.24037».counterexample_union_without_tail_decay_sign_flip`
- `Papers.«arxiv-2604.24037».counterexample_union_without_tail_decay_dyadic`
- `Papers.«arxiv-2604.24037».counterexample_mlp_identity_without_sqrt_n`
- `Papers.«arxiv-2604.24037».counterexample_transformer_id_normOp_unbounded`
- `Papers.«arxiv-2604.24037».counterexample_transformer_discontinuous_normOp`

## Source correspondence

- Appendix C.2.2–C.2.4 (`LLMlimit.tex`, lines 3694–4155).
-/

@[expose] public section

noncomputable section

open Filter Real Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2604_24037

private def unitBatch1 : BatchAct 1 1 := fun _ ↦ WithLp.toLp 2 fun _ ↦ 1

private lemma norm_unitBatch1 : ‖unitBatch1‖ = 1 := by
  have hsq : ‖unitBatch1 0‖ ^ 2 = 1 := by simp [unitBatch1, EuclideanSpace.norm_sq_eq]
  have h1 : ‖unitBatch1 0‖ = 1 := by nlinarith [norm_nonneg (unitBatch1 0)]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i; exact h1.le)
    (h1 ▸ norm_le_pi_norm unitBatch1 0)

private lemma coord0_abs_le_norm (A : BatchAct 1 1) : |(A 0).ofLp 0| ≤ ‖A‖ := by
  have hsq : ‖A 0‖ ^ 2 = |(A 0).ofLp 0| ^ 2 := by simp [EuclideanSpace.norm_sq_eq, sq_abs]
  exact ((sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq.symm).le.trans (norm_le_pi_norm A 0)

private lemma matrixTwoOneNorm_const1 (c : ℝ) :
    matrixTwoOneNorm (Matrix.of fun _ _ : Fin 1 ↦ c) = |c| := by
  have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ c)‖ ^ 2 = |c| ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, sq_abs]
  rw [matrixTwoOneNorm_def]
  simpa using (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

private lemma card_cover_ge_of_spaced_points {ℱ : Set (BatchAct 1 1 → BatchAct 1 1)}
    {Z_sample : Fin 1 → BatchAct 1 1} {C : Finset (BatchAct 1 1 → BatchAct 1 1)}
    {P : ℕ} {x₀ step ε : ℝ} (hstep : 2 * ε < step)
    (hC : IsExternalEmpiricalNet ℱ ε Z_sample C)
    (hpts : ∀ t : Fin (P + 1), ∃ f ∈ ℱ, (f (Z_sample 0) 0).ofLp 0 = x₀ + (t.val : ℝ) * step) :
    P + 1 ≤ C.card := by
  by_contra hlt; push Not at hlt
  have hpick : ∀ t : Fin (P + 1), ∃ g : C,
      |(x₀ + (t.val : ℝ) * step) - (g.1 (Z_sample 0) 0).ofLp 0| ≤ ε := fun t ↦ by
    obtain ⟨f, hf, hfx⟩ := hpts t; obtain ⟨g, hgC, herr⟩ := hC f hf
    exact ⟨⟨g, hgC⟩, by simpa [hfx] using
      (coord0_abs_le_norm (f (Z_sample 0) - g (Z_sample 0))).trans (herr 0)⟩
  choose gMap hgMap using hpick
  obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt gMap (by simpa using hlt)
  wlog hlt_t : t₁ < t₂ generalizing t₁ t₂
  · exact this t₂ t₁ hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt_t) hne.symm)
  have hlt_r : (t₁.val : ℝ) + 1 ≤ (t₂.val : ℝ) := by
    exact_mod_cast (show t₁.val + 1 ≤ t₂.val from hlt_t)
  have hdiff1 : (1 : ℝ) ≤ (t₂.val : ℝ) - (t₁.val : ℝ) := by linarith
  have h1 := hgMap t₁; have h2 := hgMap t₂; rw [heq] at h1
  have hgap : ((t₂.val : ℝ) - (t₁.val : ℝ)) * step ≤ 2 * ε := by
    linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, (abs_le.mp h2).1, (abs_le.mp h2).2]
  have hstep_pos : 0 ≤ step := by have := (abs_nonneg _).trans (hgMap 0); linarith
  nlinarith

/-- **Counterexample C1 (Homogeneity and outer cube at $K = 1, B = 1$).** -/
theorem counterexample_uncubed_exponent_bound :
    ∃ (spec : LayerStability 1 1 1 1) (Z_sample : Fin 1 → BatchAct 1 1),
      ‖Z_sample 0‖ = 1 ∧ (∀ k W Ŵ, spec.M₁ k W Ŵ = 1 ∧ spec.M₂ k 0 W Ŵ = 1) ∧
      ¬∃ C₀ : ℝ, ∀ (R ε : ℝ), 0 < R → 0 < ε →
        ∀ C : Finset (BatchAct 1 1 → BatchAct 1 1),
          IsExternalEmpiricalNet (finiteDepthClass spec.T (fun _ _ ↦ R) 1) ε Z_sample C →
          Real.log (C.card : ℝ) ≤ C₀ * (R ^ (1 / 3 : ℝ) / ε ^ 2) := by
  let spec : LayerStability 1 1 1 1 :=
    { T := fun _ Z W ↦ mulRightAct Z (W 0), g := fun _ Z ↦ Z, M₁ := fun _ _ _ ↦ 1,
      M₂ := fun _ _ _ _ ↦ 1, M₃ := fun _ W ↦ matrixSpectralNorm (W 0),
      param_stab := fun _ Z W Ŵ ↦ by simp [← mulRightAct_sub_right],
      input_stab := fun _ Z Z' W ↦ by
        rw [← mulRightAct_sub_left]; exact norm_mulRightAct_le_spectralNorm _ _ }
  let Z_sample : Fin 1 → BatchAct 1 1 := fun _ ↦ unitBatch1
  refine ⟨spec, Z_sample, norm_unitBatch1, fun _ _ _ ↦ ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨C₀, hC₀⟩
  let a : ℝ := max (Real.exp 1 + 1) (C₀ + 1)
  have hexp_pos := Real.exp_pos 1
  have hexp_le : Real.exp 1 ≤ a := by linarith [le_max_left (Real.exp 1 + 1) (C₀ + 1)]
  have ha1 : 1 < a := by linarith [le_max_left (Real.exp 1 + 1) (C₀ + 1)]
  have ha_pos : 0 < a := by linarith
  let R : ℝ := a ^ 6
  let ε : ℝ := a ^ 3
  have hR : 0 < R := by positivity
  have hε : 0 < ε := by positivity
  obtain ⟨C, hCne, hCcov, _⟩ := foundation_model_finite_depth_covering Nat.one_pos Nat.one_pos
    spec 1 (B_Z := fun _ _ ↦ 1) (B_W := fun _ _ ↦ R) (M₁ := fun _ ↦ 1) (M₂ := fun _ _ ↦ 1)
    (M₃ := fun _ ↦ R) (fun _ _ _ ↦ zero_le_one) (fun _ _ _ ↦ hR.le) (fun _ _ ↦ zero_le_one)
    (fun _ _ _ ↦ zero_le_one) (fun _ _ ↦ hR.le) Z_sample
    (fun k hk _ _ _ j ↦ by
      have hk0 : k = 0 := by omega
      subst hk0; fin_cases j; simp [spec, Z_sample, norm_unitBatch1])
    (fun _ _ W _ hW _ ↦ ⟨le_rfl, fun _ ↦ ⟨zero_le_one, le_rfl⟩,
      (matrixSpectralNorm_le_twoOneNorm (W 0)).trans (hW 0)⟩) hε
  have hcard_ge : R / ε ≤ (C.card : ℝ) := by
    by_contra hlt; push Not at hlt
    have hP_pos : (0 : ℝ) < C.card := by exact_mod_cast hCne.card_pos
    have hstep : 2 * ε < 2 * R / (C.card : ℝ) := (lt_div_iff₀ hP_pos).mpr (by
      have := (lt_div_iff₀ hε).mp hlt; linarith)
    have hge := card_cover_ge_of_spaced_points (P := C.card) (x₀ := -R) hstep hCcov.2 fun t ↦ by
      let xt : ℝ := -R + (t.val : ℝ) * (2 * R / (C.card : ℝ))
      have ht_le : (t.val : ℝ) ≤ C.card := by exact_mod_cast Nat.le_of_lt_succ t.isLt
      have hxt_abs : |xt| ≤ R := abs_le.mpr ⟨le_add_of_nonneg_right (by positivity), by
        have : (t.val : ℝ) * (2 * R / (C.card : ℝ)) ≤ 2 * R := by
          rw [mul_div_assoc', div_le_iff₀ hP_pos]; nlinarith
        linarith⟩
      let Wx : ℕ → LayerBlocks 1 1 1 := fun _ _ ↦ Matrix.of fun _ _ ↦ xt
      refine ⟨fun Z ↦ evalLayers spec.T 1 Z Wx,
        ⟨Wx, fun _ _ _ ↦ by simpa [Wx, matrixTwoOneNorm_const1] using hxt_abs, rfl⟩, ?_⟩
      simp [evalLayers_succ, evalLayers_zero, spec, mulRightAct_apply, Wx, Z_sample, unitBatch1,
        Matrix.mulVec, dotProduct, xt]
    omega
  have hupper := hC₀ R ε hR hε C hCcov.2
  have hR_div_ε : R / ε = a ^ 3 := by dsimp [R, ε]; field_simp [ha_pos.ne']
  have hR_rpow : R ^ (1 / 3 : ℝ) = a ^ 2 := by
    dsimp [R]; rw [← Real.rpow_natCast a 6, ← Real.rpow_mul ha_pos.le]; norm_num
  have hlog_ge : 3 ≤ Real.log (C.card : ℝ) := by
    have hlog_a : 1 ≤ Real.log a := by simpa using Real.log_le_log hexp_pos hexp_le
    have hlog_a3 : 3 ≤ Real.log (a ^ 3) := by rw [Real.log_pow]; push_cast; linarith
    exact hlog_a3.trans (Real.log_le_log (by positivity) (hR_div_ε ▸ hcard_ge))
  have hrhs_lt : C₀ * (R ^ (1 / 3 : ℝ) / ε ^ 2) < 1 := by
    rw [hR_rpow, show a ^ 2 / ε ^ 2 = 1 / a ^ 4 by dsimp [ε]; field_simp [ha_pos.ne']]
    have hC₀_lt : C₀ < a := by have : C₀ + 1 ≤ a := le_max_right _ _; linarith
    calc C₀ * (1 / a ^ 4) ≤ a * (1 / a ^ 4) := mul_le_mul_of_nonneg_right hC₀_lt.le (by positivity)
      _ = 1 / a ^ 3 := by field_simp [ha_pos.ne']
      _ < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  linarith

/-- **Counterexample C2 (Literal infinite tail product $\prod_{j=k+1}^\infty \gamma = 0$).** -/
theorem counterexample_literal_infinite_product_collapses {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∀ k : ℕ, Tendsto (fun K ↦ ∏ _j ∈ Finset.Ico (k + 1) K, γ) atTop (𝓝 0)) ∧
    ∃ (T_mlp : ℕ → BatchAct 1 1 → LayerBlocks 2 1 1 → BatchAct 1 1)
      (Z_sample : Fin 1 → BatchAct 1 1), ‖Z_sample 0‖ ≤ 1 ∧
      ∀ C : Finset (BatchAct 1 1 → BatchAct 1 1),
        IsExternalEmpiricalNet (infiniteDepthUnionClass T_mlp (fun _ _ ↦ Real.sqrt γ))
          (γ / 3) Z_sample C → Real.log 2 ≤ Real.log (C.card : ℝ) := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hshift : Tendsto (fun m ↦ ∏ _j ∈ Finset.Ico (k + 1) (m + (k + 1)), γ) atTop (𝓝 0) := by
      simpa [Finset.prod_const, Nat.card_Ico] using tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1
    exact (tendsto_add_atTop_iff_nat (k + 1)).mp hshift
  · let T_mlp : ℕ → BatchAct 1 1 → LayerBlocks 2 1 1 → BatchAct 1 1 :=
      fun _ Z W ↦ mulRightAct (batchElemAct relu (mulRightAct Z (W 1))) (W 0)
    let Z_sample : Fin 1 → BatchAct 1 1 := fun _ ↦ unitBatch1
    refine ⟨T_mlp, Z_sample, norm_unitBatch1.le, fun C hC ↦ ?_⟩
    have hge := card_cover_ge_of_spaced_points (P := 1) (x₀ := 0) (step := γ) (by linarith) hC
      fun t ↦ by
        fin_cases t
        · exact ⟨fun Z ↦ evalLayers T_mlp 1 Z 0,
            Set.mem_iUnion₂.mpr ⟨1, le_rfl, 0, fun _ _ _ ↦ by simp, rfl⟩,
            by simp [evalLayers_succ, evalLayers_zero, T_mlp, mulRightAct_apply]⟩
        · let Wγ : ℕ → LayerBlocks 2 1 1 := fun _ _ ↦ Matrix.of fun _ _ ↦ Real.sqrt γ
          exact ⟨fun Z ↦ evalLayers T_mlp 1 Z Wγ, Set.mem_iUnion₂.mpr ⟨1, le_rfl, Wγ,
            fun _ _ _ ↦ by simp [Wγ, matrixTwoOneNorm_const1, abs_of_nonneg (Real.sqrt_nonneg γ)],
            rfl⟩, by simp [evalLayers_succ, evalLayers_zero, T_mlp, Wγ, Z_sample, unitBatch1,
              mulRightAct_apply, batchElemAct_apply, relu_def, Matrix.mulVec, dotProduct,
              Real.mul_self_sqrt hγ0.le]⟩
    exact Real.log_le_log two_pos (by exact_mod_cast hge)

/-- **Counterexample C3a (Union class without tail decay: sign-flip isometry).** -/
theorem counterexample_union_without_tail_decay_sign_flip :
    ∃ (spec : LayerStability 1 1 1 1) (Z_sample : Fin 1 → BatchAct 1 1),
      (∀ K, finiteDepthComplexity 1 (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ _ ↦ 0)
        (fun _ ↦ 1) K = 0) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ C : Finset (BatchAct 1 1 → BatchAct 1 1),
        IsExternalEmpiricalNet (infiniteDepthUnionClass spec.T (fun _ _ ↦ 0)) ε Z_sample C →
        Real.log 2 ≤ Real.log (C.card : ℝ) := by
  let spec : LayerStability 1 1 1 1 :=
    { T := fun _ Z _ ↦ -Z, g := fun _ Z ↦ Z, M₁ := fun _ _ _ ↦ 1, M₂ := fun _ _ _ _ ↦ 0,
      M₃ := fun _ _ ↦ 1, param_stab := by simp,
      input_stab := fun _ Z Z' _ ↦ by rw [neg_sub_neg, norm_sub_rev, one_mul] }
  let Z_sample : Fin 1 → BatchAct 1 1 := fun _ ↦ unitBatch1
  refine ⟨spec, Z_sample, fun K ↦ by simp [finiteDepthComplexity_def], fun ε _ hε1 C hC ↦ ?_⟩
  have hge := card_cover_ge_of_spaced_points (P := 1) (x₀ := -1) (step := 2) (by linarith) hC
    fun t ↦ by
      fin_cases t
      · exact ⟨fun Z ↦ evalLayers spec.T 1 Z 0, Set.mem_iUnion₂.mpr ⟨1, le_rfl, 0, by simp, rfl⟩,
          by simp [evalLayers_succ, evalLayers_zero, spec, Z_sample, unitBatch1]⟩
      · exact ⟨fun Z ↦ evalLayers spec.T 2 Z 0, Set.mem_iUnion₂.mpr ⟨2, by omega, 0, by simp, rfl⟩,
          by simp [evalLayers_succ, evalLayers_zero, spec, Z_sample, unitBatch1]; norm_num⟩
  exact Real.log_le_log two_pos (by exact_mod_cast hge)

/-- **Counterexample C3b (Union class without tail decay: $M_{3k} = 0$, unbounded entropy).** -/
theorem counterexample_union_without_tail_decay_dyadic :
    ∃ (spec : LayerStability 1 1 1 1) (Z_sample : Fin 1 → BatchAct 1 1),
      (∀ k Z Z' W, spec.M₃ k W = 0 ∧ ‖spec.T k Z W - spec.T k Z' W‖ = 0) ∧
      (∀ K, finiteDepthComplexity 1 (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ _ ↦ 0)
        (fun _ ↦ 0) K = 0) ∧
      ∀ (q : ℕ) (ε : ℝ), 0 < ε → 2 * ε * (2 : ℝ) ^ q < 1 →
        ∀ C : Finset (BatchAct 1 1 → BatchAct 1 1),
          IsExternalEmpiricalNet (infiniteDepthUnionClass spec.T (fun _ _ ↦ 0)) ε Z_sample C →
          2 ^ q + 1 ≤ C.card := by
  let dyad : ℕ → ℝ := fun k ↦
    if (Nat.unpair k).1 ≤ 2 ^ (Nat.unpair k).2 then
      ((Nat.unpair k).1 : ℝ) / (2 : ℝ) ^ (Nat.unpair k).2
    else 0
  let spec : LayerStability 1 1 1 1 :=
    { T := fun k _ _ _ ↦ WithLp.toLp 2 fun _ ↦ dyad k, g := fun _ Z ↦ Z, M₁ := fun _ _ _ ↦ 1,
      M₂ := fun _ _ _ _ ↦ 0, M₃ := fun _ _ ↦ 0, param_stab := by simp, input_stab := by simp }
  let Z_sample : Fin 1 → BatchAct 1 1 := fun _ ↦ unitBatch1
  refine ⟨spec, Z_sample, fun _ _ _ _ ↦ ⟨rfl, by simp [spec]⟩,
    fun K ↦ by simp [finiteDepthComplexity_def], fun q ε _ h2ε C hC ↦ ?_⟩
  have hstep : 2 * ε < 1 / (2 : ℝ) ^ q := (lt_div_iff₀ (by positivity)).mpr h2ε
  exact card_cover_ge_of_spaced_points (P := 2 ^ q) (x₀ := 0) hstep hC fun p ↦ by
    let k := Nat.pair p.val q
    have hp_le : p.val ≤ 2 ^ q := Nat.le_of_lt_succ p.isLt
    exact ⟨fun Z ↦ evalLayers spec.T (k + 1) Z 0,
      Set.mem_iUnion₂.mpr ⟨k + 1, by omega, 0, by simp, rfl⟩,
      by simp [evalLayers_succ, spec, dyad, k, hp_le, div_eq_mul_inv]⟩

/-- **Counterexample C4 (MLP spectral norm vs. $(2,\infty)$-norm for $n \ge 2$).** For
$D = \mathbf{1}_n \mathbf{1}_n^\top \in \mathbb{R}^{n \times n}$,
$\|D\|_2 = n > \sqrt{n} = \|D^\top I_n^\top\|_{2,\infty}$. -/
theorem counterexample_mlp_identity_without_sqrt_n {n : ℕ} (hn : 2 ≤ n) :
    let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
    let IdAct : BatchAct n n := fun i ↦ WithLp.toLp 2 fun j ↦ if i = j then 1 else 0
    ‖mulRightAct IdAct D‖ = Real.sqrt (n : ℝ) ∧
    (n : ℝ) ≤ matrixSpectralNorm D ∧
    ‖mulRightAct IdAct D‖ < matrixSpectralNorm D := by
  intro D IdAct
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmul_row : ∀ i : Fin n, ‖mulRightAct IdAct D i‖ = Real.sqrt (n : ℝ) := fun i ↦ by
    have hsq : ‖mulRightAct IdAct D i‖ ^ 2 = (n : ℝ) := by
      rw [mulRightAct_apply, EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ j : Fin n, (Dᵀ.mulVec (IdAct i).ofLp) j = 1 := fun j ↦ by
        simp [D, IdAct, Matrix.mulVec, dotProduct]
      simp [hcoord]
    have := congr_arg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at this
  have hnorm_id : ‖mulRightAct IdAct D‖ = Real.sqrt (n : ℝ) := le_antisymm
    ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ (hmul_row i).le)
    ((hmul_row ⟨0, by omega⟩) ▸ norm_le_pi_norm (mulRightAct IdAct D) ⟨0, by omega⟩)
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ 1
  have hones_norm : ‖ones‖ = Real.sqrt (n : ℝ) := by
    have hsq : ‖ones‖ ^ 2 = (n : ℝ) := by simp [ones, EuclideanSpace.norm_sq_eq]
    simpa [Real.sqrt_sq (norm_nonneg _)] using congr_arg Real.sqrt hsq
  have hDones : WithLp.toLp 2 (D.mulVec ones.ofLp) = (n : ℝ) • ones := by
    ext i; simp [D, ones, Matrix.mulVec, dotProduct]
  have hspec_ge : (n : ℝ) ≤ matrixSpectralNorm D := by
    have hbd := norm_toLp_mulVec_le_spectralNorm D ones
    rw [hDones, norm_smul, Real.norm_of_nonneg hn_pos.le, hones_norm] at hbd
    exact le_of_mul_le_mul_right hbd (Real.sqrt_pos.mpr hn_pos)
  have hlt : Real.sqrt (n : ℝ) < (n : ℝ) := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq : (Real.sqrt (n : ℝ)) ^ 2 < (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]; nlinarith
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  exact ⟨hnorm_id, hspec_ge, by linarith⟩

/-- **Counterexample C5a (Sublinear normalization $\Pi_{\mathrm{norm}} = \mathrm{id}$ fails
unit-ball boundedness).** -/
theorem counterexample_transformer_id_normOp_unbounded :
    let normOp : BatchAct 1 1 → BatchAct 1 1 := id
    (∀ A, ‖normOp A‖ ≤ ‖A‖) ∧ ¬∀ A, ‖normOp A‖ ≤ 1 := by
  refine ⟨fun _ ↦ le_rfl, fun h ↦ ?_⟩
  have h2 := h ((2 : ℝ) • unitBatch1)
  rw [id, norm_smul, Real.norm_of_nonneg zero_le_two, norm_unitBatch1, mul_one] at h2
  linarith

/-- **Counterexample C5b (Sublinear unit-ball-bounded $\Pi_{\mathrm{norm}}$ can still be
discontinuous, violating $1$-Lipschitzness).** -/
theorem counterexample_transformer_discontinuous_normOp :
    let normOp : BatchAct 1 1 → BatchAct 1 1 := fun A ↦ if ‖A‖ ≤ 1 then A else 0
    (∀ A, ‖normOp A‖ ≤ ‖A‖ ∧ ‖normOp A‖ ≤ 1) ∧
    ∃ A B : BatchAct 1 1, ‖A - B‖ = (1 : ℝ) / 10 ∧ ‖normOp A - normOp B‖ = 1 := by
  intro normOp
  refine ⟨fun A ↦ by dsimp only [normOp]; split_ifs with h <;> [exact ⟨le_rfl, h⟩;
    exact ⟨by simp, by simp⟩], unitBatch1, ((11 : ℝ) / 10) • unitBatch1, ?_, ?_⟩
  · have hsub : unitBatch1 - ((11 : ℝ) / 10) • unitBatch1 = (-(1 : ℝ) / 10) • unitBatch1 := by
      ext i j; simp [unitBatch1]; ring
    rw [hsub, norm_smul, norm_unitBatch1, mul_one, Real.norm_eq_abs]; norm_num
  · have hA : ‖unitBatch1‖ ≤ 1 := norm_unitBatch1.le
    have hB : ¬‖((11 : ℝ) / 10) • unitBatch1‖ ≤ 1 := by
      rw [norm_smul, norm_unitBatch1, mul_one, Real.norm_of_nonneg (by norm_num)]; norm_num
    simp [normOp, hB, norm_unitBatch1]

end Papers.arxiv_2604_24037
