module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Hofgard, Asaf Cohen, Mathieu
   Laurière, "Operator Learning for Families of Finite-State Mean-Field Games",
   arXiv:2602.13169 (v1), https://arxiv.org/abs/2602.13169v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13169.ReLURademacher

import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Expected Excess-Risk Generalization Bounds for ReLU Networks

This module formalizes the vector-valued and scalar $O(n^{-1/(d + 3)} \log n)$ expected
excess-risk generalization bounds for clamped and bounded approximate empirical risk minimizers
over $\mathcal{NN}(W, L, K)$ on $[0, 1]^d$ in Lean with standard axioms for `arXiv:2602.13169v1`.

## Main declarations

- `Papers.arxiv_2602_13169.integrable_populationSqRisk_clamped`: joint measurability and
  integrability of the clamped population squared risk over i.i.d. samples.
- `Papers.arxiv_2602_13169.jiao_generalization_vector`,
  `Papers.arxiv_2602_13169.jiao_generalization_vector_boundedDepth`: vector-valued
  generalization guarantees for coordinatewise clamped approximate ERMs under balanced weight
  scaling $K = \Theta(n^{(d + 1)/(2d + 6)})$ (fixed depth $L$ and uniform over bounded depths
  $2\lceil\log d\rceil + 2 \le L \le c_L (2\lceil\log d\rceil + 3)$).
- `Papers.arxiv_2602_13169.jiao_generalization_unregularized`,
  `Papers.arxiv_2602_13169.jiao_generalization_unregularized_boundedDepth`,
  `Papers.arxiv_2602_13169.jiao_generalization_unregularized_canonicalDepth`,
  `Papers.arxiv_2602_13169.jiao_generalization_unregularized_of_bdd`: scalar specializations
  for clamped approximate ERMs (general fixed $L$, uniform bounded-depth regime, canonical depth
  $L = 2\lceil\log d\rceil + 3 = O(\log d)$ with $\widetilde{C}$ independent of any free $L$,
  and unclamped corollary when the ERM is bounded in $[-B, B]$ on $[0, 1]^d$).

Note on depth dependence: for arbitrary fixed depth $L$, layer-by-layer Rademacher contraction
peeling (`absEmpiricalRademacherComplexity_nnEvalSet_le`, Lemma 4.3 of Jiao, Wang, and Yang
2023) contributes a factor $2^L$ to $\widetilde{C}$. Fixing the canonical logarithmic depth
$L = 2\lceil\log d\rceil + 3$ (`jiao_generalization_unregularized_canonicalDepth`, as in Theorem
4.1 of Jiao, Wang, and Yang 2023) or bounding $L \le c_L (2\lceil\log d\rceil + 3)$
(`*_boundedDepth`) removes any unbounded external depth parameter $L$ from $\widetilde{C}$.

## Source correspondence

- Section 4 (`prop:jiao-generalization-unregularized`, Eq. `eqn:trained-erm`, expected excess-risk
  bound): `jiao_generalization_unregularized`, `jiao_generalization_unregularized_canonicalDepth`,
  `jiao_generalization_unregularized_boundedDepth`, `jiao_generalization_unregularized_of_bdd`.
- Appendix E.2 (`Proof of Corollary 4.5`): `jiao_generalization_vector`,
  `jiao_generalization_vector_boundedDepth`.

## Formalization Notes

In `arXiv:2602.13169v1`, Proposition 4.4 (`prop:jiao-generalization-unregularized`) cites Theorem
4.1 of Jiao, Wang, and Yang (2023) with $K = \mathcal{O}(n^{(d + 1)/(2d + 6)})$ and states the
expected excess-risk bound directly for unclipped $\widehat{\Psi}_n \in \mathcal{NN}(W, L, K)$:
1. Reading $K = \mathcal{O}(n^{(d + 1)/(2d + 6)})$ merely as an upper bound (for instance $K = 1$)
   prevents approximation error from decaying: for $\Phi(x) = 2 x_0$ under the uniform measure on
   $[0, 1]^d$, every $\Psi \in \mathcal{NN}(W, L, 1)$ has squared $L^2$ risk at least $1 / 32$.
   The weight budget therefore requires two-sided scaling
   $c_1 n^{(d + 1)/(2d + 6)} \le K \le c_2 n^{(d + 1)/(2d + 6)}$.
2. Without post-training output clamping $\pi_B$ onto $[-B, B]$ (as applied in Theorem 4.1 of
   Jiao, Wang, and Yang (2023)), functions in $\mathcal{NN}(W, L, K)$ can attain amplitude $O(K)$
   with $K \to \infty$, allowing an $\varepsilon_{\mathrm{opt}}$-approximate empirical risk
   minimizer on $[0, 1]^d$ to incur non-vanishing expected excess risk bounded away from zero for
   all $n \ge 2$. Proposition 4.4 is formalized for the clamped estimator
   $\pi_B \circ \widehat{\Psi}_n$ (`jiao_generalization_unregularized`), with the unclipped case
   recovered whenever $|\widehat{\Psi}_n(x)| \le B$ on $[0, 1]^d$
   (`jiao_generalization_unregularized_of_bdd`), and both counterexamples are proved in
   `Papers.arxiv_2602_13169.ReLUGeneralizationCounterexamples`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2602_13169

open NeuralNetwork (relu)

private def projUnitCube {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ := fun i ↦ max 0 (min (x i) 1)

private theorem projUnitCube_mem_unitCube {d : ℕ} (x : Fin d → ℝ) :
    projUnitCube x ∈ unitCube d := fun _ ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_right _ 1)⟩

private theorem projUnitCube_eq_of_mem {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    projUnitCube x = x := by
  ext i; exact (max_eq_right ((hx i).1.trans (by simp [(hx i).2]))).trans (min_eq_left (hx i).2)

private theorem clamp01_eq_clampScalar (t : ℝ) :
    max 0 (min t 1) = clampScalar (1 / 2) (t - 1 / 2) + 1 / 2 := by
  cases le_total t 1 with
  | inl hle =>
    rw [min_eq_left hle]
    cases le_total 0 t with
    | inl hge =>
      rw [max_eq_right hge, clampScalar_eq_self (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
    | inr hle0 =>
      rw [max_eq_left hle0]; change 0 = max (-(1 / 2 : ℝ)) (min (t - 1 / 2) (1 / 2)) + 1 / 2
      rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
  | inr hge1 =>
    rw [min_eq_right hge1, max_eq_right zero_le_one]
    change 1 = max (-(1 / 2 : ℝ)) (min (t - 1 / 2) (1 / 2)) + 1 / 2
    rw [min_eq_right (by linarith), max_eq_right (by norm_num)]; ring

private theorem abs_projUnitCube_sub_le {d : ℕ} (x y : Fin d → ℝ) (i : Fin d) :
    |projUnitCube x i - projUnitCube y i| ≤ |x i - y i| := by
  dsimp only [projUnitCube]
  rw [clamp01_eq_clampScalar (x i), clamp01_eq_clampScalar (y i), add_sub_add_right_eq_sub]
  simpa [sub_sub_sub_cancel_right] using
    abs_clampScalar_sub_clampScalar_le (1 / 2) (x i - 1 / 2) (y i - 1 / 2)

private theorem continuous_ext_on_unitCube {d : ℕ} {B : ℝ} (hB : 0 < B) {g : (Fin d → ℝ) → ℝ}
    (hlip : ∀ x ∈ unitCube d, ∀ y ∈ unitCube d,
      |g x - g y| ≤ B * Finset.univ.fold max 0 (fun i ↦ |x i - y i|)) :
    Continuous (fun x ↦ g (projUnitCube x)) := by
  rw [Metric.continuous_iff]; intro x ε hε
  refine ⟨ε / (B + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
  have hfold : Finset.univ.fold max 0 (fun i ↦ |projUnitCube y i - projUnitCube x i|) ≤
      ε / (B + 1) := (fold_max_zero_le_iff _ _).mpr ⟨by positivity, fun i ↦
    (abs_projUnitCube_sub_le y x i).trans
      ((Real.dist_eq (y i) (x i)).symm.le.trans ((dist_le_pi_dist y x i).trans hy.le))⟩
  rw [Real.dist_eq]
  exact (hlip _ (projUnitCube_mem_unitCube y) _ (projUnitCube_mem_unitCube x)).trans_lt
    ((mul_le_mul_of_nonneg_left hfold hB.le).trans_lt
      ((mul_lt_mul_of_pos_right (lt_add_one B) (div_pos hε (by linarith))).trans_eq
        (mul_div_cancel₀ ε (by linarith))))

theorem ofLp_clampEuclidean_apply {k₂ : ℕ} (B : ℝ) (z : EuclideanSpace ℝ (Fin k₂))
    (r : Fin k₂) : (WithLp.ofLp (clampEuclidean B z)) r = clampScalar B ((WithLp.ofLp z) r) := rfl

theorem continuous_clampEuclidean {k₂ : ℕ} (B : ℝ) :
    Continuous (clampEuclidean B : EuclideanSpace ℝ (Fin k₂) → EuclideanSpace ℝ (Fin k₂)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    (lipschitzWith_clampScalar B).continuous.comp
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)))

theorem inv_sqrt_nat_eq_rpow (n : ℕ) :
    (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ) ^ (-(1 : ℝ) / 2) :=
  (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg n)]; push_cast; norm_num
    exact (Real.rpow_neg_one (n : ℝ)).symm)

theorem integrable_populationSqRisk_clamped {d m L n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {ρ : Measure (Fin d → ℝ)} [IsProbabilityMeasure ρ]
    {Φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin m)} (hΦ_meas : Measurable Φ)
    (hΦ_bdd : ∀ᵐ x ∂ρ, ∀ r : Fin m, |(WithLp.ofLp (Φ x)) r| ≤ B)
    {Ψ_hat : (Fin n → (Fin d → ℝ)) → ReLUNetwork d m L}
    (hmeas : AEStronglyMeasurable
      (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (Ψ_hat p.1).eval p.2)
      ((Measure.pi fun _ : Fin n ↦ ρ).prod ρ)) :
    Integrable (fun S ↦ populationSqRisk
        (fun x ↦ clampEuclidean B ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x))) Φ ρ)
      (Measure.pi fun _ : Fin n ↦ ρ) := by
  let μn := Measure.pi (fun _ : Fin n ↦ ρ)
  let g_prod (p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ)) : ℝ :=
    ‖clampEuclidean B (WithLp.toLp 2 ((Ψ_hat p.1).eval p.2)) - Φ p.2‖ ^ 2
  have hc1 : Continuous (fun v : Fin m → ℝ ↦ clampEuclidean B (WithLp.toLp 2 v)) :=
    (continuous_clampEuclidean B).comp (PiLp.continuous_toLp 2 _)
  have ha1 : AEStronglyMeasurable
      (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦
        clampEuclidean B (WithLp.toLp 2 ((Ψ_hat p.1).eval p.2)) - Φ p.2) (μn.prod ρ) :=
    (hc1.comp_aestronglyMeasurable hmeas).sub (hΦ_meas.comp measurable_snd).aestronglyMeasurable
  have hg_int : Integrable g_prod (μn.prod ρ) := by
    refine Integrable.of_bound ((continuous_norm.pow 2).comp_aestronglyMeasurable ha1)
      ((m : ℝ) * (2 * B) ^ 2) ?_
    have hprod_ae : ∀ᵐ p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ∂(μn.prod ρ),
        ∀ r : Fin m, |(WithLp.ofLp (Φ p.2)) r| ≤ B :=
      Measure.quasiMeasurePreserving_snd.ae hΦ_bdd
    filter_upwards [hprod_ae] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
    calc ∑ r : Fin m,
            ‖(clampEuclidean B (WithLp.toLp 2 ((Ψ_hat p.1).eval p.2)) - Φ p.2).ofLp r‖ ^ 2
        ≤ ∑ _r : Fin m, (2 * B) ^ 2 := Finset.sum_le_sum fun r _ ↦ by
          rw [Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_nonneg (mul_nonneg zero_le_two hB)]
          change |clampScalar B ((Ψ_hat p.1).eval p.2 r) - (WithLp.ofLp (Φ p.2)) r| ≤ 2 * B
          exact (abs_sub _ _).trans
            (by linarith [abs_clampScalar_le hB ((Ψ_hat p.1).eval p.2 r), hp r])
      _ = (m : ℝ) * (2 * B) ^ 2 := by simp
  exact hg_int.integral_prod_left

private theorem extract_coord_net {d m L : ℕ} (Ψ : ReLUNetwork d m L) (r : Fin m) :
    ∃ Ψ_r : ReLUNetwork d 1 L, Ψ_r.width = Ψ.width ∧ Ψ_r.weightNormProd ≤ Ψ.weightNormProd ∧
      ∀ x, Ψ_r.eval x 0 = Ψ.eval x r := by
  let Ψ_r : ReLUNetwork d 1 L :=
    { hiddenWidths := Ψ.hiddenWidths, weights := Ψ.weights, biases := Ψ.biases,
      outWeight := fun _ col ↦ Ψ.outWeight r col }
  have hhid : ∀ (j : Fin (L + 1)) (x : Fin d → ℝ), Ψ_r.evalHidden j x = Ψ.evalHidden j x := by
    intro j x; induction j using Fin.induction with
    | zero => rfl
    | succ s ih =>
      ext q; change relu ((∑ col, Ψ.weights s q col * Ψ_r.evalHidden s.castSucc x col) + _) = _
      rw [ih]; rfl
  have hout : Ψ_r.outRowNorm ≤ Ψ.outRowNorm := by
    rw [ReLUNetwork.outRowNorm_def, Ψ.outRowNorm_def]
    exact (fold_max_zero_le_iff _ _).mpr
      ⟨fold_max_zero_nonneg _ _, fun _ ↦ le_fold_max_zero (fun q ↦ ∑ c, |Ψ.outWeight q c|) r⟩
  refine ⟨Ψ_r, rfl, ?_, fun x ↦ ?_⟩
  · rw [ReLUNetwork.weightNormProd_def, Ψ.weightNormProd_def]
    exact mul_le_mul_of_nonneg_right hout
      (Finset.prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_right _ 1))
  · rw [ReLUNetwork.eval_apply, ReLUNetwork.eval_apply, hhid (Fin.last L) x]

private theorem jiao_generalization_vector_le_max {d : ℕ} (hd : 1 ≤ d) (m L_max : ℕ)
    {B c₁ c₂ : ℝ} (hB : 0 < B) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ c_W > 0, ∃ C_tilde > 0,
      ∀ {L : ℕ}, 2 * ⌈Real.log (d : ℝ)⌉₊ + 2 ≤ L → L ≤ L_max →
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {K : ℝ}, c₁ * (n : ℝ) ^ (((d : ℝ) + 1) / (2 * (d : ℝ) + 6)) ≤ K →
        K ≤ c₂ * (n : ℝ) ^ (((d : ℝ) + 1) / (2 * (d : ℝ) + 6)) →
      ∀ {W : ℕ}, (m : ℝ) * (c_W * K ^ ((2 * (d : ℝ) + 1) / (2 * (d : ℝ) + 2))) ≤ (W : ℝ) →
      ∀ (ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ρ], ρ (unitCube d)ᶜ = 0 →
      ∀ {Φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin m)},
        (∀ x ∈ unitCube d, ∀ r : Fin m, |(WithLp.ofLp (Φ x)) r| ≤ B) →
        (∀ x ∈ unitCube d, ∀ y ∈ unitCube d, ∀ r : Fin m,
          |(WithLp.ofLp (Φ x)) r - (WithLp.ofLp (Φ y)) r| ≤
            B * Finset.univ.fold max 0 (fun i ↦ |x i - y i|)) →
      ∀ {ε_opt : ℝ}, 0 ≤ ε_opt →
      ∀ {Ψ_hat : (Fin n → (Fin d → ℝ)) → ReLUNetwork d m L},
        AEStronglyMeasurable
          (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (Ψ_hat p.1).eval p.2)
          ((Measure.pi fun _ : Fin n ↦ ρ).prod ρ) →
        (∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ ρ),
          IsApproxERM W K ε_opt (fun i ↦ (S i, Φ (S i))) (Ψ_hat S)) →
        (∫ S, populationSqRisk
            (fun x ↦ clampEuclidean B ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x))) Φ ρ
            ∂Measure.pi (fun _ : Fin n ↦ ρ)) - ε_opt ≤
          C_tilde * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) * Real.log (n : ℝ) := by
  obtain ⟨c_app, hc_app, C_app, hC_app, happ⟩ := jiao_approx_bound_vector hd m
  let α : ℝ := (2 * (d : ℝ) + 1) / (2 * (d : ℝ) + 2)
  let β : ℝ := ((d : ℝ) + 1) / (2 * (d : ℝ) + 6)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  let K_min : ℝ := c₁ * (2 : ℝ) ^ β
  have hK_min_pos : 0 < K_min := by dsimp [K_min]; positivity
  let c_W : ℝ := c_app * max 1 (B ^ (-α)) + (K_min ^ α)⁻¹
  let C_app_part : ℝ := ((m : ℝ) + 1) * max
    ((B * C_app * B ^ ((1 : ℝ) / ((d : ℝ) + 1))) ^ 2 * c₁ ^ (-(2 : ℝ) / ((d : ℝ) + 1)))
    (B ^ 2 * (B / c₁) ^ ((2 : ℝ) / ((d : ℝ) + 1)))
  let C_gen_part : ℝ :=
    ((m : ℝ) + 1) * 8 * B * (2 : ℝ) ^ L_max * c₂ *
      Real.sqrt (2 * Real.log (4 * ((d : ℝ) + 1)))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_tilde : ℝ := (C_app_part + C_gen_part) / Real.log 2
  have hC_app_pos : 0 < C_app_part := by dsimp [C_app_part]; positivity
  have hC_gen_pos : 0 < C_gen_part := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlog_pos : 0 < Real.log (4 * ((d : ℝ) + 1)) := Real.log_pos (by linarith)
    have hsq : 0 < Real.sqrt (2 * Real.log (4 * ((d : ℝ) + 1))) :=
      Real.sqrt_pos.mpr (mul_pos zero_lt_two hlog_pos)
    have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
    dsimp [C_gen_part]; positivity
  refine ⟨c_W, by dsimp [c_W]; positivity, C_tilde,
    div_pos (add_pos hC_app_pos hC_gen_pos) hlog2_pos, ?_⟩
  intro L hL hL_max n hn K hK_lo hK_hi W hW ρ _ hρ Φ hΦ_bdd hΦ_lip ε_opt hε_opt Ψ_hat hmeas herm
  have hn_pos : 0 < n := by omega
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hK_ge_min : K_min ≤ K :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) hn_ge2 hβ_pos.le) hc₁.le).trans
      hK_lo
  have hK_pos : 0 < K := lt_of_lt_of_le hK_min_pos hK_ge_min
  let μn := Measure.pi (fun _ : Fin n ↦ ρ)
  let Φ_ext (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin m) := Φ (projUnitCube x)
  have hΦ_ext_cont : ∀ r : Fin m, Continuous (fun x ↦ (WithLp.ofLp (Φ_ext x)) r) := fun r ↦
    continuous_ext_on_unitCube hB (fun x hx y hy ↦ hΦ_lip x hx y hy r)
  have hΦ_ext_full : Continuous Φ_ext :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi hΦ_ext_cont)
  have hΦ_ext_bdd : ∀ x : Fin d → ℝ, ∀ r : Fin m, |(WithLp.ofLp (Φ_ext x)) r| ≤ B := fun x r ↦
    hΦ_bdd _ (projUnitCube_mem_unitCube x) r
  have hΦ_ae : Φ_ext =ᵐ[ρ] Φ := (ae_mem_unitCube hρ).mono fun x hx ↦ by
    dsimp [Φ_ext]; rw [projUnitCube_eq_of_mem hx]
  have hex_star : ∃ Ψ_star : ReLUNetwork d m L, InNNClass Ψ_star W K ∧
      populationSqRisk (fun x ↦ Ψ_star.evalEuclidean (WithLp.toLp 2 x)) Φ_ext ρ ≤
        C_app_part * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) := by
    by_cases hKB : B ≤ K
    · have hunit : ∀ r : Fin m,
          InUnitLipschitzBall d (fun x ↦ B⁻¹ * (WithLp.ofLp (Φ_ext x)) r) := fun r ↦ by
        rw [inUnitLipschitzBall_def]; refine ⟨fun x _ ↦ ?_, fun x hx y hy ↦ ?_⟩
        · rw [abs_mul, abs_of_pos (inv_pos.mpr hB)]
          exact (inv_mul_le_iff₀ hB).mpr (by rw [mul_one]; exact hΦ_ext_bdd x r)
        · rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hB)]; refine (inv_mul_le_iff₀ hB).mpr ?_
          dsimp only [Φ_ext]; rw [projUnitCube_eq_of_mem hx, projUnitCube_eq_of_mem hy]
          exact hΦ_lip x hx y hy r
      have hW_scaled : (m : ℝ) * (c_app * (K / B) ^ α + 1) ≤ (W : ℝ) := by
        have h1 : (K / B) ^ α ≤ max 1 (B ^ (-α)) * K ^ α := by
          rw [div_eq_mul_inv, Real.mul_rpow hK_pos.le (inv_nonneg.mpr hB.le),
            Real.inv_rpow hB.le, ← Real.rpow_neg hB.le, mul_comm (K ^ α)]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        have h2 : 1 ≤ (K_min ^ α)⁻¹ * K ^ α := (one_le_inv_mul₀ (by positivity)).mpr
          (Real.rpow_le_rpow hK_min_pos.le hK_ge_min hα_pos.le)
        have h3 : c_app * (K / B) ^ α + 1 ≤ c_W * K ^ α := by
          dsimp only [c_W]; rw [add_mul, mul_assoc]
          exact add_le_add (mul_le_mul_of_nonneg_left h1 hc_app.le) h2
        exact (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg m)).trans hW
      obtain ⟨Ψ₀, hΨ₀_in, hΨ₀_err⟩ := happ ((one_le_div hB).mpr hKB) hW_scaled hL hunit
      let Ψ_star := Ψ₀.scaleOutput B
      rw [inNNClass_def] at hΨ₀_in
      refine ⟨Ψ_star, ⟨by rw [Ψ₀.scaleOutput_width]; exact hΨ₀_in.1, ?_⟩, ?_⟩
      · rw [Ψ₀.scaleOutput_weightNormProd, abs_of_pos hB]
        exact (mul_le_mul_of_nonneg_left hΨ₀_in.2 hB.le).trans_eq (mul_div_cancel₀ K hB.ne')
      · set err1 : ℝ :=
          B * C_app * B ^ ((1 : ℝ) / ((d : ℝ) + 1)) * K ^ (-(1 : ℝ) / ((d : ℝ) + 1))
        have herr_pt : ∀ x ∈ unitCube d,
            ‖Ψ_star.evalEuclidean (WithLp.toLp 2 x) - Φ_ext x‖ ^ 2 ≤ (m : ℝ) * err1 ^ 2 := by
          intro x hx; rw [EuclideanSpace.norm_sq_eq]
          calc ∑ r : Fin m, ‖(Ψ_star.evalEuclidean (WithLp.toLp 2 x) - Φ_ext x).ofLp r‖ ^ 2
              ≤ ∑ _r : Fin m, err1 ^ 2 := Finset.sum_le_sum fun r _ ↦ by
                rw [Real.norm_eq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                change |Ψ_star.eval x r - (WithLp.ofLp (Φ_ext x)) r| ≤ err1
                have hsc : Ψ_star.eval x r = B * Ψ₀.eval x r := by
                  change (Ψ₀.scaleOutput B).eval x r = _; rw [Ψ₀.scaleOutput_eval]; rfl
                rw [abs_sub_comm, hsc, show (WithLp.ofLp (Φ_ext x)) r - B * Ψ₀.eval x r =
                  B * (B⁻¹ * (WithLp.ofLp (Φ_ext x)) r - Ψ₀.eval x r) by field_simp [hB.ne'],
                  abs_mul, abs_of_pos hB]
                refine (mul_le_mul_of_nonneg_left (hΨ₀_err x hx r) hB.le).trans_eq ?_
                have hB_inv : (K / B) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) =
                    K ^ (-(1 : ℝ) / ((d : ℝ) + 1)) * B ^ ((1 : ℝ) / ((d : ℝ) + 1)) := by
                  rw [div_eq_mul_inv, Real.mul_rpow hK_pos.le (inv_nonneg.mpr hB.le),
                    Real.inv_rpow hB.le, ← Real.rpow_neg hB.le,
                    show -(-(1 : ℝ) / ((d : ℝ) + 1)) = (1 : ℝ) / ((d : ℝ) + 1) by ring]
                rw [hB_inv]; dsimp only [err1]; ring
            _ = (m : ℝ) * err1 ^ 2 := by simp
        have hint_star : Integrable
            (fun x ↦ ‖Ψ_star.evalEuclidean (WithLp.toLp 2 x) - Φ_ext x‖ ^ 2) ρ :=
          Integrable.of_bound ((continuous_norm.comp
            ((Ψ_star.continuous_evalEuclidean.comp (PiLp.continuous_toLp 2 _)).sub
              hΦ_ext_full)).pow 2).aestronglyMeasurable ((m : ℝ) * err1 ^ 2)
            ((ae_mem_unitCube hρ).mono fun x hx ↦
              (Real.norm_of_nonneg (sq_nonneg _)).trans_le (herr_pt x hx))
        have hK_pow : K ^ (-(2 : ℝ) / ((d : ℝ) + 1)) ≤
            c₁ ^ (-(2 : ℝ) / ((d : ℝ) + 1)) * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) := by
          refine (Real.rpow_le_rpow_of_nonpos (by positivity) hK_lo
            (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))).trans_eq ?_
          rw [Real.mul_rpow hc₁.le (by positivity), ← Real.rpow_mul (Nat.cast_nonneg n)]
          congr 2
          have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
          have hd3 : (d : ℝ) + 3 ≠ 0 := by positivity
          change (((d : ℝ) + 1) / (2 * (d : ℝ) + 6)) * (-(2 : ℝ) / ((d : ℝ) + 1)) =
            -(1 : ℝ) / ((d : ℝ) + 3)
          rw [show (2 * (d : ℝ) + 6) = 2 * ((d : ℝ) + 3) by ring]; field_simp [hd1, hd3]
        have herr_sq : err1 ^ 2 = (B * C_app * B ^ ((1 : ℝ) / ((d : ℝ) + 1))) ^ 2 *
            K ^ (-(2 : ℝ) / ((d : ℝ) + 1)) := by
          dsimp only [err1]; rw [mul_pow, ← Real.rpow_natCast (K ^ _), ← Real.rpow_mul hK_pos.le]
          congr 2; push_cast; ring
        rw [populationSqRisk_def]
        calc (∫ x, ‖Ψ_star.evalEuclidean (WithLp.toLp 2 x) - Φ_ext x‖ ^ 2 ∂ρ)
            ≤ (m : ℝ) * err1 ^ 2 := (integral_mono_ae hint_star (integrable_const _)
                ((ae_mem_unitCube hρ).mono herr_pt)).trans_eq (by simp)
          _ ≤ ((m : ℝ) + 1) * ((B * C_app * B ^ ((1 : ℝ) / ((d : ℝ) + 1))) ^ 2 *
                (c₁ ^ (-(2 : ℝ) / ((d : ℝ) + 1)) * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)))) := by
              rw [herr_sq]; exact mul_le_mul (by linarith)
                (mul_le_mul_of_nonneg_left hK_pow (sq_nonneg _)) (by positivity) (by positivity)
          _ ≤ C_app_part * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) := by
              have hmax := mul_le_mul_of_nonneg_right (le_max_left
                ((B * C_app * B ^ ((1 : ℝ) / ((d : ℝ) + 1))) ^ 2 *
                  c₁ ^ (-(2 : ℝ) / ((d : ℝ) + 1)))
                (B ^ 2 * (B / c₁) ^ ((2 : ℝ) / ((d : ℝ) + 1))))
                (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 : ℝ) / ((d : ℝ) + 3)))
              have hmul := mul_le_mul_of_nonneg_left hmax (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
              refine le_trans (le_of_eq (by ring)) (hmul.trans_eq ?_)
              dsimp [C_app_part]; ring
    · push Not at hKB
      refine ⟨zeroNetwork d m L, zeroNetwork_inNNClass d m L W hK_pos.le, ?_⟩
      have herr_pt : ∀ x : Fin d → ℝ,
          ‖(zeroNetwork d m L).evalEuclidean (WithLp.toLp 2 x) - Φ_ext x‖ ^ 2 ≤
            (m : ℝ) * B ^ 2 := fun x ↦ by
        rw [zeroNetwork_evalEuclidean, zero_sub, norm_neg, EuclideanSpace.norm_sq_eq]
        calc ∑ r : Fin m, ‖(WithLp.ofLp (Φ_ext x)) r‖ ^ 2
            ≤ ∑ _r : Fin m, B ^ 2 := Finset.sum_le_sum fun r _ ↦ by
              rw [Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_nonneg hB.le]; exact hΦ_ext_bdd x r
          _ = (m : ℝ) * B ^ 2 := by simp
      have hint_zero : Integrable
          (fun x ↦ ‖(zeroNetwork d m L).evalEuclidean (WithLp.toLp 2 x) - Φ_ext x‖ ^ 2) ρ :=
        Integrable.of_bound ((continuous_norm.comp
          (((zeroNetwork d m L).continuous_evalEuclidean.comp (PiLp.continuous_toLp 2 _)).sub
            hΦ_ext_full)).pow 2).aestronglyMeasurable ((m : ℝ) * B ^ 2)
          (ae_of_all ρ fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (herr_pt x))
      have hn_low : 1 ≤ (B / c₁) ^ ((2 : ℝ) / ((d : ℝ) + 1)) *
          (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) := by
        have hpow := Real.rpow_le_rpow (by positivity)
          ((le_div_iff₀' hc₁).mpr (hK_lo.trans hKB.le))
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) / ((d : ℝ) + 1))
        rw [← Real.rpow_mul (Nat.cast_nonneg n)] at hpow
        have hexp : β * ((2 : ℝ) / ((d : ℝ) + 1)) = (1 : ℝ) / ((d : ℝ) + 3) := by
          dsimp only [β]; have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
          have hd3 : (d : ℝ) + 3 ≠ 0 := by positivity
          rw [show (2 * (d : ℝ) + 6) = 2 * ((d : ℝ) + 3) by ring]; field_simp [hd1, hd3]
        rw [hexp] at hpow
        have hmul := mul_le_mul_of_nonneg_right hpow
          (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 : ℝ) / ((d : ℝ) + 3)))
        rw [mul_comm ((n : ℝ) ^ _), ← Real.rpow_add (by positivity)] at hmul
        have hzero : -(1 : ℝ) / ((d : ℝ) + 3) + (1 : ℝ) / ((d : ℝ) + 3) = 0 := by ring
        rwa [hzero, Real.rpow_zero] at hmul
      rw [populationSqRisk_def]
      calc (∫ x, ‖(zeroNetwork d m L).evalEuclidean (WithLp.toLp 2 x) - Φ_ext x‖ ^ 2 ∂ρ)
          ≤ (m : ℝ) * B ^ 2 :=
            (integral_mono hint_zero (integrable_const _) herr_pt).trans_eq (by simp)
        _ ≤ ((m : ℝ) + 1) * ((B ^ 2 * (B / c₁) ^ ((2 : ℝ) / ((d : ℝ) + 1))) *
              (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3))) := by
            have h1 := mul_le_mul (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
              (le_mul_of_one_le_right (sq_nonneg B) hn_low) (by positivity) (by positivity)
            exact h1.trans_eq (by ring)
        _ ≤ C_app_part * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) := by
            have hmax := mul_le_mul_of_nonneg_right (le_max_right
              ((B * C_app * B ^ ((1 : ℝ) / ((d : ℝ) + 1))) ^ 2 *
                c₁ ^ (-(2 : ℝ) / ((d : ℝ) + 1)))
              (B ^ 2 * (B / c₁) ^ ((2 : ℝ) / ((d : ℝ) + 1))))
              (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 : ℝ) / ((d : ℝ) + 3)))
            exact (mul_le_mul_of_nonneg_left hmax (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)).trans_eq
              (by dsimp [C_app_part]; ring)
  obtain ⟨Ψ_star, hΨ_star_in, hΨ_star_risk⟩ := hex_star
  let f_star (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin m) := Ψ_star.evalEuclidean (WithLp.toLp 2 x)
  let f_hat (S : Fin n → (Fin d → ℝ)) (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin m) :=
    clampEuclidean B ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x))
  have hpop_eq_ext : ∀ S, populationSqRisk (f_hat S) Φ ρ = populationSqRisk (f_hat S) Φ_ext ρ :=
    fun S ↦ integral_congr_ae (hΦ_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hint_pop := integrable_populationSqRisk_clamped hB.le hΦ_ext_full.measurable
    (ae_of_all ρ hΦ_ext_bdd) hmeas
  let 𝒢_r (r : Fin m) := clampedSqLossSet d B (fun x ↦ (WithLp.ofLp (Φ_ext x)) r) W L K
  have hf_star_int : Integrable (fun x ↦ ‖f_star x - Φ_ext x‖ ^ 2) ρ := by
    refine Integrable.of_bound ((continuous_norm.comp
      ((Ψ_star.continuous_evalEuclidean.comp (PiLp.continuous_toLp 2 _)).sub
        hΦ_ext_full)).pow 2).aestronglyMeasurable ((m : ℝ) * (K + B) ^ 2) ?_
    filter_upwards [ae_mem_unitCube hρ] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
    calc ∑ r : Fin m, ‖(f_star x - Φ_ext x).ofLp r‖ ^ 2
        ≤ ∑ _r : Fin m, (K + B) ^ 2 := Finset.sum_le_sum fun r _ ↦ by
          rw [Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_nonneg (add_nonneg hK_pos.le hB.le)]
          rw [inNNClass_def] at hΨ_star_in
          exact (abs_sub (Ψ_star.eval x r) ((WithLp.ofLp (Φ_ext x)) r)).trans (add_le_add
            ((Ψ_star.abs_eval_le_weightNormProd_of_abs_le_one
              (fun q ↦ abs_le_one_of_mem_unitCube hx q) r).trans hΨ_star_in.2)
            (hΦ_ext_bdd x r))
      _ = (m : ℝ) * (K + B) ^ 2 := by simp
  have hae_bound : ∀ᵐ S ∂μn, populationSqRisk (f_hat S) Φ_ext ρ ≤
      empiricalSqRisk f_star Φ_ext S +
        (∑ r : Fin m, ProbabilityTheory.empiricalSupExcess ρ ((-·) '' 𝒢_r r) S) + ε_opt := by
    filter_upwards [ae_mem_unitCube_pi hρ, herm] with S hS_cube hS_erm
    rw [isApproxERM_def] at hS_erm
    have hemp_eq : ∀ f, empiricalSqRisk f Φ S = empiricalSqRisk f Φ_ext S := fun f ↦ by
      simp only [empiricalSqRisk_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Φ_ext]; rw [projUnitCube_eq_of_mem (hS_cube i)]
    have hclamp_emp : empiricalSqRisk (f_hat S) Φ_ext S ≤
        empiricalSqRisk f_star Φ_ext S + ε_opt := by
      have h2 := hS_erm.2 Ψ_star hΨ_star_in
      simp only [empiricalSqLoss_noiseless, hemp_eq] at h2
      exact (empiricalSqRisk_clampEuclidean_le _ Φ_ext S (fun i r ↦ hΦ_ext_bdd (S i) r)).trans h2
    let g_r (r : Fin m) (x : Fin d → ℝ) : ℝ :=
      (clampScalar B ((Ψ_hat S).eval x r) - clampScalar B ((WithLp.ofLp (Φ_ext x)) r)) ^ 2
    have hmem_r : ∀ r : Fin m, g_r r ∈ 𝒢_r r := fun r ↦ by
      obtain ⟨Ψ_r, hWr, hKr, heval_r⟩ := extract_coord_net (Ψ_hat S) r
      rw [mem_clampedSqLossSet_iff]
      refine ⟨fun x ↦ Ψ_r.eval x 0, ⟨Ψ_r, ⟨hWr.trans_le hS_erm.1.1, hKr.trans hS_erm.1.2⟩, rfl⟩,
        funext fun x ↦ ?_⟩
      change (clampScalar B ((Ψ_hat S).eval x r) - clampScalar B ((WithLp.ofLp (Φ_ext x)) r)) ^ 2 =
        (clampScalar B (Ψ_r.eval x 0) - clampScalar B ((WithLp.ofLp (Φ_ext x)) r)) ^ 2
      rw [← heval_r x]
    have hpop_sum : populationSqRisk (f_hat S) Φ_ext ρ = ∑ r : Fin m, ∫ x, g_r r x ∂ρ := by
      rw [populationSqRisk_def]
      have hpt : ∀ x, ‖f_hat S x - Φ_ext x‖ ^ 2 = ∑ r : Fin m, g_r r x := fun x ↦ by
        rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]; dsimp only [f_hat, g_r]
        change (clampScalar B ((Ψ_hat S).eval x r) - (WithLp.ofLp (Φ_ext x)) r) ^ 2 = _
        rw [clampScalar_eq_self (hΦ_ext_bdd x r)]
      simp_rw [hpt]
      refine integral_finsetSum Finset.univ fun r _ ↦ ?_
      obtain ⟨hmG, hbdG⟩ := measurable_and_bdd_clampedSqLossSet (W := W) (L := L) (K := K)
        hB.le (hΦ_ext_cont r).measurable
      exact Integrable.of_bound (hmG (g_r r) (hmem_r r)).aestronglyMeasurable (4 * B ^ 2)
        (ae_of_all ρ fun x ↦ (Real.norm_eq_abs _).trans_le (hbdG (g_r r) (hmem_r r) x))
    have hemp_sum : empiricalSqRisk (f_hat S) Φ_ext S =
        ∑ r : Fin m, ProbabilityTheory.empiricalExpectation S (g_r r) := by
      rw [empiricalSqRisk_def]
      simp_rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum]; congr 1; rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]; dsimp only [f_hat, g_r]
      change (clampScalar B ((Ψ_hat S).eval (S i) r) - (WithLp.ofLp (Φ_ext (S i))) r) ^ 2 = _
      rw [clampScalar_eq_self (hΦ_ext_bdd (S i) r)]
    have hdiff_sum : populationSqRisk (f_hat S) Φ_ext ρ - empiricalSqRisk (f_hat S) Φ_ext S ≤
        ∑ r : Fin m, ProbabilityTheory.empiricalSupExcess ρ ((-·) '' 𝒢_r r) S := by
      rw [hpop_sum, hemp_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      obtain ⟨hmG, hbdG⟩ := measurable_and_bdd_clampedSqLossSet (W := W) (L := L) (K := K)
        hB.le (hΦ_ext_cont r).measurable
      have hbdd_sup : BddAbove
          ((fun h ↦ ProbabilityTheory.empiricalExpectation S h - ∫ x, h x ∂ρ) ''
            ((-·) '' 𝒢_r r)) := by
        refine ⟨8 * B ^ 2, ?_⟩; rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        have hint_u : Integrable (fun x ↦ (-u) x) ρ :=
          Integrable.of_bound (hmG u hu).neg.aestronglyMeasurable (4 * B ^ 2)
            (ae_of_all ρ fun x ↦ (Real.norm_eq_abs _).trans_le
              ((abs_neg _).trans_le (hbdG u hu x)))
        have he1 : |ProbabilityTheory.empiricalExpectation S (-u)| ≤ 4 * B ^ 2 := by
          rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
          refine (mul_le_mul_of_nonneg_left
            (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
          have hs : (∑ i : Fin n, |(-u) (S i)|) ≤ (n : ℝ) * (4 * B ^ 2) :=
            (Finset.sum_le_sum fun i _ ↦ (abs_neg _).trans_le (hbdG u hu (S i))).trans_eq
              (by simp)
          calc (n : ℝ)⁻¹ * ∑ i : Fin n, |(-u) (S i)|
              ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (4 * B ^ 2)) :=
                mul_le_mul_of_nonneg_left hs (by positivity)
            _ = 4 * B ^ 2 := by
                have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
                field_simp [hn0]
        have hi1 : |∫ x, (-u) x ∂ρ| ≤ 4 * B ^ 2 :=
          (by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (-u) :
            |∫ x, (-u) x ∂ρ| ≤ ∫ x, |(-u) x| ∂ρ).trans
            ((integral_mono hint_u.abs (integrable_const _) fun x ↦
              (abs_neg _).trans_le (hbdG u hu x)).trans_eq (by simp))
        linarith [(le_abs_self _).trans he1, (neg_le_abs _).trans hi1]
      have hdiff_eq : (∫ x, g_r r x ∂ρ) - ProbabilityTheory.empiricalExpectation S (g_r r) =
          ProbabilityTheory.empiricalExpectation S (-(g_r r)) - ∫ x, (-(g_r r)) x ∂ρ := by
        change (∫ x, g_r r x ∂ρ) - ProbabilityTheory.empiricalExpectation S (g_r r) =
          ProbabilityTheory.empiricalExpectation S (fun x ↦ -g_r r x) - ∫ x, -g_r r x ∂ρ
        rw [ProbabilityTheory.empiricalExpectation_neg, integral_neg]; ring
      rw [hdiff_eq]
      exact ProbabilityTheory.le_empiricalSupExcess hbdd_sup ⟨g_r r, hmem_r r, rfl⟩
    linarith
  have hint_sup (r : Fin m) : Integrable
      (ProbabilityTheory.empiricalSupExcess ρ ((-·) '' 𝒢_r r)) μn :=
    integrable_empiricalSupExcess_neg_clampedSqLossSet (W := W) (L := L) (K := K)
      hn_pos hB.le (hΦ_ext_cont r).measurable ρ
  have hint_le : (∫ S, populationSqRisk (f_hat S) Φ_ext ρ ∂μn) ≤
      populationSqRisk f_star Φ_ext ρ +
        (∑ r : Fin m, ∫ S, ProbabilityTheory.empiricalSupExcess ρ ((-·) '' 𝒢_r r) S ∂μn) +
        ε_opt := by
    let G_sum (S : Fin n → Fin d → ℝ) : ℝ :=
      ∑ r : Fin m, ProbabilityTheory.empiricalSupExcess ρ ((-·) '' 𝒢_r r) S
    have hG_int : Integrable G_sum μn := integrable_finsetSum Finset.univ fun r _ ↦ hint_sup r
    have h1 : (∫ S, populationSqRisk (f_hat S) Φ_ext ρ ∂μn) ≤
        ∫ S, ((empiricalSqRisk f_star Φ_ext S + G_sum S) + ε_opt) ∂μn :=
      integral_mono_ae hint_pop
        (((integrable_empiricalSqRisk hf_star_int).add hG_int).add (integrable_const ε_opt))
        hae_bound
    have h2 : (∫ S, ((empiricalSqRisk f_star Φ_ext S + G_sum S) + ε_opt) ∂μn) =
        (∫ S, empiricalSqRisk f_star Φ_ext S ∂μn) + (∫ S, G_sum S ∂μn) +
          ∫ _S : Fin n → Fin d → ℝ, ε_opt ∂μn := by
      have ha := integral_add ((integrable_empiricalSqRisk hf_star_int).add hG_int)
        (integrable_const ε_opt)
      have hb := integral_add (integrable_empiricalSqRisk hf_star_int) hG_int
      exact ha.trans (congrArg (· + ∫ _S : Fin n → Fin d → ℝ, ε_opt ∂μn) hb)
    rw [h2, integral_empiricalSqRisk_eq_populationSqRisk hn_pos hf_star_int] at h1
    have h3 : (∫ S, G_sum S ∂μn) =
        ∑ r : Fin m, ∫ S, ProbabilityTheory.empiricalSupExcess ρ ((-·) '' 𝒢_r r) S ∂μn :=
      integral_finsetSum Finset.univ fun r _ ↦ hint_sup r
    rw [h3, integral_const] at h1
    simpa [μn] using h1
  set A_log : ℝ := 2 * Real.log (4 * ((d : ℝ) + 1))
  have hA_nn : 0 ≤ A_log := mul_nonneg zero_le_two
    (Real.log_nonneg (by have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith))
  have hK_sqrt : K * Real.sqrt (A_log / (n : ℝ)) ≤
      c₂ * Real.sqrt A_log * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) := by
    rw [Real.sqrt_div hA_nn, div_eq_mul_inv, inv_sqrt_nat_eq_rpow]
    refine (mul_le_mul_of_nonneg_right hK_hi (by positivity)).trans_eq ?_
    rw [show (c₂ * (n : ℝ) ^ β) * (Real.sqrt A_log * (n : ℝ) ^ (-(1 : ℝ) / 2)) =
      c₂ * Real.sqrt A_log * ((n : ℝ) ^ β * (n : ℝ) ^ (-(1 : ℝ) / 2)) by ring,
      ← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ))]
    congr 2; dsimp only [β]; have hd3 : (d : ℝ) + 3 ≠ 0 := by positivity
    rw [show (2 * (d : ℝ) + 6) = 2 * ((d : ℝ) + 3) by ring]; field_simp [hd3]; ring
  have hpowL : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ L_max := pow_le_pow_right₀ (by norm_num) hL_max
  have hgen_tot : (∑ r : Fin m, ∫ S, ProbabilityTheory.empiricalSupExcess ρ ((-·) '' 𝒢_r r) S
      ∂Measure.pi (fun _ : Fin n ↦ ρ)) ≤
      C_gen_part * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) := by
    calc (∑ r : Fin m, ∫ S, ProbabilityTheory.empiricalSupExcess ρ ((-·) '' 𝒢_r r) S
            ∂Measure.pi (fun _ : Fin n ↦ ρ))
        ≤ ∑ _r : Fin m, 8 * B * (2 : ℝ) ^ L * K * Real.sqrt (A_log / (n : ℝ)) :=
          Finset.sum_le_sum fun r _ ↦ integral_empiricalSupExcess_neg_clampedSqLossSet_le
            hn_pos hB.le hK_pos.le (hΦ_ext_cont r).measurable hρ
      _ = (m : ℝ) * (8 * B * (2 : ℝ) ^ L * (K * Real.sqrt (A_log / (n : ℝ)))) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ ((m : ℝ) + 1) * (8 * B * (2 : ℝ) ^ L_max *
            (c₂ * Real.sqrt A_log * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)))) :=
          mul_le_mul (by linarith)
            (mul_le_mul (mul_le_mul_of_nonneg_left hpowL (by positivity)) hK_sqrt
              (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = C_gen_part * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) := by dsimp [C_gen_part, A_log]; ring
  have h1_le_log : 1 ≤ Real.log (n : ℝ) / Real.log 2 :=
    (one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num) hn_ge2)
  have hlhs_eq : (∫ S, populationSqRisk (f_hat S) Φ ρ ∂Measure.pi (fun _ : Fin n ↦ ρ)) =
      ∫ S, populationSqRisk (f_hat S) Φ_ext ρ ∂μn := by simp_rw [hpop_eq_ext]; rfl
  rw [hlhs_eq]
  calc (∫ S, populationSqRisk (f_hat S) Φ_ext ρ ∂μn) - ε_opt
      ≤ (C_app_part + C_gen_part) * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) * 1 := by
        linarith [hint_le, hΨ_star_risk, hgen_tot]
    _ ≤ (C_app_part + C_gen_part) * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) *
          (Real.log (n : ℝ) / Real.log 2) := mul_le_mul_of_nonneg_left h1_le_log (by positivity)
    _ = C_tilde * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) * Real.log (n : ℝ) := by
        dsimp [C_tilde]; ring

/-- **Vector-valued ReLU generalization guarantee**: for coordinatewise $B$-bounded, $B$-Lipschitz
targets $\Phi : [0, 1]^d \to \mathbb{R}^m$ and balanced weight budgets
$K = \Theta(n^{(d + 1)/(2d + 6)})$, the coordinatewise clamped approximate empirical risk minimizer
achieves expected excess risk $O(n^{-1/(d + 3)} \log n)$. -/
theorem jiao_generalization_vector {d : ℕ} (hd : 1 ≤ d) (m : ℕ) {L : ℕ}
    (hL : 2 * ⌈Real.log (d : ℝ)⌉₊ + 2 ≤ L) {B c₁ c₂ : ℝ} (hB : 0 < B) (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) :
    ∃ c_W > 0, ∃ C_tilde > 0,
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {K : ℝ}, c₁ * (n : ℝ) ^ (((d : ℝ) + 1) / (2 * (d : ℝ) + 6)) ≤ K →
        K ≤ c₂ * (n : ℝ) ^ (((d : ℝ) + 1) / (2 * (d : ℝ) + 6)) →
      ∀ {W : ℕ}, (m : ℝ) * (c_W * K ^ ((2 * (d : ℝ) + 1) / (2 * (d : ℝ) + 2))) ≤ (W : ℝ) →
      ∀ (ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ρ], ρ (unitCube d)ᶜ = 0 →
      ∀ {Φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin m)},
        (∀ x ∈ unitCube d, ∀ r : Fin m, |(WithLp.ofLp (Φ x)) r| ≤ B) →
        (∀ x ∈ unitCube d, ∀ y ∈ unitCube d, ∀ r : Fin m,
          |(WithLp.ofLp (Φ x)) r - (WithLp.ofLp (Φ y)) r| ≤
            B * Finset.univ.fold max 0 (fun i ↦ |x i - y i|)) →
      ∀ {ε_opt : ℝ}, 0 ≤ ε_opt →
      ∀ {Ψ_hat : (Fin n → (Fin d → ℝ)) → ReLUNetwork d m L},
        AEStronglyMeasurable
          (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (Ψ_hat p.1).eval p.2)
          ((Measure.pi fun _ : Fin n ↦ ρ).prod ρ) →
        (∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ ρ),
          IsApproxERM W K ε_opt (fun i ↦ (S i, Φ (S i))) (Ψ_hat S)) →
        (∫ S, populationSqRisk
            (fun x ↦ clampEuclidean B ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x))) Φ ρ
            ∂Measure.pi (fun _ : Fin n ↦ ρ)) - ε_opt ≤
          C_tilde * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) * Real.log (n : ℝ) := by
  obtain ⟨c_W, hc_W, C_tilde, hC_tilde, hmain⟩ :=
    jiao_generalization_vector_le_max hd m L hB hc₁ hc₁₂
  exact ⟨c_W, hc_W, C_tilde, hC_tilde, hmain hL le_rfl⟩

/-- **Bounded-depth uniform vector ReLU generalization guarantee**: provides constants $c_W,
\widetilde{C} > 0$ depending only on $(d, m, c_L, B, c_1, c_2)$—uniformly over all depths
$2\lceil\log d\rceil + 2 \le L \le c_L (2\lceil\log d\rceil + 3)$ with no unbounded external $L$
dependence. -/
theorem jiao_generalization_vector_boundedDepth {d : ℕ} (hd : 1 ≤ d) (m : ℕ) {c_L : ℕ}
    (_hc_L : 1 ≤ c_L) {B c₁ c₂ : ℝ} (hB : 0 < B) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ c_W > 0, ∃ C_tilde > 0,
      ∀ {L : ℕ}, 2 * ⌈Real.log (d : ℝ)⌉₊ + 2 ≤ L →
        L ≤ c_L * (2 * ⌈Real.log (d : ℝ)⌉₊ + 3) →
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {K : ℝ}, c₁ * (n : ℝ) ^ (((d : ℝ) + 1) / (2 * (d : ℝ) + 6)) ≤ K →
        K ≤ c₂ * (n : ℝ) ^ (((d : ℝ) + 1) / (2 * (d : ℝ) + 6)) →
      ∀ {W : ℕ}, (m : ℝ) * (c_W * K ^ ((2 * (d : ℝ) + 1) / (2 * (d : ℝ) + 2))) ≤ (W : ℝ) →
      ∀ (ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ρ], ρ (unitCube d)ᶜ = 0 →
      ∀ {Φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin m)},
        (∀ x ∈ unitCube d, ∀ r : Fin m, |(WithLp.ofLp (Φ x)) r| ≤ B) →
        (∀ x ∈ unitCube d, ∀ y ∈ unitCube d, ∀ r : Fin m,
          |(WithLp.ofLp (Φ x)) r - (WithLp.ofLp (Φ y)) r| ≤
            B * Finset.univ.fold max 0 (fun i ↦ |x i - y i|)) →
      ∀ {ε_opt : ℝ}, 0 ≤ ε_opt →
      ∀ {Ψ_hat : (Fin n → (Fin d → ℝ)) → ReLUNetwork d m L},
        AEStronglyMeasurable
          (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (Ψ_hat p.1).eval p.2)
          ((Measure.pi fun _ : Fin n ↦ ρ).prod ρ) →
        (∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ ρ),
          IsApproxERM W K ε_opt (fun i ↦ (S i, Φ (S i))) (Ψ_hat S)) →
        (∫ S, populationSqRisk
            (fun x ↦ clampEuclidean B ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x))) Φ ρ
            ∂Measure.pi (fun _ : Fin n ↦ ρ)) - ε_opt ≤
          C_tilde * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) * Real.log (n : ℝ) :=
  jiao_generalization_vector_le_max hd m (c_L * (2 * ⌈Real.log (d : ℝ)⌉₊ + 3)) hB hc₁ hc₁₂

/-- **Scalar ReLU generalization guarantee** (Jiao, Wang, and Yang 2023): for $B$-bounded,
$B$-Lipschitz targets $\Phi : [0, 1]^d \to \mathbb{R}$ and balanced weight budgets
$K = \Theta(n^{(d + 1)/(2d + 6)})$, the clamped approximate empirical risk minimizer achieves
expected excess risk $O(n^{-1/(d + 3)} \log n)$. -/
theorem jiao_generalization_unregularized {d : ℕ} (hd : 1 ≤ d) {L : ℕ}
    (hL : 2 * ⌈Real.log (d : ℝ)⌉₊ + 2 ≤ L) {B c₁ c₂ : ℝ} (hB : 0 < B) (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) :
    ∃ c_W > 0, ∃ C_tilde > 0,
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {K : ℝ}, c₁ * (n : ℝ) ^ (((d : ℝ) + 1) / (2 * (d : ℝ) + 6)) ≤ K →
        K ≤ c₂ * (n : ℝ) ^ (((d : ℝ) + 1) / (2 * (d : ℝ) + 6)) →
      ∀ {W : ℕ}, c_W * K ^ ((2 * (d : ℝ) + 1) / (2 * (d : ℝ) + 2)) ≤ (W : ℝ) →
      ∀ (ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ρ], ρ (unitCube d)ᶜ = 0 →
      ∀ {Φ : (Fin d → ℝ) → ℝ},
        (∀ x ∈ unitCube d, |Φ x| ≤ B) →
        (∀ x ∈ unitCube d, ∀ y ∈ unitCube d,
          |Φ x - Φ y| ≤ B * Finset.univ.fold max 0 (fun i ↦ |x i - y i|)) →
      ∀ {ε_opt : ℝ}, 0 ≤ ε_opt →
      ∀ {Ψ_hat : (Fin n → (Fin d → ℝ)) → ReLUNetwork d 1 L},
        AEStronglyMeasurable
          (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (Ψ_hat p.1).eval p.2 0)
          ((Measure.pi fun _ : Fin n ↦ ρ).prod ρ) →
        (∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ ρ),
          IsApproxERM W K ε_opt (fun i ↦ (S i, WithLp.toLp 2 (fun _ : Fin 1 ↦ Φ (S i))))
            (Ψ_hat S)) →
        (∫ S, populationSqRisk
            (fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ clampScalar B ((Ψ_hat S).eval x 0)))
            (fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Φ x)) ρ
            ∂Measure.pi (fun _ : Fin n ↦ ρ)) - ε_opt ≤
          C_tilde * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) * Real.log (n : ℝ) := by
  obtain ⟨c_W, hc_W, C_tilde, hC_tilde, hvec⟩ := jiao_generalization_vector hd 1 hL hB hc₁ hc₁₂
  refine ⟨c_W, hc_W, C_tilde, hC_tilde, ?_⟩
  intro n hn K hK_lo hK_hi W hW ρ _ hρ Φ hΦ_bdd hΦ_lip ε_opt hε_opt Ψ_hat hmeas herm
  have hmeas_vec : AEStronglyMeasurable
      (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (Ψ_hat p.1).eval p.2)
      ((Measure.pi fun _ : Fin n ↦ ρ).prod ρ) := by
    have heq : (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (Ψ_hat p.1).eval p.2) =
        (fun z : ℝ ↦ fun _ : Fin 1 ↦ z) ∘
          (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (Ψ_hat p.1).eval p.2 0) := by
      ext p r; rw [Fin.eq_zero r]; rfl
    rw [heq]; exact (continuous_pi fun _ ↦ continuous_id).comp_aestronglyMeasurable hmeas
  have hclamp_eq : ∀ S : Fin n → (Fin d → ℝ),
      (fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ clampScalar B ((Ψ_hat S).eval x 0))) =
        fun x ↦ clampEuclidean B ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x)) := fun S ↦ by
    ext x r; rw [Fin.eq_zero r, ofLp_clampEuclidean_apply, ReLUNetwork.ofLp_evalEuclidean]
  simp_rw [hclamp_eq]
  exact hvec hn hK_lo hK_hi (by simpa using hW) ρ hρ
    (fun x hx _ ↦ hΦ_bdd x hx) (fun x hx y hy _ ↦ hΦ_lip x hx y hy) hε_opt hmeas_vec herm

/-- Unclamped specialization of `jiao_generalization_unregularized`: whenever the trained network
family already takes values in $[-B, B]$ on $[0, 1]^d$, output clamping acts as the identity and
the $O(n^{-1/(d + 3)} \log n)$ excess-risk bound holds directly for $\widehat{\Psi}_n$. -/
theorem jiao_generalization_unregularized_of_bdd {d : ℕ} (hd : 1 ≤ d) {L : ℕ}
    (hL : 2 * ⌈Real.log (d : ℝ)⌉₊ + 2 ≤ L) {B c₁ c₂ : ℝ} (hB : 0 < B) (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) :
    ∃ c_W > 0, ∃ C_tilde > 0,
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {K : ℝ}, c₁ * (n : ℝ) ^ (((d : ℝ) + 1) / (2 * (d : ℝ) + 6)) ≤ K →
        K ≤ c₂ * (n : ℝ) ^ (((d : ℝ) + 1) / (2 * (d : ℝ) + 6)) →
      ∀ {W : ℕ}, c_W * K ^ ((2 * (d : ℝ) + 1) / (2 * (d : ℝ) + 2)) ≤ (W : ℝ) →
      ∀ (ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ρ], ρ (unitCube d)ᶜ = 0 →
      ∀ {Φ : (Fin d → ℝ) → ℝ},
        (∀ x ∈ unitCube d, |Φ x| ≤ B) →
        (∀ x ∈ unitCube d, ∀ y ∈ unitCube d,
          |Φ x - Φ y| ≤ B * Finset.univ.fold max 0 (fun i ↦ |x i - y i|)) →
      ∀ {ε_opt : ℝ}, 0 ≤ ε_opt →
      ∀ {Ψ_hat : (Fin n → (Fin d → ℝ)) → ReLUNetwork d 1 L},
        AEStronglyMeasurable
          (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (Ψ_hat p.1).eval p.2 0)
          ((Measure.pi fun _ : Fin n ↦ ρ).prod ρ) →
        (∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ ρ),
          IsApproxERM W K ε_opt (fun i ↦ (S i, WithLp.toLp 2 (fun _ : Fin 1 ↦ Φ (S i))))
            (Ψ_hat S)) →
        (∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ ρ),
          ∀ x ∈ unitCube d, |(Ψ_hat S).eval x 0| ≤ B) →
        (∫ S, populationSqRisk
            (fun x ↦ (Ψ_hat S).evalEuclidean (WithLp.toLp 2 x))
            (fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Φ x)) ρ
            ∂Measure.pi (fun _ : Fin n ↦ ρ)) - ε_opt ≤
          C_tilde * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) * Real.log (n : ℝ) := by
  obtain ⟨c_W, hc_W, C_tilde, hC_tilde, hmain⟩ :=
    jiao_generalization_unregularized hd hL hB hc₁ hc₁₂
  refine ⟨c_W, hc_W, C_tilde, hC_tilde, ?_⟩
  intro n hn K hK_lo hK_hi W hW ρ _ hρ Φ hΦ_bdd hΦ_lip ε_opt hε_opt Ψ_hat hmeas herm hΨ_bdd
  have hcongr : (fun S : Fin n → (Fin d → ℝ) ↦
      populationSqRisk (fun x ↦ (Ψ_hat S).evalEuclidean (WithLp.toLp 2 x))
        (fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Φ x)) ρ) =ᵐ[Measure.pi (fun _ : Fin n ↦ ρ)]
      fun S ↦ populationSqRisk
        (fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ clampScalar B ((Ψ_hat S).eval x 0)))
        (fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Φ x)) ρ := by
    filter_upwards [hΨ_bdd] with S hS
    rw [populationSqRisk_def, populationSqRisk_def]
    refine integral_congr_ae ((ae_mem_unitCube hρ).mono fun x hx ↦ ?_)
    have heq_x : (Ψ_hat S).evalEuclidean (WithLp.toLp 2 x) =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ clampScalar B ((Ψ_hat S).eval x 0)) := by
      ext r; rw [Fin.eq_zero r, ReLUNetwork.ofLp_evalEuclidean, clampScalar_eq_self (hS x hx)]
    dsimp only; rw [heq_x]
  rw [integral_congr_ae hcongr]
  exact hmain hn hK_lo hK_hi hW ρ hρ hΦ_bdd hΦ_lip hε_opt hmeas herm

/-- **Bounded-depth uniform scalar ReLU generalization guarantee**: provides constants
$c_W, \widetilde{C} > 0$ depending only on $(d, c_L, B, c_1, c_2)$ uniformly across all depths
$2\lceil\log d\rceil + 2 \le L \le c_L (2\lceil\log d\rceil + 3)$, with no unbounded external $L$
dependence. -/
theorem jiao_generalization_unregularized_boundedDepth {d : ℕ} (hd : 1 ≤ d) {c_L : ℕ}
    (hc_L : 1 ≤ c_L) {B c₁ c₂ : ℝ} (hB : 0 < B) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ c_W > 0, ∃ C_tilde > 0,
      ∀ {L : ℕ}, 2 * ⌈Real.log (d : ℝ)⌉₊ + 2 ≤ L →
        L ≤ c_L * (2 * ⌈Real.log (d : ℝ)⌉₊ + 3) →
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {K : ℝ}, c₁ * (n : ℝ) ^ (((d : ℝ) + 1) / (2 * (d : ℝ) + 6)) ≤ K →
        K ≤ c₂ * (n : ℝ) ^ (((d : ℝ) + 1) / (2 * (d : ℝ) + 6)) →
      ∀ {W : ℕ}, c_W * K ^ ((2 * (d : ℝ) + 1) / (2 * (d : ℝ) + 2)) ≤ (W : ℝ) →
      ∀ (ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ρ], ρ (unitCube d)ᶜ = 0 →
      ∀ {Φ : (Fin d → ℝ) → ℝ},
        (∀ x ∈ unitCube d, |Φ x| ≤ B) →
        (∀ x ∈ unitCube d, ∀ y ∈ unitCube d,
          |Φ x - Φ y| ≤ B * Finset.univ.fold max 0 (fun i ↦ |x i - y i|)) →
      ∀ {ε_opt : ℝ}, 0 ≤ ε_opt →
      ∀ {Ψ_hat : (Fin n → (Fin d → ℝ)) → ReLUNetwork d 1 L},
        AEStronglyMeasurable
          (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (Ψ_hat p.1).eval p.2 0)
          ((Measure.pi fun _ : Fin n ↦ ρ).prod ρ) →
        (∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ ρ),
          IsApproxERM W K ε_opt (fun i ↦ (S i, WithLp.toLp 2 (fun _ : Fin 1 ↦ Φ (S i))))
            (Ψ_hat S)) →
        (∫ S, populationSqRisk
            (fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ clampScalar B ((Ψ_hat S).eval x 0)))
            (fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Φ x)) ρ
            ∂Measure.pi (fun _ : Fin n ↦ ρ)) - ε_opt ≤
          C_tilde * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) * Real.log (n : ℝ) := by
  obtain ⟨c_W, hc_W, C_tilde, hC_tilde, hvec⟩ :=
    jiao_generalization_vector_boundedDepth hd 1 hc_L hB hc₁ hc₁₂
  refine ⟨c_W, hc_W, C_tilde, hC_tilde, ?_⟩
  intro L hL hL_max n hn K hK_lo hK_hi W hW ρ _ hρ Φ hΦ_bdd hΦ_lip ε_opt hε_opt Ψ_hat hmeas herm
  have hmeas_vec : AEStronglyMeasurable
      (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (Ψ_hat p.1).eval p.2)
      ((Measure.pi fun _ : Fin n ↦ ρ).prod ρ) := by
    have heq : (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (Ψ_hat p.1).eval p.2) =
        (fun z : ℝ ↦ fun _ : Fin 1 ↦ z) ∘
          (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (Ψ_hat p.1).eval p.2 0) := by
      ext p r; rw [Fin.eq_zero r]; rfl
    rw [heq]; exact (continuous_pi fun _ ↦ continuous_id).comp_aestronglyMeasurable hmeas
  have hclamp_eq : ∀ S : Fin n → (Fin d → ℝ),
      (fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ clampScalar B ((Ψ_hat S).eval x 0))) =
        fun x ↦ clampEuclidean B ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x)) := fun S ↦ by
    ext x r; rw [Fin.eq_zero r, ofLp_clampEuclidean_apply, ReLUNetwork.ofLp_evalEuclidean]
  simp_rw [hclamp_eq]
  exact hvec hL hL_max hn hK_lo hK_hi (by simpa using hW) ρ hρ
    (fun x hx _ ↦ hΦ_bdd x hx) (fun x hx y hy _ ↦ hΦ_lip x hx y hy) hε_opt hmeas_vec herm

/-- **Canonical logarithmic-depth scalar ReLU generalization guarantee** (Jiao, Wang, and Yang
2023, Theorem 4.1): fixes $L = 2\lceil\log d\rceil + 3 = O(\log d)$ so $c_W, \widetilde{C} > 0$
depend only on $(d, B, c_1, c_2)$ with no external depth parameter $L$. -/
theorem jiao_generalization_unregularized_canonicalDepth {d : ℕ} (hd : 1 ≤ d) {B c₁ c₂ : ℝ}
    (hB : 0 < B) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ c_W > 0, ∃ C_tilde > 0,
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {K : ℝ}, c₁ * (n : ℝ) ^ (((d : ℝ) + 1) / (2 * (d : ℝ) + 6)) ≤ K →
        K ≤ c₂ * (n : ℝ) ^ (((d : ℝ) + 1) / (2 * (d : ℝ) + 6)) →
      ∀ {W : ℕ}, c_W * K ^ ((2 * (d : ℝ) + 1) / (2 * (d : ℝ) + 2)) ≤ (W : ℝ) →
      ∀ (ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ρ], ρ (unitCube d)ᶜ = 0 →
      ∀ {Φ : (Fin d → ℝ) → ℝ},
        (∀ x ∈ unitCube d, |Φ x| ≤ B) →
        (∀ x ∈ unitCube d, ∀ y ∈ unitCube d,
          |Φ x - Φ y| ≤ B * Finset.univ.fold max 0 (fun i ↦ |x i - y i|)) →
      ∀ {ε_opt : ℝ}, 0 ≤ ε_opt →
      ∀ {Ψ_hat : (Fin n → (Fin d → ℝ)) → ReLUNetwork d 1 (2 * ⌈Real.log (d : ℝ)⌉₊ + 3)},
        AEStronglyMeasurable
          (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (Ψ_hat p.1).eval p.2 0)
          ((Measure.pi fun _ : Fin n ↦ ρ).prod ρ) →
        (∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ ρ),
          IsApproxERM W K ε_opt (fun i ↦ (S i, WithLp.toLp 2 (fun _ : Fin 1 ↦ Φ (S i))))
            (Ψ_hat S)) →
        (∫ S, populationSqRisk
            (fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ clampScalar B ((Ψ_hat S).eval x 0)))
            (fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Φ x)) ρ
            ∂Measure.pi (fun _ : Fin n ↦ ρ)) - ε_opt ≤
          C_tilde * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 3)) * Real.log (n : ℝ) :=
  jiao_generalization_unregularized hd (by omega : 2 * ⌈Real.log (d : ℝ)⌉₊ + 2 ≤
    2 * ⌈Real.log (d : ℝ)⌉₊ + 3) hB hc₁ hc₁₂

end Papers.arxiv_2602_13169
