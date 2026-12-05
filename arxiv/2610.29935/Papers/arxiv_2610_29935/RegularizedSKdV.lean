module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.VariationalSPDE.GalerkinPicard
public import Papers.arxiv_2610_29935.StochasticEstimates
public import Papers.arxiv_2610_29935.InteractionModeIto

/-!
# Galerkin-Regularized SKdV Global Existence and Uniform $L^2$ Energy Bound

This module constructs global adapted continuous mild solutions on $[0, T]$ to the finite-mode
Galerkin stochastic Korteweg–de Vries equation (`M = some M_g` on frequencies $|n| \le M_g$) in
$L^2_0(\mathbb{T})$ (`RealHSpaceZero 0`), together with an explicit $M_g$-independent expected
running-supremum $L^2$ energy bound supporting **Lemma 2.2** and **Lemma 5.6** / **Proposition
5.2**.

Working in the interaction representation $\bm{u}_g(t) = S(-t) u_g(t)$ eliminates the unbounded
Airy operator $\partial_x^3$, while the projected Burgers nonlinearity
$\mathbf{P}_{M_g} \partial_x(v^2)$ satisfies exact $L^2$ skew-symmetry
$\langle \mathbf{P}_{M_g} \partial_x(v^2), v \rangle_{L^2} = 0$ by cyclic cancellation on
$k_1 + k_2 + k_3 = 0$. Radial ball clamping `ProbabilityTheory.clampBall` preserves scalar
homogeneity, so Itô's Hilbert-space squared-norm formula (`ProbabilityTheory.ito_norm_sq_hilbert`)
combined with the $p = 1$ inner-integral Burkholder–Davis–Gundy inequality
(`ProbabilityTheory.IsCylindricalInnerIntegral.integral_sSup_abs_le_bdg`) yields the uniform bound
$$\mathbb{E}\Big[\sup_{t \in [0, T]} \|u_g(t)\|_{L^2}^2\Big] \le
  2 \|u_0\|_{L^2}^2 + 326 T \|\Phi\|_{\mathrm{HS}}^2,$$
allowing pathwise patching across clamping radii $R_k = k + 1 \to \infty$ via Borel–Cantelli.

## Main declarations

* `Papers.arxiv_2610_29935.galerkinInterDrift`: interaction-picture Galerkin KdV drift on
  `RealHSpaceZero 0`.
* `Papers.arxiv_2610_29935.inner_galerkinInterDrift_self`: exact $L^2$ skew-symmetry
  `⟪galerkinInterDrift M_g r w, w⟫_ℝ = 0`.
* `Papers.arxiv_2610_29935.skdvEnergyBound`: universal $L^2$ energy bound
  `2 * ‖u₀‖ ^ 2 + 326 * T * ‖Φ‖_HS ^ 2`.
* `Papers.arxiv_2610_29935.exists_galerkin_skdv_mild_sol`: global existence of an adapted
  continuous Galerkin SKdV mild solution `u_g` on `[0, T]` with mode support `|n| ≤ M_g` and
  uniform $L^2$ running-supremum energy bound `≤ skdvEnergyBound u₀ T Φ`.

## Source correspondence

* Lemma 2.2 and Section 5.2
  of `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2610_29935

/-! ### Section 1: Radial Ball Clamping Lipschitz Bound and Integral Gronwall Lemma -/

section ClampAndGronwall

private lemma norm_clampBall_sub_le_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) {x y : E} (hxy : ‖x‖ ≤ ‖y‖) :
    ‖clampBall R x - clampBall R y‖ ≤ 2 * ‖x - y‖ := by
  by_cases hy : ‖y‖ ≤ R
  · have hx : ‖x‖ ≤ R := hxy.trans hy
    simp only [clampBall_def, hx, hy, ↓reduceIte]
    linarith [norm_nonneg (x - y)]
  · have hy_gt : R < ‖y‖ := lt_of_not_ge hy
    have hy_pos : 0 < ‖y‖ := hR.trans hy_gt
    have hcx : clampBall R x = (R / max R ‖x‖) • x := by
      rw [clampBall_def]
      split_ifs with hx
      · rw [max_eq_left hx, div_self hR.ne', one_smul]
      · rw [max_eq_right (le_of_not_ge hx)]
    have hcy : clampBall R y = (R / ‖y‖) • y := by simp only [clampBall_def, hy, ↓reduceIte]
    rw [hcx, hcy]
    set mx := max R ‖x‖
    have hmx_pos : 0 < mx := hR.trans_le (le_max_left R ‖x‖)
    have hdiv_le : R / mx ≤ 1 := (div_le_one hmx_pos).2 (le_max_left R ‖x‖)
    have hdiv_nn : 0 ≤ R / mx := div_nonneg hR.le hmx_pos.le
    have hsplit : (R / mx) • x - (R / ‖y‖) • y =
        (R / mx) • (x - y) + (R / mx - R / ‖y‖) • y := by
      rw [smul_sub, sub_smul]; abel
    rw [hsplit]
    have h1 : ‖(R / mx) • (x - y)‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hdiv_nn]
      exact mul_le_of_le_one_left (norm_nonneg _) hdiv_le
    have hmx_le_y : mx ≤ ‖y‖ := max_le hy_gt.le hxy
    have h2 : ‖(R / mx - R / ‖y‖) • y‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hsub_eq : (R / mx - R / ‖y‖) * ‖y‖ = (R / mx) * (‖y‖ - mx) := by
        field_simp [hmx_pos.ne', hy_pos.ne']
      have hdiff_nn : 0 ≤ R / mx - R / ‖y‖ :=
        sub_nonneg.2 (div_le_div_of_nonneg_left hR.le hmx_pos hmx_le_y)
      rw [abs_of_nonneg hdiff_nn, hsub_eq]
      calc (R / mx) * (‖y‖ - mx)
          ≤ 1 * (‖y‖ - mx) := mul_le_mul_of_nonneg_right hdiv_le (sub_nonneg.2 hmx_le_y)
        _ = ‖y‖ - mx := one_mul _
        _ ≤ ‖y‖ - ‖x‖ := sub_le_sub_left (le_max_right R ‖x‖) ‖y‖
        _ ≤ ‖x - y‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le y x
    exact (norm_add_le _ _).trans (by linarith)

/-- Radial ball clamping `clampBall R` is globally $2$-Lipschitz on any normed space for $R > 0$. -/
theorem norm_clampBall_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (x y : E) :
    ‖clampBall R x - clampBall R y‖ ≤ 2 * ‖x - y‖ := by
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact norm_clampBall_sub_le_of_le hR hxy
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact norm_clampBall_sub_le_of_le hR hyx

/-- Elementary deterministic Gronwall lemma on `[0, τ]`: any continuous nonnegative function `g`
satisfying `g t ≤ L * ∫ s in Icc 0 t, g s.toNNReal` vanishes on `[0, τ]`. -/
theorem eq_zero_of_le_integral_Icc {τ : ℝ≥0} {L : ℝ} (hL : 0 ≤ L) {g : ℝ≥0 → ℝ}
    (hg_nn : ∀ t ≤ τ, 0 ≤ g t) (hg_cont : ContinuousOn g (Iic τ))
    (hg_int_le : ∀ t ≤ τ, g t ≤ L * ∫ s in Icc (0 : ℝ) t, g s.toNNReal) :
    ∀ t ≤ τ, g t = 0 := by
  let D : ℝ := sSup (g '' Iic τ)
  have hD_nn : 0 ≤ D := Real.sSup_nonneg fun _ ⟨t, ht, hr⟩ ↦ hr ▸ hg_nn t ht
  have hg_cont_real : ContinuousOn (fun s : ℝ ↦ g s.toNNReal) (Icc (0 : ℝ) τ) :=
    hg_cont.comp continuous_real_toNNReal.continuousOn fun s hs ↦
      Real.toNNReal_le_iff_le_coe.2 hs.2
  have hind : ∀ k : ℕ, ∀ t ≤ τ, g t ≤ D * (L * (t : ℝ)) ^ k / (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      have hcomp : IsCompact (Iic τ) := by rw [← Icc_bot]; exact isCompact_Icc
      have hbdd : BddAbove (g '' Iic τ) := (hcomp.image_of_continuousOn hg_cont).bddAbove
      simpa using le_csSup hbdd ⟨t, ht, rfl⟩
    | succ k ih =>
      intro t ht
      have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) τ := Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht)
      have hint_g : IntegrableOn (fun s : ℝ ↦ g s.toNNReal) (Icc (0 : ℝ) t) :=
        (hg_cont_real.mono hsub).integrableOn_Icc
      have hint_pow : IntegrableOn
          (fun s : ℝ ↦ (D * L ^ k / (k.factorial : ℝ)) * s ^ k) (Icc (0 : ℝ) t) :=
        (continuous_const.mul (continuous_pow k)).continuousOn.integrableOn_Icc
      have hle_int : ∫ s in Icc (0 : ℝ) t, g s.toNNReal ≤
          ∫ s in Icc (0 : ℝ) t, (D * L ^ k / (k.factorial : ℝ)) * s ^ k := by
        refine setIntegral_mono_on hint_g hint_pow measurableSet_Icc fun s hs ↦ ?_
        have hs_le : s.toNNReal ≤ τ := (Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht
        have h1 := ih s.toNNReal hs_le
        rw [Real.coe_toNNReal s hs.1, mul_pow] at h1
        linarith [show (D * L ^ k / (k.factorial : ℝ)) * s ^ k =
          D * (L ^ k * s ^ k) / (k.factorial : ℝ) by ring]
      have hpow_Icc : ∫ s in Icc (0 : ℝ) t, s ^ k = (t : ℝ) ^ (k + 1) / ((k : ℝ) + 1) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
          integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
      refine (hg_int_le t ht).trans ((mul_le_mul_of_nonneg_left hle_int hL).trans_eq ?_)
      have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [integral_const_mul, hpow_Icc, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
        mul_pow L (t : ℝ) (k + 1), pow_succ L k, pow_succ (t : ℝ) k]
      field_simp
  intro t ht
  have hlim : Tendsto (fun k : ℕ ↦ D * (L * (t : ℝ)) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) := by
    have hs := (Real.summable_pow_div_factorial (L * (t : ℝ))).tendsto_atTop_zero.const_mul D
    simpa only [mul_zero, mul_div_assoc] using hs
  exact le_antisymm (ge_of_tendsto' hlim fun k ↦ hind k t ht) (hg_nn t ht)

end ClampAndGronwall

/-! ### Section 2: Galerkin Interaction-Picture Nonlinearity and Exact $L^2$ Skew-Symmetry -/

section GalerkinDrift

private lemma inMode_some_iff_abs_le (M_g : ℕ) (n : ℤ) :
    inMode (some M_g) n ↔ |n| ≤ (M_g : ℤ) := by
  rw [inMode_some, ← Int.natCast_natAbs, Int.ofNat_le]

/-- Mode-projected interaction-picture Burgers nonlinearity on `RealHSpaceZero 0` for Galerkin
cutoff `M_g : ℕ`. -/
def galerkinInterDrift (M_g : ℕ) (r : ℝ) (w : RealHSpaceZero 0) : RealHSpaceZero 0 :=
  let wg := dirichletProjRealZero 0 M_g w
  mkRealHSpaceZeroOfCoeff 0
    (opN1Coeff (some M_g) r wg.coeff wg.coeff)
    (summable_of_ne_finset_zero (s := Finset.Icc (-(M_g : ℤ)) (M_g : ℤ)) fun n hn ↦ by
      have hnot : ¬ inMode (some M_g) n :=
        (inMode_some_iff_abs_le M_g n).not.2 (not_mem_box1 hn)
      have hz : opN1Coeff (some M_g) r wg.coeff wg.coeff n = 0 := by
        rw [opN1Coeff_def]; simp only [hnot, ↓reduceIte]
      simp [hz])
    (opN1Coeff_neg (some M_g) r wg.coeff_neg wg.coeff_neg)
    (by rw [opN1Coeff_def]; simp)

@[simp] theorem coeff_galerkinInterDrift (M_g : ℕ) (r : ℝ) (w : RealHSpaceZero 0) (n : ℤ) :
    (galerkinInterDrift M_g r w).coeff n =
      opN1Coeff (some M_g) r (dirichletProjRealZero 0 M_g w).coeff
        (dirichletProjRealZero 0 M_g w).coeff n :=
  coeff_mkRealHSpaceZeroOfCoeff 0 _ _ _ _ n

theorem coeff_galerkinInterDrift_of_gt (M_g : ℕ) (r : ℝ) (w : RealHSpaceZero 0)
    {n : ℤ} (hn : ¬ |n| ≤ (M_g : ℤ)) :
    (galerkinInterDrift M_g r w).coeff n = 0 := by
  have hn' : ¬ inMode (some M_g) n := (inMode_some_iff_abs_le M_g n).not.2 hn
  rw [coeff_galerkinInterDrift, opN1Coeff_def]
  simp only [hn', ↓reduceIte]

theorem dirichletProjRealZero_galerkinInterDrift (M_g : ℕ) (r : ℝ) (w : RealHSpaceZero 0) :
    dirichletProjRealZero 0 M_g (galerkinInterDrift M_g r w) = galerkinInterDrift M_g r w := by
  refine ext_realHSpaceZero fun n ↦ ?_
  rw [coeff_dirichletProjRealZero]
  by_cases hn : |n| ≤ (M_g : ℤ)
  · simp [hn]
  · simp [hn, coeff_galerkinInterDrift_of_gt M_g r w hn]

theorem galerkinInterDrift_smul (M_g : ℕ) (r : ℝ) (c : ℝ) (w : RealHSpaceZero 0) :
    galerkinInterDrift M_g r (c • w) = (c ^ 2) • galerkinInterDrift M_g r w := by
  refine ext_realHSpaceZero fun n ↦ ?_
  rw [RealHSpaceZero.coeff_smul, coeff_galerkinInterDrift, coeff_galerkinInterDrift,
    opN1Coeff_def, opN1Coeff_def]
  by_cases hn : inMode (some M_g) n
  · simp only [hn, ↓reduceIte]
    have hfin (u : RealHSpaceZero 0) :
        (∑' n₁ : ℤ, oscPhase r (modulation n n₁ (n - n₁)) *
          (dirichletProjRealZero 0 M_g u).coeff n₁ *
          (dirichletProjRealZero 0 M_g u).coeff (n - n₁)) =
        ∑ n₁ ∈ Finset.Icc (-(M_g : ℤ)) (M_g : ℤ),
          oscPhase r (modulation n n₁ (n - n₁)) *
            (dirichletProjRealZero 0 M_g u).coeff n₁ *
            (dirichletProjRealZero 0 M_g u).coeff (n - n₁) :=
      tsum_eq_sum fun n₁ hn₁ ↦ by
        simp [supp_dirichletProjRealZero M_g u n₁ (not_mem_box1 hn₁)]
    rw [hfin (c • w), hfin w]
    have hsum_c : (∑ n₁ ∈ Finset.Icc (-(M_g : ℤ)) (M_g : ℤ),
        oscPhase r (modulation n n₁ (n - n₁)) *
          (dirichletProjRealZero 0 M_g (c • w)).coeff n₁ *
          (dirichletProjRealZero 0 M_g (c • w)).coeff (n - n₁)) =
        ((c : ℂ) ^ 2) * ∑ n₁ ∈ Finset.Icc (-(M_g : ℤ)) (M_g : ℤ),
          oscPhase r (modulation n n₁ (n - n₁)) *
            (dirichletProjRealZero 0 M_g w).coeff n₁ *
            (dirichletProjRealZero 0 M_g w).coeff (n - n₁) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
      simp only [map_smul, RealHSpaceZero.coeff_smul]
      ring
    rw [hsum_c]; push_cast; ring
  · simp [hn]

/-- Explicit Galerkin quadratic bound constant `(2 * M_g + 1) * (M_g + 1)`. -/
@[expose] def galerkinDriftConst (M_g : ℕ) : ℝ :=
  (2 * (M_g : ℝ) + 1) * ((M_g : ℝ) + 1)

theorem galerkinDriftConst_pos (M_g : ℕ) : 0 < galerkinDriftConst M_g := by
  unfold galerkinDriftConst; positivity

theorem norm_galerkinInterDrift_sub_le (M_g : ℕ) (r : ℝ) (u v : RealHSpaceZero 0) :
    ‖galerkinInterDrift M_g r u - galerkinInterDrift M_g r v‖ ≤
      galerkinDriftConst M_g * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  let F : Finset ℤ := Finset.Icc (-(M_g : ℤ)) (M_g : ℤ)
  let ug := dirichletProjRealZero 0 M_g u
  let vg := dirichletProjRealZero 0 M_g v
  have hmode : ∀ n : ℤ,
      ‖(galerkinInterDrift M_g r u - galerkinInterDrift M_g r v).coeff n‖ ≤
        if |n| ≤ (M_g : ℤ) then ((M_g : ℝ) + 1) * (‖u‖ + ‖v‖) * ‖u - v‖ else 0 := by
    intro n
    rw [RealHSpaceZero.coeff_sub]
    by_cases hn : |n| ≤ (M_g : ℤ)
    · simp only [hn, ↓reduceIte]
      rw [coeff_galerkinInterDrift, coeff_galerkinInterDrift, opN1Coeff_def, opN1Coeff_def]
      have hin : inMode (some M_g) n := (inMode_some_iff_abs_le M_g n).2 hn
      simp only [hin, ↓reduceIte]
      have hfin (w : RealHSpaceZero 0) :
          (∑' n₁ : ℤ, oscPhase r (modulation n n₁ (n - n₁)) *
            (dirichletProjRealZero 0 M_g w).coeff n₁ *
            (dirichletProjRealZero 0 M_g w).coeff (n - n₁)) =
          ∑ n₁ ∈ F, oscPhase r (modulation n n₁ (n - n₁)) *
            (dirichletProjRealZero 0 M_g w).coeff n₁ *
            (dirichletProjRealZero 0 M_g w).coeff (n - n₁) :=
        tsum_eq_sum fun n₁ hn₁ ↦ by
          simp [supp_dirichletProjRealZero M_g w n₁ (not_mem_box1 hn₁)]
      rw [hfin u, hfin v, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_mul,
        norm_neg, Complex.norm_I, one_mul, Complex.norm_intCast]
      have hn_le : |(n : ℝ)| ≤ (M_g : ℝ) + 1 := by
        have h1 : |(n : ℝ)| ≤ (M_g : ℝ) := by exact_mod_cast hn
        linarith
      have hsum_le : ‖∑ n₁ ∈ F, (oscPhase r (modulation n n₁ (n - n₁)) * ug.coeff n₁ *
            ug.coeff (n - n₁) - oscPhase r (modulation n n₁ (n - n₁)) * vg.coeff n₁ *
            vg.coeff (n - n₁))‖ ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
        calc ‖∑ n₁ ∈ F, _‖
            ≤ ∑ n₁ ∈ F, ‖oscPhase r (modulation n n₁ (n - n₁)) * ug.coeff n₁ *
                ug.coeff (n - n₁) - oscPhase r (modulation n n₁ (n - n₁)) * vg.coeff n₁ *
                vg.coeff (n - n₁)‖ := norm_sum_le _ _
          _ = ∑ n₁ ∈ F, ‖(ug.coeff n₁ - vg.coeff n₁) * ug.coeff (n - n₁) +
                vg.coeff n₁ * (ug.coeff (n - n₁) - vg.coeff (n - n₁))‖ := by
              refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
              have hfac : oscPhase r (modulation n n₁ (n - n₁)) * ug.coeff n₁ *
                  ug.coeff (n - n₁) - oscPhase r (modulation n n₁ (n - n₁)) * vg.coeff n₁ *
                  vg.coeff (n - n₁) = oscPhase r (modulation n n₁ (n - n₁)) *
                  ((ug.coeff n₁ - vg.coeff n₁) * ug.coeff (n - n₁) +
                    vg.coeff n₁ * (ug.coeff (n - n₁) - vg.coeff (n - n₁))) := by ring
              rw [hfac, norm_mul, norm_oscPhase, one_mul]
          _ ≤ (∑ n₁ ∈ F, ‖ug.coeff n₁ - vg.coeff n₁‖ * ‖ug.coeff (n - n₁)‖) +
                ∑ n₁ ∈ F, ‖vg.coeff n₁‖ * ‖ug.coeff (n - n₁) - vg.coeff (n - n₁)‖ := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun n₁ _ ↦ ?_
              exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ ‖ug - vg‖ * ‖ug‖ + ‖vg‖ * ‖ug - vg‖ := by
              have hcs (a b : RealHSpaceZero 0) :
                  ∑ n₁ ∈ F, ‖a.coeff n₁‖ * ‖b.coeff (n - n₁)‖ ≤ ‖a‖ * ‖b‖ := by
                have hsq := Finset.sum_mul_sq_le_sq_mul_sq F
                  (fun n₁ ↦ ‖a.coeff n₁‖) (fun n₁ ↦ ‖b.coeff (n - n₁)‖)
                have ha : ∑ n₁ ∈ F, ‖a.coeff n₁‖ ^ 2 ≤ ‖a‖ ^ 2 := by
                  rw [show ‖a‖ = ‖a.1‖ from rfl, RealHSpace.norm_sq_eq_tsum]
                  have hsum_a : Summable (fun k : ℤ ↦ ‖a.coeff k‖ ^ 2) :=
                    (RealHSpace.hasSum_norm_sq a.1).summable.congr fun k ↦ by
                      change TauCeti.CircleSobolev.weight (2 * (0 : ℝ)) k * ‖a.coeff k‖ ^ 2 =
                        ‖a.coeff k‖ ^ 2
                      rw [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul]
                  refine (hsum_a.sum_le_tsum F fun _ _ ↦ sq_nonneg _).trans_eq
                    (tsum_congr fun k ↦ ?_)
                  change ‖a.coeff k‖ ^ 2 =
                    TauCeti.CircleSobolev.weight (2 * (0 : ℝ)) k * ‖a.coeff k‖ ^ 2
                  rw [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul]
                have hb : ∑ n₁ ∈ F, ‖b.coeff (n - n₁)‖ ^ 2 ≤ ‖b‖ ^ 2 := by
                  let emb : ℤ ↪ ℤ := ⟨fun n₁ ↦ n - n₁, fun x y hxy ↦ by dsimp only at hxy; omega⟩
                  have hmap : ∑ n₁ ∈ F, ‖b.coeff (n - n₁)‖ ^ 2 =
                      ∑ k ∈ F.map emb, ‖b.coeff k‖ ^ 2 :=
                    (Finset.sum_map F emb (fun k ↦ ‖b.coeff k‖ ^ 2)).symm
                  rw [hmap, show ‖b‖ = ‖b.1‖ from rfl, RealHSpace.norm_sq_eq_tsum]
                  have hsum_b : Summable (fun k : ℤ ↦ ‖b.coeff k‖ ^ 2) :=
                    (RealHSpace.hasSum_norm_sq b.1).summable.congr fun k ↦ by
                      change TauCeti.CircleSobolev.weight (2 * (0 : ℝ)) k * ‖b.coeff k‖ ^ 2 =
                        ‖b.coeff k‖ ^ 2
                      rw [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul]
                  refine (hsum_b.sum_le_tsum (F.map emb) fun _ _ ↦ sq_nonneg _).trans_eq
                    (tsum_congr fun k ↦ ?_)
                  change ‖b.coeff k‖ ^ 2 =
                    TauCeti.CircleSobolev.weight (2 * (0 : ℝ)) k * ‖b.coeff k‖ ^ 2
                  rw [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul]
                have hprod_le : (∑ n₁ ∈ F, ‖a.coeff n₁‖ * ‖b.coeff (n - n₁)‖) ^ 2 ≤
                    (‖a‖ * ‖b‖) ^ 2 :=
                  hsq.trans ((mul_le_mul ha hb (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                    (sq_nonneg _)).trans_eq (by ring))
                exact (pow_le_pow_iff_left₀
                  (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _)) two_ne_zero).1 hprod_le
              have h1 : ∑ n₁ ∈ F, ‖ug.coeff n₁ - vg.coeff n₁‖ * ‖ug.coeff (n - n₁)‖ ≤
                  ‖ug - vg‖ * ‖ug‖ := by
                simpa only [RealHSpaceZero.coeff_sub] using hcs (ug - vg) ug
              have h2 : ∑ n₁ ∈ F, ‖vg.coeff n₁‖ * ‖ug.coeff (n - n₁) - vg.coeff (n - n₁)‖ ≤
                  ‖vg‖ * ‖ug - vg‖ := by
                simpa only [RealHSpaceZero.coeff_sub] using hcs vg (ug - vg)
              exact add_le_add h1 h2
          _ ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
              have hug : ‖ug‖ ≤ ‖u‖ := norm_dirichletProjRealZero_le M_g u
              have hvg : ‖vg‖ ≤ ‖v‖ := norm_dirichletProjRealZero_le M_g v
              have hd : ‖ug - vg‖ ≤ ‖u - v‖ := by
                change ‖dirichletProjRealZero 0 M_g u - dirichletProjRealZero 0 M_g v‖ ≤ ‖u - v‖
                rw [← map_sub]; exact norm_dirichletProjRealZero_le M_g (u - v)
              nlinarith [norm_nonneg (ug - vg), norm_nonneg (u - v), norm_nonneg u, norm_nonneg v]
      calc |(n : ℝ)| * ‖∑ n₁ ∈ F, _‖
          ≤ ((M_g : ℝ) + 1) * ((‖u‖ + ‖v‖) * ‖u - v‖) :=
            mul_le_mul hn_le hsum_le (norm_nonneg _) (by positivity)
        _ = ((M_g : ℝ) + 1) * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring
    · simp only [hn, ↓reduceIte, coeff_galerkinInterDrift_of_gt M_g r u hn,
        coeff_galerkinInterDrift_of_gt M_g r v hn, sub_zero, norm_zero, le_rfl]
  let B : ℝ := ((M_g : ℝ) + 1) * (‖u‖ + ‖v‖) * ‖u - v‖
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      (norm_nonneg _)
  have hsq : ‖galerkinInterDrift M_g r u - galerkinInterDrift M_g r v‖ ^ 2 ≤
      (galerkinDriftConst M_g * (‖u‖ + ‖v‖) * ‖u - v‖) ^ 2 := by
    let Δ := galerkinInterDrift M_g r u - galerkinInterDrift M_g r v
    have hnorm_sq : ‖Δ‖ ^ 2 = ∑ n ∈ F, ‖Δ.coeff n‖ ^ 2 := by
      rw [show ‖Δ‖ = ‖Δ.1‖ from rfl, RealHSpace.norm_sq_eq_tsum]
      refine (tsum_eq_sum (s := F) fun n hn ↦ ?_).trans (Finset.sum_congr rfl fun n _ ↦ ?_)
      · have hnot := not_mem_box1 hn
        change TauCeti.CircleSobolev.weight (2 * (0 : ℝ)) n *
          ‖(galerkinInterDrift M_g r u - galerkinInterDrift M_g r v).coeff n‖ ^ 2 = 0
        simp [RealHSpaceZero.coeff_sub, coeff_galerkinInterDrift_of_gt M_g r u hnot,
          coeff_galerkinInterDrift_of_gt M_g r v hnot]
      · change TauCeti.CircleSobolev.weight (2 * (0 : ℝ)) n * ‖Δ.coeff n‖ ^ 2 = ‖Δ.coeff n‖ ^ 2
        rw [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul]
    rw [hnorm_sq]
    have hcard : (F.card : ℝ) ≤ 2 * (M_g : ℝ) + 1 := by
      have hc : F.card = 2 * M_g + 1 := by
        simp only [F, Int.card_Icc]; omega
      rw [hc]; push_cast; linarith
    calc ∑ n ∈ F, ‖Δ.coeff n‖ ^ 2
        ≤ ∑ _ ∈ F, B ^ 2 := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hm : |n| ≤ (M_g : ℤ) := abs_le.2 (Finset.mem_Icc.1 hn)
          have h1 := hmode n
          simp only [hm, ↓reduceIte] at h1
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (F.card : ℝ) * B ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (M_g : ℝ) + 1) * B ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg B)
      _ ≤ (2 * (M_g : ℝ) + 1) ^ 2 * B ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg B)
          have hge1 : 1 ≤ 2 * (M_g : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M_g]
          nlinarith
      _ = (galerkinDriftConst M_g * (‖u‖ + ‖v‖) * ‖u - v‖) ^ 2 := by
          dsimp only [galerkinDriftConst, B]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (galerkinDriftConst_pos M_g).le
      (add_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)) two_ne_zero).1 hsq

theorem norm_galerkinInterDrift_le (M_g : ℕ) (r : ℝ) (u : RealHSpaceZero 0) :
    ‖galerkinInterDrift M_g r u‖ ≤ galerkinDriftConst M_g * ‖u‖ ^ 2 := by
  have hz : galerkinInterDrift M_g r 0 = 0 := by
    simpa using galerkinInterDrift_smul M_g r 0 u
  simpa [hz, sq, mul_assoc] using norm_galerkinInterDrift_sub_le M_g r u 0

theorem continuous_galerkinInterDrift_time (M_g : ℕ) (w : RealHSpaceZero 0) :
    Continuous (fun r : ℝ ↦ galerkinInterDrift M_g r w) := by
  let wg := dirichletProjRealZero 0 M_g w
  have hwg_s : ∀ k : ℤ, ¬ |k| ≤ (M_g : ℤ) → wg.coeff k = 0 := supp_dirichletProjRealZero M_g w
  let F : Finset ℤ := Finset.Icc (-(M_g : ℤ)) (M_g : ℤ)
  refine continuous_of_finite_mode_support M_g
    (fun r n hn ↦ coeff_galerkinInterDrift_of_gt M_g r w hn) (fun n ↦ ?_)
  have heq : (fun r : ℝ ↦ (galerkinInterDrift M_g r w).coeff n) =
      fun r : ℝ ↦ opN1Coeff (some M_g) r wg.coeff wg.coeff n :=
    funext fun r ↦ coeff_galerkinInterDrift M_g r w n
  rw [heq]; simp only [opN1Coeff_def]
  split_ifs
  · refine continuous_const.mul (continuous_tsum_of_finite_supp F
      (fun r n₁ hn₁ ↦ by simp [hwg_s n₁ (not_mem_box1 hn₁)])
      (fun n₁ _ ↦ ?_))
    have hc_osc : Continuous (fun r : ℝ ↦ oscPhase r (modulation n n₁ (n - n₁))) := by
      have ho : (fun r : ℝ ↦ oscPhase r (modulation n n₁ (n - n₁))) =
          fun r : ℝ ↦ Complex.exp
            (Complex.I * ((r * (modulation n n₁ (n - n₁) : ℝ) : ℝ) : ℂ)) :=
        funext fun r ↦ oscPhase_def r _
      rw [ho]
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
    exact (hc_osc.mul continuous_const).mul continuous_const
  · exact continuous_const

/-- **Exact $L^2$ skew-symmetry** of `galerkinInterDrift`: for every $w \in L^2_0(\mathbb{T})$,
$\langle \mathrm{galerkinInterDrift}\ M_g\ r\ w, w \rangle_{\mathbb{R}} = 0$ via cyclic permutation
of $(k_1, k_2, k_3) \in [-M_g, M_g]^3$ on $k_1 + k_2 + k_3 = 0$. -/
theorem inner_galerkinInterDrift_self (M_g : ℕ) (r : ℝ) (w : RealHSpaceZero 0) :
    ⟪galerkinInterDrift M_g r w, w⟫_ℝ = 0 := by
  let F : Finset ℤ := Finset.Icc (-(M_g : ℤ)) (M_g : ℤ)
  let wg := dirichletProjRealZero 0 M_g w
  let v := airyGroupRealZero 0 r wg
  have hv_supp : ∀ k : ℤ, k ∉ F → v.coeff k = 0 := fun k hk ↦ by
    have hnot : ¬ |k| ≤ (M_g : ℤ) := not_mem_box1 hk
    change (airyGroupRealZero 0 r (dirichletProjRealZero 0 M_g w)).coeff k = 0
    rw [coeff_airyGroupRealZero, supp_dirichletProjRealZero M_g w k hnot, mul_zero]
  change inner ℝ (galerkinInterDrift M_g r w).1 w.1 = 0
  rw [RealHSpace.inner_eq_tsum]
  have hfin_sum : (∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * (0 : ℝ)) n *
      (star ((galerkinInterDrift M_g r w).1.coeff n) * w.1.coeff n).re) =
      ∑ n ∈ F, ((galerkinInterDrift M_g r w).coeff n * star (wg.coeff n)).re := by
    refine (tsum_eq_sum (s := F) fun n hn ↦ ?_).trans (Finset.sum_congr rfl fun n hn ↦ ?_)
    · change TauCeti.CircleSobolev.weight (2 * (0 : ℝ)) n *
        (star ((galerkinInterDrift M_g r w).coeff n) * w.coeff n).re = 0
      simp [coeff_galerkinInterDrift_of_gt M_g r w (not_mem_box1 hn)]
    · change TauCeti.CircleSobolev.weight (2 * (0 : ℝ)) n *
        (star ((galerkinInterDrift M_g r w).coeff n) * w.coeff n).re = _
      have hm : |n| ≤ (M_g : ℤ) := abs_le.2 (Finset.mem_Icc.1 hn)
      have hwn : w.coeff n = wg.coeff n := by
        change w.coeff n = (dirichletProjRealZero 0 M_g w).coeff n
        simp [hm]
      have hre : (star ((galerkinInterDrift M_g r w).coeff n) * wg.coeff n).re =
          ((galerkinInterDrift M_g r w).coeff n * star (wg.coeff n)).re := by
        have hst : (star ((galerkinInterDrift M_g r w).coeff n * star (wg.coeff n))).re =
            ((galerkinInterDrift M_g r w).coeff n * star (wg.coeff n)).re :=
          Complex.conj_re _
        rw [star_mul, star_star, mul_comm] at hst
        exact hst
      rw [mul_zero, TauCeti.CircleSobolev.weight_zero_left, one_mul, hwn, hre]
  rw [hfin_sum, ← Complex.re_sum]
  suffices hZ : (∑ n ∈ F, (galerkinInterDrift M_g r w).coeff n * star (wg.coeff n)) = 0 by
    rw [hZ, Complex.zero_re]
  have hwg_s : ∀ k : ℤ, ¬ |k| ≤ (M_g : ℤ) → wg.coeff k = 0 := supp_dirichletProjRealZero M_g w
  have hterm_eq : ∀ n ∈ F,
      (galerkinInterDrift M_g r w).coeff n * star (wg.coeff n) =
        ∑ n₁ ∈ F, (-Complex.I * (n : ℂ)) * v.coeff n₁ * v.coeff (n - n₁) * v.coeff (-n) := by
    intro n hn
    have hm : |n| ≤ (M_g : ℤ) := abs_le.2 (Finset.mem_Icc.1 hn)
    rw [coeff_galerkinInterDrift]
    change opN1Coeff (some M_g) r wg.coeff wg.coeff n * star (wg.coeff n) = _
    rw [opN1Coeff_def]
    have hin : inMode (some M_g) n := (inMode_some_iff_abs_le M_g n).2 hm
    simp only [hin, ↓reduceIte]
    have hts : (∑' n₁ : ℤ, oscPhase r (modulation n n₁ (n - n₁)) *
        wg.coeff n₁ * wg.coeff (n - n₁)) =
        ∑ n₁ ∈ F, oscPhase r (modulation n n₁ (n - n₁)) * wg.coeff n₁ * wg.coeff (n - n₁) :=
      tsum_eq_sum fun n₁ hn₁ ↦ by
        simp [hwg_s n₁ (not_mem_box1 hn₁)]
    rw [hts, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    have hmod_phase : oscPhase r (modulation n n₁ (n - n₁)) =
        airyPhase (-r) n * airyPhase r n₁ * airyPhase r (n - n₁) := by
      simp only [oscPhase_def, airyPhase_def, modulation_def]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hv1 : airyPhase r n₁ * wg.coeff n₁ = v.coeff n₁ := rfl
    have hv2 : airyPhase r (n - n₁) * wg.coeff (n - n₁) = v.coeff (n - n₁) := rfl
    have hv3 : airyPhase (-r) n * star (wg.coeff n) = v.coeff (-n) := by
      have hvn : airyPhase r n * wg.coeff n = v.coeff n := rfl
      rw [airyPhase_neg_time, ← star_mul', hvn]
      exact (v.1.coeff_neg n).symm
    calc (-Complex.I * (n : ℂ)) *
          ((oscPhase r (modulation n n₁ (n - n₁)) * wg.coeff n₁ * wg.coeff (n - n₁)) *
            star (wg.coeff n))
        = (-Complex.I * (n : ℂ)) * (airyPhase r n₁ * wg.coeff n₁) *
            (airyPhase r (n - n₁) * wg.coeff (n - n₁)) *
            (airyPhase (-r) n * star (wg.coeff n)) := by rw [hmod_phase]; ring
      _ = (-Complex.I * (n : ℂ)) * v.coeff n₁ * v.coeff (n - n₁) * v.coeff (-n) := by
          rw [hv1, hv2, hv3]
  rw [Finset.sum_congr rfl hterm_eq]
  let S3 : Finset (ℤ × ℤ × ℤ) :=
    (F ×ˢ (F ×ˢ F)).filter (fun q ↦ q.1 + q.2.1 + q.2.2 = 0)
  have hto_S3 : (∑ n ∈ F, ∑ n₁ ∈ F,
      (-Complex.I * (n : ℂ)) * v.coeff n₁ * v.coeff (n - n₁) * v.coeff (-n)) =
      Complex.I * ∑ q ∈ S3, (q.2.2 : ℂ) * v.coeff q.1 * v.coeff q.2.1 * v.coeff q.2.2 := by
    rw [Finset.mul_sum, ← Finset.sum_product']
    have hsplit : ∑ p ∈ F ×ˢ F,
        (-Complex.I * (p.1 : ℂ)) * v.coeff p.2 * v.coeff (p.1 - p.2) * v.coeff (-p.1) =
        ∑ p ∈ (F ×ˢ F).filter (fun p ↦ p.1 - p.2 ∈ F),
          (-Complex.I * (p.1 : ℂ)) * v.coeff p.2 * v.coeff (p.1 - p.2) * v.coeff (-p.1) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp_not ↦ ?_
      have hnotF : p.1 - p.2 ∉ F := fun hm ↦ hp_not (Finset.mem_filter.2 ⟨‹_›, hm⟩)
      simp [hv_supp (p.1 - p.2) hnotF]
    rw [hsplit]
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1 - p.2, -p.1))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
    · obtain ⟨hpF, hsubF⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hpF
      have hnegF : -p.1 ∈ F := by
        simp only [F, Finset.mem_Icc] at hp1 ⊢; omega
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp2, Finset.mem_product.2 ⟨hsubF, hnegF⟩⟩,
        by dsimp only; omega⟩
    · simp only [Prod.mk.injEq] at heq
      ext <;> omega
    · rcases q with ⟨q₁, q₂, q₃⟩
      obtain ⟨hqF, hsum0⟩ := Finset.mem_filter.1 hq
      dsimp only at hsum0
      obtain ⟨hq1, hq23⟩ := Finset.mem_product.1 hqF
      obtain ⟨hq2, hq3⟩ := Finset.mem_product.1 hq23
      have hneg3 : -q₃ ∈ F := by
        simp only [F, Finset.mem_Icc] at hq3 ⊢; omega
      refine ⟨(-q₃, q₁), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hneg3, hq1⟩, ?_⟩, ?_⟩
      · convert hq2 using 1; dsimp only; omega
      · simp only [Prod.mk.injEq]; exact ⟨trivial, by omega, by omega⟩
    · push_cast; ring
  rw [hto_S3]
  have hcyc1 : (∑ q ∈ S3, (q.2.2 : ℂ) * v.coeff q.1 * v.coeff q.2.1 * v.coeff q.2.2) =
      ∑ q ∈ S3, (q.1 : ℂ) * v.coeff q.1 * v.coeff q.2.1 * v.coeff q.2.2 := by
    refine Finset.sum_bij (fun q _ ↦ (q.2.2, q.1, q.2.1))
      (fun q hq ↦ ?_) (fun q₁ _ q₂ _ heq ↦ ?_) (fun q hq ↦ ?_) (fun q _ ↦ by ring)
    · rcases q with ⟨q₁, q₂, q₃⟩
      obtain ⟨hqF, h0⟩ := Finset.mem_filter.1 hq
      dsimp only at h0
      obtain ⟨h1, h23⟩ := Finset.mem_product.1 hqF
      obtain ⟨h2, h3⟩ := Finset.mem_product.1 h23
      exact Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨h3, Finset.mem_product.2 ⟨h1, h2⟩⟩, by dsimp only; omega⟩
    · simp only [Prod.mk.injEq] at heq; ext <;> omega
    · rcases q with ⟨q₁, q₂, q₃⟩
      obtain ⟨hqF, h0⟩ := Finset.mem_filter.1 hq
      dsimp only at h0
      obtain ⟨h1, h23⟩ := Finset.mem_product.1 hqF
      obtain ⟨h2, h3⟩ := Finset.mem_product.1 h23
      exact ⟨(q₂, q₃, q₁), Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨h2, Finset.mem_product.2 ⟨h3, h1⟩⟩, by dsimp only; omega⟩, rfl⟩
  have hcyc2 : (∑ q ∈ S3, (q.2.2 : ℂ) * v.coeff q.1 * v.coeff q.2.1 * v.coeff q.2.2) =
      ∑ q ∈ S3, (q.2.1 : ℂ) * v.coeff q.1 * v.coeff q.2.1 * v.coeff q.2.2 := by
    refine Finset.sum_bij (fun q _ ↦ (q.2.1, q.2.2, q.1))
      (fun q hq ↦ ?_) (fun q₁ _ q₂ _ heq ↦ ?_) (fun q hq ↦ ?_) (fun q _ ↦ by ring)
    · rcases q with ⟨q₁, q₂, q₃⟩
      obtain ⟨hqF, h0⟩ := Finset.mem_filter.1 hq
      dsimp only at h0
      obtain ⟨h1, h23⟩ := Finset.mem_product.1 hqF
      obtain ⟨h2, h3⟩ := Finset.mem_product.1 h23
      exact Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨h2, Finset.mem_product.2 ⟨h3, h1⟩⟩, by dsimp only; omega⟩
    · simp only [Prod.mk.injEq] at heq; ext <;> omega
    · rcases q with ⟨q₁, q₂, q₃⟩
      obtain ⟨hqF, h0⟩ := Finset.mem_filter.1 hq
      dsimp only at h0
      obtain ⟨h1, h23⟩ := Finset.mem_product.1 hqF
      obtain ⟨h2, h3⟩ := Finset.mem_product.1 h23
      exact ⟨(q₃, q₁, q₂), Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨h3, Finset.mem_product.2 ⟨h1, h2⟩⟩, by dsimp only; omega⟩, rfl⟩
  set S_val := ∑ q ∈ S3, (q.2.2 : ℂ) * v.coeff q.1 * v.coeff q.2.1 * v.coeff q.2.2
  have h3zero : (3 : ℂ) * S_val = 0 := by
    have hsum3 : (3 : ℂ) * S_val =
        (∑ q ∈ S3, (q.1 : ℂ) * v.coeff q.1 * v.coeff q.2.1 * v.coeff q.2.2) +
          (∑ q ∈ S3, (q.2.1 : ℂ) * v.coeff q.1 * v.coeff q.2.1 * v.coeff q.2.2) +
          ∑ q ∈ S3, (q.2.2 : ℂ) * v.coeff q.1 * v.coeff q.2.1 * v.coeff q.2.2 := by
      dsimp only [S_val]; rw [← hcyc1, ← hcyc2]; ring
    rw [hsum3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have h0 : ((q.1 + q.2.1 + q.2.2 : ℤ) : ℂ) = 0 := by
      rw [(Finset.mem_filter.1 hq).2]; simp
    calc (q.1 : ℂ) * v.coeff q.1 * v.coeff q.2.1 * v.coeff q.2.2 +
          (q.2.1 : ℂ) * v.coeff q.1 * v.coeff q.2.1 * v.coeff q.2.2 +
          (q.2.2 : ℂ) * v.coeff q.1 * v.coeff q.2.1 * v.coeff q.2.2
        = ((q.1 + q.2.1 + q.2.2 : ℤ) : ℂ) * (v.coeff q.1 * v.coeff q.2.1 * v.coeff q.2.2) := by
          push_cast; ring
      _ = 0 := by rw [h0, zero_mul]
  have hS0 : S_val = 0 := (mul_eq_zero.1 h3zero).resolve_left (by norm_num)
  rw [hS0, mul_zero]

/-- Clamping the state inside `galerkinInterDrift` preserves exact $L^2$ orthogonality against `w`
for ALL radii `R : ℝ` and ALL `w : RealHSpaceZero 0`. -/
theorem inner_galerkinInterDrift_clampBall_self (M_g : ℕ) (r R : ℝ) (w : RealHSpaceZero 0) :
    ⟪galerkinInterDrift M_g r (clampBall R w), w⟫_ℝ = 0 := by
  rw [clampBall_def]
  split_ifs with hw
  · exact inner_galerkinInterDrift_self M_g r w
  · rw [galerkinInterDrift_smul, real_inner_smul_left, inner_galerkinInterDrift_self, mul_zero]

theorem continuous_galerkinInterDrift_clampBall_uncurry (M_g : ℕ) {R : ℝ} (hR : 0 < R) :
    Continuous (fun q : ℝ × RealHSpaceZero 0 ↦
      galerkinInterDrift M_g q.1 (clampBall R q.2)) := by
  let L : ℝ := 4 * galerkinDriftConst M_g * R
  have hL_pos : 0 < L + 1 := by positivity [galerkinDriftConst_pos M_g]
  rw [Metric.continuous_iff]
  intro q₀ ε hε
  obtain ⟨δ₂, hδ₂, ht_cl⟩ := Metric.continuousAt_iff.1
    (continuous_galerkinInterDrift_time M_g (clampBall R q₀.2)).continuousAt
    (ε / 2) (half_pos hε)
  refine ⟨min (ε / (2 * (L + 1))) δ₂, lt_min (by positivity) hδ₂, fun q hdist ↦ ?_⟩
  have hd1_in : ‖q.2 - q₀.2‖ < ε / (2 * (L + 1)) := by
    simpa only [dist_eq_norm] using
      (le_max_right (dist q.1 q₀.1) (dist q.2 q₀.2)).trans_lt (hdist.trans_le (min_le_left _ _))
  have hd2_in : dist q.1 q₀.1 < δ₂ :=
    (le_max_left (dist q.1 q₀.1) (dist q.2 q₀.2)).trans_lt (hdist.trans_le (min_le_right _ _))
  have h1 := norm_galerkinInterDrift_sub_le M_g q.1 (clampBall R q.2) (clampBall R q₀.2)
  have hs : ‖clampBall R q.2‖ + ‖clampBall R q₀.2‖ ≤ 2 * R := by
    linarith [norm_clampBall_le hR.le q.2, norm_clampBall_le hR.le q₀.2]
  have hd := norm_clampBall_sub_le hR q.2 q₀.2
  have hleL : ‖galerkinInterDrift M_g q.1 (clampBall R q.2) -
      galerkinInterDrift M_g q.1 (clampBall R q₀.2)‖ ≤ L * ‖q.2 - q₀.2‖ :=
    h1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hs (galerkinDriftConst_pos M_g).le) hd
      (norm_nonneg _) (by positivity [galerkinDriftConst_pos M_g])).trans_eq
      (by dsimp only [L]; ring))
  have hd1 : dist (galerkinInterDrift M_g q.1 (clampBall R q.2))
      (galerkinInterDrift M_g q.1 (clampBall R q₀.2)) < ε / 2 := by
    rw [dist_eq_norm]
    calc _ ≤ (L + 1) * ‖q.2 - q₀.2‖ := by nlinarith [norm_nonneg (q.2 - q₀.2)]
      _ < (L + 1) * (ε / (2 * (L + 1))) := mul_lt_mul_of_pos_left hd1_in hL_pos
      _ = ε / 2 := by field_simp [hL_pos.ne']
  exact (dist_triangle _ (galerkinInterDrift M_g q.1 (clampBall R q₀.2)) _).trans_lt
    ((add_lt_add hd1 (ht_cl hd2_in)).trans_eq (add_halves ε))

end GalerkinDrift

/-! ### Section 3: Global Galerkin SKdV Existence and Uniform $L^2$ Running-Supremum Bound -/

section GlobalGalerkinSKdV

private lemma airyNoiseIntegrandZero_eq_local {Ω : Type*} (s : ℝ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s) (r : ℝ≥0) (ω : Ω) :
    airyNoiseIntegrandZero s Φ r ω = (airyGroupRealZero s (-(r : ℝ))).comp Φ :=
  ContinuousLinearMap.ext fun f ↦ airyNoiseIntegrandZero_apply s Φ r ω f

private lemma setIntegral_Icc_zero_nnreal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : ∫ s in Icc (0 : ℝ) (0 : ℝ≥0), f s = 0 :=
  MeasureTheory.setIntegral_measure_zero f
    (by rw [NNReal.coe_zero, Real.volume_Icc, sub_self, ENNReal.ofReal_zero])

/-- Universal $M_g$-independent expected running-supremum $L^2$ energy bound on $[0, T]$:
`2 * ‖u₀‖ ^ 2 + 326 * T * ‖Φ‖_HS ^ 2`. -/
@[expose] def skdvEnergyBound (u₀ : RealHSpaceZero 0) (T : ℝ≥0)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0) : ℝ :=
  2 * ‖u₀‖ ^ 2 + 326 * (T : ℝ) * Φ.hilbertSchmidtNorm ^ 2

theorem skdvEnergyBound_nonneg (u₀ : RealHSpaceZero 0) (T : ℝ≥0)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0) :
    0 ≤ skdvEnergyBound u₀ T Φ := by
  unfold skdvEnergyBound; positivity

/-- Clamped Galerkin interaction SDE global solution at clamping radius `R > 0`, together with the
uniform $L^2$ running-supremum energy bound `≤ skdvEnergyBound u₀ T Φ`. -/
theorem exists_clamped_galerkin_inter_sde {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (M_g : ℕ) {R : ℝ} (hR : 0 < R) (T : ℝ≥0)
    (u₀ : RealHSpaceZero 0) {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : IsStochConvInterZero ℱ P β 0 Φ T Ψinter) :
    ∃ X : ℝ≥0 → Ω → RealHSpaceZero 0,
      HasContinuousSupMoment ℱ P T 2 X ∧
      (∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T) ^ 2 ∂P ≤ skdvEnergyBound u₀ T Φ) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T,
        X t ω = dirichletProjRealZero 0 M_g u₀ +
          (∫ s in Icc (0 : ℝ) t,
            galerkinInterDrift M_g (s.toNNReal : ℝ) (clampBall R (X s.toNNReal ω))) +
          Ψinter t ω) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let u₀g := dirichletProjRealZero 0 M_g u₀
  let b : ℝ≥0 → Ω → RealHSpaceZero 0 → RealHSpaceZero 0 :=
    fun s _ x ↦ galerkinInterDrift M_g (s : ℝ) (clampBall R x)
  let σ : ℝ≥0 → Ω → RealHSpaceZero 0 → (RealHSpace 0 →L[ℝ] RealHSpaceZero 0) :=
    fun s ω _ ↦ airyNoiseIntegrandZero 0 Φ s ω
  let C0 : ℝ := max (galerkinDriftConst M_g * R ^ 2) Φ.hilbertSchmidtNorm
  let L : ℝ := 4 * galerkinDriftConst M_g * R
  have hC0 : 0 ≤ C0 := le_max_of_le_right (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
  have hL : 0 ≤ L := by positivity [galerkinDriftConst_pos M_g]
  have hb_prog : ∀ x : RealHSpaceZero 0, IsStronglyProgressiveOn ℱ T (fun t ω ↦ b t ω x) := by
    intro x t _
    let mP : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
    have hm_fst : @Measurable (Iic t × Ω) (Iic t) mP Subtype.instMeasurableSpace Prod.fst :=
      @measurable_fst _ _ Subtype.instMeasurableSpace (ℱ t)
    have hc : Continuous (fun q : Iic t ↦
        galerkinInterDrift M_g (q.1 : ℝ) (clampBall R x)) :=
      (continuous_galerkinInterDrift_time M_g (clampBall R x)).comp
        (NNReal.continuous_coe.comp continuous_subtype_val)
    exact hc.stronglyMeasurable.comp_measurable hm_fst
  have hσ_prog : ∀ x : RealHSpaceZero 0, IsStronglyProgressiveOn ℱ T (fun t ω ↦ σ t ω x) :=
    fun _ ↦ isStronglyProgressiveOn_airyNoiseIntegrandZero ℱ T hΦ
  have hσ_hs : ∀ t ≤ T, ∀ ω x, (σ t ω x).IsHilbertSchmidt := fun t _ ω _ ↦ by
    change (airyNoiseIntegrandZero 0 Φ t ω).IsHilbertSchmidt
    rw [airyNoiseIntegrandZero_eq_local]
    exact isHilbertSchmidt_airyGroupRealZero_comp (-(t : ℝ)) hΦ
  have hb_bd : ∀ t ≤ T, ∀ ω x, ‖b t ω x‖ ≤ C0 := fun t _ _ x ↦ by
    refine (norm_galerkinInterDrift_le M_g (t : ℝ) (clampBall R x)).trans ?_
    have hcl := pow_le_pow_left₀ (norm_nonneg _) (norm_clampBall_le hR.le x) 2
    exact (mul_le_mul_of_nonneg_left hcl (galerkinDriftConst_pos M_g).le).trans
      (le_max_left _ _)
  have hσ_bd : ∀ t ≤ T, ∀ ω x, (σ t ω x).hilbertSchmidtNorm ≤ C0 := fun t _ ω _ ↦ by
    change (airyNoiseIntegrandZero 0 Φ t ω).hilbertSchmidtNorm ≤ C0
    rw [airyNoiseIntegrandZero_eq_local, hilbertSchmidtNorm_airyGroupRealZero_comp]
    exact le_max_right _ _
  have hb_lip : ∀ t ≤ T, ∀ ω x y, ‖b t ω x - b t ω y‖ ≤ L * ‖x - y‖ := fun t _ ω x y ↦ by
    have h1 := norm_galerkinInterDrift_sub_le M_g (t : ℝ) (clampBall R x) (clampBall R y)
    have hsum : ‖clampBall R x‖ + ‖clampBall R y‖ ≤ 2 * R := by
      linarith [norm_clampBall_le hR.le x, norm_clampBall_le hR.le y]
    have hd := norm_clampBall_sub_le hR x y
    calc ‖b t ω x - b t ω y‖
        ≤ galerkinDriftConst M_g * (2 * R) * (2 * ‖x - y‖) :=
          h1.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left hsum (galerkinDriftConst_pos M_g).le) hd
            (norm_nonneg _) (by positivity [galerkinDriftConst_pos M_g]))
      _ = L * ‖x - y‖ := by dsimp only [L]; ring
  have hσ_lip : ∀ t ≤ T, ∀ ω x y, (σ t ω x - σ t ω y).hilbertSchmidtNorm ≤ L * ‖x - y‖ :=
    fun _ _ _ x y ↦ by
      simp only [σ, sub_self, ContinuousLinearMap.hilbertSchmidtNorm_zero]
      exact mul_nonneg hL (norm_nonneg _)
  obtain ⟨X, I, hX_sup, hI, hrep_I⟩ := exists_globalLipschitz_hilbert_sde hβ realFourierBasis T
    (ξ := fun _ ↦ u₀g) stronglyMeasurable_const (memLp_const u₀g)
    hC0 hL hb_prog hσ_prog hσ_hs hb_bd hσ_bd hb_lip hσ_lip
  have hΨ_w : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (airyNoiseIntegrandZero 0 Φ) Ψinter := isStochConvInterZero_iff.1 hΨ
  have hI_eq_Ψ : ∀ᵐ ω ∂P, ∀ t ≤ T, I t ω = Ψinter t ω :=
    hI.ae_forall_eq_of_ae_eq hβ hΨ_w (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
  have hrep : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = u₀g + (∫ s in Icc (0 : ℝ) t, b s.toNNReal ω (X s.toNNReal ω)) + Ψinter t ω := by
    filter_upwards [hrep_I, hI_eq_Ψ] with ω h1 h2 t ht
    rw [h1 t ht, h2 t ht]
  let bX : ℝ≥0 → Ω → RealHSpaceZero 0 := fun r ω ↦ b r ω (X r ω)
  have hrep0 : ∀ᵐ ω ∂P, ∀ r ≤ T,
      X r ω = X 0 ω + (∫ s in Icc (0 : ℝ) r, bX s.toNNReal ω) + Ψinter r ω := by
    filter_upwards [hrep] with ω hω r hr
    have h0 := hω 0 zero_le
    rw [setIntegral_Icc_zero_nnreal, hΨ_w.eval_zero ω, add_zero, add_zero] at h0
    rw [h0]; exact hω r hr
  have hb_ae : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ bX s.toNNReal ω) (Icc (0 : ℝ) T) := by
    refine Eventually.of_forall fun ω ↦ ?_
    have hc : ContinuousOn (fun s : ℝ ↦ bX s.toNNReal ω) (Icc (0 : ℝ) T) := by
      refine ((continuous_galerkinInterDrift_clampBall_uncurry M_g hR).comp_continuousOn
        (continuousOn_id.prodMk ((hX_sup.continuousOn_path ω).comp
          continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
            Real.toNNReal_le_iff_le_coe.2 hs.2))).congr fun s hs ↦ ?_
      change galerkinInterDrift M_g (s.toNNReal : ℝ) (clampBall R (X s.toNNReal ω)) =
        galerkinInterDrift M_g s (clampBall R (X s.toNNReal ω))
      rw [Real.coe_toNNReal s hs.1]
    exact hc.integrableOn_Icc
  obtain ⟨M_in, hM_in⟩ := hβ.exists_isCylindricalInnerIntegral realFourierBasis T hX_sup
    hΨ_w.isStronglyProgressiveOn (fun _ hr ↦ hΨ_w.isHilbertSchmidt hr)
    hΨ_w.ae_integrableOn_hilbertSchmidtNorm_sq hΨ_w.integrable_integral_hilbertSchmidtNorm_sq
  have hito := ito_norm_sq_hilbert hβ (Y := X) (b := bX) hX_sup hb_ae hΨ_w hM_in hrep0
  let SX : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)
  let SM : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |M_in t ω|) '' Iic T)
  have hSX_pt : ∀ᵐ ω ∂P,
      SX ω ^ 2 ≤ ‖u₀‖ ^ 2 + 2 * SM ω + (T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 := by
    filter_upwards [hito, hrep] with ω hω hrepω
    have h0 : X 0 ω = u₀g := by
      have h := hrepω 0 zero_le
      simpa [setIntegral_Icc_zero_nnreal, hΨ_w.eval_zero ω] using h
    have hSM_nn : 0 ≤ SM ω := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
    have hSX_nn : 0 ≤ SX ω := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
    have hrhs_nn : 0 ≤ ‖u₀‖ ^ 2 + 2 * SM ω + (T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 := by positivity
    have hsup_le : SX ω ≤ Real.sqrt (‖u₀‖ ^ 2 + 2 * SM ω +
        (T : ℝ) * Φ.hilbertSchmidtNorm ^ 2) := by
      refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [← Real.sqrt_sq (norm_nonneg (X t ω))]
      refine Real.sqrt_le_sqrt ?_
      rw [hω t ht, h0]
      have hskew : ∫ s in Icc (0 : ℝ) t,
          ⟪bX s.toNNReal ω, X s.toNNReal ω⟫_ℝ = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
        exact inner_galerkinInterDrift_clampBall_self M_g (s.toNNReal : ℝ) R (X s.toNNReal ω)
      have hhs_int : ∫ s in Icc (0 : ℝ) t,
          (airyNoiseIntegrandZero 0 Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 =
          (t : ℝ) * Φ.hilbertSchmidtNorm ^ 2 := by
        have heq_f : (fun s : ℝ ↦
            (airyNoiseIntegrandZero 0 Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) =
            fun _ ↦ Φ.hilbertSchmidtNorm ^ 2 := funext fun s ↦ by
          rw [airyNoiseIntegrandZero_eq_local, hilbertSchmidtNorm_airyGroupRealZero_comp]
        rw [heq_f, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (NNReal.coe_nonneg t)]
        ring
      have hM_le : M_in t ω ≤ SM ω :=
        (le_abs_self _).trans
          (abs_le_sSup_image_Iic ht (hM_in.hasContinuousSupMoment.continuousOn_path ω))
      have hu₀_le : ‖u₀g‖ ^ 2 ≤ ‖u₀‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_dirichletProjRealZero_le M_g u₀) 2
      have ht_le : (t : ℝ) * Φ.hilbertSchmidtNorm ^ 2 ≤ (T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 :=
        mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ht) (sq_nonneg _)
      rw [hskew, mul_zero, add_zero, hhs_int]
      linarith
    have hsq := pow_le_pow_left₀ hSX_nn hsup_le 2
    rwa [Real.sq_sqrt hrhs_nn] at hsq
  have hSX_sq_int : Integrable (fun ω ↦ SX ω ^ 2) P := hX_sup.memLp_sSup_norm.integrable_sq
  have hSX_int : Integrable SX P :=
    (hX_sup.memLp_sSup_norm.mono_exponent one_le_two).integrable le_rfl
  have hSM_int : Integrable SM P := by
    have heq : SM = fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖M_in t ω‖) '' Iic T) := by
      funext ω; simp [SM, Real.norm_eq_abs]
    rw [heq]
    exact hM_in.hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl
  have hint_step := integral_mono_ae hSX_sq_int
    (((integrable_const (‖u₀‖ ^ 2)).fun_add (hSM_int.const_mul 2)).fun_add
      (integrable_const ((T : ℝ) * Φ.hilbertSchmidtNorm ^ 2))) hSX_pt
  rw [integral_add ((integrable_const _).fun_add (hSM_int.const_mul 2)) (integrable_const _),
    integral_add (integrable_const _) (hSM_int.const_mul 2),
    integral_const, integral_const, probReal_univ, one_smul, one_smul,
    integral_const_mul] at hint_step
  have hbdg := hM_in.integral_sSup_abs_le_bdg hβ
  have hbdg_rhs : (∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T) *
      Real.sqrt (∫ s in Icc (0 : ℝ) T,
        (airyNoiseIntegrandZero 0 Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) =
      Real.sqrt (T : ℝ) * Φ.hilbertSchmidtNorm * ∫ ω, SX ω ∂P := by
    have hconst : ∀ (ω : Ω), Real.sqrt (∫ s in Icc (0 : ℝ) T,
        (airyNoiseIntegrandZero 0 Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) =
        Real.sqrt (T : ℝ) * Φ.hilbertSchmidtNorm := fun ω ↦ by
      have heq_f : (fun s : ℝ ↦
          (airyNoiseIntegrandZero 0 Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) =
          fun _ ↦ Φ.hilbertSchmidtNorm ^ 2 := funext fun s ↦ by
        rw [airyNoiseIntegrandZero_eq_local, hilbertSchmidtNorm_airyGroupRealZero_comp]
      rw [heq_f, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (NNReal.coe_nonneg T),
        sub_zero, Real.sqrt_mul (NNReal.coe_nonneg T),
        Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)]
    have hcongr : (fun ω : Ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T) *
        Real.sqrt (∫ s in Icc (0 : ℝ) T,
          (airyNoiseIntegrandZero 0 Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)) =
        fun ω ↦ (Real.sqrt (T : ℝ) * Φ.hilbertSchmidtNorm) * SX ω :=
      funext fun ω ↦ by rw [hconst ω]; dsimp only [SX]; ring
    rw [hcongr, integral_const_mul]
  rw [hbdg_rhs] at hbdg
  change ∫ ω, SM ω ∂P ≤ _ at hbdg
  have hyoung : 18 * (Real.sqrt (T : ℝ) * Φ.hilbertSchmidtNorm * ∫ ω, SX ω ∂P) ≤
      (1 / 2 : ℝ) * (∫ ω, SX ω ^ 2 ∂P) + 162 * (T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 := by
    let α : ℝ := 18 * Real.sqrt (T : ℝ) * Φ.hilbertSchmidtNorm
    have hpt : ∀ ω, α * SX ω ≤ (1 / 2 : ℝ) * SX ω ^ 2 + (1 / 2 : ℝ) * α ^ 2 := fun ω ↦ by
      nlinarith [sq_nonneg (SX ω - α)]
    have hm := integral_mono (hSX_int.const_mul α)
      ((hSX_sq_int.const_mul (1 / 2)).fun_add (integrable_const ((1 / 2 : ℝ) * α ^ 2))) hpt
    rw [integral_const_mul, integral_add (hSX_sq_int.const_mul (1 / 2)) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hm
    have hα2 : (1 / 2 : ℝ) * α ^ 2 = 162 * (T : ℝ) * Φ.hilbertSchmidtNorm ^ 2 := by
      dsimp only [α]
      rw [mul_pow, mul_pow, Real.sq_sqrt (NNReal.coe_nonneg T)]
      ring
    have hα_lhs : α * ∫ ω, SX ω ∂P =
        18 * (Real.sqrt (T : ℝ) * Φ.hilbertSchmidtNorm * ∫ ω, SX ω ∂P) := by
      dsimp only [α]; ring
    linarith only [hm, hα2, hα_lhs]
  have henergy : ∫ ω, SX ω ^ 2 ∂P ≤ skdvEnergyBound u₀ T Φ := by
    unfold skdvEnergyBound
    linarith only [hint_step, hbdg, hyoung]
  exact ⟨X, hX_sup, henergy, hrep⟩

/-- **Global existence and uniform $L^2$ energy bound for Galerkin SKdV (`M = some M_g`)**:
given any $u_0 \in L^2_0(\mathbb{T})$, any Hilbert–Schmidt $\Phi_g : L^2 \to L^2_0$ whose range is
supported on $|n| \le M_g$ (e.g. $\Phi_g = \mathrm{hsTruncZero}\ 0\ L\ \Phi$ with $L \le M_g$), and
its interaction-picture stochastic convolution $\bm{\Psi}_g$, there exists an adapted continuous
process $u_g$ on $[0, T]$ supported on $|n| \le M_g$ that almost surely satisfies
`IsSKdVMildSolOn (some M_g) T (dirichletProjRealZero 0 M_g u₀) ... u_g` and obeys
$\mathbb{E}[\sup_{t \le T} \|u_g(t)\|_{L^2}^2] \le \mathrm{skdvEnergyBound}\ u_0\ T\ \Phi_g$. -/
theorem exists_galerkin_skdv_mild_sol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (M_g : ℕ) (T : ℝ≥0)
    (u₀ : RealHSpaceZero 0)
    {Φ_g : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ_g : Φ_g.IsHilbertSchmidt)
    (hΦ_supp : ∀ (f : RealHSpace 0) (n : ℤ), ¬ |n| ≤ (M_g : ℤ) → (Φ_g f).coeff n = 0)
    {Ψinter_g : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : IsStochConvInterZero ℱ P β 0 Φ_g T Ψinter_g) :
    ∃ u_g : ℝ≥0 → Ω → RealHSpaceZero 0,
      HasContinuousSupMoment ℱ P T 2 u_g ∧
      (∀ t ≤ T, ∀ ω, dirichletProjRealZero 0 M_g (u_g t ω) = u_g t ω) ∧
      (∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖u_g t ω‖) '' Iic T) ^ 2 ∂P ≤ skdvEnergyBound u₀ T Φ_g) ∧
      (∀ᵐ ω ∂P, IsSKdVMildSolOn (some M_g) T (dirichletProjRealZero 0 M_g u₀)
        (stochConvZeroOfInter 0 Ψinter_g) u_g ω) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let PM := dirichletProjRealZero 0 M_g
  let Ψproj : ℝ≥0 → Ω → RealHSpaceZero 0 := fun t ω ↦ PM (Ψinter_g t ω)
  have hΨ_w : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (airyNoiseIntegrandZero 0 Φ_g) Ψinter_g := isStochConvInterZero_iff.1 hΨ
  have hΨproj_w : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (airyNoiseIntegrandZero 0 Φ_g) Ψproj := by
    refine (hΨ_w.comp_left hβ PM).congr_integrand fun r _ ω ↦ ?_
    refine ContinuousLinearMap.ext fun f ↦ ext_realHSpaceZero fun n ↦ ?_
    change (PM (airyNoiseIntegrandZero 0 Φ_g r ω f)).coeff n =
      (airyNoiseIntegrandZero 0 Φ_g r ω f).coeff n
    rw [airyNoiseIntegrandZero_eq_local, ContinuousLinearMap.comp_apply,
      coeff_dirichletProjRealZero, coeff_airyGroupRealZero]
    by_cases hn : |n| ≤ (M_g : ℤ)
    · simp [hn]
    · simp [hn, hΦ_supp f n hn]
  have hΨproj : IsStochConvInterZero ℱ P β 0 Φ_g T Ψproj := isStochConvInterZero_iff.2 hΨproj_w
  have hΨ_ae_eq : ∀ᵐ ω ∂P, ∀ t ≤ T, Ψproj t ω = Ψinter_g t ω :=
    hΨproj_w.ae_forall_eq_of_ae_eq hβ hΨ_w
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
  have hex_k (k : ℕ) := exists_clamped_galerkin_inter_sde hβ M_g
    (show (0 : ℝ) < (k : ℝ) + 1 by positivity) T u₀ hΦ_g hΨproj
  let Xk : ℕ → ℝ≥0 → Ω → RealHSpaceZero 0 := fun k ↦ (hex_k k).choose
  have hXk_sup (k : ℕ) : HasContinuousSupMoment ℱ P T 2 (Xk k) := (hex_k k).choose_spec.1
  have hXk_en (k : ℕ) :
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖Xk k t ω‖) '' Iic T) ^ 2 ∂P ≤ skdvEnergyBound u₀ T Φ_g :=
    (hex_k k).choose_spec.2.1
  have hXk_rep_all : ∀ᵐ ω ∂P, ∀ (k : ℕ), ∀ t ≤ T,
      Xk k t ω = PM u₀ + (∫ s in Icc (0 : ℝ) t,
        galerkinInterDrift M_g (s.toNNReal : ℝ) (clampBall ((k : ℝ) + 1) (Xk k s.toNNReal ω))) +
        Ψproj t ω := ae_all_iff.2 fun k ↦ (hex_k k).choose_spec.2.2
  let τ : ℕ → Ω → ℝ≥0 := fun k ↦ hitTime T ((k : ℝ) + 1) (Xk k)
  let Eset : ℕ → Set Ω := fun k ↦ {ω | τ k ω < T}
  have hsum_P : ∑' k : ℕ, P (Eset k) ≠ ⊤ := by
    let C1 := skdvEnergyBound u₀ T Φ_g
    have hC1_nn : 0 ≤ C1 := skdvEnergyBound_nonneg u₀ T Φ_g
    have hE_le (k : ℕ) : P (Eset k) ≤ ENNReal.ofReal (C1 / ((k : ℝ) + 1) ^ 2) := by
      let Sk : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Xk k t ω‖) '' Iic T)
      have hsub : Eset k ⊆ {ω | ((k : ℝ) + 1) ^ 2 ≤ Sk ω ^ 2} := by
        intro ω hω
        have hlt : τ k ω < T := hω
        have hge : (k : ℝ) + 1 ≤ Sk ω := by
          by_contra hlt_S
          have heq := hitTime_eq_T_of_sSup_lt ((hXk_sup k).continuousOn_path ω)
            (by rw [runningSupNorm_def]; exact lt_of_not_ge hlt_S)
          exact hlt.ne heq
        exact pow_le_pow_left₀ (by positivity) hge 2
      have hSk2_int := (hXk_sup k).memLp_sSup_norm.integrable_sq
      have hmark := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hSk2_int (((k : ℝ) + 1) ^ 2)
      have hpos : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
      have hreal : P.real (Eset k) ≤ C1 / ((k : ℝ) + 1) ^ 2 :=
        (measureReal_mono hsub).trans ((le_div_iff₀' hpos).2 (hmark.trans (hXk_en k)))
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (Eset k))]
      exact ENNReal.ofReal_le_ofReal hreal
    have hsumR : Summable (fun k : ℕ ↦ C1 / ((k : ℝ) + 1) ^ 2) := by
      have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (2 : ℝ)) :=
        Real.summable_one_div_nat_rpow.2 (by norm_num)
      have hp1 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
        (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).2
          (hp.congr fun n ↦ by rw [Real.rpow_two])
      exact (hp1.mul_left C1).congr fun k ↦ by push_cast; ring
    have hne : ∑' k : ℕ, ENNReal.ofReal (C1 / ((k : ℝ) + 1) ^ 2) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ div_nonneg hC1_nn (sq_nonneg _)) hsumR]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hne (tsum_le_tsum hE_le)
  have hbc : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ Eset k := ae_eventually_notMem hsum_P
  let k0 : ℕ := Nat.ceil ‖PM u₀‖
  have hk0_ge : ‖PM u₀‖ ≤ (k0 : ℝ) := Nat.le_ceil _
  let good : Set Ω := {ω |
    (∀ k : ℕ, ∀ t ≤ T, Xk k t ω = PM u₀ + (∫ s in Icc (0 : ℝ) t,
      galerkinInterDrift M_g (s.toNNReal : ℝ) (clampBall ((k : ℝ) + 1) (Xk k s.toNNReal ω))) +
      Ψproj t ω) ∧
    (∃ K : ℕ, k0 ≤ K ∧ ∀ k ≥ K, τ k ω = T)}
  have hgood_ae : ∀ᵐ ω ∂P, ω ∈ good := by
    filter_upwards [hXk_rep_all, hbc] with ω hrepω hbcω
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hbcω
    refine ⟨hrepω, max k0 K₁, le_max_left _ _, fun k hk ↦ ?_⟩
    have hnE := hK₁ k ((le_max_right k0 K₁).trans hk)
    exact le_antisymm (by simp only [τ, hitTime_def]; exact firstHitTime_le T _ _ _)
      (le_of_not_gt hnE)
  have hPgoodc : P goodᶜ = 0 := ae_iff.1 hgood_ae
  let bad : Set Ω := toMeasurable P goodᶜ
  have hbad_meas : MeasurableSet bad := measurableSet_toMeasurable P goodᶜ
  have hPbad : P bad = 0 := by rw [measure_toMeasurable, hPgoodc]
  have hbad_F0 : MeasurableSet[ℱ 0] bad := hβ.measurableSet_zero_of_null hbad_meas hPbad
  have hconsist : ∀ {ω : Ω}, ω ∈ good → ∀ {k m : ℕ}, k0 ≤ k → k ≤ m →
      ∀ t ≤ τ k ω, Xk k t ω = Xk m t ω := by
    intro ω ⟨hrepω, _⟩ k m hk0_k hkm
    let σ_km : ℝ≥0 := min (τ k ω) (τ m ω)
    have hσ_le_T : σ_km ≤ T := (min_le_left _ _).trans (by simp [τ, hitTime_def, firstHitTime_le])
    have hX0_eq (j : ℕ) : Xk j 0 ω = PM u₀ := by
      have h := hrepω j 0 zero_le
      simpa [setIntegral_Icc_zero_nnreal, hΨproj_w.eval_zero ω] using h
    have hnorm_le_stop : ∀ (j : ℕ), k0 ≤ j → ∀ r ≤ τ j ω, ‖Xk j r ω‖ ≤ (j : ℝ) + 1 := by
      intro j hj r hr
      rcases eq_zero_or_pos (τ j ω) with h0 | hpos
      · have hr0 : r = 0 := le_zero_iff.1 (hr.trans_eq h0)
        rw [hr0, hX0_eq j]
        have hj_cast : (k0 : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 hj
        linarith
      · exact norm_le_of_le_hitTime_of_pos ((hXk_sup j).continuousOn_path ω) hpos hr
    let g : ℝ≥0 → ℝ := fun t ↦ ‖Xk k t ω - Xk m t ω‖
    have hg_zero : ∀ t ≤ σ_km, g t = 0 := by
      refine eq_zero_of_le_integral_Icc
        (L := 2 * galerkinDriftConst M_g * ((m : ℝ) + 1))
        (by positivity [galerkinDriftConst_pos M_g])
        (fun _ _ ↦ norm_nonneg _)
        ((((hXk_sup k).continuousOn_path ω).sub ((hXk_sup m).continuousOn_path ω)).norm.mono
          (Iic_subset_Iic.2 hσ_le_T))
        (fun t ht ↦ ?_)
      have htT : t ≤ T := ht.trans hσ_le_T
      have htk : t ≤ τ k ω := ht.trans (min_le_left _ _)
      have htm : t ≤ τ m ω := ht.trans (min_le_right _ _)
      have hdiff : Xk k t ω - Xk m t ω =
          (∫ s in Icc (0 : ℝ) t, galerkinInterDrift M_g (s.toNNReal : ℝ)
            (clampBall ((k : ℝ) + 1) (Xk k s.toNNReal ω))) -
          (∫ s in Icc (0 : ℝ) t, galerkinInterDrift M_g (s.toNNReal : ℝ)
            (clampBall ((m : ℝ) + 1) (Xk m s.toNNReal ω))) := by
        rw [hrepω k t htT, hrepω m t htT]; abel
      have hint_j (j : ℕ) : IntegrableOn (fun s : ℝ ↦
          galerkinInterDrift M_g (s.toNNReal : ℝ)
            (clampBall ((j : ℝ) + 1) (Xk j s.toNNReal ω))) (Icc (0 : ℝ) t) :=
        ((continuous_galerkinInterDrift_clampBall_uncurry M_g
          (show (0 : ℝ) < (j : ℝ) + 1 by positivity)).comp_continuousOn
          ((NNReal.continuous_coe.comp continuous_real_toNNReal).continuousOn.prodMk
            (((hXk_sup j).continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
              fun s (hs : s ∈ Icc (0 : ℝ) t) ↦
                (Real.toNNReal_le_iff_le_coe.2 hs.2).trans htT))).integrableOn_Icc
      dsimp only [g]
      rw [hdiff, ← integral_sub (hint_j k) (hint_j m)]
      have hg_int : IntegrableOn (fun s : ℝ ↦ g s.toNNReal) (Icc (0 : ℝ) t) :=
        (((((hXk_sup k).continuousOn_path ω).sub ((hXk_sup m).continuousOn_path ω)).norm.comp
          continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) t) ↦
            (Real.toNNReal_le_iff_le_coe.2 hs.2).trans htT)).integrableOn_Icc
      calc ‖∫ s in Icc (0 : ℝ) t, _‖
          ≤ ∫ s in Icc (0 : ℝ) t, ‖galerkinInterDrift M_g (s.toNNReal : ℝ)
              (clampBall ((k : ℝ) + 1) (Xk k s.toNNReal ω)) -
              galerkinInterDrift M_g (s.toNNReal : ℝ)
              (clampBall ((m : ℝ) + 1) (Xk m s.toNNReal ω))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Icc (0 : ℝ) t,
            (2 * galerkinDriftConst M_g * ((m : ℝ) + 1)) * g s.toNNReal := by
            refine setIntegral_mono_on (hint_j k |>.sub (hint_j m)).norm
              (hg_int.const_mul _) measurableSet_Icc fun s hs ↦ ?_
            have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
            have hnk := hnorm_le_stop k hk0_k s.toNNReal (hst.trans htk)
            have hnm := hnorm_le_stop m (hk0_k.trans hkm) s.toNNReal (hst.trans htm)
            have hck : clampBall ((k : ℝ) + 1) (Xk k s.toNNReal ω) = Xk k s.toNNReal ω := by
              rw [clampBall_def]; simp only [hnk, ↓reduceIte]
            have hcm : clampBall ((m : ℝ) + 1) (Xk m s.toNNReal ω) = Xk m s.toNNReal ω := by
              rw [clampBall_def]; simp only [hnm, ↓reduceIte]
            rw [hck, hcm]
            have h1 := norm_galerkinInterDrift_sub_le M_g (s.toNNReal : ℝ)
              (Xk k s.toNNReal ω) (Xk m s.toNNReal ω)
            have hkm_r : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hkm
            have hsum : ‖Xk k s.toNNReal ω‖ + ‖Xk m s.toNNReal ω‖ ≤ 2 * ((m : ℝ) + 1) := by
              linarith
            exact h1.trans ((mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsum (galerkinDriftConst_pos M_g).le)
              (norm_nonneg _)).trans_eq (by dsimp only [g]; ring))
        _ = (2 * galerkinDriftConst M_g * ((m : ℝ) + 1)) *
            ∫ s in Icc (0 : ℝ) t, g s.toNNReal := integral_const_mul _ _
    have hτ_le : τ k ω ≤ τ m ω := by
      by_contra hgt
      have hlt : τ m ω < τ k ω := lt_of_not_ge hgt
      have hτm_lt_T : τ m ω < T :=
        hlt.trans_le (by simp [τ, hitTime_def, firstHitTime_le])
      have h_eq_on : ∀ s ≤ τ m ω, Xk m s ω = Xk k s ω := fun s hs ↦
        (sub_eq_zero.1 (norm_eq_zero.1 (hg_zero s (le_min (hs.trans hlt.le) hs)))).symm
      have hsup_le : runningSupNorm (fun s ↦ Xk m s ω) (τ m ω) ≤ (k : ℝ) + 1 := by
        refine runningSupNorm_le_of_le (by positivity) fun s hs ↦ ?_
        rw [h_eq_on s hs]
        exact hnorm_le_stop k hk0_k s (hs.trans hlt.le)
      have hlt_m1 : (k : ℝ) + 1 < (m : ℝ) + 1 := by
        have hkltm : k < m := lt_of_le_of_ne hkm fun h ↦ by subst h; exact hlt.false
        exact_mod_cast Nat.succ_lt_succ hkltm
      obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.1
        (((hXk_sup m).continuousOn_path ω).continuousAt
          (Iic_mem_nhds hτm_lt_T))
        (((m : ℝ) + 1 - ((k : ℝ) + 1)) / 2) (by linarith)
      let t_ext : ℝ≥0 := min T (τ m ω + Real.toNNReal (δ / 2))
      have hτm_lt_ext : τ m ω < t_ext := by
        refine lt_min hτm_lt_T ?_
        exact lt_add_of_pos_right _ (Real.toNNReal_pos.2 (half_pos hδ_pos))
      obtain ⟨s_bad, hs_lt, hs_ge⟩ : ∃ s < t_ext, (m : ℝ) + 1 ≤ ‖Xk m s ω‖ := by
        by_contra hall; push Not at hall
        have hle_t : t_ext ≤ τ m ω := by
          simp only [τ, hitTime_def, firstHitTime]
          refine le_csInf ⟨T, Or.inr rfl⟩ fun s hs ↦ ?_
          rcases hs with ⟨_, hsM⟩ | rfl
          · by_contra hlt_s; exact (hall s (lt_of_not_ge hlt_s)).not_ge hsM
          · exact min_le_left _ _
        exact hτm_lt_ext.not_ge hle_t
      by_cases hs_le : s_bad ≤ τ m ω
      · have h1 := (norm_le_runningSupNorm
          ((hXk_sup m).continuousOn_path ω) hτm_lt_T.le hs_le).trans hsup_le
        linarith
      · have hs_gt : τ m ω < s_bad := lt_of_not_ge hs_le
        have hs_gt_r : (τ m ω : ℝ) < (s_bad : ℝ) := NNReal.coe_lt_coe.2 hs_gt
        have hdist : dist s_bad (τ m ω) < δ := by
          rw [NNReal.dist_eq, abs_of_pos (sub_pos.2 hs_gt_r)]
          have hle_add : (s_bad : ℝ) < (τ m ω : ℝ) + (Real.toNNReal (δ / 2) : ℝ) := by
            exact_mod_cast (hs_lt.trans_le (min_le_right _ _))
          rw [Real.coe_toNNReal _ (by positivity)] at hle_add
          linarith
        have hclose := hδ_lt hdist
        rw [dist_eq_norm] at hclose
        have h_at_τ : ‖Xk m (τ m ω) ω‖ ≤ (k : ℝ) + 1 :=
          (norm_le_runningSupNorm
            ((hXk_sup m).continuousOn_path ω) hτm_lt_T.le le_rfl).trans hsup_le
        have htri := norm_add_le (Xk m (τ m ω) ω) (Xk m s_bad ω - Xk m (τ m ω) ω)
        rw [add_sub_cancel] at htri
        linarith
    intro t ht
    exact sub_eq_zero.1 (norm_eq_zero.1 (hg_zero t (le_min ht (ht.trans hτ_le))))
  let bm_u : ℝ≥0 → Ω → RealHSpaceZero 0 := fun t ω ↦
    if ω ∈ bad then 0 else limUnder atTop (fun k ↦ Xk k t ω)
  have hgood_of_nbad {ω : Ω} (hω : ω ∉ bad) : ω ∈ good :=
    not_not.1 fun hng ↦ hω (subset_toMeasurable P goodᶜ hng)
  have hev_eq {ω : Ω} (hω : ω ∉ bad) :
      ∃ K : ℕ, k0 ≤ K ∧ τ K ω = T ∧ ∀ t ≤ T, bm_u t ω = Xk K t ω := by
    obtain ⟨K, hk0K, hKT⟩ := (hgood_of_nbad hω).2
    refine ⟨K, hk0K, hKT K le_rfl, fun t ht ↦ ?_⟩
    have hev : ∀ᶠ k in atTop, Xk K t ω = Xk k t ω :=
      eventually_atTop.2 ⟨K, fun k hk ↦
        hconsist (hgood_of_nbad hω) hk0K hk t ((hKT K le_rfl).symm ▸ ht)⟩
    have hlim : Tendsto (fun k ↦ Xk k t ω) atTop (𝓝 (Xk K t ω)) :=
      tendsto_const_nhds.congr' hev
    simp only [bm_u, hω, ↓reduceIte, hlim.limUnder_eq]
  have hbm_cont (ω : Ω) : ContinuousOn (fun t ↦ bm_u t ω) (Iic T) := by
    by_cases hω : ω ∈ bad
    · have hz : (fun t : ℝ≥0 ↦ bm_u t ω) = fun _ ↦ 0 := funext fun t ↦ by simp [bm_u, hω]
      rw [hz]; exact continuousOn_const
    · obtain ⟨K, _, _, hbmK⟩ := hev_eq hω
      exact ((hXk_sup K).continuousOn_path ω).congr fun t ht ↦ hbmK t ht
  have hbm_adapt (t : ℝ≥0) (ht : t ≤ T) : StronglyMeasurable[ℱ t] (bm_u t) := by
    let Yk : ℕ → Ω → RealHSpaceZero 0 := fun k ω ↦ if ω ∈ bad then 0 else Xk k t ω
    have hYk_sm (k : ℕ) : StronglyMeasurable[ℱ t] (Yk k) := by
      have heq : Yk k = badᶜ.indicator (Xk k t) := by
        funext ω; by_cases h : ω ∈ bad <;> simp [Yk, h]
      rw [heq]
      exact ((hXk_sup k).stronglyAdapted ht).indicator
        (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t) _ hbad_F0).compl
    refine @stronglyMeasurable_of_tendsto Ω (RealHSpaceZero 0) ℕ (ℱ t) _ _ atTop _ _ Yk (bm_u t)
      hYk_sm ?_
    rw [tendsto_pi_nhds]; intro ω
    by_cases hω : ω ∈ bad
    · simp only [Yk, bm_u, hω, ↓reduceIte]; exact tendsto_const_nhds
    · obtain ⟨K, _, _, hbmK⟩ := hev_eq hω
      simp only [Yk, hω, ↓reduceIte, hbmK t ht]
      exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨K, fun k hk ↦
        hconsist (hgood_of_nbad hω) ‹_› hk t (‹τ K ω = T›.symm ▸ ht)⟩)
  have hbm_proj (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : PM (bm_u t ω) = bm_u t ω := by
    by_cases hω : ω ∈ bad
    · simp [bm_u, hω]
    · obtain ⟨K, _, _, hbmK⟩ := hev_eq hω
      have hrepK := (hgood_of_nbad hω).1 K t ht
      rw [hbmK t ht, hrepK, map_add, map_add]
      have h1 : PM (PM u₀) = PM u₀ := by
        refine ext_realHSpaceZero fun n ↦ ?_
        simp only [PM, coeff_dirichletProjRealZero]; split_ifs <;> rfl
      have h3 : PM (Ψproj t ω) = Ψproj t ω := by
        refine ext_realHSpaceZero fun n ↦ ?_
        simp only [PM, Ψproj, coeff_dirichletProjRealZero]; split_ifs <;> rfl
      have h2 : PM (∫ s in Icc (0 : ℝ) t, galerkinInterDrift M_g (s.toNNReal : ℝ)
          (clampBall ((K : ℝ) + 1) (Xk K s.toNNReal ω))) =
          ∫ s in Icc (0 : ℝ) t, galerkinInterDrift M_g (s.toNNReal : ℝ)
            (clampBall ((K : ℝ) + 1) (Xk K s.toNNReal ω)) := by
        have hc : ContinuousOn (fun s : ℝ ↦ galerkinInterDrift M_g (s.toNNReal : ℝ)
            (clampBall ((K : ℝ) + 1) (Xk K s.toNNReal ω))) (Icc (0 : ℝ) t) :=
          (continuous_galerkinInterDrift_clampBall_uncurry M_g
            (show (0 : ℝ) < (K : ℝ) + 1 by positivity)).comp_continuousOn
            ((NNReal.continuous_coe.comp continuous_real_toNNReal).continuousOn.prodMk
              (((hXk_sup K).continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
                fun s (hs : s ∈ Icc (0 : ℝ) t) ↦
                  (Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht))
        rw [← PM.integral_comp_comm hc.integrableOn_Icc]
        exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦
          dirichletProjRealZero_galerkinInterDrift M_g _ _
      rw [h1, h2, h3]
  have hbm_en : ∫⁻ ω, ENNReal.ofReal
      (sSup ((fun t : ℝ≥0 ↦ ‖bm_u t ω‖) '' Iic T) ^ 2) ∂P ≤
      ENNReal.ofReal (skdvEnergyBound u₀ T Φ_g) := by
    have hliminf : ∀ ω, ENNReal.ofReal (sSup ((fun t : ℝ≥0 ↦ ‖bm_u t ω‖) '' Iic T) ^ 2) ≤
        liminf (fun k : ℕ ↦ ENNReal.ofReal
          (sSup ((fun t : ℝ≥0 ↦ ‖Xk k t ω‖) '' Iic T) ^ 2)) atTop := by
      intro ω
      by_cases hω : ω ∈ bad
      · have hz : sSup ((fun t : ℝ≥0 ↦ ‖bm_u t ω‖) '' Iic T) = 0 := by
          have himg : ((fun t : ℝ≥0 ↦ ‖bm_u t ω‖) '' Iic T) = {0} := by
            ext x; simp [bm_u, hω]
          rw [himg, csSup_singleton]
        rw [hz, zero_pow two_ne_zero, ENNReal.ofReal_zero]; exact bot_le
      · obtain ⟨K, hk0K, hKT, hbmK⟩ := hev_eq hω
        have hev : ∀ᶠ k in atTop,
            ENNReal.ofReal (sSup ((fun t : ℝ≥0 ↦ ‖bm_u t ω‖) '' Iic T) ^ 2) =
              ENNReal.ofReal (sSup ((fun t : ℝ≥0 ↦ ‖Xk k t ω‖) '' Iic T) ^ 2) :=
          eventually_atTop.2 ⟨K, fun k hk ↦ by
            congr 2
            have heq_img : ((fun t : ℝ≥0 ↦ ‖bm_u t ω‖) '' Iic T) =
                ((fun t : ℝ≥0 ↦ ‖Xk k t ω‖) '' Iic T) := by
              ext x; simp only [mem_image, mem_Iic]
              constructor <;> rintro ⟨t, ht, rfl⟩ <;> refine ⟨t, ht, ?_⟩
              · rw [hbmK t ht, hconsist (hgood_of_nbad hω) hk0K hk t (hKT.symm ▸ ht)]
              · rw [hbmK t ht, hconsist (hgood_of_nbad hω) hk0K hk t (hKT.symm ▸ ht)]
            rw [heq_img]⟩
        exact (Tendsto.liminf_eq (tendsto_const_nhds.congr' hev)).ge
    have hmeas_k (k : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal
        (sSup ((fun t : ℝ≥0 ↦ ‖Xk k t ω‖) '' Iic T) ^ 2)) P :=
      (ENNReal.continuous_ofReal.measurable.comp
        ((measurable_sSup_norm_image_Iic
          (fun t ht ↦ ((hXk_sup k).stronglyAdapted ht).mono (ℱ.le t))
          (hXk_sup k).continuousOn_path).pow_const 2)).aemeasurable
    calc ∫⁻ ω, ENNReal.ofReal (sSup ((fun t : ℝ≥0 ↦ ‖bm_u t ω‖) '' Iic T) ^ 2) ∂P
        ≤ ∫⁻ ω, liminf (fun k ↦ ENNReal.ofReal
            (sSup ((fun t : ℝ≥0 ↦ ‖Xk k t ω‖) '' Iic T) ^ 2)) atTop ∂P :=
          lintegral_mono hliminf
      _ ≤ liminf (fun k ↦ ∫⁻ ω, ENNReal.ofReal
            (sSup ((fun t : ℝ≥0 ↦ ‖Xk k t ω‖) '' Iic T) ^ 2) ∂P) atTop :=
          lintegral_liminf_le' hmeas_k
      _ ≤ ENNReal.ofReal (skdvEnergyBound u₀ T Φ_g) := by
          refine liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦ ?_).frequently
          rw [← ofReal_integral_eq_lintegral_ofReal
            (hXk_sup k).memLp_sSup_norm.integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hXk_en k)
  let u_g : ℝ≥0 → Ω → RealHSpaceZero 0 := fun t ω ↦
    if t ≤ T then airyGroupRealZero 0 (t : ℝ) (bm_u t ω) else airyGroupRealZero 0 (T : ℝ) (bm_u T ω)
  have hu_g_apply {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
      u_g t ω = airyGroupRealZero 0 (t : ℝ) (bm_u t ω) :=
    ite_eq_left_iff.2 fun h ↦ (h ht).elim
  have hu_g_cont (ω : Ω) : ContinuousOn (fun t ↦ u_g t ω) (Iic T) := by
    refine ((continuous_airyGroupRealZero_uncurry 0).comp_continuousOn
      (NNReal.continuous_coe.continuousOn.prodMk (hbm_cont ω))).congr fun t ht ↦ ?_
    exact hu_g_apply (mem_Iic.1 ht) ω
  have hu_g_adapt (t : ℝ≥0) (ht : t ≤ T) : StronglyMeasurable[ℱ t] (u_g t) := by
    have heq : u_g t = airyGroupRealZero 0 (t : ℝ) ∘ bm_u t :=
      funext fun ω ↦ hu_g_apply ht ω
    rw [heq]
    exact (airyGroupRealZero 0 (t : ℝ)).continuous.comp_stronglyMeasurable (hbm_adapt t ht)
  have hsup_eq : ∀ ω, sSup ((fun t : ℝ≥0 ↦ ‖u_g t ω‖) '' Iic T) =
      sSup ((fun t : ℝ≥0 ↦ ‖bm_u t ω‖) '' Iic T) := fun ω ↦ by
    congr 1; ext x; simp only [mem_image, mem_Iic]
    constructor <;> rintro ⟨t, ht, rfl⟩ <;> refine ⟨t, ht, ?_⟩
    · rw [hu_g_apply ht ω, norm_airyGroupRealZero]
    · rw [hu_g_apply ht ω, norm_airyGroupRealZero]
  have hu_g_sup : HasContinuousSupMoment ℱ P T 2 u_g := by
    refine ⟨hu_g_adapt, hu_g_cont, ?_⟩
    have hm : AEStronglyMeasurable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖u_g t ω‖) '' Iic T)) P :=
      (measurable_sSup_norm_image_Iic
        (fun t ht ↦ (hu_g_adapt t ht).mono (ℱ.le t)) hu_g_cont).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm]
    refine ⟨hm.pow 2, ?_⟩
    rw [HasFiniteIntegral]
    refine (lintegral_congr fun ω ↦ ?_).trans_lt (hbm_en.trans_lt ENNReal.ofReal_lt_top)
    rw [Real.eNorm_eq_ofReal (sq_nonneg _), hsup_eq ω]
  have hu_g_en : ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖u_g t ω‖) '' Iic T) ^ 2 ∂P ≤
      skdvEnergyBound u₀ T Φ_g := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hu_g_sup.memLp_sSup_norm.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have h2 : ∫⁻ ω, ENNReal.ofReal (sSup ((fun t : ℝ≥0 ↦ ‖u_g t ω‖) '' Iic T) ^ 2) ∂P =
        ∫⁻ ω, ENNReal.ofReal (sSup ((fun t : ℝ≥0 ↦ ‖bm_u t ω‖) '' Iic T) ^ 2) ∂P :=
      lintegral_congr fun ω ↦ by rw [hsup_eq ω]
    rw [← h2, ← h1] at hbm_en
    exact (ENNReal.ofReal_le_ofReal_iff (skdvEnergyBound_nonneg u₀ T Φ_g)).1 hbm_en
  have hu_g_proj (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : PM (u_g t ω) = u_g t ω := by
    rw [hu_g_apply ht ω]
    refine ext_realHSpaceZero fun n ↦ ?_
    rw [coeff_dirichletProjRealZero, coeff_airyGroupRealZero]
    by_cases hn : |n| ≤ (M_g : ℤ)
    · simp [hn]
    · have hb0 : (bm_u t ω).coeff n = 0 := by
        rw [← hbm_proj t ht ω, coeff_dirichletProjRealZero]; simp [hn]
      simp [hn, hb0]
  have hu_g_sol : ∀ᵐ ω ∂P, IsSKdVMildSolOn (some M_g) T (PM u₀)
      (stochConvZeroOfInter 0 Ψinter_g) u_g ω := by
    have hnbad : ∀ᵐ ω ∂P, ω ∉ bad := by rw [ae_iff]; simpa using hPbad
    filter_upwards [hnbad, hΨ_ae_eq] with ω hω hΨω
    rw [isSKdVMildSolOn_iff_interaction_coeff (some M_g) le_rfl (PM u₀)
      (stochConvZeroOfInter 0 Ψinter_g) u_g ω (hu_g_cont ω)]
    obtain ⟨K, hk0K, hKT, hbmK⟩ := hev_eq hω
    have hrepK := (hgood_of_nbad hω).1 K
    have hinter_eq : ∀ s ≤ T, interactionRep u_g s ω = bm_u s ω := fun s hs ↦ by
      rw [interactionRep_apply, hu_g_apply hs ω]
      exact (airyGroupRealZero_add 0 (-(s : ℝ)) (s : ℝ) (bm_u s ω)).symm.trans (by simp)
    have hnorm_K : ∀ s ≤ T, ‖Xk K s ω‖ ≤ (K : ℝ) + 1 := by
      intro s hs
      have hsτ : s ≤ τ K ω := hKT.symm ▸ hs
      rcases eq_zero_or_pos (τ K ω) with h0 | hpos
      · have hs0 : s = 0 := le_zero_iff.1 (hsτ.trans_eq h0)
        have hX0 : Xk K 0 ω = PM u₀ := by
          have h := hrepK 0 zero_le
          simpa [setIntegral_Icc_zero_nnreal, hΨproj_w.eval_zero ω] using h
        rw [hs0, hX0]
        have hKc : (k0 : ℝ) ≤ (K : ℝ) := Nat.cast_le.2 hk0K
        linarith
      · exact norm_le_of_le_hitTime_of_pos ((hXk_sup K).continuousOn_path ω) hpos hsτ
    intro n t ht
    rw [hinter_eq t ht, hbmK t ht, hrepK t ht]
    have hpsi_n : (interactionRep (stochConvZeroOfInter 0 Ψinter_g) t ω).coeff n =
        (Ψproj t ω).coeff n := by
      rw [interactionRep_apply, stochConvZeroOfInter_apply, ← airyGroupRealZero_add,
        neg_add_cancel, airyGroupRealZero_zero, hΨω t ht]
    rw [RealHSpaceZero.coeff_add, RealHSpaceZero.coeff_add, hpsi_n]
    congr 1; congr 1
    let Ln := RealHSpaceZero.coeffCLM 0 n
    have hcomm : ((∫ s in Icc (0 : ℝ) t, galerkinInterDrift M_g (s.toNNReal : ℝ)
        (clampBall ((K : ℝ) + 1) (Xk K s.toNNReal ω)))).coeff n =
        ∫ s in Icc (0 : ℝ) t, (galerkinInterDrift M_g (s.toNNReal : ℝ)
          (clampBall ((K : ℝ) + 1) (Xk K s.toNNReal ω))).coeff n := by
      have hc : ContinuousOn (fun s : ℝ ↦ galerkinInterDrift M_g (s.toNNReal : ℝ)
          (clampBall ((K : ℝ) + 1) (Xk K s.toNNReal ω))) (Icc (0 : ℝ) t) :=
        (continuous_galerkinInterDrift_clampBall_uncurry M_g
          (show (0 : ℝ) < (K : ℝ) + 1 by positivity)).comp_continuousOn
          ((NNReal.continuous_coe.comp continuous_real_toNNReal).continuousOn.prodMk
            (((hXk_sup K).continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
              fun s (hs : s ∈ Icc (0 : ℝ) t) ↦
                (Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht))
      simpa only [Ln, RealHSpaceZero.coeffCLM_apply] using
        (Ln.integral_comp_comm hc.integrableOn_Icc).symm
    rw [hcomm]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht
    have hcl : clampBall ((K : ℝ) + 1) (Xk K s.toNNReal ω) = bm_u s.toNNReal ω := by
      rw [clampBall_def]
      simp only [hnorm_K s.toNNReal hsT, ↓reduceIte]
      exact (hbmK s.toNNReal hsT).symm
    rw [hcl, coeff_galerkinInterDrift, hbm_proj s.toNNReal hsT ω, hinter_eq s.toNNReal hsT]
  exact ⟨u_g, hu_g_sup, hu_g_proj, hu_g_en, hu_g_sol⟩

end GlobalGalerkinSKdV

end Papers.arxiv_2610_29935
