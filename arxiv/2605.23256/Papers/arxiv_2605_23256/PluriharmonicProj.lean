module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, Đorđije Vujadinović,
   "Toeplitz operators on pluriharmonic Fock spaces", arXiv:2605.23256,
   https://arxiv.org/abs/2605.23256. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23256.FockProjection
public import Papers.arxiv_2605_23256.PluriharmonicDecomp

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Pluriharmonic Fock Projection Bounds on $L_\alpha^p(\mathbb{C}^n)$

For any pluriharmonic function $f = g + \overline{h}$ in $L_\alpha^p(\mathbb{C}^n)$
($1 \le p < \infty$, $\alpha > 0$) with $g, h$ entire and $h(0) = 0$:

* `fockProjFun_eq_of_entire_add_conj`: a truncated-ball $B(0, m)$ Taylor-series argument proves
  directly that $P_{p,\alpha} f = g$ without assuming a priori $L_\alpha^p$-membership of $g, h$.
* `memLp_holo_of_isPluriharmonic`, `eLpNorm_holo_le_of_isPluriharmonic`:
  $g \in L_\alpha^p(\mathbb{C}^n)$ and $\|g\|_{p,\alpha} \le 2^n \|f\|_{p,\alpha}$.
* `memLp_antiHolo_of_isPluriharmonic`, `eLpNorm_antiHolo_le_of_isPluriharmonic`:
  $h \in L_\alpha^p(\mathbb{C}^n)$ and $\|h\|_{p,\alpha} \le (2^n + 1) \|f\|_{p,\alpha}$.
* `fockProjFun_conj_eq_of_entire_add_conj`:
  $P_{p,\alpha}(\overline{f}) = h + \overline{f(0)}$.
* `fockProjCLM_eq_of_isPluriharmonic`: `Lp` representative version for `fockProjCLM α p n`.

## Source correspondence

From `Pluriharmonic-Fock-spaces.tex`:

* Section 2.4 (`p-Carleson measures`, L296–305): $P_{p,\alpha} f = g$,
  $\|g\|_{p,\alpha} \le 2^n \|f\|_{p,\alpha}$, and
  $h = P_{p,\alpha}(\overline{f}) - \overline{f(0)}$
  with $\|h\|_{p,\alpha} \le (2^n + 1) \|f\|_{p,\alpha}$.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate

namespace Papers.arxiv_2605_23256

private def coordRotIso {n : ℕ} (j : Fin n) (u : ℂ) (hu : ‖u‖ = 1) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun z := WithLp.toLp 2 (Function.update (z : Fin n → ℂ) j (u * z j))
  invFun z := WithLp.toLp 2 (Function.update (z : Fin n → ℂ) j (conj u * z j))
  map_add' x y := by
    ext i
    by_cases hi : i = j
    · subst hi; simp [mul_add]
    · simp [hi]
  map_smul' r x := by
    ext i
    by_cases hi : i = j
    · subst hi
      simp only [RingHom.id_apply, PiLp.smul_apply, Complex.real_smul, Function.update_self]
      ring
    · simp [hi]
  left_inv z := by
    ext i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self, ← mul_assoc, Complex.conj_mul', hu, one_pow,
        Complex.ofReal_one, one_mul]
    · simp [hi]
  right_inv z := by
    ext i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self, ← mul_assoc, Complex.mul_conj', hu, one_pow,
        Complex.ofReal_one, one_mul]
    · simp [hi]
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (fun i ↦ ‖z i‖ ^ 2) (Finset.mem_univ j)]
    congr 1
    · simp [hu]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [hij]

private lemma integral_ball_monomial_conj_monomial_of_ne {α R : ℝ} {n : ℕ}
    {β γ : Fin n → ℕ} (hne : β ≠ γ) :
    (∫ w in ball (0 : EuclideanSpace ℂ (Fin n)) R,
      (∏ i, w i ^ β i) * (∏ i, conj (w i) ^ γ i) ∂gaussianMeasure α 2 n) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin n, β j ≠ γ j := Function.ne_iff.mp hne
  let d_bg : ℝ := (β j : ℝ) - (γ j : ℝ)
  have hd_ne : d_bg ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hj)
  let θ : ℝ := Real.pi / d_bg
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  let U := coordRotIso j u hu
  have hμ_inv : IsOrthogonalInvariantMeasure ((gaussianMeasure α 2 n).restrict (ball 0 R)) := by
    have hpre : ball (0 : EuclideanSpace ℂ (Fin n)) R = norm ⁻¹' Iio R := by
      ext w; simp
    rw [hpre]
    exact (isOrthogonalInvariantMeasure_gaussianMeasure α 2 n).restrict_preimage_norm (Iio R)
  have hconj_u : conj u = Complex.exp ((-(θ : ℂ)) * Complex.I) := by
    rw [← Complex.exp_conj]
    simp
  have hfac : u ^ β j * conj u ^ γ j = -1 := by
    rw [hconj_u, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp : (β j : ℂ) * ((θ : ℂ) * Complex.I) +
        (γ j : ℂ) * (-(θ : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
      have hdC : ((β j : ℂ) - (γ j : ℂ)) * (θ : ℂ) = (Real.pi : ℂ) := by
        rw [show (β j : ℂ) - (γ j : ℂ) = (d_bg : ℂ) by simp [d_bg], ← Complex.ofReal_mul]
        exact congrArg Complex.ofReal (mul_div_cancel₀ _ hd_ne)
      calc (β j : ℂ) * ((θ : ℂ) * Complex.I) + (γ j : ℂ) * (-(θ : ℂ) * Complex.I)
          = (((β j : ℂ) - (γ j : ℂ)) * (θ : ℂ)) * Complex.I := by ring
        _ = (Real.pi : ℂ) * Complex.I := by rw [hdC]
    rw [hexp, Complex.exp_pi_mul_I]
  have hcomp : ∀ w : EuclideanSpace ℂ (Fin n),
      (∏ i, (U w i) ^ β i) * (∏ i, conj (U w i) ^ γ i) =
        -((∏ i, w i ^ β i) * (∏ i, conj (w i) ^ γ i)) := fun w ↦ by
    have hj1 : U w j = u * w j := by
      change (WithLp.toLp 2 (Function.update (w : Fin n → ℂ) j (u * w j))) j = u * w j
      simp
    have hi1 : ∀ {i : Fin n}, i ≠ j → U w i = w i := fun {i} hij ↦ by
      change (WithLp.toLp 2 (Function.update (w : Fin n → ℂ) j (u * w j))) i = w i
      simp [hij]
    have hp1 : (∏ i, (U w i) ^ β i) = u ^ β j * (∏ i, w i ^ β i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ w i ^ β i) (Finset.mem_univ j),
        hj1, mul_pow, mul_assoc]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [hi1 (Finset.mem_erase.mp hi).1]
    have hp2 : (∏ i, conj (U w i) ^ γ i) = conj u ^ γ j * (∏ i, conj (w i) ^ γ i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ conj (w i) ^ γ i) (Finset.mem_univ j),
        hj1, map_mul, mul_pow, mul_assoc]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [hi1 (Finset.mem_erase.mp hi).1]
    rw [hp1, hp2]
    calc (u ^ β j * ∏ i, w i ^ β i) * (conj u ^ γ j * ∏ i, conj (w i) ^ γ i)
        = (u ^ β j * conj u ^ γ j) * ((∏ i, w i ^ β i) * ∏ i, conj (w i) ^ γ i) := by ring
      _ = -((∏ i, w i ^ β i) * ∏ i, conj (w i) ^ γ i) := by rw [hfac, neg_one_mul]
  have heq_int : (∫ w in ball 0 R, (∏ i, (U w i) ^ β i) * (∏ i, conj (U w i) ^ γ i)
      ∂gaussianMeasure α 2 n) =
      ∫ w in ball 0 R, (∏ i, w i ^ β i) * (∏ i, conj (w i) ^ γ i) ∂gaussianMeasure α 2 n := by
    have hmp := integral_map_equiv U.toMeasurableEquiv
      (fun w : EuclideanSpace ℂ (Fin n) ↦ (∏ i, w i ^ β i) * (∏ i, conj (w i) ^ γ i))
      (μ := (gaussianMeasure α 2 n).restrict (ball 0 R))
    rw [LinearIsometryEquiv.coe_toMeasurableEquiv, hμ_inv.map_linearIsometryEquiv U] at hmp
    exact hmp.symm
  simp_rw [hcomp, integral_neg] at heq_int
  have h2 : (2 : ℂ) * ∫ w in ball 0 R, (∏ i, w i ^ β i) * (∏ i, conj (w i) ^ γ i)
      ∂gaussianMeasure α 2 n = 0 := by linear_combination -heq_int
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma integrable_monomial_sq_gaussianMeasure {α : ℝ} (hα : 0 < α) {n : ℕ}
    (β : Fin n → ℕ) :
    Integrable (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖∏ i, w i ^ β i‖ ^ 2)
      (gaussianMeasure α 2 n) := by
  have h1α : 0 < 1 / α := one_div_pos.mpr hα
  let e : (Fin n → ℂ) ≃ᵐ EuclideanSpace ℂ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℂ)
  have hemp : MeasurePreserving e (Complex.gaussianPiMeasure (1 / α) n)
      (gaussianMeasure α 2 n) := by
    have heq : 1 / α = 2 / (2 * α) := by ring
    rw [heq, gaussianMeasure_eq_map_gaussianPiMeasure hα two_pos n]
    exact (PiLp.continuous_toLp 2 _).measurable.measurePreserving _
  rw [← hemp.integrable_comp_emb e.measurableEmbedding]
  have hm := Complex.memLp_monomial_gaussianPiMeasure h1α β
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm

private lemma integral_monomial_sq_gaussianMeasure {α : ℝ} (hα : 0 < α) {n : ℕ}
    (β : Fin n → ℕ) :
    (∫ w : EuclideanSpace ℂ (Fin n), ‖∏ i, w i ^ β i‖ ^ 2 ∂gaussianMeasure α 2 n) =
      α ^ (∑ i, β i) * (∏ i, ((β i).factorial : ℝ)) := by
  have h1α : 0 < 1 / α := one_div_pos.mpr hα
  let e : (Fin n → ℂ) ≃ᵐ EuclideanSpace ℂ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℂ)
  have hemp : MeasurePreserving e (Complex.gaussianPiMeasure (1 / α) n)
      (gaussianMeasure α 2 n) := by
    have heq : 1 / α = 2 / (2 * α) := by ring
    rw [heq, gaussianMeasure_eq_map_gaussianPiMeasure hα two_pos n]
    exact (PiLp.continuous_toLp 2 _).measurable.measurePreserving _
  have hc_int : (∫ w : EuclideanSpace ℂ (Fin n),
        ((‖∏ i, w i ^ β i‖ ^ 2 : ℝ) : ℂ) ∂gaussianMeasure α 2 n) =
      (α : ℂ) ^ (∑ i, β i) * (∏ i, ((β i).factorial : ℂ)) := by
    have hcomp_eq : (fun z : Fin n → ℂ ↦ ((‖∏ i, (e z) i ^ β i‖ ^ 2 : ℝ) : ℂ)) =
        fun z : Fin n → ℂ ↦ (∏ i, conj (z i) ^ β i) * (∏ i, z i ^ β i) := by
      ext z
      have hz : ((‖∏ i, z i ^ β i‖ ^ 2 : ℝ) : ℂ) =
          (∏ i, conj (z i) ^ β i) * (∏ i, z i ^ β i) := by
        rw [Complex.ofReal_pow, ← Complex.conj_mul', map_prod]
        simp [map_pow]
      simpa [e] using hz
    rw [← hemp.integral_comp e.measurableEmbedding _, hcomp_eq,
      Complex.integral_conj_monomial_mul_monomial_gaussianPiMeasure h1α β β]
    simp only [ite_true]
    push_cast
    rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]
  rw [integral_complex_ofReal] at hc_int
  exact_mod_cast hc_int

private lemma summable_norm_taylor_mul_pow {n : ℕ}
    {g : (Fin n → ℂ) → ℂ} (hg : Differentiable ℂ g) (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) :
    Summable (fun β : Fin n → ℕ ↦ ‖Complex.holomorphicTaylorCoeff g 0 β‖ * ∏ i, r i ^ β i) := by
  let R : Fin n → ℝ := fun i ↦ r i + 1
  have hR : ∀ i, 0 < R i := fun i ↦ by linarith [hr i]
  have hK : IsCompact (univ.pi fun i ↦ sphere (0 : ℂ) (R i)) :=
    isCompact_univ_pi fun i ↦ isCompact_sphere 0 (R i)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
  have hbound : ∀ β : Fin n → ℕ,
      ‖Complex.holomorphicTaylorCoeff g 0 β‖ * ∏ i, r i ^ β i ≤
        M * ∏ i, (r i / R i) ^ β i := fun β ↦ by
    have hcauchy := Complex.norm_holomorphicTaylorCoeff_le isOpen_univ hg.differentiableOn
      hR (subset_univ _) hM β
    calc ‖Complex.holomorphicTaylorCoeff g 0 β‖ * ∏ i, r i ^ β i
        ≤ (M * ∏ i, (R i)⁻¹ ^ β i) * ∏ i, r i ^ β i :=
          mul_le_mul_of_nonneg_right hcauchy (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr i) _)
      _ = M * ((∏ i, (R i)⁻¹ ^ β i) * ∏ i, r i ^ β i) := by ring
      _ = M * ∏ i, (r i / R i) ^ β i := by
          congr 1; rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← mul_pow, mul_comm, ← div_eq_mul_inv]
  have hgeom : Summable (fun β : Fin n → ℕ ↦ M * ∏ i, (r i / R i) ^ β i) := by
    have hi : ∀ i : Fin n, Summable fun k : ℕ ↦ ‖(r i / R i) ^ k‖ := fun i ↦ by
      have hlt : ‖r i / R i‖ < 1 := by
        rw [Real.norm_of_nonneg (div_nonneg (hr i) (hR i).le), div_lt_one (hR i)]
        dsimp [R]; linarith
      exact (summable_geometric_of_norm_lt_one hlt).norm
    have hprod := (TauCeti.summable_norm_prod_of_summable_norm hi).congr fun β ↦ by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦
        pow_nonneg (div_nonneg (hr i) (hR i).le) _)]
    exact hprod.mul_left M
  exact Summable.of_nonneg_of_le
    (fun β ↦ mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr i) _))
    hbound hgeom

private lemma hasSum_exp_inner {α : ℝ} {n : ℕ}
    (w z : EuclideanSpace ℂ (Fin n)) :
    HasSum (fun γ : Fin n → ℕ ↦
        (∏ i, conj (w i) ^ γ i) * (∏ i, (z i / (α : ℂ)) ^ γ i / ((γ i).factorial : ℂ)))
      (Complex.exp (⟪w, z⟫_ℂ / (α : ℂ))) := by
  let f : Fin n → ℕ → ℂ := fun i k ↦ (conj (w i) * (z i / (α : ℂ))) ^ k / (k.factorial : ℂ)
  have h1 : ∀ i : Fin n, HasSum (f i) (Complex.exp (conj (w i) * (z i / (α : ℂ)))) := fun i ↦ by
    dsimp [f]
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable _).hasSum
  have hnorm : ∀ i : Fin n, Summable fun k ↦ ‖f i k‖ := fun i ↦ by
    simpa [f, norm_div] using NormedSpace.norm_expSeries_div_summable (conj (w i) * (z i / (α : ℂ)))
  have hprod := TauCeti.hasSum_prod_of_summable_norm h1 hnorm
  have heq_exp : (∏ i : Fin n, Complex.exp (conj (w i) * (z i / (α : ℂ)))) =
      Complex.exp (⟪w, z⟫_ℂ / (α : ℂ)) := by
    rw [← Complex.exp_sum, PiLp.inner_apply, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply]
    ring
  rw [heq_exp] at hprod
  refine hprod.congr_fun fun γ ↦ ?_
  dsimp [f]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_div_assoc', ← mul_pow]

/-- **Core projection identity on pluriharmonic functions**: if `g, h` are entire with `h 0 = 0`,
and `f = g + conj ∘ h` belongs to `L^p_α(ℂⁿ)` (`1 ≤ p`, `0 < α`), then `fockProjFun α n f = g`
(without assuming a priori that `g` or `h` individually lie in `L^p_α`). -/
theorem fockProjFun_eq_of_entire_add_conj {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {n : ℕ}
    {g h : EuclideanSpace ℂ (Fin n) → ℂ} (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (hh0 : h 0 = 0)
    (hm : MemLp (fun w ↦ g w + conj (h w)) (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    fockProjFun α n (fun w ↦ g w + conj (h w)) = g := by
  ext z
  have : Fact (0 < α) := ⟨hα⟩
  have : Fact (0 < (2 : ℝ)) := ⟨two_pos⟩
  let μ := gaussianMeasure α 2 n
  let f : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦ g w + conj (h w)
  have hint_f : Integrable (fun w ↦ f w * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ))) μ :=
    integrable_fockProjKernel_of_memLp hα hp hm z
  let B : ℕ → Set (EuclideanSpace ℂ (Fin n)) := fun m ↦ ball 0 (m : ℝ)
  -- Step 1: Truncated ball integrals converge to `fockProjFun α n f z`.
  have htend_f : Tendsto
      (fun m : ℕ ↦ ∫ w in B m, f w * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ)) ∂μ)
      atTop (𝓝 (fockProjFun α n f z)) := by
    rw [fockProjFun_def]
    simp_rw [B, ← integral_indicator measurableSet_ball]
    refine tendsto_integral_of_dominated_convergence
      (fun w ↦ ‖f w * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ))‖)
      (fun m ↦ hint_f.aestronglyMeasurable.indicator measurableSet_ball)
      hint_f.norm
      (fun m ↦ ae_of_all _ fun w ↦ norm_indicator_le_norm_self _ w)
      (ae_of_all _ fun w ↦ ?_)
    have hmem : ∀ᶠ m : ℕ in atTop, w ∈ B m := by
      refine eventually_atTop.mpr ⟨Nat.ceil ‖w‖ + 1, fun m hm ↦ ?_⟩
      rw [mem_ball_zero_iff]
      have h1 : ‖w‖ ≤ (Nat.ceil ‖w‖ : ℝ) := Nat.le_ceil ‖w‖
      have h2 : (Nat.ceil ‖w‖ + 1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    exact tendsto_const_nhds.congr' (hmem.mono fun m hm ↦ (indicator_of_mem hm _).symm)
  -- Step 2: On each ball `B m`, the anti-holomorphic part `conj (h w) * exp (⟪w, z⟫ / α)` vanishes.
  have hanti_zero : ∀ m : ℕ,
      (∫ w in B m, conj (h w) * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ)) ∂μ) = 0 := fun m ↦ by
    let H : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦ h w * Complex.exp (⟪z, w⟫_ℂ / (α : ℂ))
    have hH_diff : Differentiable ℂ H := by
      have hexp : Differentiable ℂ (fun w : EuclideanSpace ℂ (Fin n) ↦ ⟪z, w⟫_ℂ / (α : ℂ)) := by
        have heq : (fun w : EuclideanSpace ℂ (Fin n) ↦ ⟪z, w⟫_ℂ / (α : ℂ)) =
            fun w ↦ ⟪z, w⟫_ℂ * ((α : ℂ)⁻¹) := by ext w; ring
        rw [heq]
        have hlin : Differentiable ℂ (fun w : EuclideanSpace ℂ (Fin n) ↦ ⟪z, w⟫_ℂ) := by
          have heq2 : (fun w : EuclideanSpace ℂ (Fin n) ↦ ⟪z, w⟫_ℂ) =
              fun w ↦ ∑ i : Fin n, (EuclideanSpace.equiv (Fin n) ℂ w i) * conj (z i) := by
            ext w; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [RCLike.inner_apply]
          rw [heq2]
          exact Differentiable.fun_sum fun i _ ↦
            ((differentiable_apply i).comp (EuclideanSpace.equiv (Fin n) ℂ).differentiable).mul
              (differentiable_const _)
        exact hlin.mul (differentiable_const _)
      exact hh.mul hexp.cexp
    have hH_int : Integrable H (μ.restrict (B m)) :=
      (hH_diff.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (m : ℝ))).mono_set ball_subset_closedBall
    have hμ_inv : IsOrthogonalInvariantMeasure (μ.restrict (B m)) := by
      have hpre : B m = norm ⁻¹' Iio (m : ℝ) := by ext w; simp [B]
      rw [hpre]
      exact (isOrthogonalInvariantMeasure_gaussianMeasure α 2 n).restrict_preimage_norm (Iio _)
    have hmean := (differentiable_complex_harmonicOnNhd hH_diff)
      |>.integral_eq_measureReal_univ_smul_zero_of_isOrthogonalInvariantMeasure hμ_inv hH_int
    have hH0 : H 0 = 0 := by simp [H, hh0]
    rw [hH0, smul_zero] at hmean
    have hconj_eq : (∫ w in B m, conj (h w) * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ)) ∂μ) =
        conj (∫ w in B m, H w ∂μ) := by
      rw [← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      simp only [H, map_mul, ← Complex.exp_conj, map_div₀, Complex.conj_ofReal, inner_conj_symm]
    rw [hconj_eq, hmean, map_zero]
  -- Step 3: Taylor coefficients of `g` and diagonal integral evaluation on `B m`.
  let g₀ : (Fin n → ℂ) → ℂ := fun w ↦ g (WithLp.toLp 2 w)
  have hg₀ : Differentiable ℂ g₀ := hg.comp (EuclideanSpace.equiv (Fin n) ℂ).symm.differentiable
  let c : (Fin n → ℕ) → ℂ := Complex.holomorphicTaylorCoeff g₀ 0
  let d : (Fin n → ℕ) → ℂ := fun γ ↦ ∏ i, (z i / (α : ℂ)) ^ γ i / ((γ i).factorial : ℂ)
  have hc_sum : ∀ r : Fin n → ℝ, (∀ i, 0 ≤ r i) →
      Summable (fun β : Fin n → ℕ ↦ ‖c β‖ * ∏ i, r i ^ β i) :=
    fun r hr ↦ summable_norm_taylor_mul_pow hg₀ r hr
  have hd_sum : ∀ r : Fin n → ℝ, (∀ i, 0 ≤ r i) →
      Summable (fun γ : Fin n → ℕ ↦ ‖d γ‖ * ∏ i, r i ^ γ i) := fun r hr ↦ by
    let t : Fin n → ℕ → ℝ := fun i k ↦ (r i * (‖z i‖ / α)) ^ k / (k.factorial : ℝ)
    have ht_nn : ∀ i k, 0 ≤ t i k := fun i k ↦
      div_nonneg (pow_nonneg (mul_nonneg (hr i) (by positivity)) _) (Nat.cast_nonneg _)
    have ht_sum : ∀ i : Fin n, Summable (fun k ↦ ‖t i k‖) := fun i ↦ by
      have hcongr : (fun k ↦ ‖t i k‖) = fun k ↦ t i k :=
        funext fun k ↦ Real.norm_of_nonneg (ht_nn i k)
      rw [hcongr]
      simpa [t, abs_of_nonneg (hr i), abs_of_pos hα] using
        NormedSpace.norm_expSeries_div_summable (r i * (‖z i‖ / α) : ℝ)
    have hprod_sum := TauCeti.summable_norm_prod_of_summable_norm ht_sum
    refine hprod_sum.congr fun γ ↦ ?_
    have heq_t : ∏ i, t i (γ i) = ‖d γ‖ * ∏ i, r i ^ γ i := by
      dsimp [t, d]
      rw [norm_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [norm_div, norm_pow, Complex.norm_div, Complex.norm_real, Real.norm_of_nonneg hα.le,
        Complex.norm_natCast, mul_pow, div_mul_eq_mul_div, mul_comm (r i ^ γ i)]
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ ht_nn i (γ i)), heq_t]
  let w_norm : Fin n → ℝ := fun i ↦ ‖z i‖
  have hdiag_sum : Summable (fun β : Fin n → ℕ ↦ ‖c β‖ * ∏ i, ‖z i‖ ^ β i) :=
    hc_sum w_norm (fun i ↦ norm_nonneg (z i))
  let I_univ : (Fin n → ℕ) → ℝ := fun β ↦ α ^ (∑ i, β i) * (∏ i, ((β i).factorial : ℝ))
  have hI_univ_pos : ∀ β, 0 < I_univ β := fun β ↦
    mul_pos (pow_pos hα _) (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hd_mul_I : ∀ β : Fin n → ℕ, d β * (I_univ β : ℂ) = ∏ i, z i ^ β i := fun β ↦ by
    dsimp [d, I_univ]
    push_cast
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hfac : ((β i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    rw [div_pow]
    field_simp [hfac, hαC]
  have hball_eval : ∀ m : ℕ,
      (∫ w in B m, g w * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ)) ∂μ) =
        ∑' β : Fin n → ℕ,
          ((∫ w in B m, ‖∏ i, w i ^ β i‖ ^ 2 ∂μ) / I_univ β : ℝ) •
            (c β * ∏ i, z i ^ β i) := fun m ↦ by
    let r_m : Fin n → ℝ := fun _ ↦ (m : ℝ)
    have hr_m : ∀ i, 0 ≤ r_m i := fun _ ↦ Nat.cast_nonneg m
    have hsum_β := hc_sum r_m hr_m
    have hsum_γ := hd_sum r_m hr_m
    let bound : (Fin n → ℕ) × (Fin n → ℕ) → ℝ :=
      fun p ↦ (‖c p.1‖ * ∏ i, r_m i ^ p.1 i) * (‖d p.2‖ * ∏ i, r_m i ^ p.2 i)
    have hbound_sum : Summable bound := hsum_β.mul_of_nonneg hsum_γ
      (fun β ↦ mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr_m i) _))
      (fun γ ↦ mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr_m i) _))
    let term : (Fin n → ℕ) × (Fin n → ℕ) → EuclideanSpace ℂ (Fin n) → ℂ := fun p w ↦
      (c p.1 * d p.2) * ((∏ i, w i ^ p.1 i) * (∏ i, conj (w i) ^ p.2 i))
    have hterm_meas : ∀ p, AEStronglyMeasurable (term p) (μ.restrict (B m)) := fun p ↦ by
      have hc : Continuous (term p) := by
        dsimp [term]
        refine continuous_const.mul ((continuous_finsetProd _ fun i _ ↦ ?_).mul
          (continuous_finsetProd _ fun i _ ↦ ?_))
        · exact ((continuous_apply i).comp (EuclideanSpace.equiv (Fin n) ℂ).continuous).pow _
        · exact (Complex.continuous_conj.comp
            ((continuous_apply i).comp (EuclideanSpace.equiv (Fin n) ℂ).continuous)).pow _
      exact hc.aestronglyMeasurable
    have hterm_bound : ∀ p, ∀ᵐ w ∂(μ.restrict (B m)), ‖term p w‖ ≤ bound p := fun p ↦ by
      refine (ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ fun w hw ↦ ?_)
      have hwm : ∀ i, ‖w i‖ ≤ (m : ℝ) := fun i ↦
        (PiLp.norm_apply_le w i).trans (mem_ball_zero_iff.mp hw).le
      have hp1 : (∏ i, ‖w i‖ ^ p.1 i) ≤ ∏ i, r_m i ^ p.1 i := by
        gcongr with i
        exact hwm i
      have hp2 : (∏ i, ‖w i‖ ^ p.2 i) ≤ ∏ i, r_m i ^ p.2 i := by
        gcongr with i
        exact hwm i
      calc ‖term p w‖
          = (‖c p.1‖ * ‖d p.2‖) * ((∏ i, ‖w i‖ ^ p.1 i) * (∏ i, ‖w i‖ ^ p.2 i)) := by
            dsimp [term]
            simp only [norm_mul, norm_prod, norm_pow, Complex.norm_conj]
        _ ≤ (‖c p.1‖ * ‖d p.2‖) * ((∏ i, r_m i ^ p.1 i) * (∏ i, r_m i ^ p.2 i)) := by
            gcongr
        _ = bound p := by dsimp [bound]; ring
    have hterm_hasSum : ∀ᵐ w ∂(μ.restrict (B m)),
        HasSum (fun p ↦ term p w) (g w * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ))) :=
      ae_of_all _ fun w ↦ by
        have hg_has : HasSum (fun β : Fin n → ℕ ↦ (∏ i, w i ^ β i) * c β) (g w) := by
          have hs := Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
            isOpen_univ Complex.isCompleteReinhardt_univ hg₀.differentiableOn (mem_univ w.ofLp)
          simpa only [g₀, WithLp.toLp_ofLp, c, smul_eq_mul] using hs
        have he_has : HasSum (fun γ : Fin n → ℕ ↦ (∏ i, conj (w i) ^ γ i) * d γ)
            (Complex.exp (⟪w, z⟫_ℂ / (α : ℂ))) := hasSum_exp_inner w z
        have hmul_sum : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
            ((∏ i, w i ^ p.1 i) * c p.1) * ((∏ i, conj (w i) ^ p.2 i) * d p.2)) := by
          have hs1 : Summable (fun β : Fin n → ℕ ↦ ‖(∏ i, w i ^ β i) * c β‖) := by
            simpa only [norm_mul, norm_prod, norm_pow, mul_comm] using
              hc_sum (fun i ↦ ‖w i‖) (fun i ↦ norm_nonneg (w i))
          have hs2 : Summable (fun γ : Fin n → ℕ ↦ ‖(∏ i, conj (w i) ^ γ i) * d γ‖) := by
            simpa only [norm_mul, norm_prod, norm_pow, Complex.norm_conj, mul_comm] using
              hd_sum (fun i ↦ ‖w i‖) (fun i ↦ norm_nonneg (w i))
          exact Summable.of_norm (by
            simpa only [norm_mul] using hs1.mul_of_nonneg hs2
              (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
        refine (hg_has.mul he_has hmul_sum).congr_fun fun p ↦ ?_
        dsimp [term]; ring
    have hint_has := hasSum_integral_of_dominated_convergence (fun p _ ↦ bound p) hterm_meas
      hterm_bound (ae_of_all _ fun _ ↦ hbound_sum) (integrable_const (∑' p, bound p)) hterm_hasSum
    rw [← hint_has.tsum_eq]
    have hterm_int : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
        (∫ w in B m, term p w ∂μ) =
          if p.1 = p.2 then
            ((∫ w in B m, ‖∏ i, w i ^ p.1 i‖ ^ 2 ∂μ) / I_univ p.1 : ℝ) •
              (c p.1 * ∏ i, z i ^ p.1 i)
          else 0 := fun ⟨β, γ⟩ ↦ by
      dsimp [term]
      rw [integral_const_mul]
      by_cases hβγ : β = γ
      · subst hβγ
        simp only [ite_true]
        have hsq_eq : (fun w : EuclideanSpace ℂ (Fin n) ↦
              (∏ i, w i ^ β i) * (∏ i, conj (w i) ^ β i)) =
            fun w ↦ ((‖∏ i, w i ^ β i‖ ^ 2 : ℝ) : ℂ) := by
          ext w
          rw [mul_comm, Complex.ofReal_pow, ← Complex.conj_mul', map_prod]
          simp [map_pow]
        rw [hsq_eq, integral_complex_ofReal]
        have hIne : (I_univ β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hI_univ_pos β).ne'
        calc (c β * d β) * (((∫ w in B m, ‖∏ i, w i ^ β i‖ ^ 2 ∂μ : ℝ) : ℂ))
            = ((((∫ w in B m, ‖∏ i, w i ^ β i‖ ^ 2 ∂μ : ℝ) : ℂ)) / (I_univ β : ℂ)) *
                (c β * (d β * (I_univ β : ℂ))) := by field_simp [hIne]
          _ = (((∫ w in B m, ‖∏ i, w i ^ β i‖ ^ 2 ∂μ) / I_univ β : ℝ) : ℂ) *
                (c β * ∏ i, z i ^ β i) := by rw [hd_mul_I β, Complex.ofReal_div]
      · simp only [hβγ, ↓reduceIte]
        exact mul_eq_zero_of_right _ (by
          simpa only [B, μ] using
            integral_ball_monomial_conj_monomial_of_ne (α := α) (R := (m : ℝ)) hβγ)
    simp_rw [hterm_int]
    have hs_prod : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
        if p.1 = p.2 then
          ((∫ w in B m, ‖∏ i, w i ^ p.1 i‖ ^ 2 ∂μ) / I_univ p.1 : ℝ) •
            (c p.1 * ∏ i, z i ^ p.1 i)
        else 0) :=
      hint_has.summable.congr fun p ↦ hterm_int p
    rw [hs_prod.tsum_prod]
    refine tsum_congr fun β ↦ ?_
    simp only [tsum_ite_eq']
  -- Step 4: Combine both parts on `B m` and let `m → ∞`.
  have hcombine : ∀ m : ℕ,
      (∫ w in B m, f w * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ)) ∂μ) =
        ∑' β : Fin n → ℕ,
          ((∫ w in B m, ‖∏ i, w i ^ β i‖ ^ 2 ∂μ) / I_univ β : ℝ) •
            (c β * ∏ i, z i ^ β i) := fun m ↦ by
    have hg_int : IntegrableOn (fun w ↦ g w * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ))) (B m) μ :=
      ((hg.continuous.mul (by fun_prop)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (m : ℝ))).mono_set ball_subset_closedBall
    have hh_int : IntegrableOn (fun w ↦ conj (h w) * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ))) (B m) μ :=
      (((Complex.continuous_conj.comp hh.continuous).mul
        (by fun_prop)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (m : ℝ))).mono_set ball_subset_closedBall
    have heq_f : (fun w ↦ f w * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ))) =
        fun w ↦ g w * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ)) +
          conj (h w) * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ)) := by
      ext w; dsimp [f]; ring
    rw [heq_f, integral_add hg_int hh_int, hanti_zero m, add_zero, hball_eval m]
  have htend_rhs : Tendsto
      (fun m : ℕ ↦ ∑' β : Fin n → ℕ,
        ((∫ w in B m, ‖∏ i, w i ^ β i‖ ^ 2 ∂μ) / I_univ β : ℝ) •
          (c β * ∏ i, z i ^ β i))
      atTop (𝓝 (g z)) := by
    have hg_has : HasSum (fun β : Fin n → ℕ ↦ c β * ∏ i, z i ^ β i) (g z) := by
      have hs := Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
        isOpen_univ Complex.isCompleteReinhardt_univ hg₀.differentiableOn (mem_univ z.ofLp)
      simpa only [g₀, WithLp.toLp_ofLp, c, smul_eq_mul, mul_comm] using hs
    rw [← hg_has.tsum_eq]
    refine tendsto_tsum_of_dominated_convergence (g := fun β ↦ c β * ∏ i, z i ^ β i)
      (bound := fun β ↦ ‖c β * ∏ i, z i ^ β i‖)
      (hdiag_sum.congr fun β ↦ by
        rw [norm_mul, norm_prod]
        simp_rw [norm_pow])
      (fun β ↦ ?_) (Eventually.of_forall fun m β ↦ ?_)
    · have ht_I : Tendsto (fun m : ℕ ↦ ∫ w in B m, ‖∏ i, w i ^ β i‖ ^ 2 ∂μ)
          atTop (𝓝 (I_univ β)) := by
        dsimp only [I_univ, μ]
        rw [← integral_monomial_sq_gaussianMeasure hα β]
        simp_rw [B, ← integral_indicator measurableSet_ball]
        refine tendsto_integral_of_dominated_convergence
          (fun w ↦ ‖∏ i, w i ^ β i‖ ^ 2)
          (fun m ↦ (integrable_monomial_sq_gaussianMeasure hα β).aestronglyMeasurable.indicator
            measurableSet_ball)
          (integrable_monomial_sq_gaussianMeasure hα β)
          (fun m ↦ ae_of_all _ fun w ↦ by
            by_cases hw : w ∈ ball (0 : EuclideanSpace ℂ (Fin n)) (m : ℝ) <;>
              simp [hw, sq_nonneg])
          (ae_of_all _ fun w ↦ ?_)
        have hmem : ∀ᶠ m : ℕ in atTop, w ∈ B m := by
          refine eventually_atTop.mpr ⟨Nat.ceil ‖w‖ + 1, fun m hm ↦ ?_⟩
          rw [mem_ball_zero_iff]
          have h1 : ‖w‖ ≤ (Nat.ceil ‖w‖ : ℝ) := Nat.le_ceil ‖w‖
          have h2 : (Nat.ceil ‖w‖ + 1 : ℝ) ≤ m := by exact_mod_cast hm
          linarith
        exact tendsto_const_nhds.congr' (hmem.mono fun m hm ↦ (indicator_of_mem hm _).symm)
      have hrat_lim : Tendsto (fun m : ℕ ↦ (∫ w in B m, ‖∏ i, w i ^ β i‖ ^ 2 ∂μ) / I_univ β)
          atTop (𝓝 1) := by
        simpa only [div_self (hI_univ_pos β).ne'] using ht_I.div_const (I_univ β)
      simpa only [one_smul] using hrat_lim.smul_const (c β * ∏ i, z i ^ β i)
    · have hmono : ∫ w in B m, ‖∏ i, w i ^ β i‖ ^ 2 ∂μ ≤ I_univ β := by
        dsimp only [I_univ, μ]
        rw [← integral_monomial_sq_gaussianMeasure hα β]
        exact setIntegral_le_integral (integrable_monomial_sq_gaussianMeasure hα β)
          (ae_of_all _ fun w ↦ sq_nonneg _)
      have hnn : 0 ≤ ∫ w in B m, ‖∏ i, w i ^ β i‖ ^ 2 ∂μ :=
        setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
      have hrat_nn : 0 ≤ (∫ w in B m, ‖∏ i, w i ^ β i‖ ^ 2 ∂μ) / I_univ β :=
        div_nonneg hnn (hI_univ_pos β).le
      have hrat_le1 : (∫ w in B m, ‖∏ i, w i ^ β i‖ ^ 2 ∂μ) / I_univ β ≤ 1 :=
        (div_le_one (hI_univ_pos β)).mpr hmono
      rw [norm_smul, Real.norm_of_nonneg hrat_nn]
      calc ((∫ w in B m, ‖∏ i, w i ^ β i‖ ^ 2 ∂μ) / I_univ β) *
            ‖c β * ∏ i, z i ^ β i‖
          ≤ 1 * ‖c β * ∏ i, z i ^ β i‖ := by gcongr
        _ = ‖c β * ∏ i, z i ^ β i‖ := one_mul _
  have htend_lhs : Tendsto
      (fun m : ℕ ↦ ∑' β : Fin n → ℕ,
        ((∫ w in B m, ‖∏ i, w i ^ β i‖ ^ 2 ∂μ) / I_univ β : ℝ) •
          (c β * ∏ i, z i ^ β i))
      atTop (𝓝 (fockProjFun α n f z)) :=
    htend_f.congr hcombine
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- For any pluriharmonic `f ∈ L^p_α(ℂⁿ)` (`1 ≤ p`, `0 < α`) with canonical Poincaré
decomposition `f = g + conj ∘ h` (`h 0 = 0`), `fockProjFun α n f = g`. -/
theorem fockProjFun_eq_of_isPluriharmonic {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {n : ℕ}
    {f g h : EuclideanSpace ℂ (Fin n) → ℂ} (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (hh0 : h 0 = 0) (hf_eq : ∀ z, f z = g z + conj (h z))
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    fockProjFun α n f = g := by
  have heq : f = fun w ↦ g w + conj (h w) := funext hf_eq
  rw [heq] at hm ⊢
  exact fockProjFun_eq_of_entire_add_conj hα hp hg hh hh0 hm

/-- Membership of the holomorphic component `g` in `L^p_α(ℂⁿ)` when `f = g + conj ∘ h ∈ L^p_α`. -/
theorem memLp_holo_of_isPluriharmonic {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {n : ℕ}
    {f g h : EuclideanSpace ℂ (Fin n) → ℂ} (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (hh0 : h 0 = 0) (hf_eq : ∀ z, f z = g z + conj (h z))
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    MemLp g (ENNReal.ofReal p) (gaussianMeasure α p n) := by
  rw [← fockProjFun_eq_of_isPluriharmonic hα hp hg hh hh0 hf_eq hm]
  exact memLp_fockProjFun hα hp hm

/-- `L^p_α` norm bound for the holomorphic Poincaré component: `‖g‖_{p,α} ≤ 2^n ‖f‖_{p,α}`. -/
theorem eLpNorm_holo_le_of_isPluriharmonic {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {n : ℕ}
    {f g h : EuclideanSpace ℂ (Fin n) → ℂ} (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (hh0 : h 0 = 0) (hf_eq : ∀ z, f z = g z + conj (h z))
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    eLpNorm g (ENNReal.ofReal p) (gaussianMeasure α p n) ≤
      ENNReal.ofReal ((2 : ℝ) ^ n) * eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) := by
  rw [← fockProjFun_eq_of_isPluriharmonic hα hp hg hh hh0 hf_eq hm]
  exact eLpNorm_fockProjFun_le hα hp hm

/-- Membership of the anti-holomorphic component `h` in `L^p_α(ℂⁿ)`. -/
theorem memLp_antiHolo_of_isPluriharmonic {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {n : ℕ}
    {f g h : EuclideanSpace ℂ (Fin n) → ℂ} (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (hh0 : h 0 = 0) (hf_eq : ∀ z, f z = g z + conj (h z))
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    MemLp h (ENNReal.ofReal p) (gaussianMeasure α p n) := by
  have hmg := memLp_holo_of_isPluriharmonic hα hp hg hh hh0 hf_eq hm
  have hm_conj : MemLp (fun z ↦ conj (h z)) (ENNReal.ofReal p) (gaussianMeasure α p n) := by
    have heq : (fun z ↦ conj (h z)) = f - g := by
      ext z; simp only [Pi.sub_apply, hf_eq z]; ring
    rw [heq]
    exact hm.sub hmg
  have hmeas : AEStronglyMeasurable h (gaussianMeasure α p n) :=
    hh.continuous.aestronglyMeasurable
  have heq_norm : eLpNorm h (ENNReal.ofReal p) (gaussianMeasure α p n) =
      eLpNorm (fun z ↦ conj (h z)) (ENNReal.ofReal p) (gaussianMeasure α p n) :=
    eLpNorm_congr_norm_ae hmeas hm_conj.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Complex.norm_conj])
  rw [MemLp, heq_norm]
  exact hm_conj.eLpNorm_lt_top

/-- `L^p_α` norm bound for the anti-holomorphic Poincaré component:
`‖h‖_{p,α} ≤ (2^n + 1) ‖f‖_{p,α}`. -/
theorem eLpNorm_antiHolo_le_of_isPluriharmonic {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {n : ℕ}
    {f g h : EuclideanSpace ℂ (Fin n) → ℂ} (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (hh0 : h 0 = 0) (hf_eq : ∀ z, f z = g z + conj (h z))
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    eLpNorm h (ENNReal.ofReal p) (gaussianMeasure α p n) ≤
      ENNReal.ofReal ((2 : ℝ) ^ n + 1) * eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) := by
  have hmg := memLp_holo_of_isPluriharmonic hα hp hg hh hh0 hf_eq hm
  have hmeas_h : AEStronglyMeasurable h (gaussianMeasure α p n) :=
    hh.continuous.aestronglyMeasurable
  have hmeas_conj : AEStronglyMeasurable (fun z ↦ conj (h z)) (gaussianMeasure α p n) :=
    (Complex.continuous_conj.comp hh.continuous).aestronglyMeasurable
  have heq_norm : eLpNorm h (ENNReal.ofReal p) (gaussianMeasure α p n) =
      eLpNorm (fun z ↦ conj (h z)) (ENNReal.ofReal p) (gaussianMeasure α p n) :=
    eLpNorm_congr_norm_ae hmeas_h hmeas_conj (ae_of_all _ fun z ↦ by rw [Complex.norm_conj])
  have heq_fg : (fun z ↦ conj (h z)) = f - g := by
    ext z; simp only [Pi.sub_apply, hf_eq z]; ring
  rw [heq_norm, heq_fg]
  have hsub := eLpNorm_sub_le (f := f) (g := g) (μ := gaussianMeasure α p n)
    (ENNReal.one_le_ofReal.mpr hp)
  have hg_le := eLpNorm_holo_le_of_isPluriharmonic hα hp hg hh hh0 hf_eq hm
  calc eLpNorm (f - g) (ENNReal.ofReal p) (gaussianMeasure α p n)
      ≤ eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) +
          eLpNorm g (ENNReal.ofReal p) (gaussianMeasure α p n) := hsub
    _ ≤ eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) +
          ENNReal.ofReal ((2 : ℝ) ^ n) * eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) := by
        gcongr
    _ = (ENNReal.ofReal ((2 : ℝ) ^ n) + 1) *
          eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) := by ring
    _ = ENNReal.ofReal ((2 : ℝ) ^ n + 1) *
          eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one]

/-- Projection formula for `h` via `P_{p,α}(\bar{f})`:
`h = P_{p,α}(\bar{f}) - conj (f 0)`. -/
theorem fockProjFun_conj_eq_of_entire_add_conj {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {n : ℕ}
    {f g h : EuclideanSpace ℂ (Fin n) → ℂ} (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (hh0 : h 0 = 0) (hf_eq : ∀ z, f z = g z + conj (h z))
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    fockProjFun α n (fun w ↦ conj (f w)) = fun w ↦ h w + conj (f 0) := by
  have hm_conj : MemLp (fun w ↦ conj (f w)) (ENNReal.ofReal p) (gaussianMeasure α p n) := by
    have hmeas := Complex.continuous_conj.comp_aestronglyMeasurable hm.aestronglyMeasurable
    have heq : eLpNorm (fun w ↦ conj (f w)) (ENNReal.ofReal p) (gaussianMeasure α p n) =
        eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) :=
      eLpNorm_congr_norm_ae hmeas hm.aestronglyMeasurable
        (ae_of_all _ fun w ↦ by rw [Complex.norm_conj])
    rw [MemLp, heq]; exact hm.eLpNorm_lt_top
  let h₁ : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦ h w + conj (g 0)
  let g₁ : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦ g w - g 0
  have hh₁ : Differentiable ℂ h₁ := hh.add (differentiable_const _)
  have hg₁ : Differentiable ℂ g₁ := hg.sub (differentiable_const _)
  have hg₁0 : g₁ 0 = 0 := by simp [g₁]
  have hconj_eq : ∀ w, conj (f w) = h₁ w + conj (g₁ w) := fun w ↦ by
    simp only [h₁, g₁, hf_eq w, map_add, map_sub, Complex.conj_conj]
    ring
  have heq0 : f 0 = g 0 := by simp [hf_eq 0, hh0]
  rw [fockProjFun_eq_of_isPluriharmonic hα hp hh₁ hg₁ hg₁0 hconj_eq hm_conj]
  ext w; simp [h₁, heq0]

/-- On `Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n)`, if `u` is represented a.e. by
`f = g + conj ∘ h` with `g, h` entire and `h 0 = 0`, then `fockProjCLM α p n u` is represented a.e.
by `g`. -/
theorem fockProjCLM_eq_of_isPluriharmonic (α p : ℝ) [hα : Fact (0 < α)]
    [hp : Fact (1 ≤ ENNReal.ofReal p)] (n : ℕ)
    {u : Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n)}
    {f g h : EuclideanSpace ℂ (Fin n) → ℂ} (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (hh0 : h 0 = 0) (hf_eq : ∀ z, f z = g z + conj (h z))
    (hae : (u : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[gaussianMeasure α p n] f) :
    (fockProjCLM α p n u : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[gaussianMeasure α p n] g := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mp hp.out
  have hmf : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n) := (Lp.memLp u).ae_eq hae
  have hproj_eq : fockProjFun α n u = g := by
    rw [fockProjFun_congr_ae hα.out hp1 hae]
    exact fockProjFun_eq_of_isPluriharmonic hα.out hp1 hg hh hh0 hf_eq hmf
  exact (coeFn_fockProjCLM α p n u).trans (Eventually.of_forall fun z ↦ congrFun hproj_eq z)

end Papers.arxiv_2605_23256
