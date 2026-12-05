module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Elena Magnanini, "Spatial
   Coagulation Systems with Mercer Kernels: Replicator Dynamics and Gelation",
   arXiv:2606.22967v1, https://arxiv.org/abs/2606.22967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Coagulation.MercerExamples
public import Papers.arxiv_2606_22967.Examples

/-!
# Formal Counterexamples for Statement and Normalization Discrepancies (Parts 1--3)

This module formalizes concrete counterexamples on classical spatial Smoluchowski trajectories
(`PreGelationSystem`) and reversible Markov semigroups documenting Discrepancies 1--3 in Ivan Kryven
and Elena Magnanini, *Spatial Coagulation Systems with Mercer Kernels: Replicator Dynamics and
Gelation* (`arXiv:2606.22967v1`, `main.tex`). See `ErrataSpectral.lean` for Item 4
($\mathcal{S} = \mathbb{Z}$ Markov semigroup without $\ell^2$ eigenvectors).

1. **Constant row sums vs. literal row-stochasticity (`\label{cor:fixed-point-gelation}`,
   `main.tex:660-664`)**: stationarity of the uniform profile $p_0(x) = |\mathcal{S}|^{-1}$ is
   equivalent to constant row sums $\sum_y G(x, y) = \sum_y G(x', y)$ rather than literal
   row-stochasticity $\sum_y G(x, y) = 1$, witnessed on an actual strictly positive `Fin 2`
   trajectory (`counterexample_uniform_stationary_not_rowStochastic`).
2. **Translation-invariant cyclic kernel (`main.tex:720-755`)**: under the unitary DFT convention
   $\hat{f}(k) = L^{-1/2} \sum_x f(x) e^{-2\pi i k x / L}$, convolution introduces a factor of
   $\sqrt{L}$ in $\alpha(t)$ and $\alpha_{\max} = g(0) = L^{-1/2} \sum_k \hat{g}(k) \le
   \sqrt{L} \max_k \hat{g}(k)$, rather than $\alpha_{\max} = \max_k \hat{g}(k)$:
   - `counterexample_cyclicKernel_dft_scaling_ZModThree` exhibits the exact $\sqrt{3}$ scaling
     on $\mathbb{Z}/3\mathbb{Z}$;
   - `counterexample_cyclicKernel_dft_scaling_ZModFour` constructs a strictly positive classical
     `PreGelationSystem (ZMod 4)` trajectory starting at $p_0 = \delta_0$ where
     $t_{\mathrm{gel}} = 1/5 < 1/4 = (M_2(0) \max_k \hat{g}(k))^{-1} < 2/5$, directly refuting the
     unscaled displayed rate formula and both displayed gelation-time bounds in `main.tex:737-754`.
3. **Reversible Markov diffusion kernel (`\label{ex:semigroup-mercer}`, `main.tex:758-803`)**:
   for non-uniform $\pi$, $P_s(x, y) / \sqrt{\pi(x)\pi(y)}$ is asymmetric, fails
   `IsMercerKernel`, and can exceed $1$ on the diagonal, whereas
   $S_s(x, y) = \sqrt{\pi(x)/\pi(y)}\,P_s(x, y)$ is symmetric, bounded by $1$, and Mercer
   (`counterexample_asymMarkovKernel_not_mercer`,
   `counterexample_continuous_semigroup_asymMarkovKernel_not_mercer`).

## Main declarations

* `Papers.arxiv_2606_22967.counterexample_uniform_stationary_not_rowStochastic`: constant
  positive Mercer kernel on `Fin 2` with classical `PreGelationSystem` stationary uniform profile
  and row sum $2 \ne 1$.
* `Papers.arxiv_2606_22967.counterexample_cyclicKernel_dft_scaling_ZModThree`: exact `ZMod 3`
  unitary DFT Plancherel factor witness.
* `Papers.arxiv_2606_22967.counterexample_cyclicKernel_dft_scaling_ZModFour`: strictly positive
  classical `PreGelationSystem (ZMod 4)` refuting all four unscaled formulas in
  `main.tex:737-754`.
* `Papers.arxiv_2606_22967.counterexample_asymMarkovKernel_not_mercer`: `Fin 2` reversible
  semigroup square $P = P_{1/2}^2$ witness.
* `Papers.arxiv_2606_22967.counterexample_continuous_semigroup_asymMarkovKernel_not_mercer`:
  full continuous-time reversible Markov semigroup $(P_s)_{s > 0}$ witness on `Fin 2`.

## Source correspondence

* `\label{cor:fixed-point-gelation}` (`main.tex:660-664`):
  `counterexample_uniform_stationary_not_rowStochastic`.
* Translation-invariant cyclic example (`main.tex:720-755`):
  `counterexample_cyclicKernel_dft_scaling_ZModThree`,
  `counterexample_cyclicKernel_dft_scaling_ZModFour`.
* `\label{ex:semigroup-mercer}` (`main.tex:758-803`):
  `counterexample_asymMarkovKernel_not_mercer`,
  `counterexample_continuous_semigroup_asymMarkovKernel_not_mercer`.

## Formalization Notes

Items 1--3 are documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2606_22967

open Coagulation Filter Function Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

/-! ### Discrepancy 1: Constant Row Sums vs. Literal Row-Stochasticity -/

section Discrepancy1

/-- Counterexample to the literal `"row-stochastic"` phrasing in
`\label{cor:fixed-point-gelation}` (`main.tex:660-664`, `arXiv:2606.22967v1`): on
$\mathcal{S} = \mathrm{Fin}\,2$ with uniform initial profile $p_0 = (1/2, 1/2)$ and constant
strictly positive Mercer kernel $G(x, y) \equiv 1$, there exists a classical Smoluchowski
trajectory `sys : PreGelationSystem (Fin 2)` whose normalized second-moment profile stays
constant $p_t \equiv p_0$ up to $t_{\mathrm{gel}}$ with every row sum equal to $2$, yet
`Matrix.of G` is not a stochastic matrix because $\sum_y G(0, y) = 2 \ne 1$. -/
theorem counterexample_uniform_stationary_not_rowStochastic :
    let G : Fin 2 → Fin 2 → ℝ := constSpatialKernel 1
    let p₀ : Fin 2 → ℝ := fun _ ↦ (Fintype.card (Fin 2) : ℝ)⁻¹
    IsMercerKernel G ∧
    (∀ x y : Fin 2, 0 < G x y) ∧
    IsProbProfile p₀ ∧
    IsStationaryProfile G p₀ ∧
    (∀ x x' : Fin 2, ∑ y : Fin 2, G x y = ∑ y : Fin 2, G x' y) ∧
    (∑ y : Fin 2, G 0 y = 2) ∧
    ¬ ProbabilityTheory.IsStochasticMatrix (Matrix.of G) ∧
    ∃ sys : PreGelationSystem (Fin 2),
      sys.G = G ∧
      IsMonodisperseIC (sys.lam 0) ∧
      normSecondMoment sys.lam 0 = p₀ ∧
      ∀ t ∈ preGelInterval (gelationTime sys.lam), ∀ x : Fin 2,
        normSecondMoment sys.lam t x = p₀ x := by
  intro G p₀
  have hGm : IsMercerKernel G := constSpatialKernel_isMercerKernel zero_le_one
  have hG_pos : ∀ x y : Fin 2, 0 < G x y := fun _ _ ↦ by simp [G]
  have hG_bdd : IsBoundedNonnegKernel G 1 := ⟨fun _ _ ↦ zero_le_one, fun _ _ ↦ le_rfl⟩
  have hp₀ : IsProbProfile p₀ := by
    refine ⟨fun _ ↦ by norm_num [p₀], ?_⟩
    have hs : ∑ x : Fin 2, p₀ x = 1 := by
      rw [Fin.sum_univ_two]
      norm_num [p₀]
    exact hs ▸ hasSum_fintype p₀
  have hrow_const : ∀ x x' : Fin 2, ∑ y : Fin 2, G x y = ∑ y : Fin 2, G x' y :=
    fun _ _ ↦ rfl
  have hstat : IsStationaryProfile G p₀ :=
    (isStationaryProfile_uniform_iff_constant_row_sum G).2 hrow_const
  have hrow0 : ∑ y : Fin 2, G 0 y = 2 := by
    rw [Fin.sum_univ_two]
    simp only [G, constSpatialKernel_apply]
    norm_num
  have hnot_stoch : ¬ ProbabilityTheory.IsStochasticMatrix (Matrix.of G) := by
    intro hS
    have h1 := hS.row_sum 0
    change ∑ y : Fin 2, G 0 y = 1 at h1
    linarith
  obtain ⟨sys, hsysG, _, _, hsysIC, _, hp_init⟩ :=
    exists_preGelationSystem_of_probProfile hG_bdd hp₀
  have hp_const :
      ∀ t ∈ preGelInterval (gelationTime sys.lam), ∀ x : Fin 2,
        normSecondMoment sys.lam t x = p₀ x := by
    have hst := (sys.isStationaryProfile_iff_const (hsysG ▸ hGm)).1
      (by simpa [hsysG, hp_init] using hstat)
    intro t ht x
    simpa [hp_init] using hst t ht x
  exact ⟨hGm, hG_pos, hp₀, hstat, hrow_const, hrow0, hnot_stoch,
    ⟨sys, hsysG, hsysIC, hp_init, hp_const⟩⟩

end Discrepancy1

/-! ### Discrepancy 2: Unitary DFT Scaling Factor and Bounds on Cyclic Kernels -/

section Discrepancy2

private lemma unitaryDftFun_witnessZModThree_eval :
    let g : ZMod 3 → ℝ := fun x ↦ if x = 0 then 2 else 1
    (unitaryDftFun g 0).re = 4 / Real.sqrt 3 ∧
    (unitaryDftFun g 1).re = 1 / Real.sqrt 3 ∧
    (unitaryDftFun g 2).re = 1 / Real.sqrt 3 := by
  intro g
  have hre (k : ZMod 3) :
      (unitaryDftFun g k).re =
        (Real.sqrt 3)⁻¹ * ∑ x : ZMod 3, (ZMod.stdAddChar (-(x * k))).re * g x := by
    rw [unitaryDftFun_apply]
    have hsqrt_re : ((Real.sqrt (3 : ℕ) : ℂ)⁻¹).re = (Real.sqrt 3)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.ofReal_re]; norm_num
    have hsqrt_im : ((Real.sqrt (3 : ℕ) : ℂ)⁻¹).im = 0 := by
      rw [← Complex.ofReal_inv, Complex.ofReal_im]
    rw [Complex.mul_re, hsqrt_re, hsqrt_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [Complex.mul_re]
  have hsum_re (k : ZMod 3) :
      ∑ x : ZMod 3, (ZMod.stdAddChar (-(x * k))).re * g x =
        1 + ∑ x : ZMod 3, (ZMod.stdAddChar (-(x * k))).re := by
    have hsplit (x : ZMod 3) :
        (ZMod.stdAddChar (-(x * k))).re * g x =
          (if x = 0 then (ZMod.stdAddChar (-(x * k))).re else 0) +
            (ZMod.stdAddChar (-(x * k))).re := by
      by_cases hx : x = 0 <;> simp [g, hx]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [AddChar.map_zero_eq_one]
  have hchar_zero (k : ZMod 3) (hk : k ≠ 0) :
      ∑ x : ZMod 3, (ZMod.stdAddChar (-(x * k))).re = 0 := by
    have hprim : (ZMod.stdAddChar (N := 3)).IsPrimitive := ZMod.isPrimitive_stdAddChar 3
    have hsumC : ∑ x : ZMod 3, ZMod.stdAddChar (-(x * k)) = 0 := by
      have hfun : ∀ x : ZMod 3, -(x * k) = (-k) * x := fun x ↦ by ring
      simp_rw [hfun]
      exact AddChar.sum_eq_zero_of_ne_one (hprim (neg_ne_zero.2 hk))
    have hc := congrArg Complex.re hsumC
    simpa [Complex.re_sum] using hc
  refine ⟨?_, ?_, ?_⟩
  · rw [hre, hsum_re]
    simp [AddChar.map_zero_eq_one, div_eq_inv_mul]
    ring
  · rw [hre, hsum_re, hchar_zero 1 (by decide)]
    simp [div_eq_inv_mul]
  · rw [hre, hsum_re, hchar_zero 2 (by decide)]
    simp [div_eq_inv_mul]

/-- Normalization witness for the translation-invariant cyclic kernel example (`main.tex:720-755`,
`arXiv:2606.22967v1`) on $\mathcal{S} = \mathbb{Z}/3\mathbb{Z}$ with the even positive-definite
kernel $g(0) = 2$, $g(1) = g(2) = 1$:
- the unitary DFT satisfies $\hat{g}(0) = 4/\sqrt{3}$ and $\hat{g}(1) = \hat{g}(2) = 1/\sqrt{3}$;
- $\alpha_{\max} = g(0) = 2$ differs from $\max_k \mathrm{Re}\,\hat{g}(k) = 4/\sqrt{3}$ and
  satisfies $2 < 4 = \sqrt{3} \max_k \mathrm{Re}\,\hat{g}(k)$;
- at the Dirac profile $q = \delta_0$, $\langle q, G q \rangle = 2$ whereas the unscaled sum
  $\sum_k \mathrm{Re}\,\hat{g}(k) \lVert \hat{q}(k) \rVert^2 = 2/\sqrt{3} \ne 2$, confirming the
  exact $\sqrt{L}$ convolution factor in `Coagulation.kernelQuadForm_cyclicKernel`. -/
theorem counterexample_cyclicKernel_dft_scaling_ZModThree :
    let g : ZMod 3 → ℝ := fun x ↦ if x = 0 then 2 else 1
    let q : ZMod 3 → ℝ := Pi.single 0 1
    (unitaryDftFun g 0).re = 4 / Real.sqrt 3 ∧
    (unitaryDftFun g 1).re = 1 / Real.sqrt 3 ∧
    (unitaryDftFun g 2).re = 1 / Real.sqrt 3 ∧
    mercerAlphaMax (cyclicKernel g) = 2 ∧
    Finset.univ.sup' Finset.univ_nonempty (fun k : ZMod 3 ↦ (unitaryDftFun g k).re) =
      4 / Real.sqrt 3 ∧
    mercerAlphaMax (cyclicKernel g) ≠
      Finset.univ.sup' Finset.univ_nonempty (fun k : ZMod 3 ↦ (unitaryDftFun g k).re) ∧
    mercerAlphaMax (cyclicKernel g) <
      Real.sqrt 3 *
        Finset.univ.sup' Finset.univ_nonempty (fun k : ZMod 3 ↦ (unitaryDftFun g k).re) ∧
    kernelQuadForm (cyclicKernel g) q = 2 ∧
    (∑ k : ZMod 3, (unitaryDftFun g k).re * ‖unitaryDftFun q k‖ ^ 2) = 2 / Real.sqrt 3 ∧
    (∑ k : ZMod 3, (unitaryDftFun g k).re * ‖unitaryDftFun q k‖ ^ 2) ≠
      kernelQuadForm (cyclicKernel g) q := by
  intro g q
  obtain ⟨h0, h1, h2⟩ := unitaryDftFun_witnessZModThree_eval
  have hg_even : ∀ x : ZMod 3, g (-x) = g x := fun x ↦ by simp [g]
  have hdft_nn : ∀ k : ZMod 3, 0 ≤ (unitaryDftFun g k).re := fun k ↦ by
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := (by decide : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2) k
    rcases hk_cases with rfl | rfl | rfl
    · rw [h0]; positivity
    · rw [h1]; positivity
    · rw [h2]; positivity
  have halpha : mercerAlphaMax (cyclicKernel g) = 2 :=
    mercerAlphaMax_cyclicKernel hg_even hdft_nn
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty (fun k : ZMod 3 ↦ (unitaryDftFun g k).re) =
        4 / Real.sqrt 3 := by
    refine le_antisymm ?_ (h0 ▸ Finset.le_sup' (fun k : ZMod 3 ↦ (unitaryDftFun g k).re)
      (Finset.mem_univ (0 : ZMod 3)))
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := (by decide : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2) k
    rcases hk_cases with rfl | rfl | rfl
    · exact le_of_eq h0
    · rw [h1]; exact div_le_div_of_nonneg_right (by norm_num) hsqrt3_pos.le
    · rw [h2]; exact div_le_div_of_nonneg_right (by norm_num) hsqrt3_pos.le
  have hne_alpha : (2 : ℝ) ≠ 4 / Real.sqrt 3 := by
    intro heq
    have hmul : 2 * Real.sqrt 3 = 4 := by
      have := congrArg (· * Real.sqrt 3) heq
      rwa [div_mul_cancel₀ _ hsqrt3_pos.ne'] at this
    have hsq : (2 * Real.sqrt 3) ^ 2 = 4 ^ 2 := congrArg (· ^ 2) hmul
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hlt_scaled : (2 : ℝ) < Real.sqrt 3 * (4 / Real.sqrt 3) := by
    rw [mul_div_cancel₀ _ hsqrt3_pos.ne']
    norm_num
  have hquad : kernelQuadForm (cyclicKernel g) q = 2 := by
    rw [kernelQuadForm_single, cyclicKernel_apply, sub_self]
    simp [g]
  have hunscaled :
      (∑ k : ZMod 3, (unitaryDftFun g k).re * ‖unitaryDftFun q k‖ ^ 2) = 2 / Real.sqrt 3 := by
    have hplanch := kernelQuadForm_cyclicKernel (g := g) hg_even q
    rw [hquad] at hplanch
    have h3cast : Real.sqrt ((3 : ℕ) : ℝ) = Real.sqrt 3 := by norm_num
    rw [h3cast] at hplanch
    exact eq_div_of_mul_eq hsqrt3_pos.ne' (by linarith)
  have hne_quad : (2 / Real.sqrt 3 : ℝ) ≠ 2 := by
    intro heq
    have hmul : (2 : ℝ) = 2 * Real.sqrt 3 := by
      have := congrArg (· * Real.sqrt 3) heq
      rwa [div_mul_cancel₀ _ hsqrt3_pos.ne'] at this
    have hsq : (2 : ℝ) ^ 2 = (2 * Real.sqrt 3) ^ 2 := congrArg (· ^ 2) hmul
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  refine ⟨h0, h1, h2, halpha, hsup, ?_, ?_, hquad, hunscaled, ?_⟩
  · rw [halpha, hsup]; exact hne_alpha
  · rw [halpha, hsup]; exact hlt_scaled
  · rw [hunscaled, hquad]; exact hne_quad

private lemma unitaryDftFun_witnessZModFour_eval :
    let g : ZMod 4 → ℝ := fun x ↦ if x = 0 then 5 else 1
    (unitaryDftFun g 0).re = 4 ∧
    ∀ k : ZMod 4, k ≠ 0 → (unitaryDftFun g k).re = 2 := by
  intro g
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hre (k : ZMod 4) :
      (unitaryDftFun g k).re =
        (1 / 2 : ℝ) * ∑ x : ZMod 4, (ZMod.stdAddChar (-(x * k))).re * g x := by
    rw [unitaryDftFun_apply]
    have hsqrt_re : ((Real.sqrt (4 : ℕ) : ℂ)⁻¹).re = 1 / 2 := by
      rw [← Complex.ofReal_inv, Complex.ofReal_re, hsqrt4]; norm_num
    have hsqrt_im : ((Real.sqrt (4 : ℕ) : ℂ)⁻¹).im = 0 := by
      rw [← Complex.ofReal_inv, Complex.ofReal_im]
    rw [Complex.mul_re, hsqrt_re, hsqrt_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [Complex.mul_re]
  have hsum_re (k : ZMod 4) :
      ∑ x : ZMod 4, (ZMod.stdAddChar (-(x * k))).re * g x =
        4 + ∑ x : ZMod 4, (ZMod.stdAddChar (-(x * k))).re := by
    have hsplit (x : ZMod 4) :
        (ZMod.stdAddChar (-(x * k))).re * g x =
          (if x = 0 then 4 * (ZMod.stdAddChar (-(x * k))).re else 0) +
            (ZMod.stdAddChar (-(x * k))).re := by
      by_cases hx : x = 0 <;> simp [g, hx]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [AddChar.map_zero_eq_one]
  have hchar_zero (k : ZMod 4) (hk : k ≠ 0) :
      ∑ x : ZMod 4, (ZMod.stdAddChar (-(x * k))).re = 0 := by
    have hprim : (ZMod.stdAddChar (N := 4)).IsPrimitive := ZMod.isPrimitive_stdAddChar 4
    have hsumC : ∑ x : ZMod 4, ZMod.stdAddChar (-(x * k)) = 0 := by
      have hfun : ∀ x : ZMod 4, -(x * k) = (-k) * x := fun x ↦ by ring
      simp_rw [hfun]
      exact AddChar.sum_eq_zero_of_ne_one (hprim (neg_ne_zero.2 hk))
    have hc := congrArg Complex.re hsumC
    simpa [Complex.re_sum] using hc
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [hre, hsum_re]
    simp [AddChar.map_zero_eq_one]
    norm_num
  · rw [hre, hsum_re, hchar_zero k hk]
    norm_num

/-- Full classical `PreGelationSystem (ZMod 4)` counterexample to all four unscaled formulas in
the translation-invariant cyclic kernel example (`main.tex:720-755`, `arXiv:2606.22967v1`):
taking $L = 4$ and $g(0) = 5$, $g(1) = g(2) = g(3) = 1$ gives $G(x, y) = g(x - y) \ge 1 > 0$,
even $g$, strictly positive unitary DFT $\hat{g}(0) = 4$, $\hat{g}(1) = \hat{g}(2) = \hat{g}(3)
= 2$, and normalized monodisperse initial profile $p_0 = \delta_0$ ($M_2(0) = 1$). On the
resulting classical trajectory `sys : PreGelationSystem (ZMod 4)`:
- $\alpha(0) = 5$ whereas $\sum_k \hat{g}(k)\lvert\widehat{p_0}(k)\rvert^2 = 5/2 \ne 5$;
- $\alpha_{\max} = g(0) = 5$ whereas $\max_k \hat{g}(k) = 4 \ne 5$;
- the exact gelation time $t_{\mathrm{gel}} = 1/5$ violates **both** the unscaled lower bound
  $(M_2(0)\max_k \hat{g}(k))^{-1} = 1/4$ and the unscaled upper bound
  $(M_2(0)\sum_k \hat{g}(k)\lvert\widehat{p_0}(k)\rvert^2)^{-1} = 2/5$ since $1/5 < 1/4 < 2/5$. -/
theorem counterexample_cyclicKernel_dft_scaling_ZModFour :
    let g : ZMod 4 → ℝ := fun x ↦ if x = 0 then 5 else 1
    let q₀ : ZMod 4 → ℝ := Pi.single 0 1
    (∀ x y : ZMod 4, 0 < cyclicKernel g x y) ∧
    (∀ x : ZMod 4, g (-x) = g x) ∧
    (∀ k : ZMod 4, 0 < (unitaryDftFun g k).re) ∧
    ∃ sys : PreGelationSystem (ZMod 4),
      sys.G = cyclicKernel g ∧
      IsMonodisperseIC (sys.lam 0) ∧
      normSecondMoment sys.lam 0 = q₀ ∧
      globalMoment sys.lam 2 0 = 1 ∧
      IsMercerKernel sys.G ∧
      effectiveRate sys.G sys.lam 0 = 5 ∧
      (∑ k : ZMod 4, (unitaryDftFun g k).re *
        ‖unitaryDftFun (normSecondMoment sys.lam 0) k‖ ^ 2) = 5 / 2 ∧
      mercerAlphaMax sys.G = 5 ∧
      Finset.univ.sup' Finset.univ_nonempty (fun k : ZMod 4 ↦ (unitaryDftFun g k).re) = 4 ∧
      gelationTime sys.lam = ENNReal.ofReal (1 / 5) ∧
      gelationTime sys.lam < (ENNReal.ofReal (globalMoment sys.lam 2 0 *
        Finset.univ.sup' Finset.univ_nonempty (fun k : ZMod 4 ↦ (unitaryDftFun g k).re)))⁻¹ ∧
      gelationTime sys.lam < (ENNReal.ofReal (globalMoment sys.lam 2 0 *
        ∑ k : ZMod 4, (unitaryDftFun g k).re *
          ‖unitaryDftFun (normSecondMoment sys.lam 0) k‖ ^ 2))⁻¹ := by
  intro g q₀
  obtain ⟨hdft0, hdft_ne⟩ := unitaryDftFun_witnessZModFour_eval
  have hg_pos : ∀ x : ZMod 4, 0 < g x := fun x ↦ by dsimp [g]; split_ifs <;> norm_num
  have hG_pos : ∀ x y : ZMod 4, 0 < cyclicKernel g x y := fun x y ↦ hg_pos (x - y)
  have hg_even : ∀ x : ZMod 4, g (-x) = g x := fun x ↦ by simp [g]
  have hdft_pos : ∀ k : ZMod 4, 0 < (unitaryDftFun g k).re := fun k ↦ by
    by_cases hk : k = 0
    · rw [hk, hdft0]; norm_num
    · rw [hdft_ne k hk]; norm_num
  have hdft_nn : ∀ k : ZMod 4, 0 ≤ (unitaryDftFun g k).re := fun k ↦ (hdft_pos k).le
  have hGm : IsMercerKernel (cyclicKernel g) := cyclicKernel_isMercerKernel hg_even hdft_nn
  have hG : IsBoundedNonnegKernel (cyclicKernel g) 5 := ⟨fun x y ↦ (hG_pos x y).le, fun x y ↦ by
    rw [cyclicKernel_apply]; dsimp [g]; split_ifs <;> norm_num⟩
  obtain ⟨sys, hsysG, _, _, hsysIC, hM2_0, hp0⟩ :=
    exists_preGelationSystem_of_probProfile hG (isProbProfile_single (0 : ZMod 4))
  have hstat : IsStationaryProfile sys.G (normSecondMoment sys.lam 0) := by
    intro x
    by_cases hx : x = 0
    · rw [hx, hp0]
      have hmul :
          kernelMulVec sys.G (Pi.single (0 : ZMod 4) (1 : ℝ) : ZMod 4 → ℝ) 0 =
            kernelQuadForm sys.G (Pi.single (0 : ZMod 4) (1 : ℝ) : ZMod 4 → ℝ) := by
        rw [kernelQuadForm_single, kernelMulVec_apply]
        have hite :
            (fun y : ZMod 4 ↦ sys.G 0 y * (Pi.single (0 : ZMod 4) (1 : ℝ) : ZMod 4 → ℝ) y) =
            fun y : ZMod 4 ↦ if y = 0 then sys.G 0 0 else 0 := by
          ext y; by_cases hy : y = 0 <;> simp [hy]
        rw [hite, tsum_ite_eq]
      rw [hmul, ← hp0]
      have heff :
          kernelQuadForm sys.G (normSecondMoment sys.lam 0) = effectiveRate sys.G sys.lam 0 :=
        rfl
      rw [heff, sub_self, mul_zero]
    · simp [hp0, Pi.single_apply, hx]
  have hα0 : effectiveRate sys.G sys.lam 0 = 5 := by
    change kernelQuadForm sys.G (normSecondMoment sys.lam 0) = 5
    rw [hp0, kernelQuadForm_single, hsysG, cyclicKernel_apply, sub_self]
    simp [g]
  have hgel : gelationTime sys.lam = ENNReal.ofReal (1 / 5) := by
    have hpos5 : 0 < effectiveRate sys.G sys.lam 0 := by rw [hα0]; norm_num
    have hfix := (sys.fixed_point_gelation (hsysG ▸ hGm) hstat).2.2.2.1 hpos5
    rw [hα0, hM2_0, mul_one] at hfix
    simpa [one_div] using hfix
  have hαmax : mercerAlphaMax sys.G = 5 := by
    rw [hsysG, mercerAlphaMax_cyclicKernel hg_even hdft_nn]
    simp [g]
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty (fun k : ZMod 4 ↦ (unitaryDftFun g k).re) = 4 := by
    refine le_antisymm ?_ (hdft0 ▸ Finset.le_sup' (fun k : ZMod 4 ↦ (unitaryDftFun g k).re)
      (Finset.mem_univ (0 : ZMod 4)))
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    by_cases hk : k = 0
    · rw [hk, hdft0]
    · rw [hdft_ne k hk]; norm_num
  have hunscaled :
      (∑ k : ZMod 4, (unitaryDftFun g k).re *
        ‖unitaryDftFun (normSecondMoment sys.lam 0) k‖ ^ 2) = 5 / 2 := by
    have hplanch := kernelQuadForm_cyclicKernel (g := g) hg_even (normSecondMoment sys.lam 0)
    have hq_eq : kernelQuadForm (cyclicKernel g) (normSecondMoment sys.lam 0) = 5 := by
      change effectiveRate (cyclicKernel g) sys.lam 0 = 5
      rw [← hsysG, hα0]
    have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
      rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hq_eq, hsqrt4] at hplanch
    linarith
  have hlt1 : gelationTime sys.lam < (ENNReal.ofReal (globalMoment sys.lam 2 0 *
      Finset.univ.sup' Finset.univ_nonempty (fun k : ZMod 4 ↦ (unitaryDftFun g k).re)))⁻¹ := by
    rw [hgel, hM2_0, one_mul, hsup,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 4⁻¹)).2 (by norm_num)
  have hlt2 : gelationTime sys.lam < (ENNReal.ofReal (globalMoment sys.lam 2 0 *
      ∑ k : ZMod 4, (unitaryDftFun g k).re *
        ‖unitaryDftFun (normSecondMoment sys.lam 0) k‖ ^ 2))⁻¹ := by
    rw [hgel, hM2_0, one_mul, hunscaled,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < (5 / 2)⁻¹)).2 (by norm_num)
  exact ⟨hG_pos, hg_even, hdft_pos, ⟨sys, hsysG, hsysIC, hp0, hM2_0, hsysG ▸ hGm,
    hα0, hunscaled, hαmax, hsup, hgel, hlt1, hlt2⟩⟩

end Discrepancy2

/-! ### Discrepancy 3: Asymmetric vs. Symmetric Reversible Markov Diffusion Kernel -/

section Discrepancy3

/-- Counterexample to the literal normalization in `\label{ex:semigroup-mercer}`
(`main.tex:758-803`, `arXiv:2606.22967v1`): taking the lazy reversible Markov transition matrix
$P_{1/2} = \begin{pmatrix} 1/2 & 1/2 \\ 1/4 & 3/4 \end{pmatrix}$ and
its semigroup square $P = P_{1/2}^2 = \begin{pmatrix} 3/8 & 5/8 \\ 5/16 & 11/16 \end{pmatrix}$
with strictly positive reversible stationary distribution $\pi = (1/3, 2/3)$, the literal formula
$K_{\mathrm{asym}}(x, y) = P(x, y) / \sqrt{\pi(x)\pi(y)}$ satisfies
$K_{\mathrm{asym}}(0, 1) \ne K_{\mathrm{asym}}(1, 0)$ (hence fails `IsMercerKernel`) and
$K_{\mathrm{asym}}(0, 0) = 9/8 > 1$, whereas the similarity symmetrization
$S(x, y) = \sqrt{\pi(x)/\pi(y)}\,P(x, y)$ is symmetric, bounded by $1$, and Mercer. -/
theorem counterexample_asymMarkovKernel_not_mercer :
    let P_half : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 2], ![1 / 4, 3 / 4]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := P_half * P_half
    let π : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    (∀ x : Fin 2, 0 < π x) ∧
    ProbabilityTheory.IsStochasticMatrix P_half ∧
    ProbabilityTheory.IsStochasticMatrix P ∧
    ProbabilityTheory.IsReversibleMeasure P_half π ∧
    ProbabilityTheory.IsReversibleMeasure P π ∧
    P = P_half * P_half ∧
    asymMarkovKernel (fun x y ↦ P x y) π 0 1 ≠ asymMarkovKernel (fun x y ↦ P x y) π 1 0 ∧
    ¬ IsMercerKernel (asymMarkovKernel (fun x y ↦ P x y) π) ∧
    1 < asymMarkovKernel (fun x y ↦ P x y) π 0 0 ∧
    (∀ x y : Fin 2,
      symmMarkovKernel (fun a b ↦ P a b) π x y = symmMarkovKernel (fun a b ↦ P a b) π y x) ∧
    IsMercerKernel (symmMarkovKernel (fun a b ↦ P a b) π) := by
  intro P_half P π
  have hπ0 : π 0 = 1 / 3 := rfl
  have hπ1 : π 1 = 2 / 3 := rfl
  have hPh00 : P_half 0 0 = 1 / 2 := rfl
  have hPh01 : P_half 0 1 = 1 / 2 := rfl
  have hPh10 : P_half 1 0 = 1 / 4 := rfl
  have hPh11 : P_half 1 1 = 3 / 4 := rfl
  have hπ : ∀ x : Fin 2, 0 < π x := Fin.forall_fin_two.2
    ⟨by rw [hπ0]; norm_num, by rw [hπ1]; norm_num⟩
  have hP_half_stoch : ProbabilityTheory.IsStochasticMatrix P_half := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [P_half]
    · fin_cases i <;> norm_num [P_half, Fin.sum_univ_two]
  have hP_half_rev : ProbabilityTheory.IsReversibleMeasure P_half π := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [P_half, π]
  have hP_entry (i j : Fin 2) :
      P i j = P_half i 0 * P_half 0 j + P_half i 1 * P_half 1 j := by
    simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hP_stoch : ProbabilityTheory.IsStochasticMatrix P := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · rw [hP_entry]
      exact add_nonneg
        (mul_nonneg (hP_half_stoch.nonneg i 0) (hP_half_stoch.nonneg 0 j))
        (mul_nonneg (hP_half_stoch.nonneg i 1) (hP_half_stoch.nonneg 1 j))
    · calc ∑ j : Fin 2, P i j
          = ∑ j : Fin 2, ∑ k : Fin 2, P_half i k * P_half k j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [P, Matrix.mul_apply]
        _ = ∑ k : Fin 2, ∑ j : Fin 2, P_half i k * P_half k j := Finset.sum_comm
        _ = ∑ k : Fin 2, P_half i k * ∑ j : Fin 2, P_half k j :=
              Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ k : Fin 2, P_half i k := by
              refine Finset.sum_congr rfl fun k _ ↦ by rw [hP_half_stoch.row_sum k, mul_one]
        _ = 1 := hP_half_stoch.row_sum i
  have hP_rev : ProbabilityTheory.IsReversibleMeasure P π := by
    intro i j
    calc π i * P i j
        = ∑ k : Fin 2, π i * (P_half i k * P_half k j) := by
            simp only [P, Matrix.mul_apply, Finset.mul_sum]
      _ = ∑ k : Fin 2, (π i * P_half i k) * P_half k j :=
            Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
      _ = ∑ k : Fin 2, (π k * P_half k i) * P_half k j :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hP_half_rev i k]
      _ = ∑ k : Fin 2, P_half k i * (π k * P_half k j) :=
            Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin 2, P_half k i * (π j * P_half j k) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hP_half_rev k j]
      _ = π j * ∑ k : Fin 2, P_half j k * P_half k i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = π j * P j i := by simp [P, Matrix.mul_apply]
  have hP01_ne : P 0 1 ≠ 0 := by
    rw [hP_entry, hPh00, hPh01, hPh11]
    norm_num
  have hπ_ne : π 0 ≠ π 1 := by
    rw [hπ0, hπ1]
    norm_num
  have hasym_ne :
      asymMarkovKernel (fun x y ↦ P x y) π 0 1 ≠ asymMarkovKernel (fun x y ↦ P x y) π 1 0 :=
    (asymMarkovKernel_ne_swap hπ hP_rev hP01_ne hπ_ne).symm
  have hnot_mercer : ¬ IsMercerKernel (asymMarkovKernel (fun x y ↦ P x y) π) :=
    fun hM ↦ hasym_ne (hM.symm 0 1)
  have hdiag_gt : 1 < asymMarkovKernel (fun x y ↦ P x y) π 0 0 := by
    have hP00 : P 0 0 = 3 / 8 := by
      rw [hP_entry, hPh00, hPh01, hPh10]
      norm_num
    rw [asymMarkovKernel_apply, hP00, hπ0]
    have hsqrt_eq : Real.sqrt ((1 / 3 : ℝ) * (1 / 3)) = 1 / 3 :=
      Real.sqrt_mul_self (by norm_num)
    rw [hsqrt_eq]
    norm_num
  have hsemi : ∀ x y : Fin 2, HasSum (fun z : Fin 2 ↦ P_half x z * P_half z y) (P x y) := by
    intro x y
    have hs : ∑ z : Fin 2, P_half x z * P_half z y = P x y := by
      simp [P, Matrix.mul_apply]
    exact hs ▸ hasSum_fintype _
  have hsymm_mercer : IsMercerKernel (symmMarkovKernel (fun a b ↦ P a b) π) :=
    symmMarkovKernel_isMercerKernel hπ hP_stoch.nonneg
      (fun x ↦ hP_stoch.row_sum x ▸ hasSum_fintype _) hP_half_rev hP_rev hsemi
  exact ⟨hπ, hP_half_stoch, hP_stoch, hP_half_rev, hP_rev, rfl, hasym_ne, hnot_mercer,
    hdiag_gt, symmMarkovKernel_symm hπ hP_rev, hsymm_mercer⟩

/-- Full continuous-time reversible Markov semigroup counterexample to `\label{ex:semigroup-mercer}`
(`main.tex:758-803`, `arXiv:2606.22967v1`): on `Fin 2` with stationary distribution
$\pi = (1/3, 2/3)$ and Markov semigroup
$P_s = \begin{pmatrix} 1/3 + (2/3)e^{-s} & 2/3 - (2/3)e^{-s} \\
1/3 - (1/3)e^{-s} & 2/3 + (1/3)e^{-s} \end{pmatrix}$ ($s \ge 0$),
$(P_s)_{s \ge 0}$ satisfies $P_0 = I$, $P_{s + t} = P_s P_t$, strict positivity $P_s > 0$ for all
$s > 0$, stochasticity, and detailed balance $\pi(x) P_s(x, y) = \pi(y) P_s(y, x)$. Yet for every
$s > 0$, `asymMarkovKernel (P s) π` fails symmetry, fails `IsMercerKernel`, and exceeds $1$ on the
diagonal, whereas `symmMarkovKernel (P s) π` is strictly positive, symmetric, bounded by $1$,
Mercer, and drives a classical `PreGelationSystem (Fin 2)`. -/
theorem counterexample_continuous_semigroup_asymMarkovKernel_not_mercer :
    let π : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Matrix.of
      ![![1 / 3 + 2 / 3 * Real.exp (-s), 2 / 3 - 2 / 3 * Real.exp (-s)],
        ![1 / 3 - 1 / 3 * Real.exp (-s), 2 / 3 + 1 / 3 * Real.exp (-s)]]
    (∀ x : Fin 2, 0 < π x) ∧
    P 0 = 1 ∧
    (∀ s t : ℝ, P (s + t) = P s * P t) ∧
    ∀ s : ℝ, 0 < s →
      (∀ x y : Fin 2, 0 < P s x y) ∧
      ProbabilityTheory.IsStochasticMatrix (P s) ∧
      ProbabilityTheory.IsReversibleMeasure (P s) π ∧
      asymMarkovKernel (fun x y ↦ P s x y) π 0 1 ≠
        asymMarkovKernel (fun x y ↦ P s x y) π 1 0 ∧
      ¬ IsMercerKernel (asymMarkovKernel (fun x y ↦ P s x y) π) ∧
      1 < asymMarkovKernel (fun x y ↦ P s x y) π 0 0 ∧
      (∀ x y : Fin 2,
        symmMarkovKernel (fun a b ↦ P s a b) π x y =
          symmMarkovKernel (fun a b ↦ P s a b) π y x) ∧
      IsMercerKernel (symmMarkovKernel (fun a b ↦ P s a b) π) ∧
      ∃ sys : PreGelationSystem (Fin 2),
        sys.G = symmMarkovKernel (fun a b ↦ P s a b) π ∧
        (∀ x y : Fin 2, 0 < sys.G x y) ∧
        IsMonodisperseIC (sys.lam 0) := by
  intro π P
  have hπ : ∀ x : Fin 2, 0 < π x := fun x ↦ by fin_cases x <;> norm_num [π]
  have hP0 : P 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P] <;> norm_num
  have hsemi_mat (s t : ℝ) : P (s + t) = P s * P t := by
    have hexp : Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t) := by
      rw [neg_add, Real.exp_add]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      · simp only [P, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.zero_eta, Fin.mk_one, Fin.isValue, hexp]
        ring
  refine ⟨hπ, hP0, hsemi_mat, fun s hs ↦ ?_⟩
  have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have hexp_lt : Real.exp (-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hpos_ent : ∀ x y : Fin 2, 0 < P s x y := fun x y ↦ by
    fin_cases x <;> fin_cases y <;> simp [P] <;> linarith
  have hstoch : ProbabilityTheory.IsStochasticMatrix (P s) := by
    refine ⟨fun i j ↦ (hpos_ent i j).le, fun i ↦ ?_⟩
    fin_cases i <;> simp [P, Fin.sum_univ_two] <;> ring
  have hrev (r : ℝ) : ProbabilityTheory.IsReversibleMeasure (P r) π := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [P, π] <;> ring
  have hP01_ne : P s 0 1 ≠ 0 := (hpos_ent 0 1).ne'
  have hπ_ne : π 0 ≠ π 1 := by norm_num [π]
  have hasym_ne :
      asymMarkovKernel (fun x y ↦ P s x y) π 0 1 ≠
        asymMarkovKernel (fun x y ↦ P s x y) π 1 0 :=
    (asymMarkovKernel_ne_swap hπ (hrev s) hP01_ne hπ_ne).symm
  have hnot_mercer : ¬ IsMercerKernel (asymMarkovKernel (fun x y ↦ P s x y) π) :=
    fun hM ↦ hasym_ne (hM.symm 0 1)
  have hdiag_gt : 1 < asymMarkovKernel (fun x y ↦ P s x y) π 0 0 := by
    have hP00 : P s 0 0 = 1 / 3 + 2 / 3 * Real.exp (-s) := by simp [P]
    have hπ0 : π 0 = 1 / 3 := rfl
    rw [asymMarkovKernel_apply, hP00, hπ0]
    have hsqrt_eq : Real.sqrt ((1 / 3 : ℝ) * (1 / 3)) = 1 / 3 :=
      Real.sqrt_mul_self (by norm_num)
    rw [hsqrt_eq]
    linarith
  have hsq : P s = P (s / 2) * P (s / 2) := by
    rw [← hsemi_mat (s / 2) (s / 2), add_halves]
  have hsemi : ∀ x y : Fin 2,
      HasSum (fun z : Fin 2 ↦ P (s / 2) x z * P (s / 2) z y) (P s x y) := by
    intro x y
    have hsum : ∑ z : Fin 2, P (s / 2) x z * P (s / 2) z y = P s x y := by
      rw [hsq, Matrix.mul_apply]
    exact hsum ▸ hasSum_fintype _
  have hG_bdd : IsBoundedNonnegKernel (symmMarkovKernel (fun a b ↦ P s a b) π) 1 :=
    symmMarkovKernel_isBoundedNonnegKernel hπ hstoch.nonneg
      (fun x ↦ hstoch.row_sum x ▸ hasSum_fintype _) (hrev (s / 2)) (hrev s) hsemi
  have hsymm_mercer : IsMercerKernel (symmMarkovKernel (fun a b ↦ P s a b) π) :=
    symmMarkovKernel_isMercerKernel hπ hstoch.nonneg
      (fun x ↦ hstoch.row_sum x ▸ hasSum_fintype _) (hrev (s / 2)) (hrev s) hsemi
  have hsymm_pos : ∀ x y : Fin 2, 0 < symmMarkovKernel (fun a b ↦ P s a b) π x y := fun x y ↦ by
    rw [symmMarkovKernel_apply]
    exact mul_pos (Real.sqrt_pos.2 (div_pos (hπ x) (hπ y))) (hpos_ent x y)
  obtain ⟨sys, hsysG, _, _, hsysIC, _, _⟩ := exists_preGelationSystem_of_probProfile
    hG_bdd (isProbProfile_single (0 : Fin 2))
  exact ⟨hpos_ent, hstoch, hrev s, hasym_ne, hnot_mercer, hdiag_gt,
    symmMarkovKernel_symm hπ (hrev s), hsymm_mercer, ⟨sys, hsysG, hsysG ▸ hsymm_pos, hsysIC⟩⟩

end Discrepancy3

end Papers.arxiv_2606_22967
