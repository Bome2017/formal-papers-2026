module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kay Barshad, Yair Censor, "A new theorem of
   alternatives leading to sufficient conditions for the superiorization guarantee question of
   Dynamic String-Averaging in the inconsistent case", arXiv:2607.26489,
   https://arxiv.org/abs/2607.26489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26489.StringAveraging

/-!
# A New Theorem of Alternatives and Superiorization Guarantee Conditions

This module formalizes Section 3 of Barshad and Censor (*"A new theorem of alternatives leading to
sufficient conditions for the superiorization guarantee question of Dynamic String-Averaging in
the inconsistent case"*, `arXiv:2607.26489`), proved in Lean under standard Lean axioms over
`Mathlib`, `TauCeti`, `PaperLib`, and `Papers.«arxiv-2607.26489».StringAveraging`:

- **Subgradient descent separation lemma**: `aux_subdiff_descent`, establishing strict negative
  inner-product bounds on neighborhoods of points with strictly separated objective values
  $\phi(x) < \phi(y)$ together with the multi-step squared-distance decrease inequality along
  normalized subgradient perturbations.
- **New theorem of alternatives for GDSA superiorization**: `gdsa_alternatives`, proving that
  whenever the unperturbed GDSA sequence $\{x^k\}$ and the superiorized GDSA sequence $\{y^k\}$
  converge strongly to $x^*$ and $y^*$, exclusive disjunction holds between $\phi(y^*) \le
  \phi(x^*)$ and strict eventual contraction $\|y^{k+1} - x^{k+1}\| < \|y^k - x^k\|$ alongside
  $\phi(x^*) < \phi(y^*)$.
- **Subsequential norm and inner-product guarantee criteria**: `supGDSASeq_le_of_subseq_norm_ge`,
  the Hilbert-space identity `norm_sub_sq_eq_sum_inner` and inequality
  `norm_sub_le_of_inner_sub_le`, and `supGDSASeq_le_of_subseq_inner_le`, together with combined
  strong-convergence and objective-guarantee corollaries on complete and finite-dimensional real
  inner product spaces.
- **Practical step-size selection sets and strategies**: the compact truncated box-simplex
  `stepSizeSimplex`, its exact nonemptiness criterion $(p : \mathbb{R}) \tau \le \delta$,
  positivity and summability of step-size selections under $\sum_{k=1}^\infty \delta_k < \infty$,
  the distance objective `stepDistObj`, the parity-alternating extremal set `stepParitySet`, the
  inner-product objective `stepInnerObj`, conditional Weierstrass nonemptiness for general inner
  loop counts $p$, and unconditional nonemptiness at every step $k$ for single-step inner loops
  ($N_k = 1$).

## Main declarations

All declarations live in `Papers.«arxiv-2607.26489»`:

- Subgradient descent lemma: `aux_subdiff_descent`.
- Theorem of alternatives and subsequential sufficient conditions: `gdsa_alternatives`,
  `supGDSASeq_le_of_subseq_norm_ge`, `norm_sub_sq_eq_sum_inner`, `norm_sub_le_of_inner_sub_le`,
  `supGDSASeq_le_of_subseq_inner_le`.
- Combined strong-convergence and superiorization-guarantee corollaries:
  `exists_strong_limits_and_alternatives_of_sel`, `exists_strong_limits_and_alternatives`,
  `exists_strong_limits_and_le_of_subseq_norm_ge_of_sel`,
  `exists_strong_limits_and_le_of_subseq_norm_ge`,
  `exists_strong_limits_and_le_of_subseq_inner_le_of_sel`,
  `exists_strong_limits_and_le_of_subseq_inner_le`,
  `exists_strong_limits_and_le_of_subseq_norm_ge_finiteDimensional`,
  `exists_strong_limits_and_le_of_subseq_inner_le_finiteDimensional`.
- Practical step-size simplex & extremal selection sets: `stepSizeSimplex`,
  `isCompact_stepSizeSimplex`, `stepSizeSimplex_nonempty_iff`,
  `stepSizeSimplex_nonempty_iff_of_nonneg`, `stepSizeSimplex_one_nonempty`,
  `stepSizeSimplex_eq_empty_of_lt`, `pos_and_summable_of_mem_stepSizeSimplex`, `stepDistObj`,
  `stepParitySet`, `stepInnerObj`, `continuousOn_stepDistObj`, `continuousOn_stepInnerObj`,
  `argminOn_stepDistObj_nonempty`, `argmaxOn_stepDistObj_nonempty`, `stepParitySet_nonempty`,
  `argminOn_stepInnerObj_nonempty`, `supGDSAInner_one`, `continuous_supGDSAInner_one`,
  `argminOn_stepDistObj_one_nonempty`, `argmaxOn_stepDistObj_one_nonempty`,
  `stepParitySet_one_nonempty`, `argminOn_stepInnerObj_one_nonempty`,
  `gdsa_stepParitySet_one_nonempty`, `gdsa_argminOn_stepInnerObj_one_nonempty`,
  `supGDSASeq_tendsto_weak_of_mem_stepSizeSimplex`,
  `supGDSASeq_tendsto_strong_of_mem_stepSizeSimplex`.

## Source correspondence

Anchored to `thrm-alt-kb-yc-kb-yc-13072026.tex`, Section 3
(`\label{sec3}`, lines 746–1022 and 1176–1235):

- Lemma 3.1 (`\label{aux_lem}`, `\label{eq:-7-1}`, `\label{eq:-16}`, `\label{eq:-25}`):
  `aux_subdiff_descent`. Because `subdiff φ yBar` already encodes the global subgradient
  inequality, `aux_subdiff_descent` holds for any continuous $\phi : H \to \mathbb{R}$ without
  requiring an ambient subset $C \neq \emptyset$ or global convexity of $\phi$.
- Theorem 3.2 (`\label{alg_compar}`): `gdsa_alternatives` (for arbitrary starting points
  $x_0, y_0 \in H$, strong limits $x^*, y^* \in H$, and subgradient selections `sel`, without
  requiring $y_0 = x_0$, $x^*, y^* \in C$, or global convexity when `sel` is supplied), together
  with `exists_strong_limits_and_alternatives_of_sel` and `exists_strong_limits_and_alternatives`
  (deriving $x^*, y^* \in C$ and canonical subgradient existence from `ConvexOn ℝ Set.univ φ` on a
  complete space).
- Corollary 3.3 (`\label{subseq_suff_cond}`, `\label{eq:-3}`): `supGDSASeq_le_of_subseq_norm_ge`,
  `exists_strong_limits_and_le_of_subseq_norm_ge_of_sel`,
  `exists_strong_limits_and_le_of_subseq_norm_ge`, and
  `exists_strong_limits_and_le_of_subseq_norm_ge_finiteDimensional`.
- Corollary 3.4 (`\label{inner_prod}`, `\label{eq:}`): `norm_sub_sq_eq_sum_inner`,
  `norm_sub_le_of_inner_sub_le`, `supGDSASeq_le_of_subseq_inner_le`,
  `exists_strong_limits_and_le_of_subseq_inner_le_of_sel`,
  `exists_strong_limits_and_le_of_subseq_inner_le`, and
  `exists_strong_limits_and_le_of_subseq_inner_le_finiteDimensional`.
- Practical step-size selection strategies (lines 1202–1235): `stepSizeSimplex`,
  `isCompact_stepSizeSimplex`, `stepSizeSimplex_nonempty_iff`, `stepSizeSimplex_one_nonempty`,
  `stepSizeSimplex_eq_empty_of_lt`, `pos_and_summable_of_mem_stepSizeSimplex`, `stepDistObj`,
  `stepParitySet`, `stepInnerObj`, `argminOn_stepDistObj_nonempty`,
  `argmaxOn_stepDistObj_nonempty`, `stepParitySet_nonempty`, `argminOn_stepInnerObj_nonempty`,
  `stepParitySet_one_nonempty`, `argminOn_stepInnerObj_one_nonempty`,
  `gdsa_stepParitySet_one_nonempty`, `gdsa_argminOn_stepInnerObj_one_nonempty`,
  `supGDSASeq_tendsto_weak_of_mem_stepSizeSimplex`, and
  `supGDSASeq_tendsto_strong_of_mem_stepSizeSimplex` (making explicit the simplex nonemptiness
  condition $N_k \tau_k \le \delta_k$ and inner-map continuity for $N_k \ge 2$, both automatic
  when $N_k = 1$ and $\tau_k < \delta_k$).
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2607_26489

/-! ### Auxiliary Subgradient Descent Lemma -/

section SubdiffDescent

private lemma sum_Iio_castSucc {M : Type*} [AddCommMonoid M] {d : ℕ}
    (f : Fin (d + 1) → M) (n : Fin d) :
    ∑ i ∈ Finset.Iio (Fin.castSucc n), f i = ∑ i ∈ Finset.Iio n, f (Fin.castSucc i) := by
  refine Finset.sum_bij (fun (j : Fin (d + 1)) hj ↦
      ⟨j.val, ((Fin.lt_def.mp (Finset.mem_Iio.mp hj)).trans_eq (Fin.val_castSucc n)).trans n.isLt⟩)
    (fun j hj ↦ Finset.mem_Iio.mpr (Fin.lt_def.mpr
      ((Fin.lt_def.mp (Finset.mem_Iio.mp hj)).trans_eq (Fin.val_castSucc n))))
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi ↦ ⟨Fin.castSucc i,
      Finset.mem_Iio.mpr (Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_Iio.mp hi)),
      Fin.ext (Fin.val_castSucc i)⟩)
    fun _ _ ↦ rfl

private lemma sum_Iio_last {M : Type*} [AddCommMonoid M] {d : ℕ} (f : Fin (d + 1) → M) :
    ∑ i ∈ Finset.Iio (Fin.last d), f i = ∑ i : Fin d, f (Fin.castSucc i) := by
  refine Finset.sum_bij (fun (j : Fin (d + 1)) hj ↦ ⟨j.val, Fin.lt_def.mp (Finset.mem_Iio.mp hj)⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨Fin.castSucc i, Finset.mem_Iio.mpr (Fin.castSucc_lt_last i),
      Fin.ext (Fin.val_castSucc i)⟩)
    fun _ _ ↦ rfl

/-- Given a continuous function $\phi : H \to \mathbb{R}$ on a real inner product space and points
$x, y \in H$ with $\phi(x) < \phi(y)$, there exist radii $r_1 > 0$, $r_2 > 0$ and a neighborhood
$V \in \mathcal{N}(x)$ such that:
1. For every $\overline{y} \in B(y, r_1)$, $0 \notin \partial\phi(\overline{y})$, and every
   $v \in \partial\phi(\overline{y})$ satisfies
   $\langle \|v\|^{-1} v, \overline{z} - \overline{y} \rangle < 0$ on $B(x, r_2)$ and
   $\langle \|v\|^{-1} v, z - \overline{y} \rangle < -2^{-1} r_2$ on $V$.
2. For every $\overline{y} \in B(y, 2^{-1} r_1)$, every finite positive step-size tuple
   $\{\alpha_n\}_{n=0}^{p-1}$ with $\sum_n \alpha_n < 2^{-1} r_1$, and every nonzero sequence
   $v_n \in \partial\phi(\overline{y} - \sum_{i < n} \alpha_i \|v_i\|^{-1} v_i)$, every $z \in V$
   satisfies
   $\|\overline{y} - \sum_n \alpha_n \|v_n\|^{-1} v_n - z\|^2 \le
   \|\overline{y} - z\|^2 - \sum_n (r_2 - \alpha_n) \alpha_n$. -/
theorem aux_subdiff_descent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → ℝ} (hcont : Continuous φ) {x y : H} (hxy : φ x < φ y) :
    ∃ r₁ > 0, ∃ r₂ > 0, ∃ V ∈ 𝓝 x,
      (∀ yBar ∈ Metric.ball y r₁,
        (0 : H) ∉ subdiff φ yBar ∧
        ∀ v ∈ subdiff φ yBar,
          (∀ zBar ∈ Metric.ball x r₂, ⟪‖v‖⁻¹ • v, zBar - yBar⟫_ℝ < 0) ∧
          (∀ z ∈ V, ⟪‖v‖⁻¹ • v, z - yBar⟫_ℝ < -(2⁻¹ * r₂))) ∧
      (∀ yBar ∈ Metric.ball y (2⁻¹ * r₁),
        ∀ (p : ℕ) (α : Fin p → ℝ) (vSeq : Fin p → H),
          (∀ n : Fin p, 0 < α n) →
          ∑ n : Fin p, α n < 2⁻¹ * r₁ →
          (∀ n : Fin p, vSeq n ≠ 0) →
          (∀ n : Fin p,
            vSeq n ∈ subdiff φ (yBar - ∑ i ∈ Finset.Iio n, α i • (‖vSeq i‖⁻¹ • vSeq i))) →
          ∀ z ∈ V,
            ‖yBar - ∑ n : Fin p, α n • (‖vSeq n‖⁻¹ • vSeq n) - z‖ ^ 2 ≤
              ‖yBar - z‖ ^ 2 - ∑ n : Fin p, (r₂ - α n) * α n) := by
  let gap : ℝ := (φ y - φ x) / 2
  have hgap : 0 < gap := half_pos (sub_pos.mpr hxy)
  obtain ⟨r₁, hr₁, hy_cont⟩ := Metric.continuousAt_iff.mp hcont.continuousAt gap hgap
  obtain ⟨r₂, hr₂, hx_cont⟩ := Metric.continuousAt_iff.mp hcont.continuousAt gap hgap
  have hsep : ∀ yBar ∈ Metric.ball y r₁, ∀ zBar ∈ Metric.ball x r₂, φ zBar < φ yBar := by
    intro yBar hyBar zBar hzBar
    have hy_lt := abs_lt.mp (Real.dist_eq (φ yBar) (φ y) ▸ hy_cont (Metric.mem_ball.mp hyBar))
    have hx_lt := abs_lt.mp (Real.dist_eq (φ zBar) (φ x) ▸ hx_cont (Metric.mem_ball.mp hzBar))
    dsimp only [gap] at hy_lt hx_lt
    linarith
  let V : Set H := Metric.ball x (2⁻¹ * r₂)
  have hV_nhds : V ∈ 𝓝 x := Metric.ball_mem_nhds x (by positivity)
  have hpart1 : ∀ yBar ∈ Metric.ball y r₁,
      (0 : H) ∉ subdiff φ yBar ∧
      ∀ v ∈ subdiff φ yBar,
        (∀ zBar ∈ Metric.ball x r₂, ⟪‖v‖⁻¹ • v, zBar - yBar⟫_ℝ < 0) ∧
        (∀ z ∈ V, ⟪‖v‖⁻¹ • v, z - yBar⟫_ℝ < -(2⁻¹ * r₂)) := by
    intro yBar hyBar
    have h0_notMem : (0 : H) ∉ subdiff φ yBar := by
      intro h0
      have hle := mem_subdiff_iff.mp h0 x
      rw [inner_zero_left] at hle
      have hlt := hsep yBar hyBar x (Metric.mem_ball_self hr₂)
      linarith
    refine ⟨h0_notMem, fun v hv ↦ ?_⟩
    have hv_ne : v ≠ 0 := fun h ↦ h0_notMem (h ▸ hv)
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hball_neg : ∀ zBar ∈ Metric.ball x r₂, ⟪‖v‖⁻¹ • v, zBar - yBar⟫_ℝ < 0 := by
      intro zBar hzBar
      rw [real_inner_smul_left]
      have hsub : ⟪v, zBar - yBar⟫_ℝ < 0 :=
        (mem_subdiff_iff.mp hv zBar).trans_lt (sub_neg.mpr (hsep yBar hyBar zBar hzBar))
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hv_norm_pos) hsub
    refine ⟨hball_neg, fun z hz ↦ ?_⟩
    let u : H := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm_pos.le)]
      exact inv_mul_cancel₀ hv_norm_pos.ne'
    have hu_inner : ⟪u, u⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    let zBar : H := z + (2⁻¹ * r₂) • u
    have hzBar : zBar ∈ Metric.ball x r₂ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hzx : ‖z - x‖ < 2⁻¹ * r₂ := by simpa [V, Metric.mem_ball, dist_eq_norm] using hz
      have hsplit : zBar - x = (z - x) + (2⁻¹ * r₂) • u := by dsimp only [zBar]; abel
      rw [hsplit]
      calc ‖(z - x) + (2⁻¹ * r₂) • u‖
          ≤ ‖z - x‖ + ‖(2⁻¹ * r₂) • u‖ := norm_add_le _ _
        _ = ‖z - x‖ + 2⁻¹ * r₂ * ‖u‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ = ‖z - x‖ + 2⁻¹ * r₂ := by rw [hu_norm, mul_one]
        _ < 2⁻¹ * r₂ + 2⁻¹ * r₂ := by linarith
        _ = r₂ := by ring
    have hneg := hball_neg zBar hzBar
    change ⟪u, z + (2⁻¹ * r₂) • u - yBar⟫_ℝ < 0 at hneg
    have hrew : z + (2⁻¹ * r₂) • u - yBar = (z - yBar) + (2⁻¹ * r₂) • u := by abel
    rw [hrew, inner_add_right, real_inner_smul_right, hu_inner, mul_one] at hneg
    linarith
  refine ⟨r₁, hr₁, r₂, hr₂, V, hV_nhds, hpart1, ?_⟩
  intro yBar hyBar p
  induction p with
  | zero =>
    intro _ _ _ _ _ _ z _
    simp
  | succ d ih =>
    intro α vSeq hα_pos hα_sum hv_ne hv_sub z hz
    let α' : Fin d → ℝ := α ∘ Fin.castSucc
    let vSeq' : Fin d → H := vSeq ∘ Fin.castSucc
    have hα'_pos : ∀ i : Fin d, 0 < α' i := fun i ↦ hα_pos (Fin.castSucc i)
    have hlast_pos : 0 < α (Fin.last d) := hα_pos (Fin.last d)
    have hα'_sum_lt_full : ∑ i : Fin d, α' i < ∑ n : Fin (d + 1), α n := by
      rw [Fin.sum_univ_castSucc]
      dsimp only [α', Function.comp_apply]
      linarith
    have hα'_sum : ∑ i : Fin d, α' i < 2⁻¹ * r₁ := hα'_sum_lt_full.trans hα_sum
    have hv'_ne : ∀ i : Fin d, vSeq' i ≠ 0 := fun i ↦ hv_ne (Fin.castSucc i)
    have hv'_sub : ∀ i : Fin d,
        vSeq' i ∈ subdiff φ (yBar - ∑ j ∈ Finset.Iio i, α' j • (‖vSeq' j‖⁻¹ • vSeq' j)) := by
      intro i
      have hsum_eq : ∑ j ∈ Finset.Iio i, α' j • (‖vSeq' j‖⁻¹ • vSeq' j) =
          ∑ j ∈ Finset.Iio (Fin.castSucc i), α j • (‖vSeq j‖⁻¹ • vSeq j) :=
        (sum_Iio_castSucc (fun j ↦ α j • (‖vSeq j‖⁻¹ • vSeq j)) i).symm
      change vSeq (Fin.castSucc i) ∈
        subdiff φ (yBar - ∑ j ∈ Finset.Iio i, α' j • (‖vSeq' j‖⁻¹ • vSeq' j))
      rw [hsum_eq]
      exact hv_sub (Fin.castSucc i)
    let s : H := ∑ i : Fin d, α' i • (‖vSeq' i‖⁻¹ • vSeq' i)
    let w : H := yBar - s
    have hw_ih : ‖w - z‖ ^ 2 ≤ ‖yBar - z‖ ^ 2 - ∑ i : Fin d, (r₂ - α' i) * α' i :=
      ih α' vSeq' hα'_pos hα'_sum hv'_ne hv'_sub z hz
    have hs_norm : ‖s‖ ≤ ∑ i : Fin d, α' i := by
      calc ‖s‖ ≤ ∑ i : Fin d, ‖α' i • (‖vSeq' i‖⁻¹ • vSeq' i)‖ := norm_sum_le _ _
        _ = ∑ i : Fin d, α' i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hvi_pos : 0 < ‖vSeq' i‖ := norm_pos_iff.mpr (hv'_ne i)
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (hα'_pos i).le,
            Real.norm_of_nonneg (inv_nonneg.mpr hvi_pos.le),
            inv_mul_cancel₀ hvi_pos.ne', mul_one]
    have hw_ball : w ∈ Metric.ball y r₁ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hyBar_lt : ‖yBar - y‖ < 2⁻¹ * r₁ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hyBar
      have hsplit : w - y = (yBar - y) - s := by dsimp only [w]; abel
      rw [hsplit]
      calc ‖(yBar - y) - s‖ ≤ ‖yBar - y‖ + ‖s‖ := norm_sub_le _ _
        _ < 2⁻¹ * r₁ + 2⁻¹ * r₁ := add_lt_add_of_lt_of_le hyBar_lt (hs_norm.trans hα'_sum.le)
        _ = r₁ := by ring
    have hw_eq_last : w =
        yBar - ∑ j ∈ Finset.Iio (Fin.last d), α j • (‖vSeq j‖⁻¹ • vSeq j) := by
      dsimp only [w, s, α', vSeq', Function.comp_apply]
      rw [sum_Iio_last (fun j ↦ α j • (‖vSeq j‖⁻¹ • vSeq j))]
    have hv_last_sub : vSeq (Fin.last d) ∈ subdiff φ w := by
      rw [hw_eq_last]
      exact hv_sub (Fin.last d)
    let vLast : H := vSeq (Fin.last d)
    let uLast : H := ‖vLast‖⁻¹ • vLast
    have h_inner_lt : ⟪uLast, z - w⟫_ℝ < -(2⁻¹ * r₂) :=
      ((hpart1 w hw_ball).2 vLast hv_last_sub).2 z hz
    have huLast_norm : ‖uLast‖ = 1 := by
      have hv_pos : 0 < ‖vLast‖ := norm_pos_iff.mpr (hv_ne (Fin.last d))
      dsimp only [uLast]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
      exact inv_mul_cancel₀ hv_pos.ne'
    have hvec_eq : yBar - ∑ n : Fin (d + 1), α n • (‖vSeq n‖⁻¹ • vSeq n) - z =
        (w - z) - α (Fin.last d) • uLast := by
      rw [Fin.sum_univ_castSucc]
      dsimp only [w, s, α', vSeq', uLast, vLast, Function.comp_apply]
      abel
    have hnorm_step :
        ‖(w - z) - α (Fin.last d) • uLast‖ ^ 2 =
          ‖w - z‖ ^ 2 + 2 * α (Fin.last d) * ⟪uLast, z - w⟫_ℝ + α (Fin.last d) ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg hlast_pos.le, huLast_norm, mul_one]
      have hcomm : ⟪w - z, uLast⟫_ℝ = -⟪uLast, z - w⟫_ℝ := by
        rw [real_inner_comm, ← inner_neg_right, neg_sub]
      rw [hcomm]
      ring
    have hmul_lt : 2 * α (Fin.last d) * ⟪uLast, z - w⟫_ℝ < -(r₂ * α (Fin.last d)) := by
      have h1 := mul_lt_mul_of_pos_left h_inner_lt (mul_pos two_pos hlast_pos)
      linarith
    have hring : (r₂ - α (Fin.last d)) * α (Fin.last d) =
        r₂ * α (Fin.last d) - α (Fin.last d) ^ 2 := by ring
    have hsum_cast : ∑ n : Fin (d + 1), (r₂ - α n) * α n =
        (∑ i : Fin d, (r₂ - α' i) * α' i) + (r₂ - α (Fin.last d)) * α (Fin.last d) :=
      Fin.sum_univ_castSucc fun n ↦ (r₂ - α n) * α n
    rw [hvec_eq, hnorm_step, hsum_cast, hring]
    linarith

end SubdiffDescent

/-! ### Theorem of Alternatives and Subsequential Guarantee Conditions -/

section TheoremOfAlternatives

/-- New theorem of alternatives for Dynamic String-Averaging superiorization: when the unperturbed
GDSA sequence `gdsaSeq U q Ω ω lam x₀` converges strongly to $x^*$ and the superiorized GDSA
sequence `supGDSASeq U q Ω ω lam φ N β sel y₀` converges strongly to $y^*$, exclusive disjunction
holds between $\phi(y^*) \le \phi(x^*)$ and strict eventual distance contraction
$\|y^{k+1} - x^{k+1}\| < \|y^k - x^k\|$ paired with $\phi(x^*) < \phi(y^*)$. -/
theorem gdsa_alternatives {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    {φ : H → ℝ} (hcont : Continuous φ)
    {N : ℕ → ℕ} {β : ∀ k, Fin (N k) → ℝ} {sel : ∀ k, Fin (N k) → H → H}
    (hN : ∀ k, 0 < N k) (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n))
    (hsel : IsSubgradSelection φ sel)
    {x₀ y₀ xStar yStar : H}
    (hx : Tendsto (gdsaSeq U q Ω ω lam x₀) atTop (𝓝 xStar))
    (hy : Tendsto (supGDSASeq U q Ω ω lam φ N β sel y₀) atTop (𝓝 yStar)) :
    Xor (φ yStar ≤ φ xStar)
      (φ xStar < φ yStar ∧
        ∃ k₀ : ℕ, ∀ k ≥ k₀,
          ‖supGDSASeq U q Ω ω lam φ N β sel y₀ (k + 1) - gdsaSeq U q Ω ω lam x₀ (k + 1)‖ <
            ‖supGDSASeq U q Ω ω lam φ N β sel y₀ k - gdsaSeq U q Ω ω lam x₀ k‖) := by
  by_cases hle : φ yStar ≤ φ xStar
  · exact Or.inl ⟨hle, fun h2 ↦ not_lt_of_ge hle h2.1⟩
  · refine Or.inr ⟨⟨lt_of_not_ge hle, ?_⟩, hle⟩
    have hlt : φ xStar < φ yStar := lt_of_not_ge hle
    obtain ⟨r₁, hr₁, r₂, hr₂, V, hV_nhds, hball, hstep⟩ := aux_subdiff_descent hcont hlt
    have hr_min : 0 < min (2⁻¹ * r₁) r₂ := lt_min (by positivity) hr₂
    have hy_ev : ∀ᶠ k in atTop,
        supGDSASeq U q Ω ω lam φ N β sel y₀ k ∈ Metric.ball yStar (2⁻¹ * r₁) :=
      hy.eventually (Metric.ball_mem_nhds yStar (by positivity))
    have hx_ev : ∀ᶠ k in atTop, gdsaSeq U q Ω ω lam x₀ k ∈ V := hx.eventually hV_nhds
    have hβ_ev : ∀ᶠ k in atTop, ∑ n : Fin (N k), β k n < min (2⁻¹ * r₁) r₂ :=
      hβ_sum.tendsto_atTop_zero.eventually (Iio_mem_nhds hr_min)
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hy_ev.and (hx_ev.and hβ_ev))
    refine ⟨k₀, fun k hk ↦ ?_⟩
    obtain ⟨hyk_ball, hxk_V, hβk_lt⟩ := hk₀ k hk
    have hβk_r₁ : ∑ n : Fin (N k), β k n < 2⁻¹ * r₁ := lt_of_lt_of_le hβk_lt (min_le_left _ _)
    have hβk_r₂ : ∑ n : Fin (N k), β k n < r₂ := lt_of_lt_of_le hβk_lt (min_le_right _ _)
    let yk : H := supGDSASeq U q Ω ω lam φ N β sel y₀ k
    let xk : H := gdsaSeq U q Ω ω lam x₀ k
    let vk : Fin (N k) → H := supGDSAVec φ (β k) (sel k) yk
    let zn : Fin (N k) → H := fun n ↦ yk + ∑ i ∈ Finset.Iio n, β k i • vk i
    let sn : Fin (N k) → H := fun n ↦ sel k n (zn n)
    have hvk_eq_dir : ∀ n : Fin (N k), vk n = supGDSADir φ (zn n) (sn n) :=
      fun n ↦ supGDSAVec_eq_supGDSADir φ (β k) (sel k) yk n
    have hsn_sub : ∀ n : Fin (N k), sn n ∈ subdiff φ (zn n) :=
      fun n ↦ isSubgradSelection_iff.mp hsel k n (zn n)
    have hvk_norm_le : ∀ n : Fin (N k), ‖vk n‖ ≤ 1 := fun n ↦ by
      rw [hvk_eq_dir n]
      exact norm_supGDSADir_le_one (hsn_sub n)
    have hzn_ball : ∀ n : Fin (N k), zn n ∈ Metric.ball yStar r₁ := fun n ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      have hyk_lt : ‖yk - yStar‖ < 2⁻¹ * r₁ := by
        simpa [yk, Metric.mem_ball, dist_eq_norm] using hyk_ball
      have hsum_le : ‖∑ i ∈ Finset.Iio n, β k i • vk i‖ ≤ ∑ i : Fin (N k), β k i := by
        calc ‖∑ i ∈ Finset.Iio n, β k i • vk i‖
            ≤ ∑ i ∈ Finset.Iio n, ‖β k i • vk i‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.Iio n, β k i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hβ_pos k i).le]
            exact mul_le_of_le_one_right (hβ_pos k i).le (hvk_norm_le i)
          _ ≤ ∑ i : Fin (N k), β k i :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hβ_pos k i).le
      have hsplit : zn n - yStar = (yk - yStar) + ∑ i ∈ Finset.Iio n, β k i • vk i := by
        dsimp only [zn]; abel
      rw [hsplit]
      calc ‖(yk - yStar) + ∑ i ∈ Finset.Iio n, β k i • vk i‖
          ≤ ‖yk - yStar‖ + ‖∑ i ∈ Finset.Iio n, β k i • vk i‖ := norm_add_le _ _
        _ < 2⁻¹ * r₁ + 2⁻¹ * r₁ :=
          add_lt_add_of_lt_of_le hyk_lt (hsum_le.trans hβk_r₁.le)
        _ = r₁ := by ring
    have h0_notMem : ∀ n : Fin (N k), (0 : H) ∉ subdiff φ (zn n) :=
      fun n ↦ (hball (zn n) (hzn_ball n)).1
    have hsn_ne : ∀ n : Fin (N k), sn n ≠ 0 :=
      fun n h0 ↦ h0_notMem n (h0 ▸ hsn_sub n)
    have hvk_neg : ∀ n : Fin (N k), vk n = -(‖sn n‖⁻¹ • sn n) := fun n ↦ by
      rw [hvk_eq_dir n, supGDSADir_of_zero_notMem (h0_notMem n), neg_smul]
    have hzn_sub_eq : ∀ n : Fin (N k),
        zn n = yk - ∑ i ∈ Finset.Iio n, β k i • (‖sn i‖⁻¹ • sn i) := fun n ↦ by
      dsimp only [zn]
      have hneg_sum : ∑ i ∈ Finset.Iio n, β k i • vk i =
          -(∑ i ∈ Finset.Iio n, β k i • (‖sn i‖⁻¹ • sn i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hvk_neg i, smul_neg]
      rw [hneg_sum, sub_eq_add_neg]
    have hsn_sub_yBar : ∀ n : Fin (N k),
        sn n ∈ subdiff φ (yk - ∑ i ∈ Finset.Iio n, β k i • (‖sn i‖⁻¹ • sn i)) := fun n ↦ by
      rw [← hzn_sub_eq n]
      exact hsn_sub n
    have hfull_eq : yk + ∑ n : Fin (N k), β k n • vk n =
        yk - ∑ n : Fin (N k), β k n • (‖sn n‖⁻¹ • sn n) := by
      have hneg_sum : ∑ n : Fin (N k), β k n • vk n =
          -(∑ n : Fin (N k), β k n • (‖sn n‖⁻¹ • sn n)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [hvk_neg n, smul_neg]
      rw [hneg_sum, sub_eq_add_neg]
    have hstep_sq := hstep yk hyk_ball (N k) (β k) sn (hβ_pos k) hβk_r₁ hsn_ne hsn_sub_yBar xk hxk_V
    have hnonexp := isNonexpansive_iff.mp
      (isNonexpansive_gdsaStepOp hm hα hU hq_pos hq_bdd hω_pos hω_sum hε hlam k)
      (yk + ∑ n : Fin (N k), β k n • vk n) xk
    have hy_succ : supGDSASeq U q Ω ω lam φ N β sel y₀ (k + 1) =
        gdsaStepOp U q Ω ω lam k (yk + ∑ n : Fin (N k), β k n • vk n) := by
      rw [supGDSASeq_succ_krasnoselskiiAvg, gdsaStepOp_apply]
    have hx_succ : gdsaSeq U q Ω ω lam x₀ (k + 1) = gdsaStepOp U q Ω ω lam k xk := by
      rw [gdsaSeq_succ_krasnoselskiiAvg, gdsaStepOp_apply]
    have hsq_le :
        ‖supGDSASeq U q Ω ω lam φ N β sel y₀ (k + 1) - gdsaSeq U q Ω ω lam x₀ (k + 1)‖ ^ 2 ≤
          ‖yk - xk‖ ^ 2 - ∑ n : Fin (N k), (r₂ - β k n) * β k n := by
      rw [hy_succ, hx_succ]
      calc ‖gdsaStepOp U q Ω ω lam k (yk + ∑ n : Fin (N k), β k n • vk n) -
              gdsaStepOp U q Ω ω lam k xk‖ ^ 2
          ≤ ‖yk + ∑ n : Fin (N k), β k n • vk n - xk‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnonexp 2
        _ = ‖yk - ∑ n : Fin (N k), β k n • (‖sn n‖⁻¹ • sn n) - xk‖ ^ 2 := by rw [hfull_eq]
        _ ≤ ‖yk - xk‖ ^ 2 - ∑ n : Fin (N k), (r₂ - β k n) * β k n := hstep_sq
    have hsum_pos : 0 < ∑ n : Fin (N k), (r₂ - β k n) * β k n := by
      refine Finset.sum_pos (fun n _ ↦ ?_)
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hN k)))
      have hn_le : β k n ≤ ∑ i : Fin (N k), β k i :=
        Finset.single_le_sum (fun i _ ↦ (hβ_pos k i).le) (Finset.mem_univ n)
      exact mul_pos (sub_pos.mpr (lt_of_le_of_lt hn_le hβk_r₂)) (hβ_pos k n)
    have hsq_lt :
        ‖supGDSASeq U q Ω ω lam φ N β sel y₀ (k + 1) - gdsaSeq U q Ω ω lam x₀ (k + 1)‖ ^ 2 <
          ‖yk - xk‖ ^ 2 := by linarith
    by_contra hge
    exact not_le_of_gt hsq_lt (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt hge) 2)

/-- Subsequential norm-nondecrease sufficient condition for the superiorization guarantee: if
along a strictly increasing index sequence $\{\gamma_k\}_{k=0}^\infty$ the relaxed string-averaging
step does not strictly decrease $\|y^{\gamma_k} - x^{\gamma_k}\|$, then the strong limits satisfy
$\phi(y^*) \le \phi(x^*)$. -/
theorem supGDSASeq_le_of_subseq_norm_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    {φ : H → ℝ} (hcont : Continuous φ)
    {N : ℕ → ℕ} {β : ∀ k, Fin (N k) → ℝ} {sel : ∀ k, Fin (N k) → H → H}
    (hN : ∀ k, 0 < N k) (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n))
    (hsel : IsSubgradSelection φ sel)
    {x₀ y₀ xStar yStar : H}
    (hx : Tendsto (gdsaSeq U q Ω ω lam x₀) atTop (𝓝 xStar))
    (hy : Tendsto (supGDSASeq U q Ω ω lam φ N β sel y₀) atTop (𝓝 yStar))
    {γ : ℕ → ℕ} (hγ : StrictMono γ)
    (h_norm : ∀ k : ℕ,
      let yk := supGDSASeq U q Ω ω lam φ N β sel y₀ (γ k)
      let xk := gdsaSeq U q Ω ω lam x₀ (γ k)
      let vk := supGDSAVec φ (β (γ k)) (sel (γ k)) yk
      ‖yk - xk‖ ≤
        ‖krasnoselskiiAvg (lam (γ k)) (stringAvgOp U (Ω (γ k)) (ω (γ k)))
            (yk + ∑ n : Fin (N (γ k)), β (γ k) n • vk n) -
          krasnoselskiiAvg (lam (γ k)) (stringAvgOp U (Ω (γ k)) (ω (γ k))) xk‖) :
    φ yStar ≤ φ xStar := by
  rcases gdsa_alternatives hm hα hU hq_pos hq_bdd hω_pos hω_sum hε hlam hcont
      hN hβ_pos hβ_sum hsel hx hy with ⟨hle, _⟩ | ⟨⟨_, k₀, hk₀⟩, _⟩
  · exact hle
  · have hlt := hk₀ (γ k₀) (hγ.id_le k₀)
    rw [supGDSASeq_succ_krasnoselskiiAvg, gdsaSeq_succ_krasnoselskiiAvg] at hlt
    exact False.elim (not_lt_of_ge (h_norm k₀) hlt)

/-- Three-segment squared-norm identity in a real inner product space:
$\|y_1 - x_1\|^2 = \|y_1 - y\|^2 + \|y - x\|^2 + \|x - x_1\|^2
+ 2\langle y - x, x - x_1\rangle - 2\langle y - x_1, y - y_1\rangle$. -/
theorem norm_sub_sq_eq_sum_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y x₁ y₁ : H) :
    ‖y₁ - x₁‖ ^ 2 =
      ‖y₁ - y‖ ^ 2 + ‖y - x‖ ^ 2 + ‖x - x₁‖ ^ 2 +
        2 * ⟪y - x, x - x₁⟫_ℝ - 2 * ⟪y - x₁, y - y₁⟫_ℝ := by
  have hsplit : y₁ - x₁ = (y₁ - y) + ((y - x) + (x - x₁)) := by abel
  have hsum : (y - x) + (x - x₁) = y - x₁ := by abel
  have hinner : ⟪y₁ - y, y - x₁⟫_ℝ = -⟪y - x₁, y - y₁⟫_ℝ := by
    rw [real_inner_comm, ← inner_neg_right, neg_sub]
  rw [hsplit, norm_add_sq_real (y₁ - y) ((y - x) + (x - x₁)), norm_add_sq_real (y - x) (x - x₁),
    hsum, hinner]
  ring

/-- In any real inner product space, $\langle y - x_1, y - y_1\rangle \le
\langle y - x, x - x_1\rangle$ implies $\|y - x\| \le \|y_1 - x_1\|$. -/
theorem norm_sub_le_of_inner_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y x₁ y₁ : H} (h : ⟪y - x₁, y - y₁⟫_ℝ ≤ ⟪y - x, x - x₁⟫_ℝ) :
    ‖y - x‖ ≤ ‖y₁ - x₁‖ := by
  have hid := norm_sub_sq_eq_sum_inner x y x₁ y₁
  have h1 : 0 ≤ ‖y₁ - y‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖x - x₁‖ ^ 2 := sq_nonneg _
  have hsq : ‖y - x‖ ^ 2 ≤ ‖y₁ - x₁‖ ^ 2 := by linarith
  have hx_nn : 0 ≤ ‖y - x‖ := norm_nonneg _
  have hy_nn : 0 ≤ ‖y₁ - x₁‖ := norm_nonneg _
  nlinarith

/-- Subsequential inner-product sufficient condition for the superiorization guarantee: if along a
strictly increasing index sequence $\{\gamma_k\}_{k=0}^\infty$ the inner-product inequality
$\langle y^{\gamma_k} - S_{\gamma_k}(x^{\gamma_k}),\,
y^{\gamma_k} - S_{\gamma_k}(y^{\gamma_k} + \sum_n \beta_{\gamma_k, n} v^{\gamma_k, n})\rangle \le
\langle y^{\gamma_k} - x^{\gamma_k},\, x^{\gamma_k} - S_{\gamma_k}(x^{\gamma_k})\rangle$ holds,
then the strong limits satisfy $\phi(y^*) \le \phi(x^*)$. -/
theorem supGDSASeq_le_of_subseq_inner_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    {φ : H → ℝ} (hcont : Continuous φ)
    {N : ℕ → ℕ} {β : ∀ k, Fin (N k) → ℝ} {sel : ∀ k, Fin (N k) → H → H}
    (hN : ∀ k, 0 < N k) (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n))
    (hsel : IsSubgradSelection φ sel)
    {x₀ y₀ xStar yStar : H}
    (hx : Tendsto (gdsaSeq U q Ω ω lam x₀) atTop (𝓝 xStar))
    (hy : Tendsto (supGDSASeq U q Ω ω lam φ N β sel y₀) atTop (𝓝 yStar))
    {γ : ℕ → ℕ} (hγ : StrictMono γ)
    (h_inner : ∀ k : ℕ,
      let yk := supGDSASeq U q Ω ω lam φ N β sel y₀ (γ k)
      let xk := gdsaSeq U q Ω ω lam x₀ (γ k)
      let vk := supGDSAVec φ (β (γ k)) (sel (γ k)) yk
      let Sk := krasnoselskiiAvg (lam (γ k)) (stringAvgOp U (Ω (γ k)) (ω (γ k)))
      ⟪yk - Sk xk, yk - Sk (yk + ∑ n : Fin (N (γ k)), β (γ k) n • vk n)⟫_ℝ ≤
        ⟪yk - xk, xk - Sk xk⟫_ℝ) :
    φ yStar ≤ φ xStar :=
  supGDSASeq_le_of_subseq_norm_ge hm hα hU hq_pos hq_bdd hω_pos hω_sum hε hlam hcont
    hN hβ_pos hβ_sum hsel hx hy hγ fun k ↦ norm_sub_le_of_inner_sub_le (h_inner k)

end TheoremOfAlternatives

/-! ### Combined Strong-Convergence and Guarantee Corollaries -/

section CombinedGuarantees

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On a real Hilbert space, under $\limsup$-admissibility, approximate shrinking, and bounded
regularity, both `gdsaSeq` and `supGDSASeq` (for any subgradient selection `sel`) converge strongly
to fixed points $x^*, y^* \in \bigcap_{S \in I} \mathrm{Fix}(S)$ satisfying the exclusive
alternatives of `gdsa_alternatives`. -/
theorem exists_strong_limits_and_alternatives_of_sel [CompleteSpace H]
    {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    (h_shr : ∀ T ∈ opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)), IsApproxShrinking T)
    (h_reg : IsBoundedlyRegular (opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)))
      Function.fixedPoints)
    {φ : H → ℝ} (hcont : Continuous φ)
    {N : ℕ → ℕ} {β : ∀ k, Fin (N k) → ℝ} {sel : ∀ k, Fin (N k) → H → H}
    (hN : ∀ k, 0 < N k) (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n))
    (hsel : IsSubgradSelection φ sel) (x₀ y₀ : H) :
    ∃ xStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
      ∃ yStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
        Tendsto (gdsaSeq U q Ω ω lam x₀) atTop (𝓝 xStar) ∧
        Tendsto (supGDSASeq U q Ω ω lam φ N β sel y₀) atTop (𝓝 yStar) ∧
        Xor (φ yStar ≤ φ xStar)
          (φ xStar < φ yStar ∧
            ∃ k₀ : ℕ, ∀ k ≥ k₀,
              ‖supGDSASeq U q Ω ω lam φ N β sel y₀ (k + 1) - gdsaSeq U q Ω ω lam x₀ (k + 1)‖ <
                ‖supGDSASeq U q Ω ω lam φ N β sel y₀ k - gdsaSeq U q Ω ω lam x₀ k‖) := by
  obtain ⟨xStar, hxC, hx⟩ :=
    gdsaSeq_tendsto_strong hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm hε hlam h_shr h_reg x₀
  obtain ⟨yStar, hyC, hy⟩ :=
    supGDSASeq_tendsto_strong hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm hε hlam h_shr h_reg
      hN hβ_pos hβ_sum hsel y₀
  exact ⟨xStar, hxC, yStar, hyC, hx, hy,
    gdsa_alternatives hm hα hU hq_pos hq_bdd hω_pos hω_sum hε hlam hcont
      hN hβ_pos hβ_sum hsel hx hy⟩

/-- On a real Hilbert space, for any globally convex continuous function $\phi : H \to \mathbb{R}$
equipped with `canonicalSubgradSelection φ N`, both `gdsaSeq` and `supGDSASeq` converge strongly to
points in $\bigcap_{S \in I} \mathrm{Fix}(S)$ satisfying the exclusive alternatives of
`gdsa_alternatives`. -/
theorem exists_strong_limits_and_alternatives [CompleteSpace H]
    {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    (h_shr : ∀ T ∈ opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)), IsApproxShrinking T)
    (h_reg : IsBoundedlyRegular (opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)))
      Function.fixedPoints)
    {φ : H → ℝ} (hconv : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ)
    {N : ℕ → ℕ} {β : ∀ k, Fin (N k) → ℝ}
    (hN : ∀ k, 0 < N k) (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n)) (x₀ y₀ : H) :
    ∃ xStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
      ∃ yStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
        Tendsto (gdsaSeq U q Ω ω lam x₀) atTop (𝓝 xStar) ∧
        Tendsto (supGDSASeq U q Ω ω lam φ N β (canonicalSubgradSelection φ N) y₀)
          atTop (𝓝 yStar) ∧
        Xor (φ yStar ≤ φ xStar)
          (φ xStar < φ yStar ∧
            ∃ k₀ : ℕ, ∀ k ≥ k₀,
              ‖supGDSASeq U q Ω ω lam φ N β (canonicalSubgradSelection φ N) y₀ (k + 1) -
                  gdsaSeq U q Ω ω lam x₀ (k + 1)‖ <
                ‖supGDSASeq U q Ω ω lam φ N β (canonicalSubgradSelection φ N) y₀ k -
                  gdsaSeq U q Ω ω lam x₀ k‖) :=
  exists_strong_limits_and_alternatives_of_sel hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm hε
    hlam h_shr h_reg hcont hN hβ_pos hβ_sum
    (isSubgradSelection_canonicalSubgradSelection hconv hcont N) x₀ y₀

/-- Combined strong-convergence and superiorization-guarantee theorem for an arbitrary subgradient
selection `sel` under the subsequential norm-nondecrease criterion. -/
theorem exists_strong_limits_and_le_of_subseq_norm_ge_of_sel [CompleteSpace H]
    {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    (h_shr : ∀ T ∈ opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)), IsApproxShrinking T)
    (h_reg : IsBoundedlyRegular (opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)))
      Function.fixedPoints)
    {φ : H → ℝ} (hcont : Continuous φ)
    {N : ℕ → ℕ} {β : ∀ k, Fin (N k) → ℝ} {sel : ∀ k, Fin (N k) → H → H}
    (hN : ∀ k, 0 < N k) (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n))
    (hsel : IsSubgradSelection φ sel) {x₀ y₀ : H}
    {γ : ℕ → ℕ} (hγ : StrictMono γ)
    (h_norm : ∀ k : ℕ,
      let yk := supGDSASeq U q Ω ω lam φ N β sel y₀ (γ k)
      let xk := gdsaSeq U q Ω ω lam x₀ (γ k)
      let vk := supGDSAVec φ (β (γ k)) (sel (γ k)) yk
      ‖yk - xk‖ ≤
        ‖krasnoselskiiAvg (lam (γ k)) (stringAvgOp U (Ω (γ k)) (ω (γ k)))
            (yk + ∑ n : Fin (N (γ k)), β (γ k) n • vk n) -
          krasnoselskiiAvg (lam (γ k)) (stringAvgOp U (Ω (γ k)) (ω (γ k))) xk‖) :
    ∃ xStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
      ∃ yStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
        Tendsto (gdsaSeq U q Ω ω lam x₀) atTop (𝓝 xStar) ∧
        Tendsto (supGDSASeq U q Ω ω lam φ N β sel y₀) atTop (𝓝 yStar) ∧
        φ yStar ≤ φ xStar := by
  obtain ⟨xStar, hxC, hx⟩ :=
    gdsaSeq_tendsto_strong hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm hε hlam h_shr h_reg x₀
  obtain ⟨yStar, hyC, hy⟩ :=
    supGDSASeq_tendsto_strong hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm hε hlam h_shr h_reg
      hN hβ_pos hβ_sum hsel y₀
  exact ⟨xStar, hxC, yStar, hyC, hx, hy,
    supGDSASeq_le_of_subseq_norm_ge hm hα hU hq_pos hq_bdd hω_pos hω_sum hε hlam hcont
      hN hβ_pos hβ_sum hsel hx hy hγ h_norm⟩

/-- Combined strong-convergence and superiorization-guarantee theorem for a globally convex
continuous objective $\phi : H \to \mathbb{R}$ equipped with `canonicalSubgradSelection φ N` under
the subsequential norm-nondecrease criterion. -/
theorem exists_strong_limits_and_le_of_subseq_norm_ge [CompleteSpace H]
    {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    (h_shr : ∀ T ∈ opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)), IsApproxShrinking T)
    (h_reg : IsBoundedlyRegular (opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)))
      Function.fixedPoints)
    {φ : H → ℝ} (hconv : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ)
    {N : ℕ → ℕ} {β : ∀ k, Fin (N k) → ℝ}
    (hN : ∀ k, 0 < N k) (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n)) {x₀ y₀ : H}
    {γ : ℕ → ℕ} (hγ : StrictMono γ)
    (h_norm : ∀ k : ℕ,
      let sel := canonicalSubgradSelection φ N
      let yk := supGDSASeq U q Ω ω lam φ N β sel y₀ (γ k)
      let xk := gdsaSeq U q Ω ω lam x₀ (γ k)
      let vk := supGDSAVec φ (β (γ k)) (sel (γ k)) yk
      ‖yk - xk‖ ≤
        ‖krasnoselskiiAvg (lam (γ k)) (stringAvgOp U (Ω (γ k)) (ω (γ k)))
            (yk + ∑ n : Fin (N (γ k)), β (γ k) n • vk n) -
          krasnoselskiiAvg (lam (γ k)) (stringAvgOp U (Ω (γ k)) (ω (γ k))) xk‖) :
    ∃ xStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
      ∃ yStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
        Tendsto (gdsaSeq U q Ω ω lam x₀) atTop (𝓝 xStar) ∧
        Tendsto (supGDSASeq U q Ω ω lam φ N β (canonicalSubgradSelection φ N) y₀)
          atTop (𝓝 yStar) ∧
        φ yStar ≤ φ xStar :=
  exists_strong_limits_and_le_of_subseq_norm_ge_of_sel hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm
    hε hlam h_shr h_reg hcont hN hβ_pos hβ_sum
    (isSubgradSelection_canonicalSubgradSelection hconv hcont N) hγ h_norm

/-- Combined strong-convergence and superiorization-guarantee theorem for an arbitrary subgradient
selection `sel` under the subsequential inner-product criterion. -/
theorem exists_strong_limits_and_le_of_subseq_inner_le_of_sel [CompleteSpace H]
    {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    (h_shr : ∀ T ∈ opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)), IsApproxShrinking T)
    (h_reg : IsBoundedlyRegular (opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)))
      Function.fixedPoints)
    {φ : H → ℝ} (hcont : Continuous φ)
    {N : ℕ → ℕ} {β : ∀ k, Fin (N k) → ℝ} {sel : ∀ k, Fin (N k) → H → H}
    (hN : ∀ k, 0 < N k) (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n))
    (hsel : IsSubgradSelection φ sel) {x₀ y₀ : H}
    {γ : ℕ → ℕ} (hγ : StrictMono γ)
    (h_inner : ∀ k : ℕ,
      let yk := supGDSASeq U q Ω ω lam φ N β sel y₀ (γ k)
      let xk := gdsaSeq U q Ω ω lam x₀ (γ k)
      let vk := supGDSAVec φ (β (γ k)) (sel (γ k)) yk
      let Sk := krasnoselskiiAvg (lam (γ k)) (stringAvgOp U (Ω (γ k)) (ω (γ k)))
      ⟪yk - Sk xk, yk - Sk (yk + ∑ n : Fin (N (γ k)), β (γ k) n • vk n)⟫_ℝ ≤
        ⟪yk - xk, xk - Sk xk⟫_ℝ) :
    ∃ xStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
      ∃ yStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
        Tendsto (gdsaSeq U q Ω ω lam x₀) atTop (𝓝 xStar) ∧
        Tendsto (supGDSASeq U q Ω ω lam φ N β sel y₀) atTop (𝓝 yStar) ∧
        φ yStar ≤ φ xStar :=
  exists_strong_limits_and_le_of_subseq_norm_ge_of_sel hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm
    hε hlam h_shr h_reg hcont hN hβ_pos hβ_sum hsel hγ
    fun k ↦ norm_sub_le_of_inner_sub_le (h_inner k)

/-- Combined strong-convergence and superiorization-guarantee theorem for a globally convex
continuous objective $\phi : H \to \mathbb{R}$ equipped with `canonicalSubgradSelection φ N` under
the subsequential inner-product criterion. -/
theorem exists_strong_limits_and_le_of_subseq_inner_le [CompleteSpace H]
    {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    (h_shr : ∀ T ∈ opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)), IsApproxShrinking T)
    (h_reg : IsBoundedlyRegular (opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)))
      Function.fixedPoints)
    {φ : H → ℝ} (hconv : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ)
    {N : ℕ → ℕ} {β : ∀ k, Fin (N k) → ℝ}
    (hN : ∀ k, 0 < N k) (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n)) {x₀ y₀ : H}
    {γ : ℕ → ℕ} (hγ : StrictMono γ)
    (h_inner : ∀ k : ℕ,
      let sel := canonicalSubgradSelection φ N
      let yk := supGDSASeq U q Ω ω lam φ N β sel y₀ (γ k)
      let xk := gdsaSeq U q Ω ω lam x₀ (γ k)
      let vk := supGDSAVec φ (β (γ k)) (sel (γ k)) yk
      let Sk := krasnoselskiiAvg (lam (γ k)) (stringAvgOp U (Ω (γ k)) (ω (γ k)))
      ⟪yk - Sk xk, yk - Sk (yk + ∑ n : Fin (N (γ k)), β (γ k) n • vk n)⟫_ℝ ≤
        ⟪yk - xk, xk - Sk xk⟫_ℝ) :
    ∃ xStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
      ∃ yStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
        Tendsto (gdsaSeq U q Ω ω lam x₀) atTop (𝓝 xStar) ∧
        Tendsto (supGDSASeq U q Ω ω lam φ N β (canonicalSubgradSelection φ N) y₀)
          atTop (𝓝 yStar) ∧
        φ yStar ≤ φ xStar :=
  exists_strong_limits_and_le_of_subseq_inner_le_of_sel hm hα hU hq_pos hq_bdd hω_pos hω_sum hC
    hadm hε hlam h_shr h_reg hcont hN hβ_pos hβ_sum
    (isSubgradSelection_canonicalSubgradSelection hconv hcont N) hγ h_inner

private lemma finiteDimensional_limsup_shr_and_reg [FiniteDimensional ℝ H]
    {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    (hm : 0 < m) (hα : ∀ i, 0 < α i) (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty) :
    (∀ T ∈ opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)), IsApproxShrinking T) ∧
      IsBoundedlyRegular (opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)))
        Function.fixedPoints := by
  have hnonexp : ∀ T ∈ opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)), IsNonexpansive T := by
    intro T hT
    obtain ⟨k, -, rfl⟩ := mem_opLimsupSet_iff.mp hT 0
    exact isNonexpansive_stringAvgOp hm hα hU hq_pos hq_bdd hω_pos hω_sum k
  refine ⟨fun T hT ↦ isApproxShrinking_of_finiteDimensional
    (hnonexp T hT).isQuasiNonexpansive (hnonexp T hT).continuous, ?_⟩
  refine isBoundedlyRegular_of_finiteDimensional (fun T hT ↦ ?_) hC
  have heq : Function.fixedPoints T = (fun x ↦ T x - x) ⁻¹' {(0 : H)} := by
    ext x
    rw [Function.mem_fixedPoints_iff, Set.mem_preimage, Set.mem_singleton_iff,
      sub_eq_zero, eq_comm]
  rw [heq]
  exact isClosed_singleton.preimage ((hnonexp T hT).continuous.sub continuous_id)

/-- On a finite-dimensional real inner product space, approximate shrinking and bounded regularity
are automatic, yielding strong convergence to fixed points $x^*, y^* \in
\bigcap_{S \in I} \mathrm{Fix}(S)$ and $\phi(y^*) \le \phi(x^*)$ under the subsequential
norm-nondecrease criterion. -/
theorem exists_strong_limits_and_le_of_subseq_norm_ge_finiteDimensional [FiniteDimensional ℝ H]
    {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    {φ : H → ℝ} (hconv : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ)
    {N : ℕ → ℕ} {β : ∀ k, Fin (N k) → ℝ}
    (hN : ∀ k, 0 < N k) (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n)) {x₀ y₀ : H}
    {γ : ℕ → ℕ} (hγ : StrictMono γ)
    (h_norm : ∀ k : ℕ,
      let sel := canonicalSubgradSelection φ N
      let yk := supGDSASeq U q Ω ω lam φ N β sel y₀ (γ k)
      let xk := gdsaSeq U q Ω ω lam x₀ (γ k)
      let vk := supGDSAVec φ (β (γ k)) (sel (γ k)) yk
      ‖yk - xk‖ ≤
        ‖krasnoselskiiAvg (lam (γ k)) (stringAvgOp U (Ω (γ k)) (ω (γ k)))
            (yk + ∑ n : Fin (N (γ k)), β (γ k) n • vk n) -
          krasnoselskiiAvg (lam (γ k)) (stringAvgOp U (Ω (γ k)) (ω (γ k))) xk‖) :
    ∃ xStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
      ∃ yStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
        Tendsto (gdsaSeq U q Ω ω lam x₀) atTop (𝓝 xStar) ∧
        Tendsto (supGDSASeq U q Ω ω lam φ N β (canonicalSubgradSelection φ N) y₀)
          atTop (𝓝 yStar) ∧
        φ yStar ≤ φ xStar :=
  have hreg := finiteDimensional_limsup_shr_and_reg hm hα hU hq_pos hq_bdd hω_pos hω_sum hC
  exists_strong_limits_and_le_of_subseq_norm_ge hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm hε
    hlam hreg.1 hreg.2 hconv hcont hN hβ_pos hβ_sum hγ h_norm

/-- On a finite-dimensional real inner product space, approximate shrinking and bounded regularity
are automatic, yielding strong convergence to fixed points $x^*, y^* \in
\bigcap_{S \in I} \mathrm{Fix}(S)$ and $\phi(y^*) \le \phi(x^*)$ under the subsequential
inner-product criterion. -/
theorem exists_strong_limits_and_le_of_subseq_inner_le_finiteDimensional [FiniteDimensional ℝ H]
    {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    {φ : H → ℝ} (hconv : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ)
    {N : ℕ → ℕ} {β : ∀ k, Fin (N k) → ℝ}
    (hN : ∀ k, 0 < N k) (hβ_pos : ∀ k (n : Fin (N k)), 0 < β k n)
    (hβ_sum : Summable (fun k ↦ ∑ n : Fin (N k), β k n)) {x₀ y₀ : H}
    {γ : ℕ → ℕ} (hγ : StrictMono γ)
    (h_inner : ∀ k : ℕ,
      let sel := canonicalSubgradSelection φ N
      let yk := supGDSASeq U q Ω ω lam φ N β sel y₀ (γ k)
      let xk := gdsaSeq U q Ω ω lam x₀ (γ k)
      let vk := supGDSAVec φ (β (γ k)) (sel (γ k)) yk
      let Sk := krasnoselskiiAvg (lam (γ k)) (stringAvgOp U (Ω (γ k)) (ω (γ k)))
      ⟪yk - Sk xk, yk - Sk (yk + ∑ n : Fin (N (γ k)), β (γ k) n • vk n)⟫_ℝ ≤
        ⟪yk - xk, xk - Sk xk⟫_ℝ) :
    ∃ xStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
      ∃ yStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
        Tendsto (gdsaSeq U q Ω ω lam x₀) atTop (𝓝 xStar) ∧
        Tendsto (supGDSASeq U q Ω ω lam φ N β (canonicalSubgradSelection φ N) y₀)
          atTop (𝓝 yStar) ∧
        φ yStar ≤ φ xStar :=
  have hreg := finiteDimensional_limsup_shr_and_reg hm hα hU hq_pos hq_bdd hω_pos hω_sum hC
  exists_strong_limits_and_le_of_subseq_inner_le hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm hε
    hlam hreg.1 hreg.2 hconv hcont hN hβ_pos hβ_sum hγ h_inner

end CombinedGuarantees

/-! ### Practical Step-Size Selection Sets and Strategies -/

section StepSizeStrategies

/-- The truncated step-size simplex $\{\beta \in [\tau, \delta]^p \mid \sum_{n=0}^{p-1} \beta_n \le
\delta\}$ used for practical step-size selection at each outer iteration. -/
def stepSizeSimplex (p : ℕ) (τ δ : ℝ) : Set (Fin p → ℝ) :=
  {β | (∀ n : Fin p, β n ∈ Set.Icc τ δ) ∧ ∑ n : Fin p, β n ≤ δ}

/-- Definitional equality for `stepSizeSimplex`. -/
theorem stepSizeSimplex_def (p : ℕ) (τ δ : ℝ) :
    stepSizeSimplex p τ δ = {β | (∀ n : Fin p, β n ∈ Set.Icc τ δ) ∧ ∑ n : Fin p, β n ≤ δ} :=
  rfl

/-- Membership characterization for `stepSizeSimplex`. -/
@[simp, grind =]
theorem mem_stepSizeSimplex_iff {p : ℕ} {τ δ : ℝ} {β : Fin p → ℝ} :
    β ∈ stepSizeSimplex p τ δ ↔ (∀ n : Fin p, β n ∈ Set.Icc τ δ) ∧ ∑ n : Fin p, β n ≤ δ :=
  Iff.rfl

/-- For any $p \in \mathbb{N}$ and $\tau, \delta \in \mathbb{R}$, `stepSizeSimplex p τ δ` is
compact. -/
theorem isCompact_stepSizeSimplex (p : ℕ) (τ δ : ℝ) : IsCompact (stepSizeSimplex p τ δ) := by
  have heq : stepSizeSimplex p τ δ =
      (Set.pi Set.univ fun _ : Fin p ↦ Set.Icc τ δ) ∩ {β : Fin p → ℝ | ∑ n : Fin p, β n ≤ δ} := by
    ext β
    simp only [mem_stepSizeSimplex_iff, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_ofPred_eq]
  have hcont_sum : Continuous (fun β : Fin p → ℝ ↦ ∑ n : Fin p, β n) := by
    refine Finset.univ.induction_on (by simpa using (continuous_const (y := (0 : ℝ))))
      fun n s hn ih ↦ ?_
    exact ((continuous_apply n).add ih).congr fun β ↦ (Finset.sum_insert hn).symm
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_le hcont_sum continuous_const)

/-- When $\tau \le \delta$, `stepSizeSimplex p τ δ` is nonempty if and only if
$(p : \mathbb{R}) \tau \le \delta$. -/
theorem stepSizeSimplex_nonempty_iff {p : ℕ} {τ δ : ℝ} (hτδ : τ ≤ δ) :
    (stepSizeSimplex p τ δ).Nonempty ↔ (p : ℝ) * τ ≤ δ := by
  constructor
  · rintro ⟨β, hβ_box, hβ_sum⟩
    have hsum_ge : ∑ _n : Fin p, τ ≤ ∑ n : Fin p, β n :=
      Finset.sum_le_sum fun n _ ↦ (hβ_box n).1
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum_ge.trans hβ_sum
  · intro hpτ
    exact ⟨fun _ ↦ τ, ⟨fun _ ↦ ⟨le_rfl, hτδ⟩, by simpa [Finset.sum_const, nsmul_eq_mul] using hpτ⟩⟩

/-- When $0 \le \tau$, `stepSizeSimplex p τ δ` is nonempty if and only if
$(p : \mathbb{R}) \tau \le \delta$. -/
theorem stepSizeSimplex_nonempty_iff_of_nonneg {p : ℕ} {τ δ : ℝ} (hτ : 0 ≤ τ) :
    (stepSizeSimplex p τ δ).Nonempty ↔ (p : ℝ) * τ ≤ δ := by
  rcases eq_or_ne p 0 with rfl | hp
  · constructor
    · rintro ⟨_, -, hsum⟩
      simpa using hsum
    · intro h0
      exact ⟨Fin.elim0, ⟨fun n ↦ Fin.elim0 n, by simpa using h0⟩⟩
  · constructor
    · rintro ⟨β, hβ_box, hβ_sum⟩
      have hsum_ge : ∑ _n : Fin p, τ ≤ ∑ n : Fin p, β n :=
        Finset.sum_le_sum fun n _ ↦ (hβ_box n).1
      simpa [Finset.sum_const, nsmul_eq_mul] using hsum_ge.trans hβ_sum
    · intro hpτ
      have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
      have h1 : 1 * τ ≤ (p : ℝ) * τ :=
        mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hp_pos) hτ
      have hτδ : τ ≤ δ := by linarith
      exact (stepSizeSimplex_nonempty_iff hτδ).mpr hpτ

/-- For $p = 1$ and $\tau \le \delta$, `stepSizeSimplex 1 τ δ` is unconditionally nonempty. -/
theorem stepSizeSimplex_one_nonempty {τ δ : ℝ} (hτδ : τ ≤ δ) :
    (stepSizeSimplex 1 τ δ).Nonempty :=
  (stepSizeSimplex_nonempty_iff hτδ).mpr (by simpa using hτδ)

/-- Whenever $\delta < (p : \mathbb{R}) \tau$, `stepSizeSimplex p τ δ` is empty (for example, for
$p = 2$, $\tau = 2 / 3$, and $\delta = 1$, where $0 < \tau < \delta$ holds while
$2 \tau > \delta$). -/
theorem stepSizeSimplex_eq_empty_of_lt {p : ℕ} {τ δ : ℝ} (hlt : δ < (p : ℝ) * τ) :
    stepSizeSimplex p τ δ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun β ⟨hβ_box, hβ_sum⟩ ↦ ?_
  have hsum_ge : ∑ _n : Fin p, τ ≤ ∑ n : Fin p, β n :=
    Finset.sum_le_sum fun n _ ↦ (hβ_box n).1
  have hle : (p : ℝ) * τ ≤ δ :=
    by simpa [Finset.sum_const, nsmul_eq_mul] using hsum_ge.trans hβ_sum
  linarith

/-- If $\tau_k > 0$ for every $k \in \mathbb{N}$, $\sum_{k=1}^\infty \delta_k < \infty$, and
$\beta_k \in \mathrm{stepSizeSimplex}(N_k, \tau_k, \delta_k)$ for every $k \in \mathbb{N}$, then
every $\beta_{k, n}$ is strictly positive and $\sum_{k=0}^\infty \sum_{n=0}^{N_k - 1} \beta_{k, n}$
is summable. -/
theorem pos_and_summable_of_mem_stepSizeSimplex {N : ℕ → ℕ} {τ δ : ℕ → ℝ}
    {β : ∀ k, Fin (N k) → ℝ} (hτ : ∀ k, 0 < τ k)
    (hδ_sum : Summable (fun k ↦ δ (k + 1)))
    (hβ : ∀ k, β k ∈ stepSizeSimplex (N k) (τ k) (δ k)) :
    (∀ k (n : Fin (N k)), 0 < β k n) ∧ Summable (fun k ↦ ∑ n : Fin (N k), β k n) := by
  have hpos : ∀ k (n : Fin (N k)), 0 < β k n :=
    fun k n ↦ (hτ k).trans_le ((hβ k).1 n).1
  refine ⟨hpos, (summable_nat_add_iff 1).mp ?_⟩
  exact Summable.of_nonneg_of_le
    (fun k ↦ Finset.sum_nonneg fun n _ ↦ (hpos (k + 1) n).le)
    (fun k ↦ (hβ (k + 1)).2) hδ_sum

section Objectives

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The step-distance objective $\beta \mapsto \|S(\mathrm{supGDSAInner}\,\phi\,\beta\,
\mathrm{sel}_k\,y_k) - S(x_k)\|$ minimized on even steps and maximized on odd steps in the
parity-alternating strategy. -/
noncomputable def stepDistObj (S : H → H) (φ : H → ℝ) {p : ℕ}
    (selk : Fin p → H → H) (xk yk : H) (β : Fin p → ℝ) : ℝ :=
  ‖S (supGDSAInner φ β selk yk) - S xk‖

/-- Definitional equality for `stepDistObj`. -/
theorem stepDistObj_def (S : H → H) (φ : H → ℝ) {p : ℕ}
    (selk : Fin p → H → H) (xk yk : H) :
    stepDistObj S φ selk xk yk = fun β ↦ ‖S (supGDSAInner φ β selk yk) - S xk‖ :=
  rfl

/-- Pointwise evaluation formula for `stepDistObj`. -/
@[simp, grind =]
theorem stepDistObj_apply (S : H → H) (φ : H → ℝ) {p : ℕ}
    (selk : Fin p → H → H) (xk yk : H) (β : Fin p → ℝ) :
    stepDistObj S φ selk xk yk β = ‖S (supGDSAInner φ β selk yk) - S xk‖ :=
  rfl

/-- Expansion of `stepDistObj` in terms of the perturbation sum
$y_k + \sum_n \beta_n v^{k, n}$. -/
theorem stepDistObj_eq_norm_sum (S : H → H) (φ : H → ℝ) {p : ℕ}
    (selk : Fin p → H → H) (xk yk : H) (β : Fin p → ℝ) :
    stepDistObj S φ selk xk yk β =
      ‖S (yk + ∑ n : Fin p, β n • supGDSAVec φ β selk yk n) - S xk‖ := by
  rw [stepDistObj_apply, supGDSAInner_eq_add_sum]

/-- Parity-alternating step-size selection set: `argminOn` of `stepDistObj` over
`stepSizeSimplex p τ δ` when $k \bmod 2 = 0$, and `argmaxOn` when $k \bmod 2 = 1$. -/
noncomputable def stepParitySet (S : H → H) (φ : H → ℝ) {p : ℕ} (selk : Fin p → H → H)
    (τ δ : ℝ) (k : ℕ) (xk yk : H) : Set (Fin p → ℝ) :=
  if k % 2 = 0 then
    argminOn (stepDistObj S φ selk xk yk) (stepSizeSimplex p τ δ)
  else
    argmaxOn (stepDistObj S φ selk xk yk) (stepSizeSimplex p τ δ)

/-- Definitional equality for `stepParitySet`. -/
theorem stepParitySet_def (S : H → H) (φ : H → ℝ) {p : ℕ} (selk : Fin p → H → H)
    (τ δ : ℝ) (k : ℕ) (xk yk : H) :
    stepParitySet S φ selk τ δ k xk yk =
      if k % 2 = 0 then
        argminOn (stepDistObj S φ selk xk yk) (stepSizeSimplex p τ δ)
      else
        argmaxOn (stepDistObj S φ selk xk yk) (stepSizeSimplex p τ δ) :=
  rfl

/-- Even-step specialization of `stepParitySet` ($k \bmod 2 = 0$). -/
theorem stepParitySet_of_mod_two_eq_zero (S : H → H) (φ : H → ℝ) {p : ℕ}
    (selk : Fin p → H → H) (τ δ : ℝ) {k : ℕ} (hk : k % 2 = 0) (xk yk : H) :
    stepParitySet S φ selk τ δ k xk yk =
      argminOn (stepDistObj S φ selk xk yk) (stepSizeSimplex p τ δ) := by
  rw [stepParitySet_def, ite_eq_left hk]

/-- Odd-step specialization of `stepParitySet` ($k \bmod 2 = 1$). -/
theorem stepParitySet_of_mod_two_eq_one (S : H → H) (φ : H → ℝ) {p : ℕ}
    (selk : Fin p → H → H) (τ δ : ℝ) {k : ℕ} (hk : k % 2 = 1) (xk yk : H) :
    stepParitySet S φ selk τ δ k xk yk =
      argmaxOn (stepDistObj S φ selk xk yk) (stepSizeSimplex p τ δ) := by
  have hne : k % 2 ≠ 0 := by omega
  rw [stepParitySet_def, ite_eq_right hne]

/-- Every step-size tuple in `stepParitySet` belongs to `stepSizeSimplex p τ δ`. -/
theorem stepParitySet_subset_stepSizeSimplex (S : H → H) (φ : H → ℝ) {p : ℕ}
    (selk : Fin p → H → H) (τ δ : ℝ) (k : ℕ) (xk yk : H) :
    stepParitySet S φ selk τ δ k xk yk ⊆ stepSizeSimplex p τ δ := by
  intro β hβ
  rw [stepParitySet_def] at hβ
  split_ifs at hβ
  · exact (mem_argminOn_iff.mp hβ).1
  · exact (mem_argmaxOn_iff.mp hβ).1

/-- The inner-product step-size objective
$\beta \mapsto \langle y_k - S(x_k),\, y_k - S(\mathrm{supGDSAInner}\,\phi\,\beta\,
\mathrm{sel}_k\,y_k)\rangle$. -/
noncomputable def stepInnerObj (S : H → H) (φ : H → ℝ) {p : ℕ}
    (selk : Fin p → H → H) (xk yk : H) (β : Fin p → ℝ) : ℝ :=
  ⟪yk - S xk, yk - S (supGDSAInner φ β selk yk)⟫_ℝ

/-- Definitional equality for `stepInnerObj`. -/
theorem stepInnerObj_def (S : H → H) (φ : H → ℝ) {p : ℕ}
    (selk : Fin p → H → H) (xk yk : H) :
    stepInnerObj S φ selk xk yk =
      fun β ↦ ⟪yk - S xk, yk - S (supGDSAInner φ β selk yk)⟫_ℝ :=
  rfl

/-- Pointwise evaluation formula for `stepInnerObj`. -/
@[simp, grind =]
theorem stepInnerObj_apply (S : H → H) (φ : H → ℝ) {p : ℕ}
    (selk : Fin p → H → H) (xk yk : H) (β : Fin p → ℝ) :
    stepInnerObj S φ selk xk yk β =
      ⟪yk - S xk, yk - S (supGDSAInner φ β selk yk)⟫_ℝ :=
  rfl

/-- Expansion of `stepInnerObj` in terms of the perturbation sum
$y_k + \sum_n \beta_n v^{k, n}$. -/
theorem stepInnerObj_eq_inner_sum (S : H → H) (φ : H → ℝ) {p : ℕ}
    (selk : Fin p → H → H) (xk yk : H) (β : Fin p → ℝ) :
    stepInnerObj S φ selk xk yk β =
      ⟪yk - S xk, yk - S (yk + ∑ n : Fin p, β n • supGDSAVec φ β selk yk n)⟫_ℝ := by
  rw [stepInnerObj_apply, supGDSAInner_eq_add_sum]

/-- Every minimizer of `stepInnerObj` on `stepSizeSimplex p τ δ` belongs to
`stepSizeSimplex p τ δ`. -/
theorem argminOn_stepInnerObj_subset_stepSizeSimplex (S : H → H) (φ : H → ℝ) {p : ℕ}
    (selk : Fin p → H → H) (τ δ : ℝ) (xk yk : H) :
    argminOn (stepInnerObj S φ selk xk yk) (stepSizeSimplex p τ δ) ⊆ stepSizeSimplex p τ δ :=
  fun _ hβ ↦ (mem_argminOn_iff.mp hβ).1

/-- Continuity of `stepDistObj` on any set $A \subseteq \mathrm{Fin}\,p \to \mathbb{R}$ on which
$\beta \mapsto \mathrm{supGDSAInner}\,\phi\,\beta\,\mathrm{sel}_k\,y_k$ is continuous, provided
$S$ is continuous. -/
theorem continuousOn_stepDistObj {S : H → H} (hS : Continuous S) {φ : H → ℝ} {p : ℕ}
    {selk : Fin p → H → H} {A : Set (Fin p → ℝ)} {yk : H}
    (hInner : ContinuousOn (fun β ↦ supGDSAInner φ β selk yk) A) (xk : H) :
    ContinuousOn (stepDistObj S φ selk xk yk) A := by
  rw [stepDistObj_def]
  exact ((hS.comp_continuousOn hInner).sub continuousOn_const).norm

/-- Continuity of `stepInnerObj` on any set $A \subseteq \mathrm{Fin}\,p \to \mathbb{R}$ on which
$\beta \mapsto \mathrm{supGDSAInner}\,\phi\,\beta\,\mathrm{sel}_k\,y_k$ is continuous, provided
$S$ is continuous. -/
theorem continuousOn_stepInnerObj {S : H → H} (hS : Continuous S) {φ : H → ℝ} {p : ℕ}
    {selk : Fin p → H → H} {A : Set (Fin p → ℝ)} {yk : H}
    (hInner : ContinuousOn (fun β ↦ supGDSAInner φ β selk yk) A) (xk : H) :
    ContinuousOn (stepInnerObj S φ selk xk yk) A := by
  rw [stepInnerObj_def]
  exact continuousOn_const.inner (continuousOn_const.sub (hS.comp_continuousOn hInner))

/-- Nonemptiness of `argminOn (stepDistObj S φ selk xk yk) (stepSizeSimplex p τ δ)` when $S$ is
continuous, the inner perturbation map is continuous on `stepSizeSimplex p τ δ`, $\tau \le \delta$,
and $(p : \mathbb{R}) \tau \le \delta$. -/
theorem argminOn_stepDistObj_nonempty {S : H → H} (hS : Continuous S) {φ : H → ℝ} {p : ℕ}
    {selk : Fin p → H → H} {τ δ : ℝ} {xk yk : H}
    (hInner : ContinuousOn (fun β ↦ supGDSAInner φ β selk yk) (stepSizeSimplex p τ δ))
    (hτδ : τ ≤ δ) (hpτ : (p : ℝ) * τ ≤ δ) :
    (argminOn (stepDistObj S φ selk xk yk) (stepSizeSimplex p τ δ)).Nonempty := by
  obtain ⟨β, hβ_mem, hβ_min⟩ := (isCompact_stepSizeSimplex p τ δ).exists_isMinOn
    ((stepSizeSimplex_nonempty_iff hτδ).mpr hpτ) (continuousOn_stepDistObj hS hInner xk)
  exact ⟨β, mem_argminOn_iff.mpr ⟨hβ_mem, hβ_min⟩⟩

/-- Nonemptiness of `argmaxOn (stepDistObj S φ selk xk yk) (stepSizeSimplex p τ δ)` when $S$ is
continuous, the inner perturbation map is continuous on `stepSizeSimplex p τ δ`, $\tau \le \delta$,
and $(p : \mathbb{R}) \tau \le \delta$. -/
theorem argmaxOn_stepDistObj_nonempty {S : H → H} (hS : Continuous S) {φ : H → ℝ} {p : ℕ}
    {selk : Fin p → H → H} {τ δ : ℝ} {xk yk : H}
    (hInner : ContinuousOn (fun β ↦ supGDSAInner φ β selk yk) (stepSizeSimplex p τ δ))
    (hτδ : τ ≤ δ) (hpτ : (p : ℝ) * τ ≤ δ) :
    (argmaxOn (stepDistObj S φ selk xk yk) (stepSizeSimplex p τ δ)).Nonempty := by
  obtain ⟨β, hβ_mem, hβ_max⟩ := (isCompact_stepSizeSimplex p τ δ).exists_isMaxOn
    ((stepSizeSimplex_nonempty_iff hτδ).mpr hpτ) (continuousOn_stepDistObj hS hInner xk)
  exact ⟨β, mem_argmaxOn_iff.mpr ⟨hβ_mem, hβ_max⟩⟩

/-- Nonemptiness of the parity-alternating selection set `stepParitySet` at every iteration $k$
when $S$ is continuous, the inner perturbation map is continuous on `stepSizeSimplex p τ δ`,
$\tau \le \delta$, and $(p : \mathbb{R}) \tau \le \delta$. -/
theorem stepParitySet_nonempty {S : H → H} (hS : Continuous S) {φ : H → ℝ} {p : ℕ}
    {selk : Fin p → H → H} {τ δ : ℝ} (k : ℕ) {xk yk : H}
    (hInner : ContinuousOn (fun β ↦ supGDSAInner φ β selk yk) (stepSizeSimplex p τ δ))
    (hτδ : τ ≤ δ) (hpτ : (p : ℝ) * τ ≤ δ) :
    (stepParitySet S φ selk τ δ k xk yk).Nonempty := by
  rw [stepParitySet_def]
  split_ifs
  · exact argminOn_stepDistObj_nonempty hS hInner hτδ hpτ
  · exact argmaxOn_stepDistObj_nonempty hS hInner hτδ hpτ

/-- Nonemptiness of `argminOn (stepInnerObj S φ selk xk yk) (stepSizeSimplex p τ δ)` when $S$ is
continuous, the inner perturbation map is continuous on `stepSizeSimplex p τ δ`, $\tau \le \delta$,
and $(p : \mathbb{R}) \tau \le \delta$. -/
theorem argminOn_stepInnerObj_nonempty {S : H → H} (hS : Continuous S) {φ : H → ℝ} {p : ℕ}
    {selk : Fin p → H → H} {τ δ : ℝ} {xk yk : H}
    (hInner : ContinuousOn (fun β ↦ supGDSAInner φ β selk yk) (stepSizeSimplex p τ δ))
    (hτδ : τ ≤ δ) (hpτ : (p : ℝ) * τ ≤ δ) :
    (argminOn (stepInnerObj S φ selk xk yk) (stepSizeSimplex p τ δ)).Nonempty := by
  obtain ⟨β, hβ_mem, hβ_min⟩ := (isCompact_stepSizeSimplex p τ δ).exists_isMinOn
    ((stepSizeSimplex_nonempty_iff hτδ).mpr hpτ) (continuousOn_stepInnerObj hS hInner xk)
  exact ⟨β, mem_argminOn_iff.mpr ⟨hβ_mem, hβ_min⟩⟩

/-- Explicit affine formula for a single-step inner perturbation ($p = 1$):
$\mathrm{supGDSAInner}\,\phi\,\beta\,\mathrm{sel}_k\,y_k =
y_k + \beta(0) \cdot \mathrm{supGDSADir}\,\phi\,y_k\,(\mathrm{sel}_k\,0\,y_k)$. -/
theorem supGDSAInner_one (φ : H → ℝ) (β : Fin 1 → ℝ) (selk : Fin 1 → H → H) (yk : H) :
    supGDSAInner φ β selk yk = yk + β 0 • supGDSADir φ yk (selk 0 yk) := by
  rw [supGDSAInner_succ]
  dsimp only
  rw [supGDSAInner_zero]
  rfl

/-- For a single-step inner loop ($p = 1$), $\beta \mapsto \mathrm{supGDSAInner}\,\phi\,\beta\,
\mathrm{sel}_k\,y_k$ is globally continuous on $\mathrm{Fin}\,1 \to \mathbb{R}$ without any
regularity assumption on $\phi$ or $\mathrm{sel}_k$. -/
theorem continuous_supGDSAInner_one (φ : H → ℝ) (selk : Fin 1 → H → H) (yk : H) :
    Continuous (fun β : Fin 1 → ℝ ↦ supGDSAInner φ β selk yk) := by
  have heq : (fun β : Fin 1 → ℝ ↦ supGDSAInner φ β selk yk) =
      fun β : Fin 1 → ℝ ↦ yk + β 0 • supGDSADir φ yk (selk 0 yk) :=
    funext fun β ↦ supGDSAInner_one φ β selk yk
  rw [heq]
  exact continuous_const.add ((continuous_apply 0).smul continuous_const)

/-- Unconditional nonemptiness of `argminOn (stepDistObj S φ selk xk yk) (stepSizeSimplex 1 τ δ)`
for $p = 1$, nonexpansive $S$, and $\tau \le \delta$. -/
theorem argminOn_stepDistObj_one_nonempty {S : H → H} (hS : IsNonexpansive S) (φ : H → ℝ)
    (selk : Fin 1 → H → H) {τ δ : ℝ} (hτδ : τ ≤ δ) (xk yk : H) :
    (argminOn (stepDistObj S φ selk xk yk) (stepSizeSimplex 1 τ δ)).Nonempty :=
  argminOn_stepDistObj_nonempty hS.continuous
    (continuous_supGDSAInner_one φ selk yk).continuousOn hτδ (by simpa using hτδ)

/-- Unconditional nonemptiness of `argmaxOn (stepDistObj S φ selk xk yk) (stepSizeSimplex 1 τ δ)`
for $p = 1$, nonexpansive $S$, and $\tau \le \delta$. -/
theorem argmaxOn_stepDistObj_one_nonempty {S : H → H} (hS : IsNonexpansive S) (φ : H → ℝ)
    (selk : Fin 1 → H → H) {τ δ : ℝ} (hτδ : τ ≤ δ) (xk yk : H) :
    (argmaxOn (stepDistObj S φ selk xk yk) (stepSizeSimplex 1 τ δ)).Nonempty :=
  argmaxOn_stepDistObj_nonempty hS.continuous
    (continuous_supGDSAInner_one φ selk yk).continuousOn hτδ (by simpa using hτδ)

/-- Unconditional nonemptiness of the parity-alternating selection set
`stepParitySet S φ selk τ δ k xk yk` at every step $k$ for $p = 1$, nonexpansive $S$, and
$\tau \le \delta$. -/
theorem stepParitySet_one_nonempty {S : H → H} (hS : IsNonexpansive S) (φ : H → ℝ)
    (selk : Fin 1 → H → H) {τ δ : ℝ} (hτδ : τ ≤ δ) (k : ℕ) (xk yk : H) :
    (stepParitySet S φ selk τ δ k xk yk).Nonempty :=
  stepParitySet_nonempty hS.continuous k
    (continuous_supGDSAInner_one φ selk yk).continuousOn hτδ (by simpa using hτδ)

/-- Unconditional nonemptiness of `argminOn (stepInnerObj S φ selk xk yk) (stepSizeSimplex 1 τ δ)`
for $p = 1$, nonexpansive $S$, and $\tau \le \delta$. -/
theorem argminOn_stepInnerObj_one_nonempty {S : H → H} (hS : IsNonexpansive S) (φ : H → ℝ)
    (selk : Fin 1 → H → H) {τ δ : ℝ} (hτδ : τ ≤ δ) (xk yk : H) :
    (argminOn (stepInnerObj S φ selk xk yk) (stepSizeSimplex 1 τ δ)).Nonempty :=
  argminOn_stepInnerObj_nonempty hS.continuous
    (continuous_supGDSAInner_one φ selk yk).continuousOn hτδ (by simpa using hτδ)

/-- At every iteration $k$ of GDSA with $N_k = 1$ and $\tau_k < \delta_k$, the parity-alternating
step-size selection set `stepParitySet (gdsaStepOp U q Ω ω lam k) φ selk (τ k) (δ k) k xk yk` is
nonempty. -/
theorem gdsa_stepParitySet_one_nonempty
    {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    (φ : H → ℝ) {τ δ : ℕ → ℝ} (hτδ : ∀ k, τ k < δ k)
    (k : ℕ) (selk : Fin 1 → H → H) (xk yk : H) :
    (stepParitySet (gdsaStepOp U q Ω ω lam k) φ selk (τ k) (δ k) k xk yk).Nonempty :=
  stepParitySet_one_nonempty
    (isNonexpansive_gdsaStepOp hm hα hU hq_pos hq_bdd hω_pos hω_sum hε hlam k)
    φ selk (hτδ k).le k xk yk

/-- At every iteration $k$ of GDSA with $N_k = 1$ and $\tau_k < \delta_k$, the inner-product
minimizer set `argminOn (stepInnerObj (gdsaStepOp U q Ω ω lam k) φ selk xk yk)
(stepSizeSimplex 1 (τ k) (δ k))` is nonempty. -/
theorem gdsa_argminOn_stepInnerObj_one_nonempty
    {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    (φ : H → ℝ) {τ δ : ℕ → ℝ} (hτδ : ∀ k, τ k < δ k)
    (k : ℕ) (selk : Fin 1 → H → H) (xk yk : H) :
    (argminOn (stepInnerObj (gdsaStepOp U q Ω ω lam k) φ selk xk yk)
      (stepSizeSimplex 1 (τ k) (δ k))).Nonempty :=
  argminOn_stepInnerObj_one_nonempty
    (isNonexpansive_gdsaStepOp hm hα hU hq_pos hq_bdd hω_pos hω_sum hε hlam k)
    φ selk (hτδ k).le xk yk

/-- Weak convergence of `supGDSASeq` to a point in $\bigcap_{S \in I} \mathrm{Fix}(S)$ whenever
$\beta_k$ is chosen from `stepSizeSimplex (N k) (τ k) (δ k)` (in particular from `stepParitySet` or
`argminOn (stepInnerObj ...)`) with $\tau_k > 0$ and $\sum_{k=1}^\infty \delta_k < \infty$. -/
theorem supGDSASeq_tendsto_weak_of_mem_stepSizeSimplex [CompleteSpace H]
    {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    {φ : H → ℝ} {N : ℕ → ℕ} {τ δ : ℕ → ℝ} {β : ∀ k, Fin (N k) → ℝ}
    {sel : ∀ k, Fin (N k) → H → H} (hN : ∀ k, 0 < N k)
    (hτ : ∀ k, 0 < τ k) (hδ_sum : Summable (fun k ↦ δ (k + 1)))
    (hβ : ∀ k, β k ∈ stepSizeSimplex (N k) (τ k) (δ k))
    (hsel : IsSubgradSelection φ sel) (y₀ : H) :
    ∃ yStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
      Tendsto (fun k ↦ toWeakSpace ℝ H (supGDSASeq U q Ω ω lam φ N β sel y₀ k))
        atTop (𝓝 (toWeakSpace ℝ H yStar)) := by
  obtain ⟨hβ_pos, hβ_sum⟩ := pos_and_summable_of_mem_stepSizeSimplex hτ hδ_sum hβ
  exact supGDSASeq_tendsto_weak hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm hε hlam
    hN hβ_pos hβ_sum hsel y₀

/-- Strong convergence of `supGDSASeq` to a point in $\bigcap_{S \in I} \mathrm{Fix}(S)$ under
approximate shrinking and bounded regularity whenever $\beta_k$ is chosen from
`stepSizeSimplex (N k) (τ k) (δ k)` with $\tau_k > 0$ and $\sum_{k=1}^\infty \delta_k < \infty$. -/
theorem supGDSASeq_tendsto_strong_of_mem_stepSizeSimplex [CompleteSpace H]
    {m : ℕ} {α : Fin m → ℝ} {U : Fin m → H → H} {q : ℕ → ℕ}
    {Ω : ∀ k, Finset (Fin (q k) → Fin m)} {ω : ∀ k, (Fin (q k) → Fin m) → ℝ}
    {lam : ℕ → ℝ} {ε : ℝ} (hm : 0 < m) (hα : ∀ i, 0 < α i)
    (hU : ∀ i, IsRelaxedFirmlyNonexpansive (α i) (U i))
    (hq_pos : ∀ k, 0 < q k) (hq_bdd : BddAbove (Set.range q))
    (hω_pos : ∀ k, ∀ t ∈ Ω k, 0 < ω k t) (hω_sum : ∀ k, ∑ t ∈ Ω k, ω k t = 1)
    (hC : (limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k))).Nonempty)
    (hadm : IsLimsupAdmissible (fun k ↦ stringAvgOp U (Ω k) (ω k)))
    (hε : 0 < ε) (hlam : ∀ k, lam k ∈ Set.Icc ε (1 + gdsaRho α q - ε))
    (h_shr : ∀ T ∈ opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)), IsApproxShrinking T)
    (h_reg : IsBoundedlyRegular (opLimsupSet (fun k ↦ stringAvgOp U (Ω k) (ω k)))
      Function.fixedPoints)
    {φ : H → ℝ} {N : ℕ → ℕ} {τ δ : ℕ → ℝ} {β : ∀ k, Fin (N k) → ℝ}
    {sel : ∀ k, Fin (N k) → H → H} (hN : ∀ k, 0 < N k)
    (hτ : ∀ k, 0 < τ k) (hδ_sum : Summable (fun k ↦ δ (k + 1)))
    (hβ : ∀ k, β k ∈ stepSizeSimplex (N k) (τ k) (δ k))
    (hsel : IsSubgradSelection φ sel) (y₀ : H) :
    ∃ yStar ∈ limsupFixedSet (fun k ↦ stringAvgOp U (Ω k) (ω k)),
      Tendsto (supGDSASeq U q Ω ω lam φ N β sel y₀) atTop (𝓝 yStar) := by
  obtain ⟨hβ_pos, hβ_sum⟩ := pos_and_summable_of_mem_stepSizeSimplex hτ hδ_sum hβ
  exact supGDSASeq_tendsto_strong hm hα hU hq_pos hq_bdd hω_pos hω_sum hC hadm hε hlam h_shr h_reg
    hN hβ_pos hβ_sum hsel y₀

end Objectives

end StepSizeStrategies

end Papers.arxiv_2607_26489
