module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp J. di Dio, "Linear Operators T : R[x_1,...,x_n] -> R[x_1,...,x_n] and K-Positivity
Preserver: A Short Review", arXiv:2602.00967 (v1), https://arxiv.org/abs/2602.00967. Original
paper copyright (c) 2026 Philipp J. di Dio, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPowerSeries.PiTopology

/-!
# Fréchet Space Structure on Formal Power Series and Polynomial Coefficient Pairing

This module formalizes the Fréchet space structure on multivariate formal power series
$\mathbb{K}[[x_1,\dots,x_n]]$, its topological linear isomorphism with the multi-index sequence
space $\mathbb{K}^{\mathbb{N}_0^n}$, and its nondegenerate bilinear coefficient pairing with the
multivariate polynomial algebra $\mathbb{K}[x_1,\dots,x_n]$ from Subsection 2.2 (Part I) of
Philipp J. di Dio, *"Linear Operators $T : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$
and $K$-Positivity Preserver: A Short Review"* (`arXiv:2602.00967v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2602_00967.multiIndexIic`,
  `Papers.arxiv_2602_00967.mem_multiIndexIic_iff`,
  `Papers.arxiv_2602_00967.coe_multiIndexIic`,
  `Papers.arxiv_2602_00967.multiIndexIic_nonempty`,
  `Papers.arxiv_2602_00967.multiIndexIic_mono`: finite set of multi-indices in
  `Fin n →₀ ℕ` of total degree at most $d$.
* `Papers.arxiv_2602_00967.mvPowerSeriesTruncSeminorm`,
  `Papers.arxiv_2602_00967.mvPowerSeriesSeminorm`,
  `Papers.arxiv_2602_00967.mvPowerSeriesTruncSeminorm_eq_sSup`,
  `Papers.arxiv_2602_00967.mvPowerSeriesSeminorm_eq_sSup`,
  `Papers.arxiv_2602_00967.withSeminorms_mvPowerSeriesTruncSeminorm`,
  `Papers.arxiv_2602_00967.withSeminorms_mvPowerSeriesSeminorm`: degree-$d$ truncation
  seminorms $p_d(f) = \sup_{\lvert\alpha\rvert \le d} \lVert c_\alpha \rVert$ generating the
  coefficientwise topology on `MvPowerSeries (Fin n) 𝕜`.
* `Papers.arxiv_2602_00967.isFrechetSpace_mvPowerSeries`,
  `Papers.arxiv_2602_00967.isFrechetSpace_mvPowerSeries_complex`,
  `Papers.arxiv_2602_00967.isFrechetSpace_mvPowerSeries_real`,
  `Papers.arxiv_2602_00967.mvPowerSeriesContinuousLinearEquivPi`,
  `Papers.arxiv_2602_00967.isFrechetSpace_pi_finsupp`,
  `Papers.arxiv_2602_00967.isFrechetSpace_pi_finsupp_complex`,
  `Papers.arxiv_2602_00967.isFrechetSpace_pi_finsupp_real`: Fréchet space structure on
  `MvPowerSeries (Fin n) 𝕜` and topological linear equivalence with `((Fin n →₀ ℕ) → 𝕜)`.
* `Papers.arxiv_2602_00967.powerSeriesPolyPairing`,
  `Papers.arxiv_2602_00967.powerSeriesPolyPairing_eq_finsum`,
  `Papers.arxiv_2602_00967.powerSeriesPolyPairingBilinear`,
  `Papers.arxiv_2602_00967.powerSeriesPolyPairing_eq_zero_iff_left`,
  `Papers.arxiv_2602_00967.powerSeriesPolyPairing_eq_zero_iff_right`: canonical coefficient
  pairing $\langle f, p \rangle = \sum_\alpha c_\alpha p_\alpha$ and left/right nondegeneracy.

## Source correspondence

Anchored to `2026-01-13-DDG-ConfProc.tex` (`arXiv:2602.00967v1`):

* Subsection 2.2, Example 2.1, lines 239–265: `mvPowerSeriesTruncSeminorm`,
  `mvPowerSeriesSeminorm`, `withSeminorms_mvPowerSeriesTruncSeminorm`,
  `withSeminorms_mvPowerSeriesSeminorm`, `isFrechetSpace_mvPowerSeries`,
  `isFrechetSpace_mvPowerSeries_complex`, `isFrechetSpace_mvPowerSeries_real`,
  `mvPowerSeriesContinuousLinearEquivPi`, `isFrechetSpace_pi_finsupp`,
  `isFrechetSpace_pi_finsupp_complex`.
* Subsection 2.2, lines 275–286: `powerSeriesPolyPairing`, `powerSeriesPolyPairing_eq_finsum`,
  `powerSeriesPolyPairingBilinear`, `powerSeriesPolyPairing_eq_zero_iff_left`,
  `powerSeriesPolyPairing_eq_zero_iff_right`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00967

open Filter Set Topology TopologicalSpace
open scoped BigOperators MvPowerSeries.WithPiTopology NNReal

section MultiIndexFinset

/-- The finite set of multi-indices $\alpha \in \mathrm{Fin}\;n \to_0 \mathbb{N}$ of total degree
$\lvert\alpha\rvert = \sum_i \alpha_i \le d$. -/
def multiIndexIic (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin n ↦ Finset.Iic d).map
    Finsupp.equivFunOnFinite.symm.toEmbedding).filter fun α ↦ (α.sum fun _ k ↦ k) ≤ d

/-- Definitional expansion of `multiIndexIic`. -/
theorem multiIndexIic_def (n d : ℕ) :
    multiIndexIic n d =
      ((Fintype.piFinset fun _ : Fin n ↦ Finset.Iic d).map
        Finsupp.equivFunOnFinite.symm.toEmbedding).filter fun α ↦ (α.sum fun _ k ↦ k) ≤ d := by
  rfl

@[simp, grind =]
theorem mem_multiIndexIic_iff {n d : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ multiIndexIic n d ↔ (α.sum fun _ k ↦ k) ≤ d := by
  simp only [multiIndexIic, Finset.mem_filter, Finset.mem_map, Fintype.mem_piFinset,
    Finset.mem_Iic, Function.Embedding.coeFn_mk]
  refine ⟨fun h ↦ h.2,
    fun hd ↦ ⟨⟨⇑α, fun i ↦ ?_, Finsupp.equivFunOnFinite.symm_apply_apply α⟩, hd⟩⟩
  by_cases hi : α i = 0
  · rw [hi]; exact Nat.zero_le d
  · exact (Finset.single_le_sum (f := fun j ↦ α j) (fun _ _ ↦ Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hi)).trans hd

/-- Coercion of `multiIndexIic n d` to `Set (Fin n →₀ ℕ)` as the sublevel set of total degree. -/
theorem coe_multiIndexIic (n d : ℕ) :
    (multiIndexIic n d : Set (Fin n →₀ ℕ)) = {α : Fin n →₀ ℕ | (α.sum fun _ k ↦ k) ≤ d} := by
  ext α; simp

/-- `multiIndexIic n d` is nonempty for all $n, d \in \mathbb{N}$ since it contains $0$. -/
theorem multiIndexIic_nonempty (n d : ℕ) : (multiIndexIic n d).Nonempty := ⟨0, by simp⟩

/-- `multiIndexIic n` is monotone in the degree bound $d$. -/
theorem multiIndexIic_mono {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    multiIndexIic n d₁ ⊆ multiIndexIic n d₂ := fun _ hα ↦
  mem_multiIndexIic_iff.mpr ((mem_multiIndexIic_iff.mp hα).trans h)

end MultiIndexFinset

section TruncSeminormsAndFrechet

/-- The degree-$d$ truncation seminorm
$p_d(f) = \sup_{\lvert\alpha\rvert \le d} \lVert c_\alpha\rVert$ on
$\mathbb{K}[[x_1, \dots, x_n]]$ over any normed field $\mathbb{K}$. -/
def mvPowerSeriesTruncSeminorm (𝕜 : Type*) [NormedField 𝕜] (n d : ℕ) :
    Seminorm 𝕜 (MvPowerSeries (Fin n) 𝕜) :=
  (multiIndexIic n d).sup' (multiIndexIic_nonempty n d) fun α ↦
    (normSeminorm 𝕜 𝕜).comp (MvPowerSeries.coeff α)

/-- Definitional expansion of `mvPowerSeriesTruncSeminorm`. -/
theorem mvPowerSeriesTruncSeminorm_def (𝕜 : Type*) [NormedField 𝕜] (n d : ℕ) :
    mvPowerSeriesTruncSeminorm 𝕜 n d =
      (multiIndexIic n d).sup' (multiIndexIic_nonempty n d) fun α ↦
        (normSeminorm 𝕜 𝕜).comp (MvPowerSeries.coeff α) := by rfl

@[simp, grind =]
theorem mvPowerSeriesTruncSeminorm_apply {𝕜 : Type*} [NormedField 𝕜] (n d : ℕ)
    (f : MvPowerSeries (Fin n) 𝕜) :
    mvPowerSeriesTruncSeminorm 𝕜 n d f =
      (multiIndexIic n d).sup' (multiIndexIic_nonempty n d)
        fun α ↦ ‖MvPowerSeries.coeff α f‖ :=
  Finset.apply_sup'_eq_sup'_comp (s := multiIndexIic n d) (H := multiIndexIic_nonempty n d)
    (f := fun α : Fin n →₀ ℕ ↦ (normSeminorm 𝕜 𝕜).comp (MvPowerSeries.coeff α))
    (g := fun q : Seminorm 𝕜 (MvPowerSeries (Fin n) 𝕜) ↦ q f) (fun _ _ ↦ rfl)

/-- `mvPowerSeriesTruncSeminorm` equals the supremum `sSup` of $\lVert c_\alpha\rVert$ over
$\{\alpha \mid \lvert\alpha\rvert \le d\}$. -/
theorem mvPowerSeriesTruncSeminorm_eq_sSup {𝕜 : Type*} [NormedField 𝕜] (n d : ℕ)
    (f : MvPowerSeries (Fin n) 𝕜) :
    mvPowerSeriesTruncSeminorm 𝕜 n d f =
      sSup ((fun α : Fin n →₀ ℕ ↦ ‖MvPowerSeries.coeff α f‖) ''
        {α : Fin n →₀ ℕ | (α.sum fun _ k ↦ k) ≤ d}) := by
  rw [mvPowerSeriesTruncSeminorm_apply, Finset.sup'_eq_csSup_image, coe_multiIndexIic]

/-- Each coefficient norm $\lVert c_\alpha\rVert$ with $\lvert\alpha\rvert \le d$ is bounded by
`mvPowerSeriesTruncSeminorm 𝕜 n d f`. -/
theorem norm_coeff_le_mvPowerSeriesTruncSeminorm {𝕜 : Type*} [NormedField 𝕜] {n d : ℕ}
    {α : Fin n →₀ ℕ} (hα : (α.sum fun _ k ↦ k) ≤ d) (f : MvPowerSeries (Fin n) 𝕜) :
    ‖MvPowerSeries.coeff α f‖ ≤ mvPowerSeriesTruncSeminorm 𝕜 n d f := by
  rw [mvPowerSeriesTruncSeminorm_apply]
  exact Finset.le_sup' (f := fun β ↦ ‖MvPowerSeries.coeff β f‖) (mem_multiIndexIic_iff.mpr hα)

/-- The seminorms `mvPowerSeriesTruncSeminorm 𝕜 n d` are monotone nondecreasing in $d$. -/
theorem monotone_mvPowerSeriesTruncSeminorm (𝕜 : Type*) [NormedField 𝕜] (n : ℕ) :
    Monotone (mvPowerSeriesTruncSeminorm 𝕜 n) := fun d₁ _ hd f ↦ by
  rw [mvPowerSeriesTruncSeminorm_apply, mvPowerSeriesTruncSeminorm_apply]
  exact Finset.sup'_mono (fun α ↦ ‖MvPowerSeries.coeff α f‖) (multiIndexIic_mono hd)
    (multiIndexIic_nonempty n d₁)

/-- The degree-$d$ truncation seminorm
$p_d(f) = \sup_{\lvert\alpha\rvert \le d} \lvert c_\alpha\rvert$ on complex multivariate formal
power series $\mathbb{C}[[x_1, \dots, x_n]]$. -/
def mvPowerSeriesSeminorm (n d : ℕ) : Seminorm ℂ (MvPowerSeries (Fin n) ℂ) :=
  mvPowerSeriesTruncSeminorm ℂ n d

/-- Definitional expansion of `mvPowerSeriesSeminorm`. -/
theorem mvPowerSeriesSeminorm_def (n d : ℕ) :
    mvPowerSeriesSeminorm n d = mvPowerSeriesTruncSeminorm ℂ n d := by rfl

@[simp, grind =]
theorem mvPowerSeriesSeminorm_apply (n d : ℕ) (f : MvPowerSeries (Fin n) ℂ) :
    mvPowerSeriesSeminorm n d f =
      (multiIndexIic n d).sup' (multiIndexIic_nonempty n d)
        fun α ↦ ‖MvPowerSeries.coeff α f‖ :=
  mvPowerSeriesTruncSeminorm_apply n d f

/-- Equality of `mvPowerSeriesSeminorm n d f` with `sSup` over
$\{\alpha \mid \lvert\alpha\rvert \le d\}$. -/
theorem mvPowerSeriesSeminorm_eq_sSup (n d : ℕ) (f : MvPowerSeries (Fin n) ℂ) :
    mvPowerSeriesSeminorm n d f =
      sSup ((fun α : Fin n →₀ ℕ ↦ ‖MvPowerSeries.coeff α f‖) ''
        {α : Fin n →₀ ℕ | (α.sum fun _ k ↦ k) ≤ d}) :=
  mvPowerSeriesTruncSeminorm_eq_sSup n d f

/-- Each truncation seminorm `mvPowerSeriesTruncSeminorm 𝕜 n d` is continuous for the
coefficientwise product topology on `MvPowerSeries (Fin n) 𝕜`. -/
theorem continuous_mvPowerSeriesTruncSeminorm (𝕜 : Type*) [NormedField 𝕜] (n d : ℕ) :
    Continuous (mvPowerSeriesTruncSeminorm 𝕜 n d) := by
  have hfun : ⇑(mvPowerSeriesTruncSeminorm 𝕜 n d) =
      fun f : MvPowerSeries (Fin n) 𝕜 ↦ (multiIndexIic n d).sup' (multiIndexIic_nonempty n d)
        fun α ↦ ‖MvPowerSeries.coeff α f‖ := funext (mvPowerSeriesTruncSeminorm_apply n d)
  rw [hfun]
  exact Continuous.finset_sup'_apply (multiIndexIic_nonempty n d) fun α _ ↦
    continuous_norm.comp (MvPowerSeries.WithPiTopology.continuous_coeff 𝕜 α)

/-- Each complex truncation seminorm `mvPowerSeriesSeminorm n d` is continuous on
`MvPowerSeries (Fin n) ℂ`. -/
theorem continuous_mvPowerSeriesSeminorm (n d : ℕ) :
    Continuous (mvPowerSeriesSeminorm n d) :=
  continuous_mvPowerSeriesTruncSeminorm ℂ n d

/-- The countable family of degree-truncation seminorms `mvPowerSeriesTruncSeminorm 𝕜 n` generates
the product topology on `MvPowerSeries (Fin n) 𝕜`. -/
theorem withSeminorms_mvPowerSeriesTruncSeminorm (𝕜 : Type*) [NormedField 𝕜] (n : ℕ) :
    WithSeminorms (mvPowerSeriesTruncSeminorm 𝕜 n) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm (le_iInf fun d ↦ ?_) ?_
  · rw [← Filter.tendsto_iff_comap]
    exact (continuous_mvPowerSeriesTruncSeminorm 𝕜 n d).tendsto' 0 0 (map_zero _)
  · change _ ≤ nhds (0 : (Fin n →₀ ℕ) → 𝕜)
    rw [nhds_pi, Filter.pi]
    refine le_iInf fun α ↦ ?_
    let d : ℕ := α.sum fun _ k ↦ k
    refine iInf_le_of_le d ?_
    rintro U ⟨t, ht, htU⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
    refine Filter.mem_of_superset
      (Filter.preimage_mem_comap (Metric.ball_mem_nhds (0 : ℝ) hε)) fun f hf ↦ htU ?_
    have hf' : mvPowerSeriesTruncSeminorm 𝕜 n d f < ε := by
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right,
        Real.norm_of_nonneg (apply_nonneg _ _)] at hf
      exact hf
    refine hball ?_
    change dist (MvPowerSeries.coeff α f) 0 < ε
    rw [dist_zero_right]
    exact (norm_coeff_le_mvPowerSeriesTruncSeminorm le_rfl f).trans_lt hf'

/-- The countable family `mvPowerSeriesSeminorm n` generates the topology on
`MvPowerSeries (Fin n) ℂ`. -/
theorem withSeminorms_mvPowerSeriesSeminorm (n : ℕ) :
    WithSeminorms (mvPowerSeriesSeminorm n) :=
  withSeminorms_mvPowerSeriesTruncSeminorm ℂ n

/-- Formal power series `MvPowerSeries (Fin n) 𝕜` over any `[RCLike 𝕜]` (in particular `ℂ` and
`ℝ`) form a Fréchet space. -/
scoped instance isFrechetSpace_mvPowerSeries (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    IsFrechetSpace 𝕜 (MvPowerSeries (Fin n) 𝕜) :=
  IsFrechetSpace.of_withSeminorms (withSeminorms_mvPowerSeriesTruncSeminorm 𝕜 n)

/-- Complex formal power series `MvPowerSeries (Fin n) ℂ` form a Fréchet space. -/
theorem isFrechetSpace_mvPowerSeries_complex (n : ℕ) :
    IsFrechetSpace ℂ (MvPowerSeries (Fin n) ℂ) := inferInstance

/-- Real formal power series `MvPowerSeries (Fin n) ℝ` form a Fréchet space. -/
theorem isFrechetSpace_mvPowerSeries_real (n : ℕ) :
    IsFrechetSpace ℝ (MvPowerSeries (Fin n) ℝ) := inferInstance

/-- Canonical topological linear isomorphism $\mathbb{K}[[x_1,\dots,x_n]] \simeq_L
\mathbb{K}^{\mathbb{N}_0^n}$ between multivariate formal power series and multi-index sequences. -/
def mvPowerSeriesContinuousLinearEquivPi (n : ℕ) (𝕜 : Type*) [Semiring 𝕜] [TopologicalSpace 𝕜] :
    MvPowerSeries (Fin n) 𝕜 ≃L[𝕜] ((Fin n →₀ ℕ) → 𝕜) where
  toFun f α := MvPowerSeries.coeff α f
  invFun c := c
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun α ↦ MvPowerSeries.WithPiTopology.continuous_coeff 𝕜 α
  continuous_invFun := continuous_id

/-- Underlying function of `mvPowerSeriesContinuousLinearEquivPi`. -/
theorem mvPowerSeriesContinuousLinearEquivPi_def (n : ℕ) (𝕜 : Type*) [Semiring 𝕜]
    [TopologicalSpace 𝕜] (f : MvPowerSeries (Fin n) 𝕜) :
    mvPowerSeriesContinuousLinearEquivPi n 𝕜 f = fun α ↦ MvPowerSeries.coeff α f := by rfl

@[simp, grind =]
theorem mvPowerSeriesContinuousLinearEquivPi_apply {n : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    [TopologicalSpace 𝕜] (f : MvPowerSeries (Fin n) 𝕜) (α : Fin n →₀ ℕ) :
    mvPowerSeriesContinuousLinearEquivPi n 𝕜 f α = MvPowerSeries.coeff α f := by rfl

@[simp, grind =]
theorem mvPowerSeriesContinuousLinearEquivPi_symm_apply {n : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    [TopologicalSpace 𝕜] (c : (Fin n →₀ ℕ) → 𝕜) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α ((mvPowerSeriesContinuousLinearEquivPi n 𝕜).symm c) = c α := by rfl

/-- The sequence space `((Fin n →₀ ℕ) → 𝕜)` over any `[RCLike 𝕜]` is a Fréchet space. -/
scoped instance isFrechetSpace_pi_finsupp (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    IsFrechetSpace 𝕜 ((Fin n →₀ ℕ) → 𝕜) :=
  have : Countable (Fin n →₀ ℕ) :=
    Function.Injective.countable (DFunLike.coe_injective (F := Fin n →₀ ℕ))
  IsFrechetSpace.pi (hE := fun _ ↦ IsFrechetSpace.of_normed)

/-- The complex sequence space `((Fin n →₀ ℕ) → ℂ)` is a Fréchet space. -/
theorem isFrechetSpace_pi_finsupp_complex (n : ℕ) :
    IsFrechetSpace ℂ ((Fin n →₀ ℕ) → ℂ) := inferInstance

/-- The real sequence space `((Fin n →₀ ℕ) → ℝ)` is a Fréchet space. -/
theorem isFrechetSpace_pi_finsupp_real (n : ℕ) :
    IsFrechetSpace ℝ ((Fin n →₀ ℕ) → ℝ) := inferInstance

end TruncSeminormsAndFrechet

section Pairing

variable {n : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]

/-- Canonical coefficient pairing $\langle f, p \rangle = \sum_{\alpha} c_\alpha p_\alpha$ between
formal power series $f \in \mathbb{K}[[x_1,\dots,x_n]]$ and polynomials
$p \in \mathbb{K}[x_1,\dots,x_n]$. -/
def powerSeriesPolyPairing (f : MvPowerSeries (Fin n) 𝕜) (p : MvPolynomial (Fin n) 𝕜) : 𝕜 :=
  ∑ α ∈ p.support, MvPowerSeries.coeff α f * p.coeff α

/-- Definitional expansion of `powerSeriesPolyPairing`. -/
theorem powerSeriesPolyPairing_def (f : MvPowerSeries (Fin n) 𝕜)
    (p : MvPolynomial (Fin n) 𝕜) :
    powerSeriesPolyPairing f p = ∑ α ∈ p.support, MvPowerSeries.coeff α f * p.coeff α := by
  rfl

/-- `powerSeriesPolyPairing f p` agrees with the finitely supported sum `∑ᶠ α` over all
multi-indices $\alpha \in \mathrm{Fin}\;n \to_0 \mathbb{N}$. -/
theorem powerSeriesPolyPairing_eq_finsum (f : MvPowerSeries (Fin n) 𝕜)
    (p : MvPolynomial (Fin n) 𝕜) :
    powerSeriesPolyPairing f p = ∑ᶠ α : Fin n →₀ ℕ, MvPowerSeries.coeff α f * p.coeff α := by
  symm
  refine finsum_eq_sum_of_support_subset _ (fun α hα ↦ ?_)
  rw [Function.mem_support] at hα
  exact MvPolynomial.mem_support_iff.mpr fun hp0 ↦ hα (by rw [hp0, mul_zero])

@[simp, grind =]
theorem powerSeriesPolyPairing_monomial (f : MvPowerSeries (Fin n) 𝕜) (α : Fin n →₀ ℕ) (c : 𝕜) :
    powerSeriesPolyPairing f (MvPolynomial.monomial α c) =
      MvPowerSeries.coeff α f * c := by
  rw [powerSeriesPolyPairing_def, Finset.sum_subset MvPolynomial.support_monomial_subset
    (fun β _ hβ ↦ by rw [MvPolynomial.notMem_support_iff.mp hβ, mul_zero])]
  simp

@[simp]
theorem powerSeriesPolyPairing_zero_left (p : MvPolynomial (Fin n) 𝕜) :
    powerSeriesPolyPairing (0 : MvPowerSeries (Fin n) 𝕜) p = 0 := by
  simp [powerSeriesPolyPairing_def]

@[simp]
theorem powerSeriesPolyPairing_zero_right (f : MvPowerSeries (Fin n) 𝕜) :
    powerSeriesPolyPairing f 0 = 0 := by
  simp [powerSeriesPolyPairing_def]

@[simp]
theorem powerSeriesPolyPairing_add_left (f g : MvPowerSeries (Fin n) 𝕜)
    (p : MvPolynomial (Fin n) 𝕜) :
    powerSeriesPolyPairing (f + g) p =
      powerSeriesPolyPairing f p + powerSeriesPolyPairing g p := by
  simp only [powerSeriesPolyPairing_def, map_add, add_mul, Finset.sum_add_distrib]

@[simp]
theorem powerSeriesPolyPairing_smul_left (c : 𝕜) (f : MvPowerSeries (Fin n) 𝕜)
    (p : MvPolynomial (Fin n) 𝕜) :
    powerSeriesPolyPairing (c • f) p = c * powerSeriesPolyPairing f p := by
  simp only [powerSeriesPolyPairing_def, map_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

@[simp]
theorem powerSeriesPolyPairing_add_right (f : MvPowerSeries (Fin n) 𝕜)
    (p q : MvPolynomial (Fin n) 𝕜) :
    powerSeriesPolyPairing f (p + q) =
      powerSeriesPolyPairing f p + powerSeriesPolyPairing f q := by
  let S := p.support ∪ q.support
  have hsub_pq : (p + q).support ⊆ S := MvPolynomial.support_add
  rw [powerSeriesPolyPairing_def, powerSeriesPolyPairing_def, powerSeriesPolyPairing_def,
    Finset.sum_subset (s₂ := S) hsub_pq (fun α _ hα ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero]),
    Finset.sum_subset (s₂ := S) Finset.subset_union_left (fun α _ hα ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero]),
    Finset.sum_subset (s₂ := S) Finset.subset_union_right (fun α _ hα ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero]),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp [mul_add]

@[simp]
theorem powerSeriesPolyPairing_smul_right (c : 𝕜) (f : MvPowerSeries (Fin n) 𝕜)
    (p : MvPolynomial (Fin n) 𝕜) :
    powerSeriesPolyPairing f (c • p) = c * powerSeriesPolyPairing f p := by
  rw [powerSeriesPolyPairing_def, powerSeriesPolyPairing_def,
    Finset.sum_subset MvPolynomial.support_smul (fun α _ hα ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  ring

variable (n 𝕜) in
/-- `powerSeriesPolyPairing` bundled as a $\mathbb{K}$-bilinear map on
$\mathbb{K}[[x_1,\dots,x_n]] \times \mathbb{K}[x_1,\dots,x_n]$. -/
def powerSeriesPolyPairingBilinear :
    MvPowerSeries (Fin n) 𝕜 →ₗ[𝕜] MvPolynomial (Fin n) 𝕜 →ₗ[𝕜] 𝕜 where
  toFun f :=
    { toFun p := powerSeriesPolyPairing f p
      map_add' := powerSeriesPolyPairing_add_right f
      map_smul' c p := by rw [RingHom.id_apply, powerSeriesPolyPairing_smul_right, smul_eq_mul] }
  map_add' f g := LinearMap.ext (powerSeriesPolyPairing_add_left f g)
  map_smul' c f := LinearMap.ext fun p ↦ by
    rw [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul]
    exact powerSeriesPolyPairing_smul_left c f p

/-- Underlying function of `powerSeriesPolyPairingBilinear n 𝕜 f`. -/
theorem powerSeriesPolyPairingBilinear_def (f : MvPowerSeries (Fin n) 𝕜) :
    ⇑(powerSeriesPolyPairingBilinear n 𝕜 f) = powerSeriesPolyPairing f := by rfl

@[simp, grind =]
theorem powerSeriesPolyPairingBilinear_apply (f : MvPowerSeries (Fin n) 𝕜)
    (p : MvPolynomial (Fin n) 𝕜) :
    powerSeriesPolyPairingBilinear n 𝕜 f p = powerSeriesPolyPairing f p := by rfl

/-- Left nondegeneracy of `powerSeriesPolyPairing`: $\langle f, p \rangle = 0$ for all polynomials
$p$ if and only if $f = 0$. -/
theorem powerSeriesPolyPairing_eq_zero_iff_left {f : MvPowerSeries (Fin n) 𝕜} :
    (∀ p : MvPolynomial (Fin n) 𝕜, powerSeriesPolyPairing f p = 0) ↔ f = 0 := by
  refine ⟨fun h ↦ MvPowerSeries.ext fun α ↦ ?_, fun hf p ↦ by simp [hf]⟩
  have hα := h (MvPolynomial.monomial α 1)
  rwa [powerSeriesPolyPairing_monomial, mul_one] at hα

/-- Right nondegeneracy of `powerSeriesPolyPairing`: $\langle f, p \rangle = 0$ for all formal power
series $f$ if and only if $p = 0$. -/
theorem powerSeriesPolyPairing_eq_zero_iff_right {p : MvPolynomial (Fin n) 𝕜} :
    (∀ f : MvPowerSeries (Fin n) 𝕜, powerSeriesPolyPairing f p = 0) ↔ p = 0 := by
  refine ⟨fun h ↦ MvPolynomial.ext p 0 fun α ↦ ?_, fun hp f ↦ by simp [hp]⟩
  have hα := h (MvPowerSeries.monomial α 1)
  rw [powerSeriesPolyPairing_def] at hα
  by_cases hmem : α ∈ p.support
  · rw [Finset.sum_eq_single α
      (fun β _ hβα ↦ by simp [MvPowerSeries.coeff_monomial, hβα])
      (fun hnot ↦ (hnot hmem).elim), MvPowerSeries.coeff_monomial_same, one_mul] at hα
    simpa using hα
  · simpa using MvPolynomial.notMem_support_iff.mp hmem

end Pairing

end Papers.arxiv_2602_00967
