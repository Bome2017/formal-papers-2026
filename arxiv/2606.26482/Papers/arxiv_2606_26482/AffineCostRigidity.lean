module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songyan Luo, Yunxin Zhang, "Minkowski-Type
   Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to Domain
   Adaptation", arXiv:2606.26482v1, https://arxiv.org/abs/2606.26482. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2606_26482.AffineCostCharacterization
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.OptimalTransport.Cost.BoundedBelow
import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
import TauCeti.MeasureTheory.OptimalTransport.Duality.SchachermayerTeichmann
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Sufficiency, Uniqueness, Cross-Coupling Rigidity, and Location-Scale Families

This module completes the formalization of Theorem 5.4 and Remarks 5.7–5.8 from Luo and Zhang,
*Minkowski-Type Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to
Domain Adaptation* (`arXiv:2606.26482v1`, `2026-06-25`), proved entirely under standard Lean axioms.

## Main results

- **Theorem 5.4(ii) (Sufficiency and Uniqueness)**:
  - `Papers.«arxiv-2606.26482».isBddBelowOptimalTransportMap_of_separable_convex`: for any
    separable convex translation-invariant cost `c̃(z) = ∑ i, c_i((Qᵀ z)_i)` (even without `C²`
    regularity) and any SPD matrix `A = Q * diagonal d * Qᵀ` (`0 < d i`), `T_{A, b}` is a
    bounded-below optimal transport map.
  - `Papers.«arxiv-2606.26482».isUniqueBddBelowOptimalTransportMap_of_separable_strictConvex`:
    if each `c_i` is strictly convex and differentiable, `μ ≪ volume`, and the standing
    upper-semicontinuous split lower bound has finite optimal cost, then `T_{A, b}` is the unique
    bounded-below optimal transport map (`μ`-a.e.).
- **Theorem 5.4(iii) (Cross-Coupling and Quadratic Costs)**:
  - `Papers.«arxiv-2606.26482».cross_coupling_quadratic_of_offDiag_ne_zero`: an additional SPD
    matrix `Abar` optimal for all translations whose `Q`-basis representation `Qᵀ Abar Q` has a
    nonzero `(i, j)` entry (`i ≠ j`) forces `c_i` and `c_j` to be quadratic with a shared
    nonnegative second derivative `κ ≥ 0`.
- **Remark 5.7 (Rigidity to Squared Euclidean Distance)**:
  - `Papers.«arxiv-2606.26482».offDiagCouplingGraph`,
    `Papers.«arxiv-2606.26482».quadratic_euclidean_of_connected_offDiagGraph`: connectivity of the
    off-diagonal coupling graph forces `c̃(z) = (κ / 2) * ‖z‖² + ⟪b₁, z⟫ + b₂` with `κ ≥ 0`.
- **Remark 5.8 (Location-Scale Families and Non-Vacuity)**:
  - `integrableSplitLowerBound_of_nonneg_cost`,
    `isUniqueBddBelowOptimalTransportMap_sq_norm_of_mem_spdLocationScaleFamily`,
    `isBddBelowOptimalTransportMap_of_mem_diagLocationScaleFamily`,
    `isUniqueBddBelowOptimalTransportMap_of_mem_diagLocationScaleFamily`,
    `nonvacuous_thm54_fin2_stdGaussian`.

## Source correspondence

- `ex_article_my.tex` (`arXiv:2606.26482v1`, `2026-06-25`),
  Theorem 5.4(ii)–(iii) (`\label{thm:cost function}`, Steps 4–5) and Remarks 5.7–5.8.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26482

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

/-! ### 1. Theorem 5.4(ii): Sufficiency and Uniqueness -/

section SufficiencyAndUniqueness

private lemma toEuclideanLin_mul_apply_r {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun ι ℝ).toBasis (EuclideanSpace.basisFun ι ℝ).toBasis,
    LinearMap.comp_apply]

private lemma toEuclideanLin_one_apply_r {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply]

private lemma toEuclideanLin_ofLp_r {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A.toEuclideanLin x).ofLp = A.mulVec x.ofLp := by
  ext i
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma orthogonal_norm_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQQT : Q * Qᵀ = 1) (z : EuclideanSpace ℝ ι) :
    ∑ i, ((Qᵀ.toEuclideanLin z).ofLp i) ^ 2 = ‖z‖ ^ 2 := by
  have h1 : ‖Qᵀ.toEuclideanLin z‖ ^ 2 = ∑ i, ((Qᵀ.toEuclideanLin z).ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  rw [← h1]
  have hinner : ⟪Qᵀ.toEuclideanLin z, Qᵀ.toEuclideanLin z⟫_ℝ = ⟪z, z⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, toEuclideanLin_ofLp_r, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hQQT, Matrix.one_mulVec]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner
  exact hinner

private lemma eigenvectorUnitary_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary

private lemma eigenvectorUnitary_mul_transpose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℝ) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary

/-- One-dimensional submodularity for any convex function `f : ℝ → ℝ`: for `u₁ ≤ u₂` and `v₁ ≤ v₂`,
`f(u₁ - v₁) + f(u₂ - v₂) ≤ f(u₁ - v₂) + f(u₂ - v₁)`. -/
private lemma convex_submodular_oneD {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    f (u₁ - v₁) + f (u₂ - v₂) ≤ f (u₁ - v₂) + f (u₂ - v₁) := by
  set δ : ℝ := (u₂ - u₁) + (v₂ - v₁)
  by_cases hδ : δ = 0
  · have hu' : u₁ = u₂ := by linarith
    have hv' : v₁ = v₂ := by linarith
    subst hu'; subst hv'; rfl
  · have hδ_pos : 0 < δ := lt_of_le_of_ne (by linarith) (Ne.symm hδ)
    set t : ℝ := (v₂ - v₁) / δ
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hδ_pos.le
    have ht1 : 0 ≤ 1 - t := by
      have : t ≤ 1 := (div_le_one hδ_pos).mpr (by linarith)
      linarith
    have h1 := hf.2 (Set.mem_univ (u₁ - v₂)) (Set.mem_univ (u₂ - v₁)) ht1 ht0 (by ring)
    have h2 := hf.2 (Set.mem_univ (u₁ - v₂)) (Set.mem_univ (u₂ - v₁)) ht0 ht1 (by ring)
    have heq1 : (1 - t) • (u₁ - v₂) + t • (u₂ - v₁) = u₁ - v₁ := by
      simp only [smul_eq_mul, t]; field_simp [hδ_pos.ne']; ring
    have heq2 : t • (u₁ - v₂) + (1 - t) • (u₂ - v₁) = u₂ - v₂ := by
      simp only [smul_eq_mul, t]; field_simp [hδ_pos.ne']; ring
    rw [heq1] at h1; rw [heq2] at h2
    simp only [smul_eq_mul] at h1 h2
    linarith

/-- One-dimensional rearrangement / cyclical monotonicity for any convex function `f : ℝ → ℝ`
and comonotone sequences `u, v : Fin m → ℝ`. -/
private lemma sum_convex_sub_le_perm {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ∀ (m : ℕ) (u v : Fin m → ℝ), (∀ i j, u i ≤ u j → v i ≤ v j) →
      ∀ σ : Equiv.Perm (Fin m), ∑ i, f (u i - v i) ≤ ∑ i, f (u i - v (σ i)) := by
  intro m
  induction m with
  | zero => intro _ _ _ _; simp
  | succ m ih =>
    intro u v hmono σ
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
    have hmax : ∀ k : Fin (m + 1), u k ≤ u i₀ := fun k ↦ hi₀ k (Finset.mem_univ k)
    let j₀ : Fin (m + 1) := σ.symm i₀
    let τ : Equiv.Perm (Fin (m + 1)) := σ * Equiv.swap i₀ j₀
    have hτ_fix : τ i₀ = i₀ := by simp [τ, j₀]
    have hτ_le_σ : ∑ k, f (u k - v (τ k)) ≤ ∑ k, f (u k - v (σ k)) := by
      by_cases hij : i₀ = j₀
      · have hτeq : τ = σ := by ext k; simp [τ, hij]
        rw [hτeq]
      · have hsum_diff : ∀ g : Fin (m + 1) → ℝ,
            ∑ k, g k = g i₀ + g j₀ + ∑ k ∈ (Finset.univ.erase i₀).erase j₀, g k := fun g ↦ by
          rw [← Finset.add_sum_erase _ g (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ g (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j₀⟩)]
          ring
        rw [hsum_diff (fun k ↦ f (u k - v (τ k))), hsum_diff (fun k ↦ f (u k - v (σ k)))]
        have htail : ∑ k ∈ (Finset.univ.erase i₀).erase j₀, f (u k - v (τ k)) =
            ∑ k ∈ (Finset.univ.erase i₀).erase j₀, f (u k - v (σ k)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkj : k ≠ j₀ := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [τ, Equiv.swap_apply_of_ne_of_ne hki hkj]
        have hsub := convex_submodular_oneD hf (hmax j₀) (hmono (σ i₀) i₀ (hmax (σ i₀)))
        have hτj : τ j₀ = σ i₀ := by simp [τ]
        have hσj : σ j₀ = i₀ := by simp [j₀]
        rw [hτ_fix, hτj, hσj, htail]; linarith
    -- Restrict `τ` (which fixes `i₀`) to `Fin m` via `i₀.succAbove`.
    have hsurj : ∀ k : Fin m, ∃ j : Fin m, i₀.succAbove j = τ (i₀.succAbove k) := fun k ↦
      Fin.exists_succAbove_eq (fun h ↦ i₀.succAbove_ne k (τ.injective (h.trans hτ_fix.symm)))
    choose f_sub hf_sub using hsurj
    have hf_inj : Function.Injective f_sub := fun a b hab ↦
      i₀.succAbove_right_injective
        (τ.injective ((hf_sub a).symm.trans (by rw [hab]; exact hf_sub b)))
    let τ' : Equiv.Perm (Fin m) :=
      Equiv.ofBijective f_sub (Finite.injective_iff_bijective.mp hf_inj)
    have hτ'_spec : ∀ k : Fin m, i₀.succAbove (τ' k) = τ (i₀.succAbove k) := hf_sub
    have hih := ih (u ∘ i₀.succAbove) (v ∘ i₀.succAbove)
      (fun a b hab ↦ hmono _ _ hab) τ'
    have hsum_split : ∀ g : Fin (m + 1) → ℝ,
        ∑ k, g k = g i₀ + ∑ k : Fin m, g (i₀.succAbove k) := fun g ↦
      Fin.sum_univ_succAbove g i₀
    have h1 : ∑ k, f (u k - v k) ≤ ∑ k, f (u k - v (τ k)) := by
      rw [hsum_split (fun k ↦ f (u k - v k)), hsum_split (fun k ↦ f (u k - v (τ k))), hτ_fix]
      simp only [Function.comp_apply, hτ'_spec] at hih
      linarith
    exact h1.trans hτ_le_σ

/-- The graph of `affineMap A b` is cyclically monotone for any separable convex cost
`c̃(z) = ∑ i, c_i((Qᵀ z)_i)` when `A = Q * diagonal d * Qᵀ` with `0 < d i` and `Qᵀ * Q = 1`. -/
private lemma isCyclicallyMonotone_separable_convex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQTQ : Qᵀ * Q = 1)
    {c : ι → ℝ → ℝ} (hc_conv : ∀ i, ConvexOn ℝ Set.univ (c i))
    {cTilde : EuclideanSpace ℝ ι → ℝ}
    (hcTilde : ∀ z, cTilde z = ∑ i, c i ((Qᵀ.toEuclideanLin z).ofLp i))
    {A : Matrix ι ι ℝ} {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hA : A = Q * Matrix.diagonal d * Qᵀ) (b : EuclideanSpace ℝ ι) :
    IsCyclicallyMonotone (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ cTilde (p.1 - p.2))
      (Set.range fun x ↦ (x, affineMap A b x)) := by
  rw [isCyclicallyMonotone_iff]
  intro m x y hmem σ
  have hy_eq : ∀ k, y k = affineMap A b (x k) := fun k ↦ by
    rcases hmem k with ⟨xk, hpair⟩
    have h1 : xk = x k := congrArg Prod.fst hpair
    have h2 : affineMap A b xk = y k := congrArg Prod.snd hpair
    exact h1 ▸ h2.symm
  have hQ_T : ∀ (z : EuclideanSpace ℝ ι) (i : ι),
      (Qᵀ.toEuclideanLin (affineMap A b z)).ofLp i =
        d i * (Qᵀ.toEuclideanLin z).ofLp i + (Qᵀ.toEuclideanLin b).ofLp i := fun z i ↦ by
    simp only [affineMap_apply, map_add, PiLp.add_apply]
    have hmul : Qᵀ * A = Matrix.diagonal d * Qᵀ := by
      rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQTQ, Matrix.one_mul]
    rw [← toEuclideanLin_mul_apply_r, hmul, toEuclideanLin_mul_apply_r, toEuclideanLin_ofLp_r,
      Matrix.mulVec_diagonal]
  simp_rw [hcTilde]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlin : ∀ k l, (Qᵀ.toEuclideanLin (x k - y l)).ofLp i =
      (Qᵀ.toEuclideanLin (x k)).ofLp i - (Qᵀ.toEuclideanLin (y l)).ofLp i := fun k l ↦ by
    simp [map_sub]
  simp_rw [hlin]
  refine sum_convex_sub_le_perm (hc_conv i) m
    (fun k ↦ (Qᵀ.toEuclideanLin (x k)).ofLp i)
    (fun k ↦ (Qᵀ.toEuclideanLin (y k)).ofLp i) (fun a b hab ↦ ?_) σ
  rw [hy_eq a, hy_eq b, hQ_T, hQ_T]
  nlinarith [hd i]

/-- **Theorem 5.4(ii) (Sufficiency)**: if `c̃(z) = ∑ i, c_i((Qᵀ z)_i)` with orthogonal `Q`
(`Qᵀ * Q = 1`) and convex components `c_i : ℝ → ℝ` (no `C²` regularity needed), then for any SPD
matrix `A = Q * diagonal d * Qᵀ` (`0 < d i`) and any translation `b`, the affine map
`T_{A, b}(x) = A x + b` is a bounded-below optimal transport map between `μ` and `(T_{A, b})_# μ`
whenever an integrable split lower bound exists. -/
theorem isBddBelowOptimalTransportMap_of_separable_convex
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {Q : Matrix ι ι ℝ} (hQTQ : Qᵀ * Q = 1)
    {c : ι → ℝ → ℝ} (hc_conv : ∀ i, ConvexOn ℝ Set.univ (c i))
    {cTilde : EuclideanSpace ℝ ι → ℝ}
    (hcTilde : ∀ z, cTilde z = ∑ i, c i ((Qᵀ.toEuclideanLin z).ofLp i))
    {A : Matrix ι ι ℝ} {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hA : A = Q * Matrix.diagonal d * Qᵀ) (b : EuclideanSpace ℝ ι)
    (h : IntegrableSplitLowerBound (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
      (μ.map (affineMap A b))) :
    IsBddBelowOptimalTransportMap (fun p ↦ cTilde (p.1 - p.2)) μ
      (μ.map (affineMap A b)) (affineMap A b) := by
  set T := affineMap A b
  have hT_cont : Continuous T := by dsimp only [T]; rw [affineMap_def]; fun_prop
  have hT_law : HasLaw T (μ.map T) μ := ⟨hT_cont.measurable.aemeasurable, rfl⟩
  have hν_prob : IsProbabilityMeasure (μ.map T) :=
    ⟨by rw [Measure.map_apply hT_cont.measurable MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
  have hcTilde_cont : Continuous cTilde := by
    rw [show cTilde = fun z ↦ ∑ i, c i ((Qᵀ.toEuclideanLin z).ofLp i) from funext hcTilde]
    have hterm : ∀ i : ι, Continuous fun z : EuclideanSpace ℝ ι ↦
        c i ((Qᵀ.toEuclideanLin z).ofLp i) := fun i ↦
      (continuousOn_univ.mp (by simpa [interior_univ] using (hc_conv i).continuousOn_interior)).comp
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          Qᵀ.toEuclideanLin.toContinuousLinearMap.continuous)
    refine Finset.induction_on Finset.univ
      (by simp only [Finset.sum_empty]; exact continuous_const) fun a s ha hs ↦ ?_
    have hadd : Continuous fun z : EuclideanSpace ℝ ι ↦
        c a ((Qᵀ.toEuclideanLin z).ofLp a) + ∑ i ∈ s, c i ((Qᵀ.toEuclideanLin z).ofLp i) :=
      (hterm a).add hs
    simpa only [Finset.sum_insert ha] using hadd
  -- Replace `h.fst`, `h.snd` by measurable versions agreeing a.e., so Schachermayer–Teichmann
  -- applies without requiring `Measurable h.fst` or `UpperSemicontinuous h.fst`.
  let u_m : EuclideanSpace ℝ ι → ℝ := h.integrable_fst.aestronglyMeasurable.mk h.fst
  let v_m : EuclideanSpace ℝ ι → ℝ := h.integrable_snd.aestronglyMeasurable.mk h.snd
  have hu_meas : Measurable u_m := h.integrable_fst.aestronglyMeasurable.measurable_mk
  have hv_meas : Measurable v_m := h.integrable_snd.aestronglyMeasurable.measurable_mk
  have hu_ae : h.fst =ᵐ[μ] u_m := h.integrable_fst.aestronglyMeasurable.ae_eq_mk
  have hv_ae : h.snd =ᵐ[μ.map T] v_m := h.integrable_snd.aestronglyMeasurable.ae_eq_mk
  let r_m : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (cTilde (p.1 - p.2) - u_m p.1 - v_m p.2)
  have hr_meas : Measurable r_m := ENNReal.measurable_ofReal.comp
    (((hcTilde_cont.comp (continuous_fst.sub continuous_snd)).measurable.sub
      (hu_meas.comp measurable_fst)).sub (hv_meas.comp measurable_snd))
  have hr_ne_top : ∀ p, r_m p ≠ ∞ := fun _ ↦ ENNReal.ofReal_ne_top
  have hres_eq_ofReal : ∀ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      h.residual p = ENNReal.ofReal (cTilde (p.1 - p.2) - h.fst p.1 - h.snd p.2) := fun p ↦ by
    rw [IntegrableSplitLowerBound.residual_def, show ((cTilde (p.1 - p.2) : EReal) -
      ((h.fst p.1 + h.snd p.2 : ℝ) : EReal)) =
      ((cTilde (p.1 - p.2) - h.fst p.1 - h.snd p.2 : ℝ) : EReal) by
      rw [← EReal.coe_sub]; congr 1; ring]
    rfl
  have hlint_eq : ∀ {π : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)},
      IsCoupling π μ (μ.map T) → ∫⁻ p, h.residual p ∂π = ∫⁻ p, r_m p ∂π := fun {π} hπ ↦ by
    refine lintegral_congr_ae ?_
    have h1 : ∀ᵐ p ∂π, h.fst p.1 = u_m p.1 :=
      hπ.measurePreserving_fst.quasiMeasurePreserving.ae hu_ae
    have h2 : ∀ᵐ p ∂π, h.snd p.2 = v_m p.2 :=
      hπ.measurePreserving_snd.quasiMeasurePreserving.ae hv_ae
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hres_eq_ofReal, hp1, hp2]
  -- Build a cyclically monotone set `S` for `r_m` on which `graphPlan T μ` is concentrated.
  let S : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    {p | p.2 = T p.1 ∧ h.fst p.1 = u_m p.1 ∧ h.snd p.2 = v_m p.2}
  have hCM_real := isCyclicallyMonotone_separable_convex hQTQ hc_conv hcTilde hd hA b
  have hCM_S : IsCyclicallyMonotone r_m S := by
    rw [isCyclicallyMonotone_iff]
    intro m x y hmem σ
    have hnonneg : ∀ k l, 0 ≤ cTilde (x k - y l) - u_m (x k) - v_m (y l) := fun k l ↦ by
      rw [← (hmem k).2.1, ← (hmem l).2.2]
      linarith [EReal.coe_le_coe_iff.mp (h.le_cost (x k) (y l))]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hnonneg k k),
      ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hnonneg k (σ k))]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Finset.sum_sub_distrib]
    rw [Equiv.sum_comp σ (fun k ↦ v_m (y k))]
    have hle := hCM_real.sum_le m x y (fun k ↦ ⟨x k, Prod.ext rfl (hmem k).1.symm⟩) σ
    linarith
  have hgraph_S : ∀ᵐ p ∂(graphPlan T μ), p ∈ S := by
    have hpair_meas : Measurable (fun x : EuclideanSpace ℝ ι ↦ (x, T x)) :=
      measurable_id.prodMk hT_cont.measurable
    have h1 : ∀ᵐ p ∂(graphPlan T μ), h.fst p.1 = u_m p.1 :=
      (isCoupling_graphPlan hT_law).measurePreserving_fst.quasiMeasurePreserving.ae hu_ae
    have h2 : ∀ᵐ p ∂(graphPlan T μ), h.snd p.2 = v_m p.2 :=
      (isCoupling_graphPlan hT_law).measurePreserving_snd.quasiMeasurePreserving.ae hv_ae
    have h3 : ∀ᵐ p ∂(graphPlan T μ), p.2 = T p.1 := by
      have hclosed : IsClosed {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι | p.2 = T p.1} :=
        isClosed_eq continuous_snd (hT_cont.comp continuous_fst)
      rw [graphPlan_def, ae_map_iff hpair_meas.aemeasurable hclosed.measurableSet]
      exact Filter.Eventually.of_forall fun _ ↦ rfl
    filter_upwards [h3, h1, h2] with p hp3 hp1 hp2
    exact ⟨hp3, hp1, hp2⟩
  have hopt_rm : IsOptimalCoupling r_m (graphPlan T μ) μ (μ.map T) :=
    (isCoupling_graphPlan hT_law).isOptimalCoupling_of_isCyclicallyMonotone hr_meas hr_ne_top
      hCM_S hgraph_S
  rw [isBddBelowOptimalTransportMap_iff_of_lowerBound h]
  refine ⟨hT_law, le_antisymm ?_ (transportCostBddBelow_le (isCoupling_graphPlan hT_law) h)⟩
  refine le_transportCostBddBelow h fun π hπ ↦ ?_
  rw [planCostBddBelow_def, planCostBddBelow_def, hlint_eq (isCoupling_graphPlan hT_law),
    hlint_eq hπ]
  have hle : ∫⁻ p, r_m p ∂(graphPlan T μ) ≤ ∫⁻ p, r_m p ∂π := by
    rw [hopt_rm.lintegral_eq]; exact transportCost_le_lintegral hπ r_m
  exact add_le_add (add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle) le_rfl) le_rfl

/-- At any Lebesgue density point `x` of a set `G` in `EuclideanSpace ℝ ι` (`Nonempty ι`), every
unit direction `v` can be approximated arbitrarily closely by secants `r⁻¹ • (x' - x)` with
`x' ∈ G` and arbitrarily small `r > 0`. -/
private lemma exists_secant_of_density_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {G : Set (EuclideanSpace ℝ ι)} {x : EuclideanSpace ℝ ι}
    (hdens : Tendsto (fun r : ℝ ↦
        volume (G ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
      (𝓝[>] 0) (𝓝 1))
    {v : EuclideanSpace ℝ ι} (hv : ‖v‖ = 1) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ ∃ x' ∈ G, ‖r⁻¹ • (x' - x) - v‖ < ε := by
  classical
  have : Nontrivial (EuclideanSpace ℝ ι) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨0, EuclideanSpace.single i₀ (1 : ℝ), fun h ↦ by
      have := congrArg (fun w : EuclideanSpace ℝ ι ↦ w.ofLp i₀) h; simp at this⟩
  set ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hratio_pos : (0 : ℝ) < (ε' / (1 + ε')) ^ Module.finrank ℝ (EuclideanSpace ℝ ι) := by
    positivity
  have hratio_lt1 : ENNReal.ofReal (1 - (ε' / (1 + ε')) ^ Module.finrank ℝ (EuclideanSpace ℝ ι)) <
      (1 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  have hev := hdens.eventually (Ioi_mem_nhds hratio_lt1)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hev
  let R : ℝ := min (r₀ / 2) (δ / 2)
  have hR_pos : 0 < R := lt_min (by positivity) (by positivity)
  have hR_lt_r₀ : R < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
  have hR_lt_δ : R < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have hgt : ENNReal.ofReal (1 - (ε' / (1 + ε')) ^ Module.finrank ℝ (EuclideanSpace ℝ ι)) <
      volume (G ∩ Metric.closedBall x R) / volume (Metric.closedBall x R) :=
    hr₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hR_pos]; exact hR_lt_r₀) hR_pos
  let r : ℝ := R / (1 + ε')
  have hr_pos : 0 < r := div_pos hR_pos (by linarith)
  have hr_lt_δ : r < δ := lt_of_lt_of_le (div_lt_self hR_pos (by linarith)) hR_lt_δ.le
  let B_sub : Set (EuclideanSpace ℝ ι) := Metric.ball (x + r • v) (ε' * r)
  have hB_sub_le : B_sub ⊆ Metric.closedBall x R := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : ‖y - (x + r • v)‖ < ε' * r := by
      simpa [B_sub, Metric.mem_ball, dist_eq_norm] using hy
    have htri : ‖y - x‖ ≤ ‖y - (x + r • v)‖ + ‖r • v‖ := by
      rw [show y - x = (y - (x + r • v)) + r • v by abel]; exact norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hv, mul_one] at htri
    have heq : ε' * r + r = R := by dsimp [r]; field_simp [(by linarith : 1 + ε' ≠ 0)]; ring
    linarith
  have hvol_R_pos : 0 < volume (Metric.closedBall x R) :=
    lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hR_pos⟩)
      (measure_mono Metric.ball_subset_closedBall)
  have hvol_R_ne_top : volume (Metric.closedBall x R) ≠ ∞ := measure_closedBall_lt_top.ne
  have hvol_sub_eq : volume B_sub =
      ENNReal.ofReal ((ε' / (1 + ε')) ^ Module.finrank ℝ (EuclideanSpace ℝ ι)) *
        volume (Metric.closedBall x R) := by
    rw [Measure.addHaar_ball_of_pos volume (x + r • v) (mul_pos hε'_pos hr_pos),
      Measure.addHaar_closedBall volume x hR_pos.le, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2; rw [← mul_pow]; congr 1; dsimp [r]; field_simp [(by linarith : 1 + ε' ≠ 0)]
  have hne : (G ∩ B_sub).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint (G ∩ Metric.closedBall x R) B_sub :=
      Set.disjoint_iff.mpr fun y ⟨hyG, hyB⟩ ↦ hemp ▸ ⟨hyG.1, hyB⟩
    have hadd : volume (G ∩ Metric.closedBall x R) + volume B_sub ≤
        volume (Metric.closedBall x R) := by
      rw [← measure_union hdisj Metric.isOpen_ball.measurableSet]
      exact measure_mono (Set.union_subset Set.inter_subset_right hB_sub_le)
    have hdiv_le : volume (G ∩ Metric.closedBall x R) / volume (Metric.closedBall x R) +
        ENNReal.ofReal ((ε' / (1 + ε')) ^ Module.finrank ℝ (EuclideanSpace ℝ ι)) ≤ 1 := by
      rw [← ENNReal.mul_le_mul_iff_left hvol_R_pos.ne' hvol_R_ne_top, add_mul,
        ENNReal.div_mul_cancel hvol_R_pos.ne' hvol_R_ne_top, ← hvol_sub_eq, one_mul]
      exact hadd
    have hlt_sum : (1 : ℝ≥0∞) <
        volume (G ∩ Metric.closedBall x R) / volume (Metric.closedBall x R) +
          ENNReal.ofReal ((ε' / (1 + ε')) ^ Module.finrank ℝ (EuclideanSpace ℝ ι)) := by
      have h1_eq : (1 : ℝ≥0∞) =
          ENNReal.ofReal (1 - (ε' / (1 + ε')) ^ Module.finrank ℝ (EuclideanSpace ℝ ι)) +
          ENNReal.ofReal ((ε' / (1 + ε')) ^ Module.finrank ℝ (EuclideanSpace ℝ ι)) := by
        rw [← ENNReal.ofReal_add (by
          have hq : ε' / (1 + ε') ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith [pow_le_one₀ (by positivity) hq (n := Module.finrank ℝ (EuclideanSpace ℝ ι))])
          (by positivity)]
        simp
      rw [h1_eq]; exact ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hgt
    exact not_lt_of_ge hdiv_le hlt_sum
  obtain ⟨x', hx'G, hx'B⟩ := hne
  refine ⟨r, hr_pos, hr_lt_δ, x', hx'G, ?_⟩
  have h1 : ‖x' - (x + r • v)‖ < ε' * r := by
    simpa [B_sub, Metric.mem_ball, dist_eq_norm] using hx'B
  have heq : r⁻¹ • (x' - x) - v = r⁻¹ • (x' - (x + r • v)) := by
    rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ hr_pos.ne']; abel
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
  calc r⁻¹ * ‖x' - (x + r • v)‖ < r⁻¹ * (ε' * r) := by gcongr
    _ = ε' := by field_simp [hr_pos.ne']
    _ ≤ ε := min_le_left _ _

/-- **Theorem 5.4(ii) (Uniqueness)**: under the hypotheses of Theorem 5.4(ii) with strictly convex
differentiable components `c_i`, `μ ≪ volume`, an upper-semicontinuous integrable split lower bound
`h`, and finite optimal transport cost, the affine map `T_{A, b}` is the **unique** bounded-below
optimal transport map (`μ`-a.e.). -/
theorem isUniqueBddBelowOptimalTransportMap_of_separable_strictConvex
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ_ac : μ ≪ volume)
    {Q : Matrix ι ι ℝ} (hQTQ : Qᵀ * Q = 1) (hQQT : Q * Qᵀ = 1)
    {c : ι → ℝ → ℝ} (hc_sconv : ∀ i, StrictConvexOn ℝ Set.univ (c i))
    (hc_diff : ∀ i, Differentiable ℝ (c i))
    {cTilde : EuclideanSpace ℝ ι → ℝ}
    (hcTilde : ∀ z, cTilde z = ∑ i, c i ((Qᵀ.toEuclideanLin z).ofLp i))
    {A : Matrix ι ι ℝ} {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hA : A = Q * Matrix.diagonal d * Qᵀ) (b : EuclideanSpace ℝ ι)
    (h : IntegrableSplitLowerBound (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
      (μ.map (affineMap A b)))
    (hfst_usc : UpperSemicontinuous h.fst) (hsnd_usc : UpperSemicontinuous h.snd)
    (hfin : transportCostBddBelow (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
      (μ.map (affineMap A b)) h < ⊤) :
    IsUniqueBddBelowOptimalTransportMap (fun p ↦ cTilde (p.1 - p.2)) μ
      (μ.map (affineMap A b)) (affineMap A b) := by
  have hc_conv : ∀ i, ConvexOn ℝ Set.univ (c i) := fun i ↦ (hc_sconv i).convexOn
  have hT_opt : IsBddBelowOptimalTransportMap (fun p ↦ cTilde (p.1 - p.2)) μ
      (μ.map (affineMap A b)) (affineMap A b) :=
    isBddBelowOptimalTransportMap_of_separable_convex hQTQ hc_conv hcTilde hd hA b h
  rw [isUniqueBddBelowOptimalTransportMap_iff]
  refine ⟨hT_opt, fun S hS_opt ↦ ?_⟩
  let T := affineMap A b
  let ν := μ.map T
  have hT_cont : Continuous T := by dsimp only [T]; rw [affineMap_def]; fun_prop
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hT_cont.measurable MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
  -- `cTilde` is globally differentiable with explicit directional derivatives along `Q e_i`.
  have hcTilde_fderiv : ∀ z : EuclideanSpace ℝ ι,
      HasFDerivAt cTilde
        (∑ i : ι, deriv (c i) ((Qᵀ.toEuclideanLin z).ofLp i) •
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp Qᵀ.toEuclideanLin.toContinuousLinearMap)) z := by
    intro z
    rw [show cTilde = fun w ↦ ∑ i, c i ((Qᵀ.toEuclideanLin w).ofLp i) from funext hcTilde]
    have hterm : ∀ i : ι, HasFDerivAt (fun w ↦ c i ((Qᵀ.toEuclideanLin w).ofLp i))
        (deriv (c i) ((Qᵀ.toEuclideanLin z).ofLp i) •
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp Qᵀ.toEuclideanLin.toContinuousLinearMap)) z := by
      intro i
      let L : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp Qᵀ.toEuclideanLin.toContinuousLinearMap
      exact (hc_diff i (L z)).hasDerivAt.comp_hasFDerivAt z L.hasFDerivAt
    simpa only [Finset.sum_fn] using HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have hcTilde_cont : Continuous cTilde :=
    continuous_iff_continuousAt.mpr fun z ↦ (hcTilde_fderiv z).continuousAt
  -- Average coupling `π = (1/2) • graphPlan T μ + (1/2) • graphPlan S μ` is optimal for `residual`.
  set πT : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := graphPlan T μ
  set πS : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := graphPlan S μ
  set π : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    (2 : ℝ≥0∞)⁻¹ • πT + (2 : ℝ≥0∞)⁻¹ • πS
  have hπT_coup : IsCoupling πT μ ν := isCoupling_graphPlan hT_opt.hasLaw
  have hπS_coup : IsCoupling πS μ ν := isCoupling_graphPlan hS_opt.hasLaw
  have hhalf_add : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
  have hπ_coup : IsCoupling π μ ν := by
    refine ⟨?_, ?_⟩
    · change π.map Prod.fst = μ
      rw [Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
        Measure.map_smul _ measurable_fst.aemeasurable, hπT_coup.measurePreserving_fst.map_eq,
        hπS_coup.measurePreserving_fst.map_eq, ← add_smul, hhalf_add, one_smul]
    · change π.map Prod.snd = ν
      rw [Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_smul _ measurable_snd.aemeasurable, hπT_coup.measurePreserving_snd.map_eq,
        hπS_coup.measurePreserving_snd.map_eq, ← add_smul, hhalf_add, one_smul]
  have htc_ne_top : transportCost h.residual μ ν ≠ ∞ := fun htop ↦ by
    have h1 := transportCostBddBelow_eq_transportCost_residual_add_integral_add_integral h
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe] at h1
    exact hfin.ne h1
  have hopt_res : ∀ {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
      (hγ : IsCoupling γ μ ν),
      planCostBddBelow γ hγ h = transportCostBddBelow (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ ν h →
      ∫⁻ p, h.residual p ∂γ = transportCost h.residual μ ν := by
    intro γ hγ heq
    rw [planCostBddBelow_def, add_assoc, ← EReal.coe_add,
      transportCostBddBelow_eq_transportCost_residual_add_integral_add_integral h] at heq
    by_cases htop : ∫⁻ p, h.residual p ∂γ = ∞
    · rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe] at heq
      rw [← EReal.coe_ennreal_top, ← ENNReal.ofReal_toReal htc_ne_top, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_add] at heq
      exact absurd heq (EReal.coe_ne_top _).symm
    · rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_toReal htc_ne_top] at heq ⊢
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
        EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
      congr 1; linarith
  have hπT_int : ∫⁻ p, h.residual p ∂πT = transportCost h.residual μ ν :=
    hopt_res hπT_coup (hT_opt.planCostBddBelow_eq h)
  have hπS_int : ∫⁻ p, h.residual p ∂πS = transportCost h.residual μ ν :=
    hopt_res hπS_coup (hS_opt.planCostBddBelow_eq h)
  have hπ_int : ∫⁻ p, h.residual p ∂π = transportCost h.residual μ ν := by
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
      smul_eq_mul, hπT_int, hπS_int, ← add_mul, hhalf_add, one_mul]
  have hπ_opt : IsOptimalCoupling h.residual π μ ν := ⟨hπ_coup, hπ_int⟩
  have hlsc_res : LowerSemicontinuous h.residual := by
    have hlsc_c : LowerSemicontinuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        (cTilde (p.1 - p.2) : EReal)) :=
      ((EReal.continuous_coe_iff.mpr continuous_id).comp
        (hcTilde_cont.comp (continuous_fst.sub continuous_snd))).lowerSemicontinuous
    rw [show h.residual = fun p ↦ ((cTilde (p.1 - p.2) : EReal) -
        ((h.fst p.1 + h.snd p.2 : ℝ) : EReal)).toENNReal from funext h.residual_def]
    exact lowerSemicontinuous_residual h.fst h.snd hlsc_c hfst_usc hsnd_usc
  have hres_ne_top : ∀ p, h.residual p ≠ ∞ := fun p ↦ by
    rw [IntegrableSplitLowerBound.residual_def, show ((cTilde (p.1 - p.2) : EReal) -
      ((h.fst p.1 + h.snd p.2 : ℝ) : EReal)) =
      ((cTilde (p.1 - p.2) - h.fst p.1 - h.snd p.2 : ℝ) : EReal) by
      rw [← EReal.coe_sub]; congr 1; ring]
    exact ENNReal.ofReal_ne_top
  -- Extract a full-measure `h.residual`-cyclically monotone set `Γ` via Schachermayer–Teichmann.
  obtain ⟨Γ, hΓ_meas, hΓ_cm_res, hπΓ⟩ :=
    (hπ_coup.isOptimalCoupling_iff_exists_isCyclicallyMonotone hlsc_res hres_ne_top
      (hπ_int ▸ htc_ne_top)).mp hπ_opt
  have hΓ_cm : IsCyclicallyMonotone (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      cTilde (p.1 - p.2)) Γ := by
    have hres_eq : h.residual =
        fun p ↦ ENNReal.ofReal (cTilde (p.1 - p.2) - h.fst p.1 - h.snd p.2) :=
      funext fun p ↦ by
        rw [IntegrableSplitLowerBound.residual_def, show ((cTilde (p.1 - p.2) : EReal) -
          ((h.fst p.1 + h.snd p.2 : ℝ) : EReal)) =
          ((cTilde (p.1 - p.2) - h.fst p.1 - h.snd p.2 : ℝ) : EReal) by
          rw [← EReal.coe_sub]; congr 1; ring]; rfl
    rw [hres_eq, isCyclicallyMonotone_ofReal_iff (fun p ↦ by
      linarith [EReal.coe_le_coe_iff.mp (h.le_cost p.1 p.2)])] at hΓ_cm_res
    have hshift : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        cTilde (p.1 - p.2) - h.fst p.1 - h.snd p.2) =
        fun p ↦ cTilde (p.1 - p.2) + (-h.fst p.1) + (-h.snd p.2) := funext fun p ↦ by ring
    rw [hshift] at hΓ_cm_res
    exact (isCyclicallyMonotone_add_add_iff (fun p ↦ cTilde (p.1 - p.2)) (fun x ↦ -h.fst x)
      (fun y ↦ -h.snd y)).mp hΓ_cm_res
  -- Both `(x, T x) ∈ Γ` and `(x, S x) ∈ Γ` hold `μ`-a.e.
  have hπTΓ : πT Γᶜ = 0 := by
    have hle : (2 : ℝ≥0∞)⁻¹ * πT Γᶜ ≤ π Γᶜ := by
      simp only [π, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul]; exact le_self_add
    exact (mul_eq_zero.mp (le_antisymm (hle.trans hπΓ.le) zero_le)).resolve_left
      (ENNReal.inv_ne_zero.mpr (by norm_num))
  have hπSΓ : πS Γᶜ = 0 := by
    have hle : (2 : ℝ≥0∞)⁻¹ * πS Γᶜ ≤ π Γᶜ := by
      simp only [π, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul]; exact le_add_self
    exact (mul_eq_zero.mp (le_antisymm (hle.trans hπΓ.le) zero_le)).resolve_left
      (ENNReal.inv_ne_zero.mpr (by norm_num))
  have hT_ae_Γ : ∀ᵐ x ∂μ, (x, T x) ∈ Γ := by
    have hpair : AEMeasurable (fun x ↦ (x, T x)) μ :=
      aemeasurable_id.prodMk hT_opt.hasLaw.aemeasurable
    have h0 : μ ((fun x ↦ (x, T x)) ⁻¹' Γᶜ) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hpair hΓ_meas.compl]
      simpa only [πT, graphPlan_def] using hπTΓ
    exact ae_iff.mpr h0
  have hS_ae_Γ : ∀ᵐ x ∂μ, (x, S x) ∈ Γ := by
    have hpair : AEMeasurable (fun x ↦ (x, S x)) μ :=
      aemeasurable_id.prodMk hS_opt.hasLaw.aemeasurable
    have h0 : μ ((fun x ↦ (x, S x)) ⁻¹' Γᶜ) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hpair hΓ_meas.compl]
      simpa only [πS, graphPlan_def] using hπSΓ
    exact ae_iff.mpr h0
  let S_m : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := hS_opt.hasLaw.aemeasurable.mk S
  have hSm_meas : Measurable S_m := hS_opt.hasLaw.aemeasurable.measurable_mk
  have hSm_ae : S =ᵐ[μ] S_m := hS_opt.hasLaw.aemeasurable.ae_eq_mk
  have hSm_ae_Γ : ∀ᵐ x ∂μ, (x, S_m x) ∈ Γ := by
    filter_upwards [hS_ae_Γ, hSm_ae] with x hx hEq; rwa [← hEq]
  let G : Set (EuclideanSpace ℝ ι) := {x | (x, T x) ∈ Γ ∧ (x, S_m x) ∈ Γ}
  have hG_meas : MeasurableSet G :=
    (hΓ_meas.preimage (measurable_id.prodMk hT_cont.measurable)).inter
      (hΓ_meas.preimage (measurable_id.prodMk hSm_meas))
  have hμG : ∀ᵐ x ∂μ, x ∈ G := by
    filter_upwards [hT_ae_Γ, hSm_ae_Γ] with x hx1 hx2; exact ⟨hx1, hx2⟩
  -- Lebesgue density theorem on `G`: `volume.restrict G`-a.e. `x` is a density point of `G`.
  have hvol_dens : ∀ᵐ x ∂volume.restrict G,
      Tendsto (fun r : ℝ ↦ volume (G ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
        (𝓝[>] 0) (𝓝 1) := by
    have h1 := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (μ := (volume : Measure
      (EuclideanSpace ℝ ι))) G (1 : ℝ)
    filter_upwards [h1] with x hx
    exact hx (fun _ ↦ x) id tendsto_id
      (by filter_upwards [self_mem_nhdsWithin] with r hr; simp [Metric.mem_closedBall, hr.le])
  -- At every density point `x ∈ G`, 2-point cyclical monotonicity forces `S_m x = T x`.
  have hpointwise : ∀ x ∈ G,
      Tendsto (fun r : ℝ ↦ volume (G ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
        (𝓝[>] 0) (𝓝 1) → S_m x = T x := by
    intro x hxG hdens
    set y₁ := T x; set y₂ := S_m x
    set L₁ : EuclideanSpace ℝ ι →L[ℝ] ℝ := fderiv ℝ cTilde (x - y₁)
    set L₂ : EuclideanSpace ℝ ι →L[ℝ] ℝ := fderiv ℝ cTilde (x - y₂)
    have hfd₁ : HasFDerivAt cTilde L₁ (x - y₁) := by
      rw [show L₁ = _ from (hcTilde_fderiv (x - y₁)).fderiv]; exact hcTilde_fderiv (x - y₁)
    have hfd₂ : HasFDerivAt cTilde L₂ (x - y₂) := by
      rw [show L₂ = _ from (hcTilde_fderiv (x - y₂)).fderiv]; exact hcTilde_fderiv (x - y₂)
    set L1A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
      (1 - A).toEuclideanLin.toContinuousLinearMap
    set LA : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := A.toEuclideanLin.toContinuousLinearMap
    have hLHS_o : (fun x' ↦ cTilde (x' - y₂) - cTilde (x - y₂) - L₂ (x' - x)) =o[𝓝 x]
        fun x' ↦ x' - x := by
      have h1 : HasFDerivAt (fun x' ↦ cTilde (x' - y₂)) L₂ x := by
        have htr : HasFDerivAt (fun x' : EuclideanSpace ℝ ι ↦ x' - y₂)
            (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const y₂
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hfd₂.comp x htr
      exact h1.isLittleO
    have hRHS_o : (fun x' ↦ cTilde (x' - T x') - cTilde (x - T x') - L₁ (x' - x)) =o[𝓝 x]
        fun x' ↦ x' - x := by
      have hL1A_eq : ∀ v : EuclideanSpace ℝ ι, L1A v = v - LA v := fun v ↦ by
        simp only [L1A, LA, map_sub, sub_apply, LinearMap.coe_toContinuousLinearMap',
          toEuclideanLin_one_apply_r]
      have hf1 : HasFDerivAt (fun x' ↦ cTilde (x' - T x')) (L₁.comp L1A) x := by
        have hlin : (fun x' : EuclideanSpace ℝ ι ↦ x' - T x') = fun x' ↦ L1A x' - b := by
          funext x'; rw [hL1A_eq]; simp only [T, affineMap_apply, LA,
            LinearMap.coe_toContinuousLinearMap']; abel
        exact hfd₁.comp x (by rw [hlin]; exact L1A.hasFDerivAt.sub_const b)
      have hf2 : HasFDerivAt (fun x' ↦ cTilde (x - T x')) (L₁.comp (-LA)) x := by
        have hlin : (fun x' : EuclideanSpace ℝ ι ↦ x - T x') = fun x' ↦ (x - b) - LA x' := by
          funext x'; simp only [T, affineMap_apply, LA, LinearMap.coe_toContinuousLinearMap']; abel
        exact hfd₁.comp x (by rw [hlin]; exact LA.hasFDerivAt.const_sub (x - b))
      have hdiff := hf1.sub hf2
      rw [show L₁.comp L1A - L₁.comp (-LA) = L₁ by
        ext v; simp only [sub_apply, ContinuousLinearMap.comp_apply, neg_apply, map_neg,
          sub_neg_eq_add, hL1A_eq, map_sub]; ring] at hdiff
      simpa only [Pi.sub_apply, sub_self, sub_zero] using hdiff.isLittleO
    have hineq_unit : ∀ v : EuclideanSpace ℝ ι, ‖v‖ = 1 → L₁ v ≤ L₂ v := by
      intro v hv
      by_contra hlt; push Not at hlt
      set gap : ℝ := L₁ v - L₂ v
      have hgap_pos : 0 < gap := sub_pos.mpr hlt
      set M : ℝ := ‖L₁ - L₂‖ + 1
      have hM_pos : 0 < M := by positivity
      set η : ℝ := min (gap / (8 * M)) (1 / 2)
      have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.mp
        (Asymptotics.isLittleO_iff.mp hLHS_o hη_pos)
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.mp
        (Asymptotics.isLittleO_iff.mp hRHS_o hη_pos)
      let δ : ℝ := min δ₁ δ₂ / 2
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨r, hr_pos, hr_lt, x', hx'G, hsec⟩ :=
        exists_secant_of_density_one hdens hv hη_pos hδ_pos
      have hnorm_sec : ‖r⁻¹ • (x' - x)‖ ≤ 3 / 2 := by
        have htri : ‖r⁻¹ • (x' - x)‖ ≤ ‖r⁻¹ • (x' - x) - v‖ + ‖v‖ := by
          calc ‖r⁻¹ • (x' - x)‖ = ‖(r⁻¹ • (x' - x) - v) + v‖ := by rw [sub_add_cancel]
            _ ≤ ‖r⁻¹ • (x' - x) - v‖ + ‖v‖ := norm_add_le _ _
        linarith [hv, min_le_right (gap / (8 * M)) (1 / 2 : ℝ)]
      have hnorm_diff : ‖x' - x‖ ≤ (3 / 2) * r := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)] at hnorm_sec
        have := mul_le_mul_of_nonneg_left hnorm_sec hr_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul, mul_comm] at this
      have hdist_lt : dist x' x < min δ₁ δ₂ := by
        rw [dist_eq_norm]; dsimp [δ] at hr_lt; linarith
      have ho1 := h1 (lt_of_lt_of_le hdist_lt (min_le_left _ _))
      have ho2 := h2 (lt_of_lt_of_le hdist_lt (min_le_right _ _))
      rw [Real.norm_eq_abs] at ho1 ho2
      have hcm := hΓ_cm.add_le_add_swap hx'G.1 hxG.2
      have hLdiff : (L₁ - L₂) (r⁻¹ • (x' - x)) ≤ 3 * η := by
        have hstep : L₁ (x' - x) - L₂ (x' - x) ≤ 2 * η * ‖x' - x‖ := by
          linarith [(abs_le.mp ho1).2, (abs_le.mp ho2).1]
        have hscale := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hr_pos.le)
        have hleft : r⁻¹ * (L₁ (x' - x) - L₂ (x' - x)) = (L₁ - L₂) (r⁻¹ • (x' - x)) := by
          simp [sub_apply, map_smul, smul_eq_mul, mul_sub]
        rw [hleft] at hscale
        calc (L₁ - L₂) (r⁻¹ • (x' - x)) ≤ r⁻¹ * (2 * η * ‖x' - x‖) := hscale
          _ ≤ r⁻¹ * (2 * η * ((3 / 2) * r)) := by gcongr
          _ = 3 * η := by field_simp [hr_pos.ne']
      have hLip : |(L₁ - L₂) (r⁻¹ • (x' - x)) - (L₁ - L₂) v| ≤ M * η := by
        rw [← map_sub, ← Real.norm_eq_abs]
        calc ‖(L₁ - L₂) (r⁻¹ • (x' - x) - v)‖ ≤ ‖L₁ - L₂‖ * ‖r⁻¹ • (x' - x) - v‖ :=
              (L₁ - L₂).le_opNorm _
          _ ≤ M * η := mul_le_mul (by dsimp [M]; linarith) hsec.le (norm_nonneg _) hM_pos.le
      have hM_ge1 : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg (L₁ - L₂)]
      have hη_bound : M * η ≤ gap / 8 := by
        calc M * η ≤ M * (gap / (8 * M)) := by gcongr; exact min_le_left _ _
          _ = gap / 8 := by field_simp [hM_pos.ne']
      have hη_bound2 : 3 * η ≤ 3 * (gap / 8) := by nlinarith
      have hval : (L₁ - L₂) v = gap := by simp [sub_apply, gap]
      linarith [(abs_le.mp hLip).1]
    have hL_eq : L₁ = L₂ := by
      ext w
      by_cases hw : w = 0
      · simp [hw]
      · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        set v : EuclideanSpace ℝ ι := ‖w‖⁻¹ • w
        have hv1 : ‖v‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
            inv_mul_cancel₀ hnorm_pos.ne']
        have hle1 := hineq_unit v hv1
        have hle2 := hineq_unit (-v) (by rw [norm_neg, hv1])
        simp only [map_neg] at hle2
        have hscale := congrArg (fun t ↦ ‖w‖ * t) (le_antisymm hle1 (by linarith))
        simpa [v, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hnorm_pos.ne'] using hscale
    -- Evaluate `L₁ = L₂` on `Q e_i` to deduce `deriv (c i) ((Qᵀ (x - y₁))_i) = ...`
    have hcoord_eq : ∀ i : ι, (Qᵀ.toEuclideanLin (x - y₁)).ofLp i =
        (Qᵀ.toEuclideanLin (x - y₂)).ofLp i := fun i ↦ by
      have hdir := congrArg (fun L : EuclideanSpace ℝ ι →L[ℝ] ℝ ↦
        L (Q.toEuclideanLin (EuclideanSpace.single i 1))) hL_eq
      have heval : ∀ z : EuclideanSpace ℝ ι,
          fderiv ℝ cTilde z (Q.toEuclideanLin (EuclideanSpace.single i 1)) =
            deriv (c i) ((Qᵀ.toEuclideanLin z).ofLp i) := fun z ↦ by
        rw [(hcTilde_fderiv z).fderiv]
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
          ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
          ← toEuclideanLin_mul_apply_r, hQTQ, toEuclideanLin_one_apply_r, smul_eq_mul]
        change ∑ k : ι, deriv (c k) ((Qᵀ.toEuclideanLin z).ofLp k) *
            (EuclideanSpace.single i (1 : ℝ)).ofLp k = deriv (c i) ((Qᵀ.toEuclideanLin z).ofLp i)
        rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp
      rw [heval (x - y₁), heval (x - y₂)] at hdir
      have hstrict : StrictMono (deriv (c i)) := fun a b hab ↦
        (hc_sconv i).strictMonoOn_deriv (fun u _ ↦ hc_diff i u) (Set.mem_univ a) (Set.mem_univ b)
          hab
      exact hstrict.injective hdir
    have hQT_eq : Qᵀ.toEuclideanLin (x - y₁) = Qᵀ.toEuclideanLin (x - y₂) := by
      ext i; exact hcoord_eq i
    have hsub_eq : x - y₁ = x - y₂ := by
      have h := congrArg Q.toEuclideanLin hQT_eq
      simpa only [← toEuclideanLin_mul_apply_r, hQQT, toEuclideanLin_one_apply_r] using h
    exact (sub_right_inj.mp hsub_eq).symm
  -- Combine `volume.restrict G`-a.e. equality with `μ ≪ volume` and `μ Gᶜ = 0`.
  have hvol_restrict : ∀ᵐ x ∂volume.restrict G, S_m x = T x := by
    filter_upwards [ae_restrict_mem hG_meas, hvol_dens] with x hxG hdens
    exact hpointwise x hxG hdens
  have hvol_imp : ∀ᵐ x ∂volume, x ∈ G → S_m x = T x := (ae_restrict_iff' hG_meas).mp hvol_restrict
  have hμ_imp : ∀ᵐ x ∂μ, x ∈ G → S_m x = T x := hμ_ac.ae_le hvol_imp
  filter_upwards [hμG, hμ_imp, hSm_ae] with x hxG himp hEq
  exact hEq.trans (himp hxG)

end SufficiencyAndUniqueness

/-! ### 2. Theorem 5.4(iii): Cross-Coupling Implies Quadratic Costs -/

section CrossCoupling

/-- If a `C²` function `f : ℝ → ℝ` has constant second derivative `κ`, then `f` is quadratic with
second derivative `κ`. -/
private lemma eq_quadratic_of_deriv2_const {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {κ : ℝ}
    (h2 : ∀ t : ℝ, deriv (deriv f) t = κ) :
    ∃ a b : ℝ, ∀ t : ℝ, f t = (κ / 2) * t ^ 2 + a * t + b := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf'_cd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hf |>.2.2
  have hf'_diff : Differentiable ℝ (deriv f) := hf'_cd.differentiable (by norm_num)
  let g₁ : ℝ → ℝ := fun t ↦ deriv f t - κ * t
  have hg₁_zero : ∀ t : ℝ, deriv g₁ t = 0 := fun t ↦ by
    have h1 : HasDerivAt g₁ (deriv (deriv f) t - κ) t := by
      have hm : HasDerivAt (fun s : ℝ ↦ κ * s) κ t := by
        simpa using (hasDerivAt_id t).const_mul κ
      exact (hf'_diff t).hasDerivAt.sub hm
    rw [h1.deriv, h2 t, sub_self]
  have hg₁_const : ∀ t : ℝ, g₁ t = g₁ 0 := fun t ↦
    is_const_of_deriv_eq_zero (hf'_diff.sub (differentiable_id.const_mul κ)) hg₁_zero t 0
  set a : ℝ := deriv f 0
  have hf'_eq : ∀ t : ℝ, deriv f t = κ * t + a := fun t ↦ by
    have h := hg₁_const t; dsimp [g₁, a] at h; linarith
  let g₂ : ℝ → ℝ := fun t ↦ f t - ((κ / 2) * t ^ 2 + a * t)
  have hg₂_zero : ∀ t : ℝ, deriv g₂ t = 0 := fun t ↦ by
    have hq : HasDerivAt (fun s : ℝ ↦ (κ / 2) * s ^ 2 + a * s) (κ * t + a) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h1 := hsq.const_mul (κ / 2)
      have h2' : HasDerivAt (fun s : ℝ ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
      convert h1.add h2' using 1; ring
    have hsub : HasDerivAt g₂ (deriv f t - (κ * t + a)) t := (hf_diff t).hasDerivAt.sub hq
    rw [hsub.deriv, hf'_eq t, sub_self]
  have hg₂_const : ∀ t : ℝ, g₂ t = g₂ 0 := fun t ↦
    is_const_of_deriv_eq_zero (hf_diff.sub (by fun_prop)) hg₂_zero t 0
  refine ⟨a, f 0, fun t ↦ ?_⟩
  have h := hg₂_const t; dsimp [g₂] at h; linarith

/-- Core Hessian cross-coupling lemma: if `c̃(z) = ∑ k, c_k((Qᵀ z)_k)` with orthogonal `Q`
(`Qᵀ * Q = 1`, `Q * Qᵀ = 1`), `c_k ∈ C²(ℝ)` convex, `Abar` is symmetric, the Hessian `D² c̃(z)`
commutes with `Abar` outside a finite set `S`, and `(Qᵀ * Abar * Q) i j ≠ 0` for `i ≠ j`, then
`c_i''` and `c_j''` are identically equal to a shared constant `κ ≥ 0`. -/
theorem cross_coupling_second_deriv_eq_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set (EuclideanSpace ℝ ι)} (hS_fin : S.Finite)
    {Q : Matrix ι ι ℝ} (hQTQ : Qᵀ * Q = 1) (hQQT : Q * Qᵀ = 1)
    {c : ι → ℝ → ℝ} (hc_c2 : ∀ k, ContDiff ℝ 2 (c k))
    (hc_conv : ∀ k, ConvexOn ℝ Set.univ (c k))
    {cTilde : EuclideanSpace ℝ ι → ℝ}
    (hcTilde : ∀ z, cTilde z = ∑ k, c k ((Qᵀ.toEuclideanLin z).ofLp k))
    {Abar : Matrix ι ι ℝ} (hAbar_symm : Abarᵀ = Abar)
    (hHess_bar : ∀ z ∈ Sᶜ,
      let H := fderiv ℝ (fderiv ℝ cTilde) z
      let Lbar := Abar.toEuclideanLin.toContinuousLinearMap
      ∀ v w, H (Lbar v) w = H v (Lbar w))
    {i j : ι} (hij : i ≠ j) (hoff : (Qᵀ * Abar * Q) i j ≠ 0) :
    ∃ κ : ℝ, 0 ≤ κ ∧ (∀ t, deriv (deriv (c i)) t = κ) ∧ (∀ t, deriv (deriv (c j)) t = κ) ∧
      (∃ a₁ b₁ a₂ b₂ : ℝ,
        (∀ t, c i t = (κ / 2) * t ^ 2 + a₁ * t + b₁) ∧
        (∀ t, c j t = (κ / 2) * t ^ 2 + a₂ * t + b₂)) := by
  have : Nonempty ι := ⟨i⟩
  have : Nontrivial (EuclideanSpace ℝ ι) :=
    ⟨0, EuclideanSpace.single i (1 : ℝ), fun h ↦ by
      have := congrArg (fun w : EuclideanSpace ℝ ι ↦ w.ofLp i) h; simp at this⟩
  set LQ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Q.toEuclideanLin.toContinuousLinearMap
  set Lbar : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Abar.toEuclideanLin.toContinuousLinearMap
  -- `cTilde` is globally `C²`, so `D² cTilde` is continuous everywhere; since `Sᶜ` is dense,
  -- commutativity with `Abar` extends to all `z : EuclideanSpace ℝ ι`.
  have hcTilde_c2 : ContDiff ℝ 2 cTilde := by
    rw [show cTilde = fun z ↦ ∑ k, c k ((Qᵀ.toEuclideanLin z).ofLp k) from funext hcTilde]
    refine ContDiff.sum fun k _ ↦ (hc_c2 k).comp ?_
    let hproj : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp Qᵀ.toEuclideanLin.toContinuousLinearMap
    change ContDiff ℝ 2 hproj; exact hproj.contDiff
  have hSc_dense : Dense Sᶜ := by
    rw [dense_iff_closure_eq]
    refine Set.eq_univ_of_forall fun z ↦ mem_closure_iff_nhds.mpr fun V hV ↦ ?_
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
    have hinf : (Metric.ball z r).Infinite := by
      have hinj : Function.Injective (fun t : ℝ ↦ z + t • EuclideanSpace.single i (1 : ℝ)) :=
        fun s t hst ↦ by
          have := congrArg (fun w : EuclideanSpace ℝ ι ↦ w.ofLp i) hst; simpa using this
      refine ((Set.Ioo_infinite (by linarith : (0 : ℝ) < r)).image hinj.injOn).mono ?_
      rintro _ ⟨t, ht, rfl⟩
      simp [Metric.mem_ball, dist_eq_norm, norm_smul, PiLp.norm_single, abs_of_pos ht.1, ht.2]
    obtain ⟨w, hwB, hwS⟩ := (hinf.sdiff hS_fin).nonempty
    exact ⟨w, hball hwB, hwS⟩
  have hHess_all : ∀ z : EuclideanSpace ℝ ι, ∀ v w,
      fderiv ℝ (fderiv ℝ cTilde) z (Lbar v) w = fderiv ℝ (fderiv ℝ cTilde) z v (Lbar w) := by
    intro z v w
    have hcont_H : Continuous (fderiv ℝ (fderiv ℝ cTilde)) :=
      (hcTilde_c2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
    have hclosed : IsClosed {z : EuclideanSpace ℝ ι |
        fderiv ℝ (fderiv ℝ cTilde) z (Lbar v) w = fderiv ℝ (fderiv ℝ cTilde) z v (Lbar w)} :=
      isClosed_eq
        ((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) (Lbar v)).continuous.comp
            hcont_H))
        ((ContinuousLinearMap.apply ℝ ℝ (Lbar w)).continuous.comp
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) v).continuous.comp hcont_H))
    have hmem : z ∈ closure Sᶜ := by rw [hSc_dense.closure_eq]; exact Set.mem_univ z
    exact closure_minimal (fun z hz ↦ hHess_bar z hz v w) hclosed hmem
  -- Compute the Hessian of `cHat t := cTilde (LQ t) = ∑ k, c k (t.ofLp k)`.
  set cHat : EuclideanSpace ℝ ι → ℝ := fun t ↦ cTilde (LQ t)
  have hcHat_eq : ∀ t : EuclideanSpace ℝ ι, cHat t = ∑ k, c k (t.ofLp k) := fun t ↦ by
    simp only [cHat, hcTilde, LQ, LinearMap.coe_toContinuousLinearMap',
      ← toEuclideanLin_mul_apply_r, hQTQ, toEuclideanLin_one_apply_r]
  have hcHat_hess_diag : ∀ (t : EuclideanSpace ℝ ι) (k l : ι),
      fderiv ℝ (fderiv ℝ cHat) t (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) =
        if k = l then deriv (deriv (c k)) (t.ofLp k) else 0 := by
    intro t k l
    have hcHat_fd : fderiv ℝ cHat = fun s ↦
        ∑ m : ι, deriv (c m) (s.ofLp m) • EuclideanSpace.proj (𝕜 := ℝ) m := by
      funext s
      rw [show cHat = fun u ↦ ∑ m, c m (u.ofLp m) from funext hcHat_eq]
      have hterm : ∀ m : ι, HasFDerivAt (fun u : EuclideanSpace ℝ ι ↦ c m (u.ofLp m))
          (deriv (c m) (s.ofLp m) • EuclideanSpace.proj (𝕜 := ℝ) m) s := fun m ↦
        ((hc_c2 m).differentiable (by norm_num) (s.ofLp m)).hasDerivAt.comp_hasFDerivAt
          s (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt
      have hsum : HasFDerivAt (fun u : EuclideanSpace ℝ ι ↦ ∑ m, c m (u.ofLp m))
          (∑ m : ι, deriv (c m) (s.ofLp m) • EuclideanSpace.proj (𝕜 := ℝ) m) s := by
        simpa only [Finset.sum_fn] using HasFDerivAt.fun_sum fun m _ ↦ hterm m
      exact hsum.fderiv
    have hterm2 : ∀ m : ι, HasFDerivAt
        (fun s : EuclideanSpace ℝ ι ↦ deriv (c m) (s.ofLp m) • EuclideanSpace.proj (𝕜 := ℝ) m)
        ((deriv (deriv (c m)) (t.ofLp m) • EuclideanSpace.proj (𝕜 := ℝ) m).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) m)) t := fun m ↦ by
      have hm1 : Differentiable ℝ (deriv (c m)) :=
        ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp (hc_c2 m)).2.2.differentiable (by norm_num)
      have hscalar := (hm1 (t.ofLp m)).hasDerivAt.comp_hasFDerivAt t
        (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt
      exact hscalar.smul_const (EuclideanSpace.proj (𝕜 := ℝ) m)
    have hfd2 : HasFDerivAt (fderiv ℝ cHat)
        (∑ m : ι, (deriv (deriv (c m)) (t.ofLp m) • EuclideanSpace.proj (𝕜 := ℝ) m).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) m)) t := by
      rw [hcHat_fd]
      simpa only [Finset.sum_fn] using HasFDerivAt.fun_sum fun m _ ↦ hterm2 m
    rw [hfd2.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul]
    change ∑ m : ι, deriv (deriv (c m)) (t.ofLp m) *
        (EuclideanSpace.single k (1 : ℝ)).ofLp m * (EuclideanSpace.single l (1 : ℝ)).ofLp m = _
    split_ifs with hkl
    · subst hkl
      rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [Ne.symm hmk])
        (fun h ↦ absurd (Finset.mem_univ k) h)]
      simp
    · exact Finset.sum_eq_zero fun m _ ↦ by
        by_cases hmk : k = m
        · subst hmk; simp [Ne.symm hkl]
        · simp [hmk]
  -- Relate `D² cHat(t)` to `D² cTilde(LQ t)` and commute with `B := Qᵀ * Abar * Q`.
  have hcHat_hess_pullback : ∀ (t v w : EuclideanSpace ℝ ι),
      fderiv ℝ (fderiv ℝ cHat) t v w = fderiv ℝ (fderiv ℝ cTilde) (LQ t) (LQ v) (LQ w) := by
    intro t v w
    have hcHat_fd_eq : fderiv ℝ cHat = fun s ↦ (fderiv ℝ cTilde (LQ s)).comp LQ := funext fun s ↦
      ((hcTilde_c2.differentiable (by norm_num) (LQ s)).hasFDerivAt.comp s LQ.hasFDerivAt).fderiv
    have hfd2 : DifferentiableAt ℝ (fderiv ℝ cTilde) (LQ t) :=
      (hcTilde_c2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (LQ t)
    have hcomp := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)
      ℝ).flip LQ).hasFDerivAt.comp t (hfd2.hasFDerivAt.comp t LQ.hasFDerivAt)
    have hfun : (fun s : EuclideanSpace ℝ ι ↦ (fderiv ℝ cTilde (LQ s)).comp LQ) =
        (⇑((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) ℝ).flip LQ) ∘
          fderiv ℝ cTilde ∘ ⇑LQ) := rfl
    rw [hcHat_fd_eq, hfun, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply]
  set B : Matrix ι ι ℝ := Qᵀ * Abar * Q
  have hB_symm : Bᵀ = B := by
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, hAbar_symm, Matrix.mul_assoc]
  have hLB : ∀ v : EuclideanSpace ℝ ι, LQ (B.toEuclideanLin v) = Lbar (LQ v) := fun v ↦ by
    simp only [LQ, Lbar, B, LinearMap.coe_toContinuousLinearMap', ← toEuclideanLin_mul_apply_r]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQT, Matrix.one_mul]
  have hcomm_B : ∀ t : EuclideanSpace ℝ ι,
      B i j * deriv (deriv (c i)) (t.ofLp i) = B i j * deriv (deriv (c j)) (t.ofLp j) := by
    intro t
    have h1 : fderiv ℝ (fderiv ℝ cHat) t (B.toEuclideanLin (EuclideanSpace.single j 1))
        (EuclideanSpace.single i 1) =
        fderiv ℝ (fderiv ℝ cHat) t (EuclideanSpace.single j 1)
          (B.toEuclideanLin (EuclideanSpace.single i 1)) := by
      rw [hcHat_hess_pullback, hcHat_hess_pullback, hLB, hLB]
      exact hHess_all (LQ t) (LQ (EuclideanSpace.single j 1)) (LQ (EuclideanSpace.single i 1))
    have hB_single : ∀ l : ι, B.toEuclideanLin (EuclideanSpace.single l 1) =
        ∑ k : ι, B k l • EuclideanSpace.single k (1 : ℝ) := fun l ↦ by
      ext m
      rw [toEuclideanLin_ofLp_r, Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply]
      simp only [PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_eq_single m (fun k _ hkm ↦ by simp [Ne.symm hkm])
        (fun h ↦ absurd (Finset.mem_univ m) h)]
      simp
    rw [hB_single j, hB_single i, map_sum, FunLike.coe_sum, Finset.sum_apply, map_sum] at h1
    simp only [map_smul, smul_apply, smul_eq_mul, hcHat_hess_diag] at h1
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki]) (fun h ↦ absurd (Finset.mem_univ i) h),
      Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj])
        (fun h ↦ absurd (Finset.mem_univ j) h)] at h1
    simp only [↓reduceIte] at h1
    have hBji : B j i = B i j := by
      have := congrFun (congrFun hB_symm i) j; simpa [Matrix.transpose_apply] using this
    rw [hBji] at h1; exact h1
  -- Deduce `deriv (deriv (c i)) u = deriv (deriv (c j)) v` for all `u, v : ℝ`.
  have heq_all : ∀ u v : ℝ, deriv (deriv (c i)) u = deriv (deriv (c j)) v := fun u v ↦ by
    let t : EuclideanSpace ℝ ι := EuclideanSpace.single i u + EuclideanSpace.single j v
    have hti : t.ofLp i = u := by simp [t, hij]
    have htj : t.ofLp j = v := by simp [t, hij.symm]
    have h := hcomm_B t; rw [hti, htj] at h
    exact mul_left_cancel₀ hoff h
  set κ : ℝ := deriv (deriv (c i)) 0
  have hci_eq : ∀ u, deriv (deriv (c i)) u = κ := fun u ↦
    (heq_all u 0).trans (heq_all 0 0).symm
  have hcj_eq : ∀ v, deriv (deriv (c j)) v = κ := fun v ↦ (heq_all 0 v).symm
  have hκ_nonneg : 0 ≤ κ := by
    have hmono : Monotone (deriv (c i)) := fun a b hab ↦
      (hc_conv i).monotoneOn_deriv (fun u _ ↦ (hc_c2 i).differentiable (by norm_num) u)
        (Set.mem_univ a) (Set.mem_univ b) hab
    have hfd : HasDerivAt (deriv (c i)) κ 0 :=
      (((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp (hc_c2 i)).2.2.differentiable
        (by norm_num) 0).hasDerivAt
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (deriv (c i) t - deriv (c i) 0)) (𝓝[>] 0) (𝓝 κ) := by
      simpa [smul_eq_mul] using
        hfd.tendsto_slope_zero.mono_left
          (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht ↦ ne_of_gt ht))
    exact ge_of_tendsto hlim (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hmono ht.le)))
  obtain ⟨a₁, b₁, hq₁⟩ := eq_quadratic_of_deriv2_const (hc_c2 i) hci_eq
  obtain ⟨a₂, b₂, hq₂⟩ := eq_quadratic_of_deriv2_const (hc_c2 j) hcj_eq
  exact ⟨κ, hκ_nonneg, hci_eq, hcj_eq, a₁, b₁, a₂, b₂, hq₁, hq₂⟩

/-- **Theorem 5.4(iii) (Cross-Coupling and Quadratic Costs)**: under the hypotheses of Theorem
5.4(i) for `A` (with eigenbasis `Q`), if an additional SPD matrix `Abar` also yields optimal affine
maps `T_{Abar, b}` for every translation `b` and `(Qᵀ * Abar * Q) i j ≠ 0` for some `i ≠ j`, then
the components `c_i` and `c_j` are quadratic functions sharing a common nonnegative second
derivative `κ ≥ 0`. -/
theorem cross_coupling_quadratic_of_offDiag_ne_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {U S : Set (EuclideanSpace ℝ ι)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hμ_pos : ∀ V : Set (EuclideanSpace ℝ ι), IsOpen V → V.Nonempty → V ⊆ U → 0 < μ V)
    (hS_fin : S.Finite) {cTilde : EuclideanSpace ℝ ι → ℝ} (hcTilde_cont : Continuous cTilde)
    (hcTilde_c2 : ContDiffOn ℝ 2 cTilde Sᶜ)
    {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (hA_inj : Function.Injective hA.isHermitian.eigenvalues)
    (hfin : ∀ b : EuclideanSpace ℝ ι,
      ∃ h : IntegrableSplitLowerBound (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
        (μ.map (affineMap A b)),
        transportCostBddBelow (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
          (μ.map (affineMap A b)) h < ⊤)
    (hopt : ∀ b : EuclideanSpace ℝ ι,
      IsBddBelowOptimalTransportMap (fun p ↦ cTilde (p.1 - p.2)) μ
        (μ.map (affineMap A b)) (affineMap A b))
    {Abar : Matrix ι ι ℝ} (hAbar : Abar.PosDef)
    (hfin_bar : ∀ b : EuclideanSpace ℝ ι,
      ∃ h : IntegrableSplitLowerBound (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
        (μ.map (affineMap Abar b)),
        transportCostBddBelow (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
          (μ.map (affineMap Abar b)) h < ⊤)
    (hopt_bar : ∀ b : EuclideanSpace ℝ ι,
      IsBddBelowOptimalTransportMap (fun p ↦ cTilde (p.1 - p.2)) μ
        (μ.map (affineMap Abar b)) (affineMap Abar b))
    {i j : ι} (hij : i ≠ j)
    (hoff : ((hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * Abar *
      (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)) i j ≠ 0) :
    let Q : Matrix ι ι ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
    ∃ (c : ι → ℝ → ℝ) (κ : ℝ),
      (∀ z : EuclideanSpace ℝ ι, cTilde z = ∑ k, c k ((Qᵀ.toEuclideanLin z).ofLp k)) ∧
      (∀ k, ConvexOn ℝ Set.univ (c k)) ∧ (∀ k, ContDiff ℝ 2 (c k)) ∧ 0 ≤ κ ∧
      (∀ t, deriv (deriv (c i)) t = κ) ∧ (∀ t, deriv (deriv (c j)) t = κ) ∧
      (∃ a₁ b₁ a₂ b₂ : ℝ,
        (∀ t, c i t = (κ / 2) * t ^ 2 + a₁ * t + b₁) ∧
        (∀ t, c j t = (κ / 2) * t ^ 2 + a₂ * t + b₂)) := by
  have hcard2 : 2 ≤ Fintype.card ι := by
    have : Nontrivial ι := ⟨i, j, hij⟩; exact Fintype.one_lt_card
  obtain ⟨c, hsep, hconv, _, hc2⟩ := affine_optimal_cost_separable_convex hU_open hU_ne hμ_pos
    hS_fin hcTilde_cont hcTilde_c2 hA hA_inj hfin hopt
  have hHess_bar := hessian_comm_and_posSemidef_of_full_translations hU_open hU_ne hμ_pos hS_fin
    hcTilde_cont hcTilde_c2 hfin_bar hopt_bar
  set Q : Matrix ι ι ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  have hQTQ : Qᵀ * Q = 1 := eigenvectorUnitary_transpose_mul_self hA.isHermitian
  have hQQT : Q * Qᵀ = 1 := eigenvectorUnitary_mul_transpose_self hA.isHermitian
  have hAbar_symm : Abarᵀ = Abar := by
    ext k l; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hAbar.isHermitian.eq k) l
  obtain ⟨κ, hκ, hci, hcj, hquad⟩ := cross_coupling_second_deriv_eq_const hS_fin hQTQ hQQT
    (hc2 hcard2) hconv hsep hAbar_symm (fun z hz ↦ (hHess_bar z hz).1) hij hoff
  exact ⟨c, κ, hsep, hconv, hc2 hcard2, hκ, hci, hcj, hquad⟩

end CrossCoupling

/-! ### 3. Remark 5.7: Rigidity to Squared Euclidean Distance -/

section ConnectedGraphRigidity

/-- The off-diagonal coupling graph on coordinates `ι` induced by a set of matrices `ℳ` in an
orthonormal basis `Q`: two distinct indices `i ≠ j` are adjacent if some `Abar ∈ ℳ` has a nonzero
`(i, j)` or `(j, i)` entry in `Qᵀ * Abar * Q`. -/
def offDiagCouplingGraph {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (ℳ : Set (Matrix ι ι ℝ)) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ∃ Abar ∈ ℳ, (Qᵀ * Abar * Q) i j ≠ 0 ∨ (Qᵀ * Abar * Q) j i ≠ 0
  symm := ⟨fun _ _ ⟨hne, Abar, hM, h⟩ ↦ ⟨hne.symm, Abar, hM, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem offDiagCouplingGraph_def {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (ℳ : Set (Matrix ι ι ℝ)) :
    (offDiagCouplingGraph Q ℳ).Adj = fun i j ↦
      i ≠ j ∧ ∃ Abar ∈ ℳ, (Qᵀ * Abar * Q) i j ≠ 0 ∨ (Qᵀ * Abar * Q) j i ≠ 0 := by
  rfl

@[simp, grind =]
theorem offDiagCouplingGraph_adj {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (ℳ : Set (Matrix ι ι ℝ)) (i j : ι) :
    (offDiagCouplingGraph Q ℳ).Adj i j ↔
      i ≠ j ∧ ∃ Abar ∈ ℳ, (Qᵀ * Abar * Q) i j ≠ 0 ∨ (Qᵀ * Abar * Q) j i ≠ 0 := by
  rfl

/-- **Remark 5.7 (Rigidity to Squared Euclidean Distance)**: if the off-diagonal coupling graph
`offDiagCouplingGraph Q ℳ` of optimal SPD matrices `ℳ` is connected (with `Nontrivial ι`), then
`c̃` must be a nonnegative multiple of the squared Euclidean norm up to an affine functional:
`c̃(z) = (κ / 2) * ‖z‖² + ⟪b₁, z⟫ + b₂` with `κ ≥ 0`. -/
theorem quadratic_euclidean_of_connected_offDiagGraph
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {U S : Set (EuclideanSpace ℝ ι)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hμ_pos : ∀ V : Set (EuclideanSpace ℝ ι), IsOpen V → V.Nonempty → V ⊆ U → 0 < μ V)
    (hS_fin : S.Finite) {cTilde : EuclideanSpace ℝ ι → ℝ} (hcTilde_cont : Continuous cTilde)
    (hcTilde_c2 : ContDiffOn ℝ 2 cTilde Sᶜ)
    {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (hA_inj : Function.Injective hA.isHermitian.eigenvalues)
    (hfin : ∀ b : EuclideanSpace ℝ ι,
      ∃ h : IntegrableSplitLowerBound (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
        (μ.map (affineMap A b)),
        transportCostBddBelow (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
          (μ.map (affineMap A b)) h < ⊤)
    (hopt : ∀ b : EuclideanSpace ℝ ι,
      IsBddBelowOptimalTransportMap (fun p ↦ cTilde (p.1 - p.2)) μ
        (μ.map (affineMap A b)) (affineMap A b))
    {ℳ : Set (Matrix ι ι ℝ)}
    (hℳ_posDef : ∀ Abar ∈ ℳ, Abar.PosDef)
    (hℳ_fin : ∀ Abar ∈ ℳ, ∀ b : EuclideanSpace ℝ ι,
      ∃ h : IntegrableSplitLowerBound (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
        (μ.map (affineMap Abar b)),
        transportCostBddBelow (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ
          (μ.map (affineMap Abar b)) h < ⊤)
    (hℳ_opt : ∀ Abar ∈ ℳ, ∀ b : EuclideanSpace ℝ ι,
      IsBddBelowOptimalTransportMap (fun p ↦ cTilde (p.1 - p.2)) μ
        (μ.map (affineMap Abar b)) (affineMap Abar b))
    (hconn : (offDiagCouplingGraph
      (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) ℳ).Connected) :
    ∃ (κ : ℝ) (b₁ : EuclideanSpace ℝ ι) (b₂ : ℝ),
      0 ≤ κ ∧ ∀ z : EuclideanSpace ℝ ι, cTilde z = (κ / 2) * ‖z‖ ^ 2 + ⟪b₁, z⟫_ℝ + b₂ := by
  have hcard2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨c, hsep, hconv, _, hc2_fn⟩ := affine_optimal_cost_separable_convex hU_open hU_ne hμ_pos
    hS_fin hcTilde_cont hcTilde_c2 hA hA_inj hfin hopt
  have hc2 : ∀ k, ContDiff ℝ 2 (c k) := hc2_fn hcard2
  set Q : Matrix ι ι ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  have hQTQ : Qᵀ * Q = 1 := eigenvectorUnitary_transpose_mul_self hA.isHermitian
  have hQQT : Q * Qᵀ = 1 := eigenvectorUnitary_mul_transpose_self hA.isHermitian
  have hedge : ∀ u v : ι, (offDiagCouplingGraph Q ℳ).Adj u v →
      ∃ κ : ℝ, 0 ≤ κ ∧ (∀ t, deriv (deriv (c u)) t = κ) ∧ (∀ t, deriv (deriv (c v)) t = κ) := by
    intro u v ⟨huv, Abar, hM, hor⟩
    have hAbar := hℳ_posDef Abar hM
    have hAbar_symm : Abarᵀ = Abar := by
      ext k l
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hAbar.isHermitian.eq k) l
    have hB_symm : (Qᵀ * Abar * Q)ᵀ = Qᵀ * Abar * Q := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hAbar_symm, Matrix.mul_assoc]
    have hoff : (Qᵀ * Abar * Q) u v ≠ 0 := by
      rcases hor with h | h
      · exact h
      · have hsym := congrFun (congrFun hB_symm u) v
        simp only [Matrix.transpose_apply] at hsym; rwa [← hsym]
    have hHess := hessian_comm_and_posSemidef_of_full_translations hU_open hU_ne hμ_pos hS_fin
      hcTilde_cont hcTilde_c2 (hℳ_fin Abar hM) (hℳ_opt Abar hM)
    obtain ⟨κ, hκ, hu, hv, _⟩ := cross_coupling_second_deriv_eq_const hS_fin hQTQ hQQT hc2 hconv
      hsep hAbar_symm (fun z hz ↦ (hHess z hz).1) huv hoff
    exact ⟨κ, hκ, hu, hv⟩
  obtain ⟨i₀, i₁, hi₀₁⟩ := exists_pair_ne ι
  set κ : ℝ := deriv (deriv (c i₀)) 0
  have hwalk : ∀ {u v : ι}, (offDiagCouplingGraph Q ℳ).Walk u v →
      (∀ t, deriv (deriv (c u)) t = κ) → (∀ t, deriv (deriv (c v)) t = κ) := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons a b d hab _ ih =>
      intro ha
      obtain ⟨κ', _, ha', hb'⟩ := hedge a b hab
      have hκ' : κ' = κ := (ha' 0).symm.trans (ha 0)
      exact ih fun t ↦ (hb' t).trans hκ'
  -- Get `0 ≤ κ` and `deriv (deriv (c i₀)) = const κ` from the first edge out of `i₀` toward `i₁`.
  obtain ⟨p₀₁⟩ := hconn i₀ i₁
  have hci₀_const : 0 ≤ κ ∧ ∀ t, deriv (deriv (c i₀)) t = κ := by
    cases p₀₁ with
    | nil => exact absurd rfl hi₀₁
    | @cons _ b _ hab _ =>
      obtain ⟨κ', hκ_nonneg, ha', _⟩ := hedge i₀ b hab
      have hκ' : κ' = κ := (ha' 0).symm
      exact ⟨hκ' ▸ hκ_nonneg, fun t ↦ (ha' t).trans hκ'⟩
  have hall_const : ∀ k : ι, ∀ t, deriv (deriv (c k)) t = κ := fun k ↦ by
    obtain ⟨p⟩ := hconn i₀ k
    exact hwalk p hci₀_const.2
  have hquad : ∀ k : ι, ∃ a d : ℝ, ∀ t, c k t = (κ / 2) * t ^ 2 + a * t + d := fun k ↦
    eq_quadratic_of_deriv2_const (hc2 k) (hall_const k)
  choose a d hqd using hquad
  let b₁ : EuclideanSpace ℝ ι := Q.toEuclideanLin (WithLp.toLp 2 a)
  let b₂ : ℝ := ∑ k, d k
  refine ⟨κ, b₁, b₂, hci₀_const.1, fun z ↦ ?_⟩
  rw [hsep z]
  simp_rw [hqd, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [orthogonal_norm_sq_eq hQQT z]
  have hlin_term : ∑ k, a k * (Qᵀ.toEuclideanLin z).ofLp k = ⟪b₁, z⟫_ℝ := by
    have hinner : ⟪b₁, z⟫_ℝ = ⟪WithLp.toLp 2 a, Qᵀ.toEuclideanLin z⟫_ℝ := by
      simp only [b₁, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toEuclideanLin_ofLp_r,
        Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    rw [hinner, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, mul_comm]
  rw [hlin_term]

end ConnectedGraphRigidity

/-! ### 4. Remark 5.8: Location-Scale Families (`LS(μ)`, `DLS(μ)`) and Non-Vacuity Witness -/

section LocationScaleAndNonVacuity

/-- **Remark 5.8 (`u = v = 0` specialization)**: for any nonnegative cost `c̃ ≥ 0`, the constant
zero functions `u ≡ 0` and `v ≡ 0` form an upper-semicontinuous `IntegrableSplitLowerBound`. -/
def integrableSplitLowerBound_of_nonneg_cost {ι : Type*}
    (μ ν : Measure (EuclideanSpace ℝ ι)) {cTilde : EuclideanSpace ℝ ι → ℝ}
    (hc_nonneg : ∀ z, 0 ≤ cTilde z) :
    IntegrableSplitLowerBound (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ ν where
  fst := 0
  snd := 0
  integrable_fst := integrable_zero _ _ _
  integrable_snd := integrable_zero _ _ _
  le_cost := fun x y ↦ by simpa using EReal.coe_nonneg.mpr (hc_nonneg (x - y))

@[simp]
theorem integrableSplitLowerBound_of_nonneg_cost_fst {ι : Type*}
    (μ ν : Measure (EuclideanSpace ℝ ι)) {cTilde : EuclideanSpace ℝ ι → ℝ}
    (hc_nonneg : ∀ z, 0 ≤ cTilde z) :
    (integrableSplitLowerBound_of_nonneg_cost μ ν hc_nonneg).fst = 0 := by
  rfl

@[simp]
theorem integrableSplitLowerBound_of_nonneg_cost_snd {ι : Type*}
    (μ ν : Measure (EuclideanSpace ℝ ι)) {cTilde : EuclideanSpace ℝ ι → ℝ}
    (hc_nonneg : ∀ z, 0 ≤ cTilde z) :
    (integrableSplitLowerBound_of_nonneg_cost μ ν hc_nonneg).snd = 0 := by
  rfl

private lemma strictConvexOn_sq : StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    have hb' : b = 1 - a := by linarith
    rw [hb']; ring
  have hpos : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  linarith

private theorem isUniqueBddBelowOptimalTransportMap_sq_norm_of_posDef
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ_ac : μ ≪ volume)
    (hmom2 : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) μ)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ ι) :
    IsUniqueBddBelowOptimalTransportMap (fun p ↦ ‖p.1 - p.2‖ ^ 2) μ
      (μ.map (affineMap A b)) (affineMap A b) := by
  set Q : Matrix ι ι ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  set d : ι → ℝ := hA.isHermitian.eigenvalues
  have hQTQ : Qᵀ * Q = 1 := eigenvectorUnitary_transpose_mul_self hA.isHermitian
  have hQQT : Q * Qᵀ = 1 := eigenvectorUnitary_mul_transpose_self hA.isHermitian
  have hA_diag : A = Q * Matrix.diagonal d * Qᵀ := by
    simpa [Q, d, Matrix.star_eq_conjTranspose] using hA.isHermitian.spectral_theorem
  have hsq_sep : ∀ z : EuclideanSpace ℝ ι, ‖z‖ ^ 2 = ∑ i, ((Qᵀ.toEuclideanLin z).ofLp i) ^ 2 :=
    fun z ↦ (orthogonal_norm_sq_eq hQQT z).symm
  let h := integrableSplitLowerBound_of_nonneg_cost μ (μ.map (affineMap A b))
    (cTilde := fun z ↦ ‖z‖ ^ 2) (fun z ↦ sq_nonneg ‖z‖)
  have hT_cont : Continuous (affineMap A b) := by rw [affineMap_def]; fun_prop
  have hT_law : HasLaw (affineMap A b) (μ.map (affineMap A b)) μ :=
    ⟨hT_cont.measurable.aemeasurable, rfl⟩
  have hfin : transportCostBddBelow (fun p ↦ (‖p.1 - p.2‖ ^ 2 : EReal)) μ
      (μ.map (affineMap A b)) h < ⊤ := by
    refine lt_of_le_of_lt (transportCostBddBelow_le (isCoupling_graphPlan hT_law) h) ?_
    have hres_eq : ∀ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        h.residual p = ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) := fun p ↦ by
      rw [IntegrableSplitLowerBound.residual_def]
      simp only [h, integrableSplitLowerBound_of_nonneg_cost_fst,
        integrableSplitLowerBound_of_nonneg_cost_snd, Pi.zero_apply, add_zero,
        EReal.coe_zero, sub_zero]
      rfl
    rw [planCostBddBelow_def]
    simp_rw [hres_eq]
    simp only [h, integrableSplitLowerBound_of_nonneg_cost_fst,
      integrableSplitLowerBound_of_nonneg_cost_snd, Pi.zero_apply, integral_zero,
      EReal.coe_zero, add_zero]
    rw [← EReal.coe_ennreal_top, EReal.coe_ennreal_lt_coe_ennreal_iff]
    rw [graphPlan_def, lintegral_map
      (by fun_prop : Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ENNReal.ofReal (‖z.1 - z.2‖ ^ 2))
      (by fun_prop : Measurable fun x : EuclideanSpace ℝ ι ↦ (x, affineMap A b x))]
    have hbound_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x - affineMap A b x‖ ^ 2) μ := by
      set L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
        (1 - A).toEuclideanLin.toContinuousLinearMap
      have hdom : Integrable (fun x : EuclideanSpace ℝ ι ↦
          2 * ‖L‖ ^ 2 * ‖x‖ ^ 2 + 2 * ‖b‖ ^ 2) μ :=
        (hmom2.const_mul (2 * ‖L‖ ^ 2)).add (integrable_const _)
      refine hdom.mono'
        (by fun_prop : Continuous fun x ↦ ‖x - affineMap A b x‖ ^ 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have heq : x - affineMap A b x = L x - b := by
        simp only [affineMap_apply, L, map_sub, sub_apply,
          LinearMap.coe_toContinuousLinearMap', toEuclideanLin_one_apply_r]; abel
      rw [heq]
      have htri : ‖L x - b‖ ≤ ‖L‖ * ‖x‖ + ‖b‖ :=
        (norm_sub_le (L x) b).trans (add_le_add (L.le_opNorm x) le_rfl)
      have hsq : ‖L x - b‖ ^ 2 ≤ (‖L‖ * ‖x‖ + ‖b‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖L‖ * ‖x‖ - ‖b‖)]
    rw [← ofReal_integral_eq_lintegral_ofReal hbound_int
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  exact isUniqueBddBelowOptimalTransportMap_of_separable_strictConvex hμ_ac hQTQ hQQT
    (fun _ ↦ strictConvexOn_sq) (fun _ ↦ differentiable_pow 2) hsq_sep hA.eigenvalues_pos hA_diag
    b h upperSemicontinuous_const upperSemicontinuous_const hfin

/-- **Remark 5.8 (`LS(μ)` with squared Euclidean cost)**: for any `μ ≪ volume` with finite second
moment and any `ν ∈ spdLocationScaleFamily μ`, there exists an SPD affine map `T_{A, b}` pushing
`μ` forward to `ν` which is the unique bounded-below optimal transport map for `‖x - y‖²`. -/
theorem isUniqueBddBelowOptimalTransportMap_sq_norm_of_mem_spdLocationScaleFamily
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ_ac : μ ≪ volume)
    (hmom2 : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) μ)
    {ν : Measure (EuclideanSpace ℝ ι)} (hν : ν ∈ spdLocationScaleFamily μ) :
    ∃ (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι), A.PosDef ∧ ν = μ.map (affineMap A b) ∧
      IsUniqueBddBelowOptimalTransportMap (fun p ↦ ‖p.1 - p.2‖ ^ 2) μ ν (affineMap A b) := by
  obtain ⟨A, b, hA, rfl⟩ := (mem_spdLocationScaleFamily_iff).mp hν
  exact ⟨A, b, hA, rfl, isUniqueBddBelowOptimalTransportMap_sq_norm_of_posDef hμ_ac hmom2 hA b⟩

/-- **Remark 5.8 (`DLS(μ)` optimality for separable convex costs)**: for any coordinatewise
separable convex cost `c̃(z) = ∑ i, c_i(z_i)` and any `ν ∈ diagLocationScaleFamily μ`, the
positive-diagonal affine map `T_{diag(d), b}` pushing `μ` to `ν` is optimal whenever an integrable
split lower bound exists. -/
theorem isBddBelowOptimalTransportMap_of_mem_diagLocationScaleFamily
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {c : ι → ℝ → ℝ} (hc_conv : ∀ i, ConvexOn ℝ Set.univ (c i))
    {cTilde : EuclideanSpace ℝ ι → ℝ} (hcTilde : ∀ z, cTilde z = ∑ i, c i (z.ofLp i))
    {ν : Measure (EuclideanSpace ℝ ι)} (hν : ν ∈ diagLocationScaleFamily μ)
    (h : IntegrableSplitLowerBound (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ ν) :
    ∃ (d : ι → ℝ) (b : EuclideanSpace ℝ ι), (∀ i, 0 < d i) ∧
      ν = μ.map (affineMap (Matrix.diagonal d) b) ∧
      IsBddBelowOptimalTransportMap (fun p ↦ cTilde (p.1 - p.2)) μ ν
        (affineMap (Matrix.diagonal d) b) := by
  obtain ⟨d, b, hd, rfl⟩ := (mem_diagLocationScaleFamily_iff).mp hν
  refine ⟨d, b, hd, rfl, ?_⟩
  refine isBddBelowOptimalTransportMap_of_separable_convex (Q := (1 : Matrix ι ι ℝ))
    (by simp) hc_conv (fun z ↦ by simp [hcTilde]) hd (by simp) b h

/-- **Remark 5.8 (`DLS(μ)` uniqueness for separable strictly convex costs)**: when each `c_i` is
strictly convex and differentiable, `μ ≪ volume`, and the standing USC split lower bound has finite
optimal cost, the positive-diagonal affine map realizing `ν ∈ diagLocationScaleFamily μ` is the
unique bounded-below optimal transport map (`μ`-a.e.). -/
theorem isUniqueBddBelowOptimalTransportMap_of_mem_diagLocationScaleFamily
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (hμ_ac : μ ≪ volume)
    {c : ι → ℝ → ℝ} (hc_sconv : ∀ i, StrictConvexOn ℝ Set.univ (c i))
    (hc_diff : ∀ i, Differentiable ℝ (c i))
    {cTilde : EuclideanSpace ℝ ι → ℝ} (hcTilde : ∀ z, cTilde z = ∑ i, c i (z.ofLp i))
    {ν : Measure (EuclideanSpace ℝ ι)} (hν : ν ∈ diagLocationScaleFamily μ)
    (h : IntegrableSplitLowerBound (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ ν)
    (hfst_usc : UpperSemicontinuous h.fst) (hsnd_usc : UpperSemicontinuous h.snd)
    (hfin : transportCostBddBelow (fun p ↦ (cTilde (p.1 - p.2) : EReal)) μ ν h < ⊤) :
    ∃ (d : ι → ℝ) (b : EuclideanSpace ℝ ι), (∀ i, 0 < d i) ∧
      ν = μ.map (affineMap (Matrix.diagonal d) b) ∧
      IsUniqueBddBelowOptimalTransportMap (fun p ↦ cTilde (p.1 - p.2)) μ ν
        (affineMap (Matrix.diagonal d) b) := by
  obtain ⟨d, b, hd, rfl⟩ := (mem_diagLocationScaleFamily_iff).mp hν
  refine ⟨d, b, hd, rfl, ?_⟩
  refine isUniqueBddBelowOptimalTransportMap_of_separable_strictConvex hμ_ac
    (Q := (1 : Matrix ι ι ℝ)) (by simp) (by simp) hc_sconv hc_diff
    (fun z ↦ by simp [hcTilde]) hd (by simp) b h hfst_usc hsnd_usc hfin

/-- **Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: the standard Gaussian measure
`μ = stdGaussian (EuclideanSpace ℝ (Fin 2))` with cost `c̃(z) = ‖z‖²`, `A = diag(2, 3)` (SPD with
distinct eigenvalues), and `Abar = !![2, 1; 1, 2]` (SPD with nonzero off-diagonal coupling in the
eigenbasis of `A`) jointly satisfies every hypothesis of Theorem 5.4(i)–(iii) and Remark 5.7. -/
theorem nonvacuous_thm54_fin2_stdGaussian :
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    let Abar : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1; 1, 2]
    μ ≪ volume ∧
      (∀ V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen V → V.Nonempty → 0 < μ V) ∧
      (∃ hA : A.PosDef, Function.Injective hA.isHermitian.eigenvalues ∧
        Abar.PosDef ∧
        ((hA.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * Abar *
          (hA.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 ≠ 0) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.PosDef → ∀ b : EuclideanSpace ℝ (Fin 2),
        IsUniqueBddBelowOptimalTransportMap (fun p ↦ ‖p.1 - p.2‖ ^ 2) μ
          (μ.map (affineMap M b)) (affineMap M b)) := by
  intro μ A Abar
  have hμ_eq : μ = volume.withDensity (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / 2))) := TauCeti.Probability.stdGaussian_eq_withDensity
  have hμ_ac : μ ≪ volume := hμ_eq ▸ withDensity_absolutelyContinuous _ _
  have hμ_pos : ∀ V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen V → V.Nonempty → 0 < μ V := by
    intro V hV_open hV_ne
    rw [hμ_eq, withDensity_apply _ hV_open.measurableSet]
    refine pos_iff_ne_zero.mpr fun h0 ↦ (hV_open.measure_pos volume hV_ne).ne' ?_
    have hzero := (lintegral_eq_zero_iff (by fun_prop)).mp h0
    have hbot : ∀ᵐ x ∂volume.restrict V, False := by
      filter_upwards [hzero] with x hx
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne' hx
    simpa [Measure.restrict_apply_univ] using (show (volume.restrict V) Set.univ = 0 by
      simpa [ae_iff] using hbot)
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hAbar : Abar.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Abar]) fun x hx ↦ ?_
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    have hquad : star x ⬝ᵥ Abar.mulVec x = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [Abar, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hquad]
    rcases hx_ne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
  have hA_inj : Function.Injective hA.isHermitian.eigenvalues := by
    have htr : hA.isHermitian.eigenvalues 0 + hA.isHermitian.eigenvalues 1 = 5 := by
      have h1 := hA.isHermitian.trace_eq_sum_eigenvalues
      simp [A, Matrix.trace, Matrix.diag, Fin.sum_univ_two] at h1; linarith
    have hdet : hA.isHermitian.eigenvalues 0 * hA.isHermitian.eigenvalues 1 = 6 := by
      have h1 := hA.isHermitian.det_eq_prod_eigenvalues
      simp [A, Matrix.det_diagonal, Fin.prod_univ_two] at h1; linarith
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at hij; exfalso; nlinarith)
  have hoff : ((hA.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * Abar *
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 ≠ 0 := by
    set Q : Matrix (Fin 2) (Fin 2) ℝ :=
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)
    have hQTQ : Qᵀ * Q = 1 := by
      simpa [Q, Matrix.star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
    have hcol_eig : ∀ j : Fin 2, A.mulVec (fun k ↦ Q k j) =
        hA.isHermitian.eigenvalues j • (fun k ↦ Q k j) := fun j ↦ by
      have hcol : (hA.isHermitian.eigenvectorBasis j).ofLp = fun k ↦ Q k j :=
        funext fun k ↦ (hA.isHermitian.eigenvectorUnitary_apply k j).symm
      rw [← hcol]; exact hA.isHermitian.mulVec_eigenvectorBasis j
    have hQ00_or : Q 0 0 = 0 ∨ Q 1 0 = 0 := by
      have h0 := congrFun (hcol_eig 0) 0; have h1 := congrFun (hcol_eig 0) 1
      simp [A, Matrix.mulVec_diagonal] at h0 h1
      by_contra h; push Not at h
      linarith [h0.resolve_right h.1, h1.resolve_right h.2]
    have hcol0_norm : (Q 0 0) ^ 2 + (Q 1 0) ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, sq] using
        congrFun (congrFun hQTQ 0) 0
    have hcol1_norm : (Q 0 1) ^ 2 + (Q 1 1) ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, sq] using
        congrFun (congrFun hQTQ 1) 1
    have horth : Q 0 0 * Q 0 1 + Q 1 0 * Q 1 1 = 0 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using
        congrFun (congrFun hQTQ 0) 1
    have hentry : (Qᵀ * Abar * Q) 0 1 =
        2 * (Q 0 0 * Q 0 1 + Q 1 0 * Q 1 1) + (Q 0 0 * Q 1 1 + Q 1 0 * Q 0 1) := by
      simp [Abar, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring
    rw [hentry, horth]
    rcases hQ00_or with h00 | h10
    · rw [h00] at hcol0_norm horth ⊢
      have h10_ne : Q 1 0 ≠ 0 := fun h ↦ by rw [h] at hcol0_norm; norm_num at hcol0_norm
      have h11 : Q 1 1 = 0 := by nlinarith
      rw [h11] at hcol1_norm
      have h01_ne : Q 0 1 ≠ 0 := fun h ↦ by rw [h] at hcol1_norm; norm_num at hcol1_norm
      simp [mul_ne_zero h10_ne h01_ne]
    · rw [h10] at hcol0_norm horth ⊢
      have h00_ne : Q 0 0 ≠ 0 := fun h ↦ by rw [h] at hcol0_norm; norm_num at hcol0_norm
      have h01 : Q 0 1 = 0 := by nlinarith
      rw [h01] at hcol1_norm
      have h11_ne : Q 1 1 ≠ 0 := fun h ↦ by rw [h] at hcol1_norm; norm_num at hcol1_norm
      simp [mul_ne_zero h00_ne h11_ne]
  have hmom2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) μ := by
    have hnorm : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) =
        fun x ↦ ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), x⟫_ℝ ^ 2 +
          ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), x⟫_ℝ ^ 2 := funext fun x ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [EuclideanSpace.inner_single_left, Real.norm_eq_abs]
    rw [hnorm]
    exact (TauCeti.Probability.memLp_inner_stdGaussian
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 2 ENNReal.ofNat_ne_top).integrable_sq.add
      (TauCeti.Probability.memLp_inner_stdGaussian
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 2 ENNReal.ofNat_ne_top).integrable_sq
  exact ⟨hμ_ac, hμ_pos, ⟨hA, hA_inj, hAbar, hoff⟩,
    fun M hM b ↦ isUniqueBddBelowOptimalTransportMap_sq_norm_of_posDef hμ_ac hmom2 hM b⟩

end LocationScaleAndNonVacuity

end Papers.arxiv_2606_26482

end
