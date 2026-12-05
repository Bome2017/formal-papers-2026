module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terence L. J. Harris, Pertti Mattila, "On
   the parabolic Hausdorff dimension of orthogonal projections", arXiv:2606.27191,
   https://arxiv.org/abs/2606.27191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import PaperLib.MeasureTheory.Geometric.MarstrandProjection
public import Papers.arxiv_2606_27191.ParabolicPotentials
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Euclidean Marstrand Theorem, Grassmannian Integral Bounds, and Spherical Disintegration

Euclidean Marstrand projection theorems, orthogonal-complement Grassmannian symmetries, small-ball
and negative-moment bounds on Grassmannians and unit spheres, dyadic logarithmic bounds for
shifted inverse projection norms, and polar-coordinate meridian disintegration on
$S^k \subset \mathbb{R}^k \times \mathbb{R}$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_27191.marstrand_projection_dimH`,
  `Papers.arxiv_2606_27191.marstrand_projection_volume_pos`: Marstrand's projection theorem.
- `Papers.arxiv_2606_27191.grassmannianMeasure_orthCompl_preimage`,
  `Papers.arxiv_2606_27191.sphere_abs_inner_lt_le`: Grassmannian and sphere tail bounds.
- `Papers.arxiv_2606_27191.gamma1_inv_norm_proj_add_le`,
  `Papers.arxiv_2606_27191.gamma1_inv_norm_proj_le`: shifted and subcritical inverse norms.
- `Papers.arxiv_2606_27191.collarSphere`, `Papers.arxiv_2606_27191.meridianCircle`,
  `Papers.arxiv_2606_27191.lintegral_uniformSphereMeasure_meridian`,
  `Papers.arxiv_2606_27191.spherele_collarSphere`: polar meridian disintegration on $S^k$.

## Source correspondence

- `main.tex` (`arXiv:2606.27191`): Theorem 1.1
  (`\label{Marstrand}`, `lines 147–152`), `\eqref{gammaperp}` (`line 264`), `\eqref{gamma}`–
  `\eqref{gamma2}` (`lines 270–284`), Lemma 2.1 (`\label{gamma1}`, `lines 288–320`), and Lemma 2.2
  (`\label{spherele}`, `lines 324–337`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_27191

open Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Sph (d : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin d)) 1
private abbrev Grass (n m : ℕ) := projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m
local notation "σ[" d "]" => TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))

/-! ### 1. Marstrand's Euclidean Projection Theorem -/

/-- Analytic-set Euclidean Marstrand dimension preservation for $\dim_E A \le m$. -/
theorem marstrand_projection_dimH_of_analyticSet {n m : ℕ} (hm : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : AnalyticSet A) (hdim : dimH A ≤ m) :
    ∀ᵐ P ∂(grassmannianMeasure n m hm), dimH (P.1 '' A) = dimH A := by
  exact ae_dimH_image_proj_eq_of_analyticSet hm hA hdim

/-- Borel-set Euclidean Marstrand dimension preservation for $\dim_E A \le m$. -/
theorem marstrand_projection_dimH {n m : ℕ} (hm : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hdim : dimH A ≤ m) :
    ∀ᵐ P ∂(grassmannianMeasure n m hm), dimH (P.1 '' A) = dimH A := by
  exact ae_dimH_image_proj_eq hm hA hdim

/-- Analytic-set Euclidean Marstrand positive Hausdorff measure for $\dim_E A > m$. -/
theorem marstrand_projection_hausdorffMeasure_pos_of_analyticSet {n m : ℕ} (hm : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : AnalyticSet A) (hdim : (m : ℝ≥0∞) < dimH A) :
    ∀ᵐ P ∂(grassmannianMeasure n m hm), 0 < μH[(m : ℝ)] (P.1 '' A) := by
  exact ae_hausdorffMeasure_image_proj_pos_of_analyticSet hm hA hdim

/-- Borel-set Euclidean Marstrand positive Hausdorff measure for $\dim_E A > m$. -/
theorem marstrand_projection_hausdorffMeasure_pos {n m : ℕ} (hm : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hdim : (m : ℝ≥0∞) < dimH A) :
    ∀ᵐ P ∂(grassmannianMeasure n m hm), 0 < μH[(m : ℝ)] (P.1 '' A) := by
  exact ae_hausdorffMeasure_image_proj_pos hm hA hdim

/-- Equivalence between positive $m$-dimensional Lebesgue measure on $\mathrm{range}(P)$ and
positive ambient $m$-dimensional Hausdorff measure of $P(A)$. -/
theorem volume_range_proj_pos_iff_hausdorffMeasure_pos {n m : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    0 < (volume : Measure (LinearMap.range P.1.toLinearMap))
        (P.1.toLinearMap.rangeRestrict '' A) ↔ 0 < μH[(m : ℝ)] (P.1 '' A) := by
  let W : Submodule ℝ (Euc n) := LinearMap.range P.1.toLinearMap
  have hiso : Isometry (Subtype.val : W → Euc n) := Isometry.of_dist_eq fun _ _ ↦ rfl
  have hvol : (volume : Measure W) (P.1.toLinearMap.rangeRestrict '' A) = μHE[m] (P.1 '' A) := by
    rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
      finrank_range_of_mem_projectionGrassmannian P.2, ← hiso.euclideanHausdorffMeasure_image]
    congr 1; ext z; simp
  rw [hvol, Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.mul_pos_iff]
  have hc0 : ((volume : Measure (Euc m)).addHaarScalarFactor μH[(m : ℝ)] : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero m
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨pos_iff_ne_zero.mpr hc0, h⟩⟩

/-- Analytic-set Marstrand positive $m$-dimensional Lebesgue measure on $\mathrm{range}(P_V)$. -/
theorem marstrand_projection_volume_pos_of_analyticSet {n m : ℕ} (hm : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : AnalyticSet A) (hdim : (m : ℝ≥0∞) < dimH A) :
    ∀ᵐ P ∂(grassmannianMeasure n m hm), 0 < (volume : Measure (LinearMap.range P.1.toLinearMap))
      (P.1.toLinearMap.rangeRestrict '' A) := by
  filter_upwards [marstrand_projection_hausdorffMeasure_pos_of_analyticSet hm hA hdim] with P hP
  exact (volume_range_proj_pos_iff_hausdorffMeasure_pos P A).mpr hP

/-- Borel-set Marstrand positive $m$-dimensional Lebesgue measure on $\mathrm{range}(P_V)$. -/
theorem marstrand_projection_volume_pos {n m : ℕ} (hm : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hdim : (m : ℝ≥0∞) < dimH A) :
    ∀ᵐ P ∂(grassmannianMeasure n m hm), 0 < (volume : Measure (LinearMap.range P.1.toLinearMap))
      (P.1.toLinearMap.rangeRestrict '' A) := by
  exact marstrand_projection_volume_pos_of_analyticSet hm hA.analyticSet hdim

/-! ### 2. Orthogonal-Complement Measure Identity and Grassmannian/Sphere Tail Bounds -/

/-- The inverse of `orthComplProjEquiv n m hm` acts on underlying projections by `.orthCompl`. -/
@[simp, grind =]
theorem coe_orthComplProjEquiv_symm {n m : ℕ} (hm : m ≤ n)
    (Q : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (n - m)) :
    ((orthComplProjEquiv n m hm).symm Q :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = Q.1.orthCompl := by
  have h := congrArg Subtype.val ((orthComplProjEquiv n m hm).apply_symm_apply Q)
  rw [coe_orthComplProjEquiv] at h
  exact (((orthComplProjEquiv n m hm).symm Q).1.orthCompl_orthCompl).symm.trans
    (congrArg ContinuousLinearMap.orthCompl h)

/-- Orthogonal-complement invariance of Grassmannian Haar probability measure. -/
theorem grassmannianMeasure_orthCompl_preimage {n m : ℕ} (hm : m ≤ n)
    (G : Set (projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)) :
    grassmannianMeasure n m hm G = grassmannianMeasure n (n - m) (Nat.sub_le n m)
      {Q | (orthComplProjEquiv n m hm).symm Q ∈ G} := by
  let e := (orthComplProjEquiv n m hm).toMeasurableEquiv
  change grassmannianMeasure n m hm G =
    grassmannianMeasure n (n - m) (Nat.sub_le n m) (e.symm ⁻¹' G)
  rw [← (measurePreserving_orthComplProj n m hm).map_eq]
  change grassmannianMeasure n m hm G = ((grassmannianMeasure n m hm).map e) (e.symm ⁻¹' G)
  rw [MeasurableEquiv.map_apply, preimage_preimage]; simp [e]

/-- Lebesgue integral change of variables $P \mapsto P^\perp$ between $\gamma_{n, m}$ and
$\gamma_{n, n - m}$. -/
theorem lintegral_grassmannianMeasure_orthCompl {n m : ℕ} (hm : m ≤ n)
    (f : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ≥0∞) :
    ∫⁻ P, f P.1.orthCompl ∂(grassmannianMeasure n m hm) =
      ∫⁻ Q, f Q.1 ∂(grassmannianMeasure n (n - m) (Nat.sub_le n m)) := by
  let e := (orthComplProjEquiv n m hm).toMeasurableEquiv
  rw [← (measurePreserving_orthComplProj n m hm).lintegral_comp_emb e.measurableEmbedding
    (fun Q ↦ f Q.1)]
  exact lintegral_congr fun P ↦ by rw [coe_orthComplProjEquiv]

/-- Small-ball anti-concentration $\gamma_{n, m}(\{V : |P_V(x)| < \delta\}) \lesssim
\delta^m |x|^{-m}$. -/
theorem grassmannian_norm_proj_lt_le {n m : ℕ} (hm : m ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ), 0 < δ →
      grassmannianMeasure n m hm {P | ‖P.1 x‖ < δ} ≤
        ENNReal.ofReal C * ENNReal.ofReal (δ ^ m) * (ENNReal.ofReal (‖x‖ ^ m))⁻¹ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · exact ⟨1, zero_lt_one, fun _ _ _ ↦ (measure_mono (subset_univ _)).trans_eq (by simp)⟩
  · exact MeasureTheory.grassmannianMeasure_norm_proj_lt_le hm1 hm

/-- Subcritical negative-moment bound on Grassmannians for $0 < s < m$. -/
theorem lintegral_grassmannian_norm_proj_rpow_neg_le {n m : ℕ} (hm : m ≤ n) {s : ℝ} (hs0 : 0 < s)
    (hsm : s < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      ∫⁻ P, ENNReal.ofReal ‖P.1 x‖ ^ (-s) ∂(grassmannianMeasure n m hm) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖x‖ ^ (-s) := by
  exact MeasureTheory.lintegral_norm_proj_rpow_neg_le
    (Nat.succ_le_of_lt (by exact_mod_cast hs0.trans hsm)) hm hs0 hsm

/-- Open-slab linear anti-concentration on the unit sphere of a real inner product space $E$. -/
theorem sphere_abs_inner_lt_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hd : 1 ≤ Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : E) (δ : ℝ), 0 < δ →
      TauCeti.Probability.uniformSphereMeasure E {e : sphere (0 : E) 1 | |⟪(e : E), x⟫_ℝ| < δ} ≤
        ENNReal.ofReal C * ENNReal.ofReal δ * (ENNReal.ofReal ‖x‖)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := MeasureTheory.uniformSphereMeasure_abs_inner_lt_le hd
  refine ⟨C, hC, fun x δ hδ ↦ ?_⟩; convert hbound x δ hδ using 2; ext e; simp [real_inner_comm]

/-- Closed-slab linear anti-concentration on the unit sphere of a real inner product space $E$. -/
theorem sphere_abs_inner_le_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hd : 1 ≤ Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : E) (δ : ℝ), 0 < δ →
      TauCeti.Probability.uniformSphereMeasure E {e : sphere (0 : E) 1 | |⟪(e : E), x⟫_ℝ| ≤ δ} ≤
        ENNReal.ofReal C * ENNReal.ofReal δ * (ENNReal.ofReal ‖x‖)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := sphere_abs_inner_lt_le hd
  refine ⟨2 * C, by positivity, fun x δ hδ ↦ ?_⟩
  have hsub : {e : sphere (0 : E) 1 | |⟪(e : E), x⟫_ℝ| ≤ δ} ⊆
      {e : sphere (0 : E) 1 | |⟪(e : E), x⟫_ℝ| < 2 * δ} :=
    fun _ he ↦ lt_of_le_of_lt (mem_ofPred_eq.mp he) (by linarith)
  refine (measure_mono hsub).trans ((hbound x (2 * δ) (by positivity)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (by positivity)]; ring_nf

/-! ### 3. Logarithmic and Subcritical Inverse Projection Integrals -/

private lemma exists_dyadic_shell_add {a y : ℝ} {N : ℕ} (ha : 0 < a) (hy0 : 0 ≤ y) (hN : 1 ≤ N)
    (hy : y < (2 : ℝ) ^ N * a) :
    ∃ j ∈ Finset.range N, (2 : ℝ) ^ j * a ≤ y + a ∧ y < (2 : ℝ) ^ (j + 1) * a := by
  by_cases hya : y < a
  · exact ⟨0, Finset.mem_range.mpr hN, by linarith, by simpa using hya.trans (by linarith)⟩
  · have hshell : ∀ M, a ≤ y → y < (2 : ℝ) ^ M * a →
        ∃ j ∈ Finset.range M, (2 : ℝ) ^ j * a ≤ y ∧ y < (2 : ℝ) ^ (j + 1) * a := fun M hay ↦ by
      induction M with
      | zero => intro h0; simp at h0; linarith
      | succ m ih =>
        intro hm; by_cases hlt : y < (2 : ℝ) ^ m * a
        · obtain ⟨j, hj, hj1, hj2⟩ := ih hlt
          exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hj1, hj2⟩
        · exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), not_lt.mp hlt, hm⟩
    obtain ⟨j, hj, hj1, hj2⟩ := hshell N (not_lt.mp hya) hy; exact ⟨j, hj, by linarith, hj2⟩

private lemma lintegral_sum_range {α : Type*} [MeasurableSpace α] (μ : Measure α) (N : ℕ)
    {g : ℕ → α → ℝ≥0∞} (hg : ∀ j, Measurable (g j)) :
    ∫⁻ x, (∑ j ∈ Finset.range N, g j x) ∂μ = ∑ j ∈ Finset.range N, ∫⁻ x, g j x ∂μ := by
  induction N with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ, add_comm _ (g m _)]
    rw [lintegral_add_left (hg m), ih, add_comm]

private lemma continuous_eval_grassmannian (n k : ℕ) (x : Euc n) :
    Continuous fun P : Grass n k ↦ P.1 x :=
  isBoundedBilinearMap_apply.continuous.comp (continuous_subtype_val.prodMk continuous_const)

/-- Logarithmic dyadic bound for shifted inverse Grassmannian projection norms. -/
theorem gamma1_inv_norm_proj_add_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 < t → t < ‖x‖ / 2 →
      ∫⁻ P, (ENNReal.ofReal (‖P.1 x‖ + t))⁻¹ ∂(grassmannianMeasure n k (by omega)) ≤
        ENNReal.ofReal (C * ‖x‖⁻¹ * Real.log (‖x‖ / t)) := by
  have hk_le : k ≤ n := by omega
  obtain ⟨C₀, hC₀, htail⟩ := MeasureTheory.grassmannianMeasure_norm_proj_lt_le hk1 hk_le
  let C : ℝ := C₀ * (2 : ℝ) ^ k * (2 / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C, by positivity, fun x t ht0 htx ↦ ?_⟩
  let γ := grassmannianMeasure n k hk_le; have hnx : 0 < ‖x‖ := by linarith
  let v : Euc n := ‖x‖⁻¹ • x; have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hnx)
  let a : ℝ := t / ‖x‖; have ha0 : 0 < a := div_pos ht0 hnx
  let L : ℝ := Real.log (‖x‖ / t) / Real.log 2; let N : ℕ := ⌊L⌋₊ + 1
  have hL_gt1 : 1 < L :=
    (one_lt_div hlog2).mpr (Real.log_lt_log two_pos (by rw [lt_div_iff₀ ht0]; linarith))
  have hN_le : (N : ℝ) ≤ (2 / Real.log 2) * Real.log (‖x‖ / t) := by
    have := Nat.floor_le (show 0 ≤ L by positivity)
    have : (N : ℝ) = (⌊L⌋₊ : ℝ) + 1 := by push_cast [N]; ring
    linarith [show 2 * L = (2 / Real.log 2) * Real.log (‖x‖ / t) by dsimp [L]; ring]
  have h2N_gt1 : 1 < (2 : ℝ) ^ N * a := by
    have hNL : L < (N : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one L
    have hpg : ‖x‖ / t < (2 : ℝ) ^ N := (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      (by rw [Real.log_pow]; exact (div_lt_iff₀ hlog2).mp hNL)
    dsimp [a]; rw [mul_div_assoc', one_lt_div hnx]; exact (div_lt_iff₀ ht0).mp hpg
  have h2j_le1 : ∀ j ∈ Finset.range N, (2 : ℝ) ^ j * a ≤ 1 := fun j hj ↦ by
    have hjl : (j : ℝ) ≤ L := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      |>.trans (Nat.floor_le (by positivity))
    have hpl : (2 : ℝ) ^ j ≤ ‖x‖ / t := (Real.log_le_log_iff (by positivity) (by positivity)).mp
      (by rw [Real.log_pow]; exact (le_div_iff₀ hlog2).mp hjl)
    dsimp [a]; rw [mul_div_assoc', div_le_one hnx]; exact (le_div_iff₀ ht0).mp hpl
  have hscale : ∀ P : Grass n k, (ENNReal.ofReal (‖P.1 x‖ + t))⁻¹ =
      ENNReal.ofReal ‖x‖⁻¹ * (ENNReal.ofReal (‖P.1 v‖ + a))⁻¹ := fun P ↦ by
    have hPx : ‖P.1 x‖ + t = ‖x‖ * (‖P.1 v‖ + a) := by
      rw [show P.1 v = ‖x‖⁻¹ • P.1 x from P.1.map_smul ‖x‖⁻¹ x, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnx.le)]; dsimp [a]; field_simp
    have hva : 0 < ‖P.1 v‖ + a := add_pos_of_nonneg_of_pos (norm_nonneg _) ha0
    rw [hPx, ← ENNReal.ofReal_inv_of_pos (mul_pos hnx hva), mul_inv,
      ENNReal.ofReal_mul (inv_nonneg.mpr hnx.le), ENNReal.ofReal_inv_of_pos hva]
  let Sj : ℕ → Set (Grass n k) := fun j ↦ {P | ‖P.1 v‖ < (2 : ℝ) ^ (j + 1) * a}
  have hS_meas : ∀ j, MeasurableSet (Sj j) :=
    fun _ ↦ (isOpen_lt (continuous_eval_grassmannian n k v).norm continuous_const).measurableSet
  have hdom : ∀ P : Grass n k, (ENNReal.ofReal (‖P.1 v‖ + a))⁻¹ ≤ ∑ j ∈ Finset.range N,
      (Sj j).indicator (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ j * a)⁻¹)) P := fun P ↦ by
    rw [← ENNReal.ofReal_inv_of_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) ha0)]
    have hPv_le1 : ‖P.1 v‖ ≤ 1 := (P.1.le_opNorm v).trans
      (by simpa [hv_norm] using norm_le_one_of_mem_projectionGrassmannian P.2)
    obtain ⟨j, hjN, hj_lo, hj_hi⟩ := exists_dyadic_shell_add ha0 (norm_nonneg _)
      (Nat.succ_le_succ (Nat.zero_le _)) (hPv_le1.trans_lt h2N_gt1)
    refine (ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) hj_lo)).trans ?_
    rw [← indicator_of_mem (show P ∈ Sj j from hj_hi)
      (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ j * a)⁻¹))]
    exact Finset.single_le_sum
      (f := fun i ↦ (Sj i).indicator (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ i * a)⁻¹)) P)
      (fun _ _ ↦ zero_le) hjN
  have hSj_bound : ∀ j ∈ Finset.range N, ENNReal.ofReal (((2 : ℝ) ^ j * a)⁻¹) * γ (Sj j) ≤
      ENNReal.ofReal (C₀ * (2 : ℝ) ^ k) := fun j hj ↦ by
    let r : ℝ := (2 : ℝ) ^ (j + 1) * a; have hr_pos : 0 < r := by positivity
    have hr_le2 : r ≤ 2 := by dsimp [r]; rw [pow_succ', mul_assoc]; linarith [h2j_le1 j hj]
    have htail_j := htail v r hr_pos
    rw [hv_norm, one_pow, ENNReal.ofReal_one, inv_one, mul_one] at htail_j
    refine (mul_le_mul_right htail_j _).trans ?_
    rw [← ENNReal.ofReal_mul hC₀.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
    have hrk : ((2 : ℝ) ^ j * a)⁻¹ * r ^ k = 2 * r ^ (k - 1) := by
      conv_lhs => rw [hk_eq, pow_succ']
      rw [show r = 2 * ((2 : ℝ) ^ j * a) by dsimp [r]; ring]
      field_simp [show (2 : ℝ) ^ j * a ≠ 0 by positivity]
    have := pow_le_pow_left₀ hr_pos.le hr_le2 (k - 1)
    have : (2 : ℝ) * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by conv_rhs => rw [hk_eq, pow_succ']
    nlinarith
  have hv_int : ∫⁻ P, (ENNReal.ofReal (‖P.1 v‖ + a))⁻¹ ∂γ ≤
      ENNReal.ofReal (C * Real.log (‖x‖ / t)) := by
    have hmj : ∀ j, Measurable ((Sj j).indicator fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ j * a)⁻¹)) :=
      fun j ↦ measurable_const.indicator (hS_meas j)
    calc ∫⁻ P, (ENNReal.ofReal (‖P.1 v‖ + a))⁻¹ ∂γ
        ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal (((2 : ℝ) ^ j * a)⁻¹) * γ (Sj j) :=
          (lintegral_mono hdom).trans_eq ((lintegral_sum_range γ N hmj).trans
            (Finset.sum_congr rfl fun j _ ↦ lintegral_indicator_const (hS_meas j) _))
      _ ≤ ∑ _j ∈ Finset.range N, ENNReal.ofReal (C₀ * (2 : ℝ) ^ k) := Finset.sum_le_sum hSj_bound
      _ = ENNReal.ofReal ((N : ℝ) * (C₀ * (2 : ℝ) ^ k)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast N,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      _ ≤ ENNReal.ofReal (C * Real.log (‖x‖ / t)) := ENNReal.ofReal_le_ofReal (by
          have := mul_le_mul_of_nonneg_right hN_le (show 0 ≤ C₀ * (2 : ℝ) ^ k by positivity)
          dsimp [C]; linarith)
  have hm_va : Measurable fun P : Grass n k ↦ (ENNReal.ofReal (‖P.1 v‖ + a))⁻¹ :=
    (ENNReal.measurable_ofReal.comp
      (((continuous_eval_grassmannian n k v).norm.add continuous_const).measurable)).inv
  simp_rw [hscale]; rw [lintegral_const_mul _ hm_va]
  refine (mul_le_mul_right hv_int _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hnx.le)]; congr 1; ring

/-- Bochner integral logarithmic bound for shifted inverse Grassmannian projection norms. -/
theorem integral_gamma1_inv_norm_proj_add_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 < t → t < ‖x‖ / 2 →
      ∫ P, (‖P.1 x‖ + t)⁻¹ ∂(grassmannianMeasure n k (by omega)) ≤
        C * ‖x‖⁻¹ * Real.log (‖x‖ / t) := by
  obtain ⟨C, hC, hlint⟩ := gamma1_inv_norm_proj_add_le (n := n) (k := k) hk1 hkn
  refine ⟨C, hC, fun x t ht0 htx ↦ ?_⟩
  let γ := grassmannianMeasure n k (by omega)
  have hpos (P : Grass n k) : 0 < ‖P.1 x‖ + t := add_pos_of_nonneg_of_pos (norm_nonneg _) ht0
  have hg_cont : Continuous fun P : Grass n k ↦ (‖P.1 x‖ + t)⁻¹ :=
    ((continuous_eval_grassmannian n k x).norm.add continuous_const).inv₀ fun P ↦ (hpos P).ne'
  have hg_int : Integrable (fun P : Grass n k ↦ (‖P.1 x‖ + t)⁻¹) γ :=
    Integrable.of_bound hg_cont.aestronglyMeasurable t⁻¹ (Eventually.of_forall fun P ↦ by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hpos P).le)]
      exact inv_anti₀ ht0 (le_add_of_nonneg_left (norm_nonneg _)))
  have hg_nn : 0 ≤ᵐ[γ] fun P : Grass n k ↦ (‖P.1 x‖ + t)⁻¹ :=
    Eventually.of_forall fun P ↦ inv_nonneg.mpr (hpos P).le
  have hnx : 0 < ‖x‖ := by linarith
  have hlog_pos : 0 < Real.log (‖x‖ / t) := Real.log_pos (by rw [one_lt_div ht0]; linarith)
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
    lintegral_congr fun P ↦ ENNReal.ofReal_inv_of_pos (hpos P)]; exact hlint x t ht0 htx

/-- Inverse projection norm bound $\int |P_V(x)|^{-1}\,d\gamma_{n, k}(V) \lesssim |x|^{-1}$. -/
theorem gamma1_inv_norm_proj_le {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      ∫⁻ P, (ENNReal.ofReal ‖P.1 x‖)⁻¹ ∂(grassmannianMeasure n k (by omega)) ≤
        ENNReal.ofReal C * (ENNReal.ofReal ‖x‖)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := MeasureTheory.lintegral_norm_proj_rpow_neg_le
    (by omega : 1 ≤ k) (by omega : k ≤ n) zero_lt_one (by exact_mod_cast hk2)
  exact ⟨C, hC, fun x ↦ by simpa only [ENNReal.rpow_neg_one] using hbound x⟩

/-! ### 4. Spherical Polar-Coordinate Disintegration and Collar Sphere Comparison -/

@[fun_prop]
private lemma continuous_ofLp {d : ℕ} (i : Fin d) : Continuous fun x : Euc d ↦ x.ofLp i :=
  (EuclideanSpace.proj i).continuous

/-- Collar subset $S^k_c = \{e \in S^k : |e_1| > c,\ |e_2| > c\}$ of $S^k$. -/
def collarSphere (k : ℕ) (c : ℝ) : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  {e | c < ‖spatialPart e.1‖ ∧ c < |timePart e.1|}

/-- Unfolding identity for `collarSphere`. -/
theorem collarSphere_def (k : ℕ) (c : ℝ) :
    collarSphere k c = {e | c < ‖spatialPart e.1‖ ∧ c < |timePart e.1|} := by rfl

/-- Membership characterization for `collarSphere`. -/
@[simp, grind =]
theorem mem_collarSphere_iff {k : ℕ} {c : ℝ} {e : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1} :
    e ∈ collarSphere k c ↔ c < ‖spatialPart e.1‖ ∧ c < |timePart e.1| := by rfl

/-- `collarSphere k c` is open in the unit sphere $S^k$. -/
theorem isOpen_collarSphere (k : ℕ) (c : ℝ) : IsOpen (collarSphere k c) := by
  exact (isOpen_lt continuous_const (by fun_prop : Continuous fun e : Sph (k + 1) ↦
    ‖spatialPart e.1‖)).inter (isOpen_lt continuous_const
      (by fun_prop : Continuous fun e : Sph (k + 1) ↦ |timePart e.1|))

/-- `collarSphere k c` is Borel measurable in $S^k$. -/
theorem measurableSet_collarSphere (k : ℕ) (c : ℝ) : MeasurableSet (collarSphere k c) := by
  exact (isOpen_collarSphere k c).measurableSet

/-- Linear isometric meridian plane embedding $(u_0, u_1) \mapsto (u_0 v, u_1)$. -/
def meridianEmbed {k : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) where
  toFun u := mkSpaceTime (u.ofLp 0 • v.1) (u.ofLp 1)
  map_add' u w := by
    change mkSpaceTime ((u.ofLp 0 + w.ofLp 0) • v.1) (u.ofLp 1 + w.ofLp 1) = _
    rw [add_smul, mkSpaceTime_add]
  map_smul' c u := by
    change mkSpaceTime ((c * u.ofLp 0) • v.1) (c * u.ofLp 1) = _; rw [mul_smul, mkSpaceTime_smul]
    rfl
  norm_map' u := by
    have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg u)]
    change ‖mkSpaceTime (u.ofLp 0 • v.1) (u.ofLp 1)‖ ^ 2 = ‖u‖ ^ 2
    rw [norm_sq_eq_spatial_add_time, spatialPart_mkSpaceTime, timePart_mkSpaceTime, norm_smul, hv,
      mul_one, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Evaluation of `meridianEmbed v` on `u : EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem meridianEmbed_apply {k : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (u : EuclideanSpace ℝ (Fin 2)) :
    meridianEmbed v u = mkSpaceTime (u.ofLp 0 • v.1) (u.ofLp 1) := by rfl

/-- Spatial part of `meridianEmbed v u`. -/
theorem spatialPart_meridianEmbed {k : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (u : EuclideanSpace ℝ (Fin 2)) : spatialPart (meridianEmbed v u) = u.ofLp 0 • v.1 := by simp

/-- Time part of `meridianEmbed v u`. -/
theorem timePart_meridianEmbed {k : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (u : EuclideanSpace ℝ (Fin 2)) : timePart (meridianEmbed v u) = u.ofLp 1 := by simp

/-- Induced isometric great-circle map $S^1 \to S^k$ along $v \in S^{k - 1}$. -/
def meridianCircle {k : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
  fun u ↦ ⟨meridianEmbed v u.1, by
    rw [mem_sphere_zero_iff_norm, LinearIsometry.norm_map]; exact mem_sphere_zero_iff_norm.mp u.2⟩

/-- Ambient vector of `meridianCircle v u`. -/
@[simp, grind =]
theorem coe_meridianCircle {k : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (meridianCircle v u : EuclideanSpace ℝ (Fin (k + 1))) =
      mkSpaceTime (u.1.ofLp 0 • v.1) (u.1.ofLp 1) := by rfl

/-- Spatial part of `(meridianCircle v u).1`. -/
theorem spatialPart_meridianCircle {k : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    spatialPart (meridianCircle v u).1 = u.1.ofLp 0 • v.1 := by simp

/-- Time part of `(meridianCircle v u).1`. -/
theorem timePart_meridianCircle {k : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    timePart (meridianCircle v u).1 = u.1.ofLp 1 := by simp

/-- Joint continuity of `(v, u) ↦ meridianCircle v u` on $S^{k - 1} \times S^1$. -/
@[continuity, fun_prop]
theorem continuous_meridianCircle_uncurry (k : ℕ) :
    Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ meridianCircle p.1 p.2 := by
  refine Continuous.subtype_mk ((?h : Continuous fun p : Sph k × Sph 2 ↦
    spatialIncl (p.2.1.ofLp 0 • p.1.1) + p.2.1.ofLp 1 • verticalUnit k).congr
      fun _ ↦ (mkSpaceTime_def _ _).symm) _; fun_prop

/-- Continuity of `meridianCircle v` for fixed $v \in S^{k - 1}$. -/
@[continuity, fun_prop]
theorem continuous_meridianCircle {k : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    Continuous (meridianCircle v) := by fun_prop

/-- The collar meridian arc $C_v = \{e \in S^k_c : e_1 / |e_1| = v\}$ over $v \in S^{k - 1}$. -/
def meridianArc (k : ℕ) (c : ℝ) (v : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  {e ∈ collarSphere k c | ‖spatialPart e.1‖⁻¹ • spatialPart e.1 = v.1}

/-- Unfolding identity for `meridianArc`. -/
theorem meridianArc_def (k : ℕ) (c : ℝ) (v : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    meridianArc k c v = {e ∈ collarSphere k c | ‖spatialPart e.1‖⁻¹ • spatialPart e.1 = v.1} := by
  rfl

/-- Membership characterization for `meridianArc`. -/
@[simp, grind =]
theorem mem_meridianArc_iff {k : ℕ} {c : ℝ} {v : sphere (0 : EuclideanSpace ℝ (Fin k)) 1}
    {e : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1} :
    e ∈ meridianArc k c v ↔
      e ∈ collarSphere k c ∧ ‖spatialPart e.1‖⁻¹ • spatialPart e.1 = v.1 := by rfl

/-- Pulling back $B \cap C_v$ along `meridianCircle v` for $B \subseteq S^k_c$ ($c > 0$). -/
theorem preimage_meridianCircle_inter_meridianArc {k : ℕ} {c : ℝ} (hc : 0 < c)
    (v : sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    {B : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)} (hB : B ⊆ collarSphere k c) :
    meridianCircle v ⁻¹' (B ∩ meridianArc k c v) =
      {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        0 < u.1.ofLp 0 ∧ meridianCircle v u ∈ B} := by
  have hv_norm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  ext u; simp only [mem_preimage, mem_inter_iff, mem_meridianArc_iff, mem_ofPred_eq]
  refine ⟨fun ⟨huB, hu_col, hdir⟩ ↦ ⟨?_, huB⟩, fun ⟨hu0, huB⟩ ↦ ⟨huB, hB huB, ?_⟩⟩
  · have hc_sp : c < |u.1.ofLp 0| := by
      simpa [norm_smul, hv_norm, Real.norm_eq_abs] using hu_col.1
    by_contra hnp; have hneg : u.1.ofLp 0 < 0 := lt_of_le_of_ne (not_lt.mp hnp) fun h0 ↦ by
      simp [h0] at hc_sp; linarith
    rw [spatialPart_meridianCircle, norm_smul, hv_norm, mul_one, Real.norm_eq_abs,
      abs_of_neg hneg, smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hneg.ne, neg_one_smul] at hdir
    have hn2 := congrArg (fun x : Euc k ↦ ‖x + v.1‖) hdir
    simp [← two_smul ℝ v.1, norm_smul, hv_norm] at hn2
  · rw [spatialPart_meridianCircle, norm_smul, hv_norm, mul_one, Real.norm_of_nonneg hu0.le,
      inv_smul_smul₀ hu0.ne']

private def meridianConstENNReal (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2)) *
    (volume : Measure (Euc k)).toSphere univ * (volume : Measure (Euc 2)).toSphere univ *
    ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ k * Real.exp (-ρ ^ 2 / 2))

/-- Normalization constant $\kappa_k > 0$ in the polar meridian disintegration on $S^k$. -/
def sphericalMeridianConst (k : ℕ) : ℝ := (meridianConstENNReal k).toReal

/-- Unfolding identity for `sphericalMeridianConst`. -/
theorem sphericalMeridianConst_def (k : ℕ) :
    sphericalMeridianConst k =
      (ENNReal.ofReal ((2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2)) *
        (volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere univ *
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere univ *
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ k * Real.exp (-ρ ^ 2 / 2))).toReal := by rfl

private lemma toSphere_eq_smul_unifSph {d : ℕ} (hd : 1 ≤ d) :
    (volume : Measure (Euc d)).toSphere = (volume : Measure (Euc d)).toSphere univ • σ[d] := by
  have : Nontrivial (Euc d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have h0 : (volume : Measure (Euc d)).toSphere univ ≠ 0 :=
    Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
  rw [TauCeti.Probability.uniformSphereMeasure_def, smul_smul,
    ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_smul]

private def spaceTimePair (k : ℕ) (p : Euc k × ℝ) : Euc (k + 1) := mkSpaceTime p.1 p.2
@[fun_prop] private lemma continuous_spaceTimePair (k : ℕ) : Continuous (spaceTimePair k) :=
  (by fun_prop : Continuous fun p : Euc k × ℝ ↦ spatialIncl p.1 + p.2 • verticalUnit k).congr
    fun p ↦ (mkSpaceTime_def p.1 p.2).symm

private lemma measurePreserving_spaceTimePair (k : ℕ) :
    MeasurePreserving (spaceTimePair k) ((volume : Measure (Euc k)).prod (volume : Measure ℝ))
      (volume : Measure (Euc (k + 1))) := by
  have hswap : MeasurePreserving Prod.swap
      ((volume : Measure (Fin k → ℝ)).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  have h1 := hswap.comp
    ((PiLp.volume_preserving_ofLp (Fin k)).prod (MeasurePreserving.id (volume : Measure ℝ)))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ)))
      (volume : Measure (Fin (k + 1) → ℝ)) := by
    simpa [volume_pi] using (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ (volume : Measure ℝ)) (Fin.last k)).symm
  convert ((PiLp.volume_preserving_toLp (Fin (k + 1))).comp h2).comp h1 using 1
  ext p i; change (mkSpaceTime p.1 p.2).ofLp i = _
  rw [mkSpaceTime_def]; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

private def finTwoPair (p : ℝ × ℝ) : Euc 2 := WithLp.toLp 2 ![p.1, p.2]
@[fun_prop] private lemma continuous_finTwoPair : Continuous finTwoPair :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)

private lemma measurePreserving_finTwoPair : MeasurePreserving finTwoPair
    ((volume : Measure ℝ).prod (volume : Measure ℝ)) (volume : Measure (Euc 2)) := by
  have h := (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  convert h using 1; ext p i; fin_cases i <;> rfl

private lemma measurableSet_posFirst : MeasurableSet {u : Sph 2 | 0 < u.1.ofLp 0} :=
  (isOpen_lt continuous_const (by fun_prop)).measurableSet

private lemma measurable_setLIntegral_posFirst {k : ℕ} {g : Sph k × Sph 2 → ℝ≥0∞}
    (hg : Measurable g) :
    Measurable fun v : Sph k ↦ ∫⁻ u in {u : Sph 2 | 0 < u.1.ofLp 0}, g (v, u) ∂σ[2] := by
  have hm : Measurable fun p : Sph k × Sph 2 ↦
      {u : Sph 2 | 0 < u.1.ofLp 0}.indicator (fun u ↦ g (p.1, u)) p.2 :=
    Measurable.ite (measurableSet_posFirst.preimage measurable_snd) hg measurable_const
  simpa only [lintegral_indicator measurableSet_posFirst] using hm.lintegral_prod_right'

private lemma setLIntegral_meridian_indicator {k : ℕ} (v : Sph k) {B : Set (Sph (k + 1))}
    (hB : MeasurableSet B) (g : Sph 2 → ℝ≥0∞) :
    (∫⁻ u in {u : Sph 2 | 0 < u.1.ofLp 0}, g u * B.indicator 1 (meridianCircle v u) ∂σ[2]) =
      ∫⁻ u in {u : Sph 2 | 0 < u.1.ofLp 0 ∧ meridianCircle v u ∈ B}, g u ∂σ[2] := by
  have hS : MeasurableSet {u : Sph 2 | 0 < u.1.ofLp 0 ∧ meridianCircle v u ∈ B} :=
    measurableSet_posFirst.inter ((continuous_meridianCircle v).measurable hB)
  rw [← lintegral_indicator measurableSet_posFirst, ← lintegral_indicator hS]
  refine lintegral_congr fun u ↦ ?_
  by_cases h0 : 0 < u.1.ofLp 0 <;> by_cases h1 : meridianCircle v u ∈ B <;>
    simp [Set.indicator, h0, h1]

private lemma lintegral_unifSph_eq_meridianConstENNReal {k : ℕ} (hk : 1 ≤ k)
    {f : Sph (k + 1) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ e, f e ∂σ[k + 1] = meridianConstENNReal k *
      ∫⁻ v, ∫⁻ u in {u : Sph 2 | 0 < u.1.ofLp 0},
        ENNReal.ofReal (u.1.ofLp 0 ^ (k - 1)) * f (meridianCircle v u) ∂σ[2] ∂σ[k] := by
  have : Nontrivial (Euc k) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have : Nontrivial (Euc 2) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  let e₀ : Sph (k + 1) := ⟨verticalUnit k, by rw [mem_sphere_zero_iff_norm, norm_verticalUnit]⟩
  let cG : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2))
  let F : Euc (k + 1) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 2)) * f (TauCeti.sphereDirection e₀ z)
  have hF : Measurable F :=
    (by fun_prop : Measurable fun z : Euc (k + 1) ↦ ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 2))).mul
      (hf.comp (TauCeti.measurable_sphereDirection e₀))
  let I : ℝ≥0∞ := ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ k * Real.exp (-ρ ^ 2 / 2))
  let Ak := (volume : Measure (Euc k)).toSphere univ
  let A2 := (volume : Measure (Euc 2)).toSphere univ
  have hlhs : ∫⁻ e, f e ∂σ[k + 1] = cG * ∫⁻ z : Euc (k + 1), F z := by
    let φG : Euc (k + 1) → ℝ≥0∞ :=
      fun x ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))
    rw [← TauCeti.Probability.stdGaussian_map_sphereDirection e₀,
      lintegral_map hf (TauCeti.measurable_sphereDirection e₀),
      TauCeti.Probability.stdGaussian_eq_withDensity_norm (Euc (k + 1)),
      finrank_euclideanSpace_fin]
    change (∫⁻ a, (f ∘ TauCeti.sphereDirection e₀) a ∂(volume : Measure (Euc (k + 1))).withDensity
      φG) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (hf.comp (TauCeti.measurable_sphereDirection e₀))]
    have hpt (z : Euc (k + 1)) : (φG * (f ∘ TauCeti.sphereDirection e₀)) z = cG * F z := by
      change φG z * f (TauCeti.sphereDirection e₀ z) = cG * F z
      dsimp only [φG, F]; rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), mul_assoc]
    simp_rw [hpt]; exact lintegral_const_mul _ hF
  have hm_sp := (continuous_spaceTimePair k).measurable
  have hsplit : ∫⁻ z : Euc (k + 1), F z = ∫⁻ x : Euc k, ∫⁻ t : ℝ, F (mkSpaceTime x t) := by
    rw [← (measurePreserving_spaceTimePair k).lintegral_comp hF,
      lintegral_prod (fun p ↦ F (spaceTimePair k p)) (hF.comp hm_sp).aemeasurable]; rfl
  have hxt_meas : Measurable fun x : Euc k ↦ ∫⁻ t : ℝ, F (mkSpaceTime x t) :=
    (hF.comp hm_sp).lintegral_prod_right'
  let S2pos : Set (Sph 2) := {u | 0 < u.1.ofLp 0}
  have hv_eq : ∀ v : Sph k, (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (k - 1)) * ∫⁻ t : ℝ, F (mkSpaceTime (r • v.1) t)) =
      (A2 * I) * ∫⁻ u in S2pos, ENNReal.ofReal (u.1.ofLp 0 ^ (k - 1)) * f (meridianCircle v u)
        ∂σ[2] := fun v ↦ by
    let Wpos : Set (Euc 2) := {w | 0 < w.ofLp 0}
    let Gv : Euc 2 → ℝ≥0∞ := fun w ↦
      Wpos.indicator (fun w ↦ ENNReal.ofReal (w.ofLp 0 ^ (k - 1)) * F (meridianEmbed v w)) w
    have hGv_meas : Measurable Gv :=
      ((by fun_prop : Measurable fun w : Euc 2 ↦ ENNReal.ofReal (w.ofLp 0 ^ (k - 1))).mul
        (hF.comp (meridianEmbed v).continuous.measurable)).indicator
        (isOpen_lt continuous_const (by fun_prop)).measurableSet
    have hlhs_v : (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (k - 1)) * ∫⁻ t : ℝ, F (mkSpaceTime (r • v.1) t)) =
        ∫⁻ w, Gv w ∂(volume : Measure (Euc 2)) := by
      rw [← measurePreserving_finTwoPair.lintegral_comp hGv_meas,
        lintegral_prod (fun p : ℝ × ℝ ↦ Gv (finTwoPair p))
          (hGv_meas.comp continuous_finTwoPair.measurable).aemeasurable,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r ↦ ?_
      have hm_t : Measurable fun t : ℝ ↦ F (mkSpaceTime (r • v.1) t) :=
        hF.comp (by fun_prop : Measurable fun t : ℝ ↦ spaceTimePair k (r • v.1, t))
      have hc_ind : (Ioi (0 : ℝ)).indicator
          (fun r ↦ ENNReal.ofReal (r ^ (k - 1)) * ∫⁻ t : ℝ, F (mkSpaceTime (r • v.1) t)) r =
          (Ioi (0 : ℝ)).indicator (fun r ↦ ENNReal.ofReal (r ^ (k - 1))) r *
            ∫⁻ t : ℝ, F (mkSpaceTime (r • v.1) t) := by
        by_cases hr : 0 < r <;> simp [Set.indicator, hr]
      rw [hc_ind, ← lintegral_const_mul _ hm_t]; refine lintegral_congr fun t ↦ ?_
      by_cases hr : 0 < r <;> simp [Gv, Wpos, finTwoPair, Set.indicator, hr]
    rw [hlhs_v, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hGv_meas,
      show Module.finrank ℝ (Euc 2) - 1 = 1 by rw [finrank_euclideanSpace_fin]]
    have hu_inner : ∀ u : Sph 2,
        (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ 1) * Gv (ρ • (u : Euc 2))) =
          S2pos.indicator (fun u ↦ I *
            (ENNReal.ofReal (u.1.ofLp 0 ^ (k - 1)) * f (meridianCircle v u))) u := fun u ↦ by
      by_cases hu : u ∈ S2pos
      · rw [indicator_of_mem hu]
        have hcongr2 : ∀ ρ ∈ Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ 1) * Gv (ρ • (u : Euc 2)) =
            ENNReal.ofReal (ρ ^ k * Real.exp (-ρ ^ 2 / 2)) *
              (ENNReal.ofReal (u.1.ofLp 0 ^ (k - 1)) * f (meridianCircle v u)) := fun ρ hρ ↦ by
          have hρ0 : 0 < ρ := hρ; have hu0 : 0 < u.1.ofLp 0 := hu
          dsimp only [Gv, F]
          rw [indicator_of_mem (show ρ • (u : Euc 2) ∈ Wpos from mul_pos hρ0 hu0)]
          have hn_emb : ‖meridianEmbed v (ρ • (u : Euc 2))‖ = ρ := by
            rw [LinearIsometry.norm_map, norm_smul, Real.norm_of_nonneg hρ0.le,
              mem_sphere_zero_iff_norm.mp u.2, mul_one]
          have hdir_eq : TauCeti.sphereDirection e₀ (meridianEmbed v (ρ • (u : Euc 2))) =
              meridianCircle v u := by
            rw [show meridianEmbed v (ρ • (u : Euc 2)) = ρ • (meridianCircle v u).1 from
              (meridianEmbed v).map_smul ρ u.1,
              TauCeti.sphereDirection_smul_of_pos e₀ hρ0 (meridianCircle v u)]
          have hpow_ρ : ρ ^ 1 * (ρ * u.1.ofLp 0) ^ (k - 1) * Real.exp (-ρ ^ 2 / 2) =
              (ρ ^ k * Real.exp (-ρ ^ 2 / 2)) * u.1.ofLp 0 ^ (k - 1) := by
            rw [mul_pow, pow_one, ← show ρ * ρ ^ (k - 1) = ρ ^ k by
              conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']]; ring
          change ENNReal.ofReal (ρ ^ 1) * (ENNReal.ofReal ((ρ * u.1.ofLp 0) ^ (k - 1)) *
            (ENNReal.ofReal (Real.exp (-‖meridianEmbed v (ρ • (u : Euc 2))‖ ^ 2 / 2)) *
              f (TauCeti.sphereDirection e₀ (meridianEmbed v (ρ • (u : Euc 2)))))) = _
          rw [hn_emb, hdir_eq, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), hpow_ρ, ENNReal.ofReal_mul (by positivity),
            mul_assoc]
        rw [setLIntegral_congr_fun measurableSet_Ioi hcongr2, lintegral_mul_const _ (by fun_prop)]
      · rw [indicator_of_notMem hu]
        refine (setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_).trans lintegral_zero
        have hnm : ρ • (u : Euc 2) ∉ Wpos := fun hp ↦ hu ((mul_pos_iff_of_pos_left hρ).mp hp)
        dsimp only [Gv]; rw [indicator_of_notMem hnm, mul_zero]
    simp_rw [hu_inner]
    have hm_u : Measurable fun u : Sph 2 ↦
        ENNReal.ofReal (u.1.ofLp 0 ^ (k - 1)) * f (meridianCircle v u) :=
      (by fun_prop : Measurable fun u : Sph 2 ↦ ENNReal.ofReal (u.1.ofLp 0 ^ (k - 1))).mul
        (hf.comp (continuous_meridianCircle v).measurable)
    rw [toSphere_eq_smul_unifSph (by decide : 1 ≤ 2), lintegral_smul_measure, smul_eq_mul,
      lintegral_indicator measurableSet_posFirst, lintegral_const_mul _ hm_u, mul_assoc]
  rw [hlhs, hsplit, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hxt_meas,
    finrank_euclideanSpace_fin]; simp_rw [hv_eq]
  have hm_v : Measurable fun v : Sph k ↦ ∫⁻ u in S2pos,
      ENNReal.ofReal (u.1.ofLp 0 ^ (k - 1)) * f (meridianCircle v u) ∂σ[2] :=
    measurable_setLIntegral_posFirst ((by fun_prop : Measurable fun p : Sph k × Sph 2 ↦
      ENNReal.ofReal (p.2.1.ofLp 0 ^ (k - 1))).mul
      (hf.comp (continuous_meridianCircle_uncurry k).measurable))
  rw [toSphere_eq_smul_unifSph hk, lintegral_smul_measure, smul_eq_mul,
    lintegral_const_mul _ hm_v]
  change cG * (Ak * ((A2 * I) * _)) = (cG * Ak * A2 * I) * _; ring

private lemma meridianConstENNReal_ne_zero_and_ne_top {k : ℕ} (hk : 1 ≤ k) :
    meridianConstENNReal k ≠ 0 ∧ meridianConstENNReal k ≠ ⊤ := by
  have : Nontrivial (Euc (k + 1)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have h1 := lintegral_unifSph_eq_meridianConstENNReal hk (f := fun _ ↦ 1) measurable_const
  rw [lintegral_const, measure_univ, one_mul] at h1
  set J := ∫⁻ v, ∫⁻ u in {u : Sph 2 | 0 < u.1.ofLp 0}, ENNReal.ofReal (u.1.ofLp 0 ^ (k - 1)) * 1
    ∂σ[2] ∂σ[k]
  refine ⟨fun h0 ↦ by simp [h0] at h1, fun htop ↦ ?_⟩
  rcases eq_or_ne J 0 with hJ0 | hJ
  · rw [hJ0, mul_zero] at h1; exact one_ne_zero h1
  · rw [htop, ENNReal.top_mul hJ] at h1; exact ENNReal.one_ne_top h1

/-- Strictly positive normalization constant $\kappa_k > 0$ for $k \ge 1$. -/
theorem sphericalMeridianConst_pos {k : ℕ} (hk : 1 ≤ k) : 0 < sphericalMeridianConst k := by
  exact ENNReal.toReal_pos (meridianConstENNReal_ne_zero_and_ne_top hk).1
    (meridianConstENNReal_ne_zero_and_ne_top hk).2

/-- Polar-coordinate meridian disintegration on $S^k \subset \mathbb{R}^k \times \mathbb{R}$. -/
theorem lintegral_uniformSphereMeasure_meridian {k : ℕ} (hk : 1 ≤ k)
    {f : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ e, f e ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (k + 1)))) =
      ENNReal.ofReal (sphericalMeridianConst k) *
        ∫⁻ v, ∫⁻ u in {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | 0 < u.1.ofLp 0},
          ENNReal.ofReal (u.1.ofLp 0 ^ (k - 1)) * f (meridianCircle v u)
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))) := by
  rw [lintegral_unifSph_eq_meridianConstENNReal hk hf, sphericalMeridianConst,
    ENNReal.ofReal_toReal (meridianConstENNReal_ne_zero_and_ne_top hk).2]

/-- Set-measure polar meridian disintegration on $S^k$ ($k \ge 1$) for Borel $B \subseteq S^k$. -/
theorem uniformSphereMeasure_eq_lintegral_meridian {k : ℕ} (hk : 1 ≤ k)
    {B : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)} (hB : MeasurableSet B) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (k + 1))) B =
      ENNReal.ofReal (sphericalMeridianConst k) *
        ∫⁻ v, ∫⁻ u in {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
            0 < u.1.ofLp 0 ∧ meridianCircle v u ∈ B}, ENNReal.ofReal (u.1.ofLp 0 ^ (k - 1))
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))) := by
  have hmB : Measurable (B.indicator (1 : Sph (k + 1) → ℝ≥0∞)) := measurable_const.indicator hB
  rw [← lintegral_indicator_one hB, lintegral_uniformSphereMeasure_meridian hk hmB]
  congr 1; exact lintegral_congr fun v ↦ setLIntegral_meridian_indicator v hB _

/-- Two-sided meridian disintegration bounds on the collar sphere $S^k_c$ ($k \ge 1$, $c > 0$). -/
theorem spherele_collarSphere {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc0 : 0 < c) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ B : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1),
        MeasurableSet B → B ⊆ collarSphere k c →
          ENNReal.ofReal C₁ *
            ∫⁻ v, TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
              {u | 0 < u.1.ofLp 0 ∧ meridianCircle v u ∈ B}
              ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))) ≤
            TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (k + 1))) B ∧
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (k + 1))) B ≤
            ENNReal.ofReal C₂ *
              ∫⁻ v, TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
                {u | 0 < u.1.ofLp 0 ∧ meridianCircle v u ∈ B}
                ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))) := by
  let κ := sphericalMeridianConst k; have hκ : 0 < κ := sphericalMeridianConst_pos hk
  refine ⟨κ * c ^ (k - 1), κ, by positivity, hκ, fun B hB hBsub ↦ ?_⟩
  let Uv : Sph k → Set (Sph 2) := fun v ↦ {u | 0 < u.1.ofLp 0 ∧ meridianCircle v u ∈ B}
  have hUv_meas (v : Sph k) : MeasurableSet (Uv v) :=
    measurableSet_posFirst.inter ((continuous_meridianCircle v).measurable hB)
  have hm_Uv : Measurable fun v ↦ σ[2] (Uv v) := by
    have heq : (fun v ↦ σ[2] (Uv v)) = fun v ↦ ∫⁻ u in {u : Sph 2 | 0 < u.1.ofLp 0},
        B.indicator 1 (meridianCircle v u) ∂σ[2] :=
      funext fun v ↦ by simpa [Uv] using (setLIntegral_meridian_indicator v hB 1).symm
    rw [heq]; exact measurable_setLIntegral_posFirst
      ((measurable_const.indicator hB).comp (continuous_meridianCircle_uncurry k).measurable)
  have hu_bounds : ∀ v (u : Sph 2), u ∈ Uv v →
      c ^ (k - 1) ≤ u.1.ofLp 0 ^ (k - 1) ∧ u.1.ofLp 0 ^ (k - 1) ≤ 1 := fun v u ⟨hu0, huB⟩ ↦ by
    have hc_lt : c < u.1.ofLp 0 := by
      simpa [norm_smul, mem_sphere_zero_iff_norm.mp v.2, Real.norm_of_nonneg hu0.le]
        using (hBsub huB).1
    have hu_le1 : u.1.ofLp 0 ≤ 1 := by
      simpa [Real.norm_of_nonneg hu0.le, mem_sphere_zero_iff_norm.mp u.2]
        using PiLp.norm_apply_le u.1 0
    exact ⟨pow_le_pow_left₀ hc0.le hc_lt.le (k - 1),
      (pow_le_pow_left₀ hu0.le hu_le1 (k - 1)).trans_eq (one_pow _)⟩
  rw [uniformSphereMeasure_eq_lintegral_meridian hk hB]; constructor
  · have hlo (v : Sph k) : ENNReal.ofReal (c ^ (k - 1)) * σ[2] (Uv v) ≤
        ∫⁻ u in Uv v, ENNReal.ofReal (u.1.ofLp 0 ^ (k - 1)) ∂σ[2] := by
      rw [← setLIntegral_const (Uv v) (ENNReal.ofReal (c ^ (k - 1)))]
      exact setLIntegral_mono' (hUv_meas v) fun _ hu ↦
        ENNReal.ofReal_le_ofReal (hu_bounds v _ hu).1
    rw [ENNReal.ofReal_mul hκ.le, mul_assoc]
    change ENNReal.ofReal κ * (ENNReal.ofReal (c ^ (k - 1)) * ∫⁻ v, σ[2] (Uv v) ∂σ[k]) ≤ _
    rw [← lintegral_const_mul _ hm_Uv]; exact mul_le_mul_right (lintegral_mono hlo) _
  · refine mul_le_mul_right (lintegral_mono fun v ↦ ?_) _
    refine (setLIntegral_mono' (g := fun _ ↦ (1 : ℝ≥0∞)) (hUv_meas v) fun u hu ↦ ?_).trans_eq
      (by simp [Uv])
    simpa using ENNReal.ofReal_le_ofReal (hu_bounds v u hu).2

end Papers.arxiv_2606_27191
