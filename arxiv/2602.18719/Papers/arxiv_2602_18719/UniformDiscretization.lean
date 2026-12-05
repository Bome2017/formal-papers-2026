module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdellah Chkifa, Matthieu Dolbeault, David
   Krieg, Mario Ullrich, "Constructive discretization and approximation in reproducing kernel
   Hilbert spaces", arXiv:2602.18719, https://arxiv.org/abs/2602.18719. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2602_18719.RKHSPreliminaries

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid

/-!
# Kiefer–Wolfowitz Discretization, Equal-Weight Lower Bounds, and Best Uniform Approximation

This module establishes the Kiefer–Wolfowitz uniform-to-$L_2$ discretization theorem for
finite-dimensional subspaces of $B(D)$ on arbitrary sets $D$, the impossibility of universal
two-sided equal-weight $L_2$ discretization across probability spaces, and the attainment of best
uniform approximation in finite-dimensional subspaces of $B(D)$, under standard Lean axioms for
`arXiv:2602.18719`.

## Main declarations

* `Papers.«arxiv-2602.18719».lpNorm_two_sum_dirac` and
  `Papers.«arxiv-2602.18719».isProbabilityMeasure_sum_dirac`: explicit $L_2$ norm and probability
  measure criteria for finitely supported weighted sums of Dirac measures on discrete measurable
  spaces.
* `Papers.«arxiv-2602.18719».kieferWolfowitz_finset`: discrete convex-combination form of the
  Kiefer–Wolfowitz theorem on a nonempty set `D`, producing a nonempty finite subset `s` and
  convex weights `p` such that `supNorm f ≤ √(m + ε) * √(∑ x ∈ s, p x * ‖f x‖ ^ 2)` on an
  `m`-dimensional subspace `V` of `B(D)`.
* `Papers.«arxiv-2602.18719».kieferWolfowitz_prob` and
  `Papers.«arxiv-2602.18719».kieferWolfowitz`: measure-theoretic Kiefer–Wolfowitz theorems on
  `(D, ⊤)` via John's maximal-volume ellipsoid theorem and complex Hahn–Banach extension.
* `Papers.«arxiv-2602.18719».twoPointProbMeasure`,
  `Papers.«arxiv-2602.18719».twoPoint_equal_weight_sample_lower_bound`, and
  `Papers.«arxiv-2602.18719».not_exists_universal_equal_weight_two_sided_discretization`: two-point
  probability measure construction showing `n ≥ (α / β) ε⁻¹` for equal-weight two-sided $L_2$
  discretization and ruling out dimension-only universal equal-weight two-sided discretization.
* `Papers.«arxiv-2602.18719».exists_min_supNorm_sub`: attainment of `⨅ g : V, supNorm (f - g.1)` in
  any finite-dimensional subspace `V` of `B(D)`.

## Source correspondence

* Kiefer–Wolfowitz uniform discretization (`CDKU.tex`, Proposition 20, lines 1115–1123):
  `kieferWolfowitz_finset`, `kieferWolfowitz_prob`, `kieferWolfowitz`.
* Impossibility of universal equal-weight two-sided discretization (`CDKU.tex`, Example 9,
  lines 419–437): `twoPointProbMeasure`, `twoPoint_equal_weight_sample_lower_bound`,
  `not_exists_twoPoint_equal_weight_two_sided_discretization`,
  `not_exists_universal_equal_weight_two_sided_discretization`.
* Attainment of best uniform approximation $\min_{g \in V_m} \|f - g\|_\infty$ (`CDKU.tex`,
  Corollary 16, lines 701–717): `exists_min_supNorm_sub`.

-/

public section

namespace Papers.arxiv_2602_18719

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal Topology

/-! ### Finitely supported discrete measures and $L_2$ norms -/

section DiscreteWeightedMeasure

variable {D : Type*} [MeasurableSpace D] [DiscreteMeasurableSpace D]

omit [DiscreteMeasurableSpace D] in
private theorem measure_finset_sum_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure D)
    (A : Set D) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i t hit ih => simp [Finset.sum_insert hit, ih]

private theorem lintegral_finset_sum_dirac (s : Finset D) (p : D → ℝ) (g : D → ℝ≥0∞) :
    ∫⁻ a, g a ∂(∑ x ∈ s, ENNReal.ofReal (p x) • Measure.dirac x) =
      ∑ x ∈ s, ENNReal.ofReal (p x) * g x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.sum_insert hxt, Finset.sum_insert hxt, lintegral_add_measure,
      lintegral_smul_measure, lintegral_dirac' _ Measurable.of_discrete, smul_eq_mul, ih]

/-- On a discrete measurable space, the $L_2$ norm with respect to a finitely supported weighted
sum of Dirac measures `∑ x ∈ s, ENNReal.ofReal (p x) • Measure.dirac x` with nonnegative weights
equals `√(∑ x ∈ s, p x * ‖f x‖ ^ 2)`. -/
theorem lpNorm_two_sum_dirac (s : Finset D) {p : D → ℝ} (hp : ∀ x ∈ s, 0 ≤ p x) (f : D → ℂ) :
    lpNorm f 2 (∑ x ∈ s, ENNReal.ofReal (p x) • Measure.dirac x) =
      √(∑ x ∈ s, p x * ‖f x‖ ^ 2) := by
  let μ : Measure D := ∑ x ∈ s, ENNReal.ofReal (p x) • Measure.dirac x
  have hmeas : AEStronglyMeasurable f μ := Measurable.of_discrete.aestronglyMeasurable
  rw [← toReal_eLpNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hmeas]
  have hlint : ∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ =
      ENNReal.ofReal (∑ x ∈ s, p x * ‖f x‖ ^ 2) := by
    rw [ENNReal.toReal_ofNat, lintegral_finset_sum_dirac,
      ENNReal.ofReal_sum_of_nonneg fun x hx ↦ mul_nonneg (hp x hx) (sq_nonneg _)]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (hp x hx)]
  have hsum_nn : 0 ≤ ∑ x ∈ s, p x * ‖f x‖ ^ 2 :=
    Finset.sum_nonneg fun x hx ↦ mul_nonneg (hp x hx) (sq_nonneg _)
  rw [hlint, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hsum_nn,
    ← Real.sqrt_eq_rpow]

/-- Squared $L_2$ norm identity for a finitely supported weighted sum of Dirac measures on a
discrete measurable space. -/
theorem lpNorm_two_sum_dirac_sq (s : Finset D) {p : D → ℝ} (hp : ∀ x ∈ s, 0 ≤ p x) (f : D → ℂ) :
    lpNorm f 2 (∑ x ∈ s, ENNReal.ofReal (p x) • Measure.dirac x) ^ 2 =
      ∑ x ∈ s, p x * ‖f x‖ ^ 2 := by
  rw [lpNorm_two_sum_dirac s hp f,
    Real.sq_sqrt (Finset.sum_nonneg fun x hx ↦ mul_nonneg (hp x hx) (sq_nonneg _))]

omit [DiscreteMeasurableSpace D] in
/-- A weighted sum of Dirac measures with nonnegative weights summing to `1` is a probability
measure. -/
theorem isProbabilityMeasure_sum_dirac (s : Finset D) {p : D → ℝ} (hp : ∀ x ∈ s, 0 ≤ p x)
    (hsum : ∑ x ∈ s, p x = 1) :
    IsProbabilityMeasure (∑ x ∈ s, ENNReal.ofReal (p x) • Measure.dirac x) where
  measure_univ := by
    rw [measure_finset_sum_apply]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg hp, hsum, ENNReal.ofReal_one]

/-- The set of atoms `{x | μ {x} ≠ 0}` of a finite weighted sum of Dirac measures is finite. -/
theorem finite_support_sum_dirac (s : Finset D) (p : D → ℝ) :
    {x : D | (∑ y ∈ s, ENNReal.ofReal (p y) • Measure.dirac y) {x} ≠ 0}.Finite := by
  refine s.finite_toSet.subset fun x hx ↦ ?_
  by_contra hxs
  apply hx
  rw [measure_finset_sum_apply]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  have hxy : x ≠ y := fun h ↦ hxs (h ▸ hy)
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' y MeasurableSet.of_discrete,
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxy.symm), mul_zero]

/-- On a discrete measurable space equipped with a finite measure, every bounded function
`f : D → ℂ` belongs to `L_p(D, μ)` for all `p ≤ ∞`. -/
theorem memLp_of_discrete_memℓp_infty (μ : Measure D) [IsFiniteMeasure μ] (p : ℝ≥0∞)
    {f : D → ℂ} (hf : Memℓp f ∞) : MemLp f p μ :=
  (memLp_top_of_memℓp_infty μ Measurable.of_discrete.aestronglyMeasurable hf).mono_exponent le_top

end DiscreteWeightedMeasure

/-! ### Kiefer–Wolfowitz theorem -/

section KieferWolfowitz

/-- Canonical injective linear map embedding a subspace `V ≤ B(D)` into `ℓ_∞(D, ℂ)`. -/
private noncomputable def toLpInftyLM {D : Type*} {V : Submodule ℂ (D → ℂ)}
    (hV : ∀ f ∈ V, Memℓp f ∞) : V →ₗ[ℂ] lp (fun _ : D ↦ ℂ) ∞ where
  toFun v := ⟨v.1, hV v.1 v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem toLpInftyLM_injective {D : Type*} {V : Submodule ℂ (D → ℂ)}
    (hV : ∀ f ∈ V, Memℓp f ∞) : Function.Injective (toLpInftyLM hV) := by
  intro u v huv
  ext x
  exact congrFun (congrArg Subtype.val huv) x

private theorem norm_toLpInftyLM {D : Type*} {V : Submodule ℂ (D → ℂ)}
    (hV : ∀ f ∈ V, Memℓp f ∞) (v : V) : ‖toLpInftyLM hV v‖ = supNorm v.1 :=
  lp.norm_eq_ciSup _

/-- Compactness of the unit sphere of a finite-dimensional subspace `U ≤ ℓ_∞(D, ℂ)` yields a
nonempty finite set `S : Finset D` on which restriction preserves norms up to any factor
`θ < 1`. -/
private theorem exists_finset_restriction_bound {D : Type*} [Nonempty D]
    (U : Submodule ℂ (lp (fun _ : D ↦ ℂ) ∞)) [FiniteDimensional ℂ U]
    {θ : ℝ} (hθ1 : θ < 1) :
    ∃ S : Finset D, S.Nonempty ∧
      ∀ u : U, θ * ‖u‖ ≤ ‖(fun x : S ↦ u.1 x.1)‖ := by
  classical
  have : ProperSpace U := FiniteDimensional.proper_rclike ℂ U
  set η : ℝ := (1 - θ) / 2 with hη_def
  have hη : 0 < η := by linarith
  let K : Set U := Metric.sphere (0 : U) 1
  have hK : IsCompact K := isCompact_sphere (0 : U) 1
  obtain ⟨F_net, hcover⟩ := hK.elim_finite_subcover (fun g : K ↦ Metric.ball g.1 η)
    (fun _ ↦ Metric.isOpen_ball)
    (fun u hu ↦ Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self hη⟩)
  have hx_exists (g : K) : ∃ x : D, 1 - η < ‖g.1.1 x‖ := by
    have hg1 : ‖g.1‖ = 1 := mem_sphere_zero_iff_norm.mp g.2
    have hsup : ⨆ x : D, ‖g.1.1 x‖ = 1 := by
      rw [← lp.norm_eq_ciSup]; exact hg1
    have hlt : 1 - η < ⨆ x : D, ‖g.1.1 x‖ := by linarith
    exact (lt_ciSup_iff (lp.memℓp g.1.1).bddAbove).mp hlt
  choose x_of hx_of using hx_exists
  let S : Finset D := insert (Classical.arbitrary D) (F_net.image x_of)
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S, hS_ne, fun u ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let u₁ : U := ((‖u‖⁻¹ : ℝ) : ℂ) • u
    have hu₁_norm : ‖u₁‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
        inv_mul_cancel₀ hu_pos.ne']
    have hu₁_mem : u₁ ∈ K := mem_sphere_zero_iff_norm.mpr hu₁_norm
    have hmem := hcover hu₁_mem
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm] at hmem
    obtain ⟨g, hgF, hdist⟩ := hmem
    let x : D := x_of g
    have hxS : x ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem x_of hgF)
    have hdiff_x : ‖u₁.1 x - g.1.1 x‖ < η :=
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (u₁.1 - g.1.1) x).trans_lt hdist
    have htri : ‖g.1.1 x‖ ≤ ‖u₁.1 x‖ + ‖u₁.1 x - g.1.1 x‖ := by
      simpa [norm_sub_rev] using norm_le_insert' (g.1.1 x) (u₁.1 x)
    have hθ_le_u₁ : θ ≤ ‖u₁.1 x‖ := by
      have hg_x : 1 - η < ‖g.1.1 x‖ := hx_of g
      linarith
    have hu₁_res : θ ≤ ‖(fun y : S ↦ u₁.1 y.1)‖ :=
      hθ_le_u₁.trans (norm_le_pi_norm (fun y : S ↦ u₁.1 y.1) ⟨x, hxS⟩)
    have hu_u₁ : u = ((‖u‖ : ℝ) : ℂ) • u₁ := by
      have hc : ((‖u‖ : ℝ) : ℂ) * ((‖u‖⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hu_pos.ne', Complex.ofReal_one]
      rw [smul_smul, hc, one_smul]
    have hu_eq : (fun y : S ↦ u.1 y.1) = ((‖u‖ : ℝ) : ℂ) • (fun y : S ↦ u₁.1 y.1) := by
      conv_lhs => rw [hu_u₁]
      rfl
    rw [hu_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hu_pos.le, mul_comm θ ‖u‖]
    exact mul_le_mul_of_nonneg_left hu₁_res hu_pos.le

/-- John's maximal-volume ellipsoid theorem combined with complex Hahn–Banach extension on an
`m`-dimensional subspace `W ≤ (ι → ℂ)` equipped with the supremum norm yields convex weights
`p : ι → ℝ` such that `‖w‖ ^ 2 ≤ m * ∑ x, p x * ‖w.1 x‖ ^ 2` for all `w : W`. -/
private theorem exists_john_hahn_banach_weights {ι : Type*} [Fintype ι]
    {W : Submodule ℂ (ι → ℂ)} {m : ℕ} (hm : 0 < m) (hW : Module.finrank ℂ W = m) :
    ∃ p : ι → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
      ∀ w : W, ‖w‖ ^ 2 ≤ (m : ℝ) * ∑ x, p x * ‖w.1 x‖ ^ 2 := by
  classical
  let E := EuclideanSpace ℂ (Fin m)
  have hdimE : Module.finrank ℂ E = Module.finrank ℂ W := by
    rw [finrank_euclideanSpace_fin, hW]
  obtain ⟨T, hT⟩ := TauCeti.exists_isMaxVolumeEllipsoid (𝕜 := ℂ) (E := E) (F := W) hdimE
  obtain ⟨k, u, c, hu, hc, hcsum, hid⟩ := hT.exists_sum_rankOne_eq_id
  rw [finrank_euclideanSpace_fin] at hcsum
  have he_norm (e : E) : ‖e‖ ^ 2 = ∑ i : Fin k, c i * ‖⟪u i, e⟫_ℂ‖ ^ 2 := by
    have h := congrArg (fun A : E →L[ℂ] E ↦ RCLike.re ⟪e, A e⟫_ℂ) hid
    simp only [_root_.sum_apply, _root_.smul_apply, InnerProductSpace.rankOne_apply,
      ContinuousLinearMap.id_apply, inner_sum, inner_smul_right, map_sum,
      RCLike.re_ofReal_mul, inner_self_eq_norm_sq] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← inner_conj_symm e (u i), RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  let ψ (i : Fin k) : StrongDual ℂ W := (innerSL ℂ (u i)).comp (T.symm : W →L[ℂ] E)
  have hψ_norm (i : Fin k) : ‖ψ i‖ ≤ 1 :=
    hT.norm_innerSL_comp_symm_le_one (hu i).1 (hu i).2
  choose Ψ hΨ_ext hΨ_norm using fun i ↦ exists_extension_norm_eq W (ψ i)
  let a (i : Fin k) (x : ι) : ℂ := Ψ i (Pi.single x 1)
  have hΨ_expand (i : Fin k) (z : ι → ℂ) : Ψ i z = ∑ x : ι, z x * a i x := by
    have hz : z = ∑ x : ι, z x • Pi.single x (1 : ℂ) := by
      ext y; simp [Pi.single_apply]
    conv_lhs => rw [hz, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
  have ha_l1 (i : Fin k) : ∑ x : ι, ‖a i x‖ ≤ 1 := by
    let z : ι → ℂ := fun x ↦ if a i x = 0 then 0 else star (a i x) / (‖a i x‖ : ℂ)
    have hz_norm : ‖z‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ ?_
      dsimp only [z]
      split_ifs with hax
      · simp
      · have hn : 0 < ‖a i x‖ := norm_pos_iff.mpr hax
        rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hn.le, div_self hn.ne']
    have hΨz : Ψ i z = ((∑ x : ι, ‖a i x‖ : ℝ) : ℂ) := by
      rw [hΨ_expand, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [z]
      split_ifs with hax
      · simp [hax]
      · have hn : (‖a i x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hax)
        rw [div_mul_eq_mul_div, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
          sq, mul_div_cancel_right₀ (‖a i x‖ : ℂ) hn]
    have hbound : ‖Ψ i z‖ ≤ 1 := by
      calc ‖Ψ i z‖ ≤ ‖Ψ i‖ * ‖z‖ := (Ψ i).le_opNorm z
        _ ≤ 1 * 1 := mul_le_mul ((hΨ_norm i).trans_le (hψ_norm i)) hz_norm (norm_nonneg _)
            zero_le_one
        _ = 1 := one_mul 1
    rwa [hΨz, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hbound
  have hψ_cs (i : Fin k) (w : W) : ‖ψ i w‖ ^ 2 ≤ ∑ x : ι, ‖a i x‖ * ‖w.1 x‖ ^ 2 := by
    have hψw : ψ i w = ∑ x : ι, w.1 x * a i x := (hΨ_ext i w).symm.trans (hΨ_expand i w.1)
    rw [hψw]
    calc ‖∑ x : ι, w.1 x * a i x‖ ^ 2
      _ ≤ (∑ x : ι, ‖w.1 x * a i x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ x : ι, √‖a i x‖ * (√‖a i x‖ * ‖w.1 x‖)) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [norm_mul, ← mul_assoc, ← Real.sqrt_mul (norm_nonneg _), Real.sqrt_mul_self
            (norm_nonneg _), mul_comm]
      _ ≤ (∑ x : ι, √‖a i x‖ ^ 2) * (∑ x : ι, (√‖a i x‖ * ‖w.1 x‖) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ x : ι, ‖a i x‖) * (∑ x : ι, ‖a i x‖ * ‖w.1 x‖ ^ 2) := by
          congr 1
          · exact Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt (norm_nonneg _)
          · refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      _ ≤ 1 * (∑ x : ι, ‖a i x‖ * ‖w.1 x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (ha_l1 i)
            (Finset.sum_nonneg fun x _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
      _ = ∑ x : ι, ‖a i x‖ * ‖w.1 x‖ ^ 2 := one_mul _
  let q (x : ι) : ℝ := ∑ i : Fin k, c i * ‖a i x‖
  have hq_nn (x : ι) : 0 ≤ q x :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i).le (norm_nonneg _)
  have hTsymm_sq (w : W) : ‖T.symm w‖ ^ 2 ≤ ∑ x : ι, q x * ‖w.1 x‖ ^ 2 := by
    calc ‖T.symm w‖ ^ 2
      _ = ∑ i : Fin k, c i * ‖ψ i w‖ ^ 2 := he_norm (T.symm w)
      _ ≤ ∑ i : Fin k, c i * (∑ x : ι, ‖a i x‖ * ‖w.1 x‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hψ_cs i w) (hc i).le
      _ = ∑ x : ι, q x * ‖w.1 x‖ ^ 2 := by
          simp_rw [Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_mul]
  let Q : ℝ := ∑ x : ι, q x
  have hQ_le : Q ≤ m := by
    calc Q = ∑ i : Fin k, c i * (∑ x : ι, ‖a i x‖) := by
          dsimp only [Q, q]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i : Fin k, c i * 1 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ha_l1 i) (hc i).le
      _ = m := by simp only [mul_one]; exact hcsum
  have hQ_pos : 0 < Q := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun x _ ↦ hq_nn x) fun hQ0 ↦ ?_
    have hq_zero : ∀ x : ι, q x = 0 := fun x ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hq_nn y).mp hQ0.symm x (Finset.mem_univ x)
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hcsum
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        linarith
      · exact hk
    let i₀ : Fin k := ⟨0, hk⟩
    have h1 := hTsymm_sq (T (u i₀))
    simp only [ContinuousLinearEquiv.symm_apply_apply, (hu i₀).1, one_pow, hq_zero, zero_mul,
      Finset.sum_const_zero] at h1
    linarith
  refine ⟨fun x ↦ q x / Q, fun x ↦ div_nonneg (hq_nn x) hQ_pos.le, ?_, fun w ↦ ?_⟩
  · rw [← Finset.sum_div, div_self hQ_pos.ne']
  · have hw_le : ‖w‖ ≤ ‖T.symm w‖ := by
      calc ‖w‖ = ‖T (T.symm w)‖ := by rw [ContinuousLinearEquiv.apply_symm_apply]
        _ ≤ ‖(T : E →L[ℂ] W)‖ * ‖T.symm w‖ := (T : E →L[ℂ] W).le_opNorm (T.symm w)
        _ ≤ 1 * ‖T.symm w‖ := mul_le_mul_of_nonneg_right hT.norm_le_one (norm_nonneg _)
        _ = ‖T.symm w‖ := one_mul _
    calc ‖w‖ ^ 2
      _ ≤ ‖T.symm w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_le 2
      _ ≤ ∑ x : ι, q x * ‖w.1 x‖ ^ 2 := hTsymm_sq w
      _ = Q * ∑ x : ι, (q x / Q) * ‖w.1 x‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← mul_assoc, mul_div_cancel₀ _ hQ_pos.ne']
      _ ≤ (m : ℝ) * ∑ x : ι, (q x / Q) * ‖w.1 x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hQ_le
            (Finset.sum_nonneg fun x _ ↦ mul_nonneg (div_nonneg (hq_nn x) hQ_pos.le) (sq_nonneg _))

/-- Discrete convex-combination form of the Kiefer–Wolfowitz theorem: for any `m`-dimensional
subspace `V` of `B(D)` on a nonempty set `D` and every `ε > 0`, there exist a nonempty finite
subset `s : Finset D` and weights `p : D → ℝ` supported on `s` with `p ≥ 0`, `∑ x ∈ s, p x = 1`,
and `supNorm f ≤ √(m + ε) * √(∑ x ∈ s, p x * ‖f x‖ ^ 2)` for all `f ∈ V`. -/
theorem kieferWolfowitz_finset {D : Type*} [Nonempty D]
    {V : Submodule ℂ (D → ℂ)} [FiniteDimensional ℂ V] {m : ℕ}
    (hV : ∀ f ∈ V, Memℓp f ∞) (hdim : Module.finrank ℂ V = m) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset D) (p : D → ℝ),
      s.Nonempty ∧ (∀ x, 0 ≤ p x) ∧ (∀ x ∉ s, p x = 0) ∧ ∑ x ∈ s, p x = 1 ∧
      ∀ f ∈ V, supNorm f ≤ √((m : ℝ) + ε) * √(∑ x ∈ s, p x * ‖f x‖ ^ 2) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hV_bot : V = ⊥ := Submodule.finrank_eq_zero.mp hdim
    let x₀ : D := Classical.arbitrary D
    refine ⟨{x₀}, fun x ↦ if x = x₀ then 1 else 0, Finset.singleton_nonempty x₀,
      fun x ↦ by dsimp only; split_ifs <;> norm_num, fun x hx ↦ ?_, by simp, fun f hf ↦ ?_⟩
    · have hne : x ≠ x₀ := Finset.notMem_singleton.mp hx
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    · rw [hV_bot, Submodule.mem_bot] at hf
      subst hf
      rw [supNorm_zero]
      positivity
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hmε_pos : 0 < (m : ℝ) + ε := by positivity
    let U : Submodule ℂ (lp (fun _ : D ↦ ℂ) ∞) := LinearMap.range (toLpInftyLM hV)
    let eV : V ≃ₗ[ℂ] U := LinearEquiv.ofInjective (toLpInftyLM hV) (toLpInftyLM_injective hV)
    have : FiniteDimensional ℂ U := Module.Finite.equiv eV
    have hdimU : Module.finrank ℂ U = m := eV.finrank_eq.symm.trans hdim
    set θ : ℝ := √((m : ℝ) / ((m : ℝ) + ε))
    have hfrac_pos : 0 < (m : ℝ) / ((m : ℝ) + ε) := div_pos hm_pos hmε_pos
    have hfrac_lt : (m : ℝ) / ((m : ℝ) + ε) < 1 :=
      (div_lt_one hmε_pos).mpr (lt_add_of_pos_right (m : ℝ) hε)
    have hθ0 : 0 < θ := Real.sqrt_pos.mpr hfrac_pos
    have hθ1 : θ < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hfrac_pos.le hfrac_lt
    obtain ⟨S, hS_ne, hS_bound⟩ := exists_finset_restriction_bound U hθ1
    let resS : U →ₗ[ℂ] (S → ℂ) :=
      { toFun := fun u x ↦ u.1 x.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hres_inj : Function.Injective resS := by
      intro u₁ u₂ hu
      have h0 : resS (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
      have hb := hS_bound (u₁ - u₂)
      change θ * ‖u₁ - u₂‖ ≤ ‖resS (u₁ - u₂)‖ at hb
      rw [h0, norm_zero] at hb
      have hnorm0 : ‖u₁ - u₂‖ = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hb hθ0) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    let W : Submodule ℂ (S → ℂ) := LinearMap.range resS
    have hdimW : Module.finrank ℂ W = m :=
      (LinearMap.finrank_range_of_inj hres_inj).trans hdimU
    obtain ⟨p₀, hp₀_nn, hp₀_sum, hp₀_bound⟩ := exists_john_hahn_banach_weights hm hdimW
    let p : D → ℝ := fun x ↦ if hx : x ∈ S then p₀ ⟨x, hx⟩ else 0
    have hp_nn (x : D) : 0 ≤ p x := by
      dsimp only [p]; split_ifs with hx
      · exact hp₀_nn ⟨x, hx⟩
      · exact le_rfl
    have hp_supp (x : D) (hx : x ∉ S) : p x = 0 := by simp [p, hx]
    have hp_sum : ∑ x ∈ S, p x = 1 := by
      rw [← Finset.sum_coe_sort S]
      convert hp₀_sum with x
      simp [p, x.2]
    refine ⟨S, p, hS_ne, hp_nn, hp_supp, hp_sum, fun f hf ↦ ?_⟩
    let u : U := ⟨toLpInftyLM hV ⟨f, hf⟩, ⟨⟨f, hf⟩, rfl⟩⟩
    let w : W := ⟨resS u, ⟨u, rfl⟩⟩
    have hu_norm : ‖u‖ = supNorm f := norm_toLpInftyLM hV ⟨f, hf⟩
    have h1 : θ ^ 2 * (supNorm f) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← hu_norm, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hθ0.le (norm_nonneg u)) (hS_bound u) 2
    have h2 : ‖w‖ ^ 2 ≤ (m : ℝ) * ∑ x ∈ S, p x * ‖f x‖ ^ 2 := by
      refine (hp₀_bound w).trans_eq ?_
      congr 1
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change p₀ x * ‖f x.1‖ ^ 2 = p x.1 * ‖f x.1‖ ^ 2
      simp [p, x.2]
    have hθ_sq : θ ^ 2 = (m : ℝ) / ((m : ℝ) + ε) := Real.sq_sqrt hfrac_pos.le
    have hsq : (supNorm f) ^ 2 ≤ ((m : ℝ) + ε) * ∑ x ∈ S, p x * ‖f x‖ ^ 2 := by
      have hcomb := h1.trans h2
      rw [hθ_sq, div_mul_eq_mul_div, div_le_iff₀ hmε_pos] at hcomb
      have hmul : (m : ℝ) * (supNorm f) ^ 2 ≤
          (m : ℝ) * (((m : ℝ) + ε) * ∑ x ∈ S, p x * ‖f x‖ ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left hmul hm_pos
    rw [← Real.sqrt_sq (supNorm_nonneg (hV f hf)), ← Real.sqrt_mul hmε_pos.le]
    exact Real.sqrt_le_sqrt hsq

/-- Probability-measure form of the Kiefer–Wolfowitz theorem on a nonempty set `D`: for any
`m`-dimensional subspace `V` of `B(D)` and every `ε > 0`, there exists a finitely supported
probability measure `μ_ε` on `(D, ⊤)` such that `supNorm f ≤ √(m + ε) * lpNorm f 2 μ_ε` for all
`f ∈ V`. -/
theorem kieferWolfowitz_prob {D : Type*} [Nonempty D]
    {V : Submodule ℂ (D → ℂ)} [FiniteDimensional ℂ V] {m : ℕ}
    (hV : ∀ f ∈ V, Memℓp f ∞) (hdim : Module.finrank ℂ V = m) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ_ε : @Measure D ⊤,
      {x : D | μ_ε {x} ≠ 0}.Finite ∧ @IsProbabilityMeasure D ⊤ μ_ε ∧
      ∀ f ∈ V, supNorm f ≤ √((m : ℝ) + ε) * lpNorm f 2 μ_ε := by
  obtain ⟨s, p, _, hp_nn, _, hp_sum, hbound⟩ := kieferWolfowitz_finset hV hdim hε
  let μ_ε : @Measure D ⊤ := ∑ x ∈ s, ENNReal.ofReal (p x) • @Measure.dirac D ⊤ x
  refine ⟨μ_ε, @finite_support_sum_dirac D ⊤ inferInstance s p,
    @isProbabilityMeasure_sum_dirac D ⊤ s p (fun x _ ↦ hp_nn x) hp_sum,
    fun f hf ↦ ?_⟩
  rw [@lpNorm_two_sum_dirac D ⊤ inferInstance s p (fun x _ ↦ hp_nn x) f]
  exact hbound f hf

/-- Kiefer–Wolfowitz uniform-to-$L_2$ discretization on an arbitrary set `D` (without assuming
`Nonempty D`): for any `m`-dimensional subspace `V` of `B(D)` and every `ε > 0`, there exists a
finitely supported finite measure `μ_ε` on `(D, ⊤)` (which is a probability measure whenever `D`
is nonempty) such that `supNorm f ≤ √(m + ε) * lpNorm f 2 μ_ε` for all `f ∈ V`. -/
theorem kieferWolfowitz {D : Type*}
    {V : Submodule ℂ (D → ℂ)} [FiniteDimensional ℂ V] {m : ℕ}
    (hV : ∀ f ∈ V, Memℓp f ∞) (hdim : Module.finrank ℂ V = m) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ_ε : @Measure D ⊤,
      {x : D | μ_ε {x} ≠ 0}.Finite ∧ @IsFiniteMeasure D ⊤ μ_ε ∧
      (Nonempty D → @IsProbabilityMeasure D ⊤ μ_ε) ∧
      ∀ f ∈ V, supNorm f ≤ √((m : ℝ) + ε) * lpNorm f 2 μ_ε := by
  rcases isEmpty_or_nonempty D with hD | hD
  · refine ⟨0, by simp, @IsFiniteMeasure.mk D ⊤ 0 (by simp), fun ⟨x⟩ ↦ (hD.false x).elim,
      fun f _ ↦ ?_⟩
    have hf0 : f = 0 := Subsingleton.elim f 0
    subst hf0
    rw [supNorm_zero, lpNorm_zero, mul_zero]
  · obtain ⟨μ_ε, hfin, hprob, hbound⟩ := kieferWolfowitz_prob hV hdim hε
    refine ⟨μ_ε, hfin, @IsFiniteMeasure.mk D ⊤ μ_ε ?_, fun _ ↦ hprob, hbound⟩
    rw [hprob.measure_univ]
    exact ENNReal.one_lt_top

end KieferWolfowitz

/-! ### Impossibility of universal equal-weight two-sided discretization -/

section EqualWeightImpossibility

/-- Two-point discrete measure on `Fin 2` assigning mass `ENNReal.ofReal ε` to `0` and
`ENNReal.ofReal (1 - ε)` to `1`; this is a probability measure whenever `0 ≤ ε ≤ 1`. -/
@[expose] noncomputable def twoPointProbMeasure (ε : ℝ) : Measure (Fin 2) :=
  ENNReal.ofReal ε • Measure.dirac 0 + ENNReal.ofReal (1 - ε) • Measure.dirac 1

/-- Unfolding lemma for `twoPointProbMeasure`. -/
theorem twoPointProbMeasure_def (ε : ℝ) :
    twoPointProbMeasure ε =
      ENNReal.ofReal ε • Measure.dirac 0 + ENNReal.ofReal (1 - ε) • Measure.dirac 1 := rfl

/-- Representation of `twoPointProbMeasure ε` as a `Finset.univ` sum of weighted Dirac measures. -/
private theorem twoPointProbMeasure_eq_sum (ε : ℝ) :
    twoPointProbMeasure ε =
      ∑ x : Fin 2, ENNReal.ofReal (if x = 0 then ε else 1 - ε) • Measure.dirac x := by
  rw [Fin.sum_univ_two]
  simp [twoPointProbMeasure_def]

/-- Mass of `{0}` under `twoPointProbMeasure ε`. -/
@[simp, grind =]
theorem twoPointProbMeasure_singleton_zero (ε : ℝ) :
    twoPointProbMeasure ε {0} = ENNReal.ofReal ε := by
  simp [twoPointProbMeasure_def]

/-- Mass of `{1}` under `twoPointProbMeasure ε`. -/
@[simp, grind =]
theorem twoPointProbMeasure_singleton_one (ε : ℝ) :
    twoPointProbMeasure ε {1} = ENNReal.ofReal (1 - ε) := by
  simp [twoPointProbMeasure_def]

/-- `twoPointProbMeasure ε` is a probability measure on `Fin 2` whenever `0 ≤ ε ≤ 1`. -/
theorem isProbabilityMeasure_twoPointProbMeasure {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsProbabilityMeasure (twoPointProbMeasure ε) := by
  rw [twoPointProbMeasure_eq_sum]
  refine isProbabilityMeasure_sum_dirac Finset.univ (fun x _ ↦ ?_) ?_
  · split_ifs <;> linarith
  · rw [Fin.sum_univ_two]; simp

/-- Explicit squared $L_2$ norm under `twoPointProbMeasure ε` for `0 ≤ ε ≤ 1`:
`lpNorm f 2 (twoPointProbMeasure ε) ^ 2 = ε * ‖f 0‖ ^ 2 + (1 - ε) * ‖f 1‖ ^ 2`. -/
@[grind =]
theorem lpNorm_two_twoPointProbMeasure_sq {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (f : Fin 2 → ℂ) :
    lpNorm f 2 (twoPointProbMeasure ε) ^ 2 = ε * ‖f 0‖ ^ 2 + (1 - ε) * ‖f 1‖ ^ 2 := by
  rw [twoPointProbMeasure_eq_sum, lpNorm_two_sum_dirac_sq Finset.univ (fun x _ ↦ by
    split_ifs <;> linarith), Fin.sum_univ_two]
  simp

/-- Sample-complexity lower bound for equal-weight two-sided $L_2$ discretization on the two-point
probability space `(Fin 2, twoPointProbMeasure ε)` (`0 < ε < 1`): if `n` sample points
`x : Fin n → Fin 2` and a positive weight `w > 0` satisfy
`α * ‖f‖_{L_2}^2 ≤ w * ∑ i, ‖f (x i)‖^2 ≤ β * ‖f‖_{L_2}^2` for all `f : Fin 2 → ℂ` with
`α, β > 0`, then `(α / β) * ε⁻¹ ≤ n`. -/
theorem twoPoint_equal_weight_sample_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {n : ℕ} (x : Fin n → Fin 2) {w α β : ℝ} (hw : 0 < w) (hα : 0 < α) (hβ : 0 < β)
    (hdisc : ∀ f : Fin 2 → ℂ,
      α * lpNorm f 2 (twoPointProbMeasure ε) ^ 2 ≤ w * ∑ i : Fin n, ‖f (x i)‖ ^ 2 ∧
      w * ∑ i : Fin n, ‖f (x i)‖ ^ 2 ≤ β * lpNorm f 2 (twoPointProbMeasure ε) ^ 2) :
    (α / β) * ε⁻¹ ≤ (n : ℝ) := by
  -- Testing `f = 1` gives `α ≤ w * n`.
  have hone := (hdisc 1).1
  rw [lpNorm_two_twoPointProbMeasure_sq hε0.le hε1.le] at hone
  simp only [Pi.one_apply, norm_one, one_pow, mul_one, add_sub_cancel, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hone
  -- Testing the indicator `f = Pi.single 0 1` shows at least one `x i = 0` and `w ≤ β * ε`.
  let ind₀ : Fin 2 → ℂ := Pi.single 0 1
  have hind_norm : lpNorm ind₀ 2 (twoPointProbMeasure ε) ^ 2 = ε := by
    rw [lpNorm_two_twoPointProbMeasure_sq hε0.le hε1.le]
    simp [ind₀]
  have hind_low := (hdisc ind₀).1
  have hind_high := (hdisc ind₀).2
  rw [hind_norm] at hind_low hind_high
  have hsum_pos : 0 < ∑ i : Fin n, ‖ind₀ (x i)‖ ^ 2 :=
    pos_of_mul_pos_right ((mul_pos hα hε0).trans_le hind_low) hw.le
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
  have hxi₀ : x i₀ = 0 := by
    by_contra hne
    apply hi₀
    simp [ind₀, Pi.single_eq_of_ne hne]
  have hone_le_sum : (1 : ℝ) ≤ ∑ i : Fin n, ‖ind₀ (x i)‖ ^ 2 := by
    have hterm : (1 : ℝ) = ‖ind₀ (x i₀)‖ ^ 2 := by simp [ind₀, hxi₀]
    rw [hterm]
    exact Finset.single_le_sum (f := fun i : Fin n ↦ ‖ind₀ (x i)‖ ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  have hw_le : w ≤ β * ε := by
    calc w = w * 1 := (mul_one w).symm
      _ ≤ w * ∑ i : Fin n, ‖ind₀ (x i)‖ ^ 2 := mul_le_mul_of_nonneg_left hone_le_sum hw.le
      _ ≤ β * ε := hind_high
  have hα_le : α ≤ (n : ℝ) * (β * ε) := by
    calc α ≤ w * (n : ℝ) := hone
      _ ≤ (β * ε) * (n : ℝ) := mul_le_mul_of_nonneg_right hw_le (Nat.cast_nonneg n)
      _ = (n : ℝ) * (β * ε) := mul_comm _ _
  calc (α / β) * ε⁻¹ = α / (β * ε) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
    _ ≤ (n : ℝ) := (div_le_iff₀ (mul_pos hβ hε0)).mpr hα_le

/-- There do not exist fixed sample count `n` and positive constants `α, β > 0` achieving equal-
weight two-sided $L_2$ discretization across the family `twoPointProbMeasure ε` for all
`ε ∈ (0, 1)`. -/
theorem not_exists_twoPoint_equal_weight_two_sided_discretization :
    ¬ ∃ (n : ℕ) (α β : ℝ), 0 < α ∧ 0 < β ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ (x : Fin n → Fin 2) (w : ℝ), 0 < w ∧
          ∀ f : Fin 2 → ℂ,
            α * lpNorm f 2 (twoPointProbMeasure ε) ^ 2 ≤ w * ∑ i : Fin n, ‖f (x i)‖ ^ 2 ∧
            w * ∑ i : Fin n, ‖f (x i)‖ ^ 2 ≤ β * lpNorm f 2 (twoPointProbMeasure ε) ^ 2 := by
  rintro ⟨n, α, β, hα, hβ, hforall⟩
  let r : ℝ := (α / β) / ((n : ℝ) + 1)
  have hr_pos : 0 < r := div_pos (div_pos hα hβ) (by positivity)
  let ε : ℝ := min (1 / 2) r
  have hε0 : 0 < ε := lt_min (by norm_num) hr_pos
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_le_r : ε ≤ r := min_le_right _ _
  obtain ⟨x, w, hw, hdisc⟩ := hforall ε hε0 hε1
  have hlb := twoPoint_equal_weight_sample_lower_bound hε0 hε1 x hw hα hβ hdisc
  have hub : (n : ℝ) + 1 ≤ (α / β) * ε⁻¹ := by
    have h1 : ((n : ℝ) + 1) * ε ≤ α / β := by
      calc ((n : ℝ) + 1) * ε ≤ ((n : ℝ) + 1) * r :=
            mul_le_mul_of_nonneg_left hε_le_r (by positivity)
        _ = α / β := mul_div_cancel₀ _ (by positivity)
    rwa [← le_div_iff₀ hε0, div_eq_mul_inv] at h1
  linarith

/-- Universal equal-weight two-sided $L_2$ discretization is impossible: there do not exist fixed
`n : ℕ` and `α, β > 0` such that every `2`-dimensional subspace `V` of `L_2(D, μ)` over every
probability space `(D, μ)` admits `n` points and an equal weight `w > 0` satisfying
`α * ‖f‖_{L_2}^2 ≤ w * ∑ i, ‖f (x i)‖^2 ≤ β * ‖f‖_{L_2}^2` for all `f ∈ V`. -/
theorem not_exists_universal_equal_weight_two_sided_discretization :
    ¬ ∃ (n : ℕ) (α β : ℝ), 0 < α ∧ 0 < β ∧
      ∀ (D : Type) [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]
        (V : Submodule ℂ (D → ℂ)),
        (∀ f ∈ V, MemLp f 2 μ) → Module.finrank ℂ V = 2 →
        ∃ (x : Fin n → D) (w : ℝ), 0 < w ∧
          ∀ f ∈ V,
            α * lpNorm f 2 μ ^ 2 ≤ w * ∑ i : Fin n, ‖f (x i)‖ ^ 2 ∧
            w * ∑ i : Fin n, ‖f (x i)‖ ^ 2 ≤ β * lpNorm f 2 μ ^ 2 := by
  rintro ⟨n, α, β, hα, hβ, huniv⟩
  refine not_exists_twoPoint_equal_weight_two_sided_discretization ⟨n, α, β, hα, hβ, ?_⟩
  intro ε hε0 hε1
  have hprob : IsProbabilityMeasure (twoPointProbMeasure ε) :=
    isProbabilityMeasure_twoPointProbMeasure hε0.le hε1.le
  have hdim : Module.finrank ℂ (⊤ : Submodule ℂ (Fin 2 → ℂ)) = 2 := by
    rw [finrank_top, Module.finrank_fin_fun]
  obtain ⟨x, w, hw, hdisc⟩ := @huniv (Fin 2) inferInstance (twoPointProbMeasure ε) hprob ⊤
    (fun _ _ ↦ MemLp.of_discrete) hdim
  exact ⟨x, w, hw, fun f ↦ hdisc f trivial⟩

end EqualWeightImpossibility

/-! ### Attainment of best uniform approximation -/

section BestUniformApproximation

/-- Every bounded function `f ∈ B(D)` on a nonempty set `D` admits a best uniform approximant
`g₀ ∈ V` in any finite-dimensional subspace `V` of `B(D)`, attaining `⨅ g : V, supNorm (f - g.1)`.
-/
theorem exists_min_supNorm_sub {D : Type*} [Nonempty D] {f : D → ℂ} (hf : Memℓp f ∞)
    {V : Submodule ℂ (D → ℂ)} [FiniteDimensional ℂ V] (hV : ∀ g ∈ V, Memℓp g ∞) :
    ∃ g₀ ∈ V, (∀ g ∈ V, supNorm (f - g₀) ≤ supNorm (f - g)) ∧
      supNorm (f - g₀) = ⨅ g : V, supNorm (f - g.1) := by
  let U : Submodule ℂ (lp (fun _ : D ↦ ℂ) ∞) := LinearMap.range (toLpInftyLM hV)
  let eV : V ≃ₗ[ℂ] U := LinearEquiv.ofInjective (toLpInftyLM hV) (toLpInftyLM_injective hV)
  have : FiniteDimensional ℂ U := Module.Finite.equiv eV
  have : ProperSpace U := FiniteDimensional.proper_rclike ℂ U
  let f_lp : lp (fun _ : D ↦ ℂ) ∞ := ⟨f, hf⟩
  let R : ℝ := 2 * ‖f_lp‖
  have hR_nn : 0 ≤ R := by positivity
  let φ : U → ℝ := fun u ↦ ‖f_lp - u.1‖
  have hφ_cont : Continuous φ :=
    (continuous_const.sub continuous_subtype_val).norm
  obtain ⟨u₀, _, hu₀_min⟩ := (isCompact_closedBall (0 : U) R).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hR_nn) hφ_cont.continuousOn
  have hu₀_all (u : U) : φ u₀ ≤ φ u := by
    by_cases huB : u ∈ Metric.closedBall (0 : U) R
    · exact hu₀_min huB
    · have hgt : 2 * ‖f_lp‖ < ‖u‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, R] using huB
      have h0_mem : (0 : U) ∈ Metric.closedBall (0 : U) R :=
        Metric.mem_closedBall_self hR_nn
      have hmin0 : φ u₀ ≤ ‖f_lp‖ := by
        simpa [φ] using hu₀_min h0_mem
      have htri : ‖u‖ - ‖f_lp‖ ≤ φ u := by
        have h := norm_sub_norm_le u.1 f_lp
        rwa [norm_sub_rev] at h
      linarith
  let g₀ : V := eV.symm u₀
  have hu₀_val (x : D) : u₀.1 x = g₀.1 x := by
    have h := congrArg Subtype.val (eV.apply_symm_apply u₀).symm
    exact congrFun (congrArg Subtype.val h) x
  have hmin_V (g : V) : supNorm (f - g₀.1) ≤ supNorm (f - g.1) := by
    have h := hu₀_all ⟨toLpInftyLM hV g, ⟨g, rfl⟩⟩
    have hL : φ u₀ = supNorm (f - g₀.1) := by
      dsimp only [φ]
      rw [lp.norm_eq_ciSup, supNorm_def]
      congr 1; ext x
      rw [lp.coeFn_sub, Pi.sub_apply, Pi.sub_apply, hu₀_val x]
    have hR_eq : φ ⟨toLpInftyLM hV g, ⟨g, rfl⟩⟩ = supNorm (f - g.1) := by
      dsimp only [φ]
      rw [lp.norm_eq_ciSup, supNorm_def]
      rfl
    rwa [hL, hR_eq] at h
  have hbdd : BddBelow (Set.range fun g : V ↦ supNorm (f - g.1)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact supNorm_nonneg (hf.sub (hV g.1 g.2))
  refine ⟨g₀.1, g₀.2, fun g hg ↦ hmin_V ⟨g, hg⟩, le_antisymm ?_ ?_⟩
  · exact le_ciInf hmin_V
  · exact ciInf_le hbdd g₀

/-- Nonnegativity of the best uniform approximation error `⨅ g : V, supNorm (f - g.1)` on a
nonempty domain `D`. -/
theorem ciInf_supNorm_sub_nonneg {D : Type*} [Nonempty D] {f : D → ℂ} (hf : Memℓp f ∞)
    {V : Submodule ℂ (D → ℂ)} (hV : ∀ g ∈ V, Memℓp g ∞) :
    0 ≤ ⨅ g : V, supNorm (f - g.1) :=
  Real.iInf_nonneg fun g ↦ supNorm_nonneg (hf.sub (hV g.1 g.2))

/-- Upper bound `⨅ h : V, supNorm (f - h.1) ≤ supNorm (f - g)` for any candidate `g ∈ V` on a
nonempty domain `D`. -/
theorem ciInf_supNorm_sub_le {D : Type*} [Nonempty D] {f : D → ℂ} (hf : Memℓp f ∞)
    {V : Submodule ℂ (D → ℂ)} (hV : ∀ g ∈ V, Memℓp g ∞) {g : D → ℂ} (hg : g ∈ V) :
    (⨅ h : V, supNorm (f - h.1)) ≤ supNorm (f - g) := by
  have hbdd : BddBelow (Set.range fun h : V ↦ supNorm (f - h.1)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨h, rfl⟩
    exact supNorm_nonneg (hf.sub (hV h.1 h.2))
  exact ciInf_le hbdd ⟨g, hg⟩

end BestUniformApproximation

end Papers.arxiv_2602_18719
