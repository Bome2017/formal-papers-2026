module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratiksha, "On normality and
   $\varphi$-normality of holomorphic functions in several complex variables",
   arXiv:2606.24209v1, https://arxiv.org/abs/2606.24209. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.SeveralComplexVariables.Zalcman
public import Papers.arxiv_2606_24209.PartialAndTotalDeriv

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Papers.arxiv_2606_24209.LiuCaoZalcman
import Papers.arxiv_2606_24209.NevanlinnaReduction
import Papers.arxiv_2606_24209.RescalingLemmas
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Normality Criteria via Total Differential Monomials on $\mathbb{C}^n$

Formalization of the normality criteria for total differential monomials and iterated total
derivatives from Pratiksha, *"On normality and $\varphi$-normality of holomorphic functions in
several complex variables"*, `arXiv:2606.24209v1`, under standard Lean axioms. The file establishes
the sharp star-convex domain theorems in arbitrary dimension `n` (together with their ball and
entire-space corollaries), the unrestricted open-preconnected domain theorems in dimension `n = 1`,
and an intended-domain joint non-vacuity witness on `ℂ²`.

## Main declarations

* `totalDiffMonomial_normal_of_zeroFree_starConvex`,
  `totalDiffMonomial_normal_order_one_starConvex`:
  repaired Theorem 1.9 on arbitrary open star-convex domains `U ⊆ ℂⁿ` centered at
  `0`, for all orders `k ≥ 1` under global non-vanishing and for order `k = 1` under local
  non-vanishing on `Metric.ball 0 δ ⊆ U`.
* `totalDiffMonomial_normal_of_zeroFree_ball`, `totalDiffMonomial_normal_of_zeroFree_univ`,
  `totalDiffMonomial_normal_order_one_ball`, `totalDiffMonomial_normal_order_one_univ`:
  ball and entire-space corollaries of the star-convex total differential monomial criteria.
* `iterTotalDeriv_normal_of_zeroFree_starConvex`, `totalDeriv_normal_starConvex`,
  `iterTotalDeriv_normal_of_zeroFree_ball`, `iterTotalDeriv_normal_of_zeroFree_univ`,
  `totalDeriv_normal_ball`, `totalDeriv_normal_univ`:
  repaired Theorem 1.7 (`\label{1.9}`, Cao--Liu 2019) on star-convex domains, balls, and `ℂⁿ`.
* `totalDiffMonomial_normal_of_zeroFree_dimOne`, `totalDiffMonomial_normal_order_one_dimOne`,
  `iterTotalDeriv_normal_of_zeroFree_dimOne`, `totalDeriv_normal_dimOne`:
  one-dimensional (`n = 1`) normality criteria on arbitrary open preconnected domains `U ⊆ ℂ¹`.
* `exists_intended_domain_totalDiffMonomial_normal`:
  joint non-vacuity witness on `ball 0 1 ⊆ ℂ²` for `k = 2`, `m = ![1, 1]`, `S = {1, 2, 3, 4}`.

## Source correspondence

In `Pratiksha_paper_1.tex` (`arXiv:2606.24209v1`):
* Theorem 1.7: `iterTotalDeriv_normal_of_zeroFree_starConvex`,
  `totalDeriv_normal_starConvex`, `iterTotalDeriv_normal_of_zeroFree_ball`,
  `iterTotalDeriv_normal_of_zeroFree_univ`, `totalDeriv_normal_ball`, `totalDeriv_normal_univ`,
  `iterTotalDeriv_normal_of_zeroFree_dimOne`, `totalDeriv_normal_dimOne`.
* Theorem 1.9: `totalDiffMonomial_normal_of_zeroFree_starConvex`,
  `totalDiffMonomial_normal_order_one_starConvex`, `totalDiffMonomial_normal_of_zeroFree_ball`,
  `totalDiffMonomial_normal_of_zeroFree_univ`, `totalDiffMonomial_normal_order_one_ball`,
  `totalDiffMonomial_normal_order_one_univ`, `totalDiffMonomial_normal_of_zeroFree_dimOne`,
  `totalDiffMonomial_normal_order_one_dimOne`.

## Formalization notes

* In `Pratiksha_paper_1.tex:285-304` (`arXiv:2606.24209v1`),
  Theorems 1.7 and 1.9 state normality under non-vanishing on a
  sub-ball `ball 0 δ ⊂ U` for general orders `k ≥ 1` and general domains `U ⊆ ℂⁿ`.
* For `k ≥ 2`, non-vanishing on a proper sub-ball `ball 0 δ ⊂ U` alone does not suffice even on
  the unit disc `U = ball 0 1 ⊆ ℂ¹`, as shown by
  `counterexample_totalDiffMonomial_local_zeroFree_higher_order` in `MonomialExamples.lean`.
* In dimension `n ≥ 2`, star-convexity of `U` with respect to `0` is also needed even for
  globally non-vanishing entire families and every order `k ≥ 1` and exponent tuple `m`, as shown
  by `counterexample_totalDiffMonomial_non_starConvex_domain` in `MonomialExamples.lean`.
* Example 1.9 (`Pratiksha_paper_1.tex:310-311`), showing that non-vanishing near the origin
  cannot be omitted, is formalized as `example_totalDiffMonomial_zeroFree_essential` in
  `MonomialExamples.lean`. See `Papers/arxiv_2606_24209/README.md` (`## Formalization Notes`)
  for a summary.
-/

public section

namespace Papers.arxiv_2606_24209

open Filter Metric Set
open scoped Topology

/-! ### 1. Monomial, Locally Uniform Limit, and Affine Rescaling Helpers -/

section Helpers

private lemma totalDiffMonomialDeg_eq {k : ℕ} (m : Fin k → ℕ) :
    totalDiffMonomialDeg m = ∑ j : Fin k, m j :=
  totalDiffMonomialDeg_def m

private lemma totalDiffMonomialDeg_le_weight {k : ℕ} (m : Fin k → ℕ) :
    totalDiffMonomialDeg m ≤ totalDiffMonomialWeight m :=
  Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left (m j) (Nat.succ_pos j.1)

private lemma totalDiffMonomial_single {n k : ℕ} (idx : Fin k)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    totalDiffMonomial (Pi.single idx 1) f z = iterTotalDeriv (idx.1 + 1) f z := by
  rw [totalDiffMonomial_def]; dsimp only
  rw [Finset.prod_eq_single idx]
  · simp
  · intro j _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ idx) hnot

private lemma totalDiffMonomialDeg_single {k : ℕ} (idx : Fin k) :
    totalDiffMonomialDeg (Pi.single idx 1) = 1 := by
  rw [totalDiffMonomialDeg_eq, Finset.sum_eq_single idx]
  · simp
  · intro j _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ idx) hnot

private lemma card_triple_finset {c₁ c₂ c₃ : ℂ} (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃)
    (h23 : c₂ ≠ c₃) : ({c₁, c₂, c₃} : Finset ℂ).card = 3 := by
  classical
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

private lemma norm_ofReal_pos {x : ℝ} (hx : 0 < x) : ‖(x : ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]

private lemma tendstoLocallyUniformlyOn_iteratedDeriv_complex {U : Set ℂ} (hU : IsOpen U)
    {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hG : ∀ᶠ t in atTop, DifferentiableOn ℂ (G t) U)
    (hconv : TendstoLocallyUniformlyOn G g atTop U) (l : ℕ) :
    (∀ᶠ t in atTop, DifferentiableOn ℂ (iteratedDeriv l (G t)) U) ∧
      TendstoLocallyUniformlyOn (fun t ↦ iteratedDeriv l (G t)) (iteratedDeriv l g) atTop U := by
  induction l with
  | zero => exact ⟨hG.mono fun _ ht ↦ by simpa using ht, by simpa using hconv⟩
  | succ l ih =>
    exact ⟨ih.1.mono fun _ ht ↦ by simpa [iteratedDeriv_succ] using ht.deriv hU,
      by simpa [Function.comp_def, iteratedDeriv_succ] using ih.2.deriv ih.1 hU⟩

private lemma tendsto_prod_nhds_of_tendstoLocallyUniformlyOn {U : Set ℂ} (hU : IsOpen U)
    {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hconv : TendstoLocallyUniformlyOn G g atTop U)
    {η₀ : ℂ} (hη₀ : η₀ ∈ U) (hg : ContinuousAt g η₀) :
    Tendsto (fun p : ℕ × ℂ ↦ G p.1 p.2) (atTop ×ˢ 𝓝 η₀) (𝓝 (g η₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hg_ev : ∀ᶠ η in 𝓝 η₀, dist (g η) (g η₀) < ε / 2 :=
    Metric.tendsto_nhds.mp hg.tendsto (ε / 2) hε2
  have h1 : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 η₀, dist (g p.2) (G p.1 p.2) < ε / 2 := by
    have hfilt := tendstoLocallyUniformlyOn_iff_filter.mp hconv η₀ hη₀ _
      (Metric.dist_mem_uniformity hε2)
    rwa [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hη₀)] at hfilt
  filter_upwards [h1, Filter.tendsto_snd.eventually hg_ev] with p hp1 hp2
  exact (dist_triangle (G p.1 p.2) (g p.2) (g η₀)).trans_lt
    (by rw [dist_comm (G p.1 p.2)]; linarith)

private lemma tendsto_finset_prod_complex {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {c : ι → ℂ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma not_forall_eq_on_ball_of_not_const_entire {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hnc : ¬ ∃ c : ℂ, ∀ η : ℂ, h η = c) {M : ℝ} (hM : 0 < M) (v : ℂ) :
    ¬ ∀ η ∈ Metric.ball (0 : ℂ) M, h η = v := fun hall ↦
  hnc ⟨v, fun η ↦ Complex.forall_eq_of_eventuallyEq_nhds_of_differentiableOn isOpen_univ
    isPreconnected_univ hh.differentiableOn (mem_univ (0 : ℂ))
    (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hM)) hall) η (mem_univ η)⟩

private lemma tendstoLocallyUniformlyOn_subseq {α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {F : ℕ → α → β} {g : α → β} {U : Set α}
    (hconv : TendstoLocallyUniformlyOn F g atTop U) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    TendstoLocallyUniformlyOn (fun j ↦ F (σ j)) g atTop U := fun u hu x hx ↦
  let ⟨t, ht, hev⟩ := hconv u hu x hx; ⟨t, ht, hσ.tendsto_atTop.eventually hev⟩

private lemma isNormalFamilyOn_of_comp_equiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {U₁ : Set E₁} {U₂ : Set E₂} (e : E₁ ≃ₜ E₂) (he_symm : Differentiable ℂ e.symm)
    (hmaps : ∀ z ∈ U₂, e.symm z ∈ U₁) {F : ℕ → E₂ → ℂ}
    (hnorm : Complex.IsNormalFamilyOn (fun t w ↦ F t (e w)) U₁) :
    Complex.IsNormalFamilyOn F U₂ := by
  rw [Complex.isNormalFamilyOn_iff] at hnorm ⊢
  intro ψ hψ; obtain ⟨φ, hφ, ⟨u, hu, hconv⟩ | hdiv⟩ := hnorm ψ hψ
  · exact ⟨φ, hφ, Or.inl ⟨fun z ↦ u (e.symm z), hu.comp he_symm.differentiableOn hmaps,
      (hconv.comp e.symm hmaps he_symm.continuous.continuousOn).congr fun _ z _ ↦ by simp⟩⟩
  · refine ⟨φ, hφ, Or.inr fun M K hKU hK ↦ ?_⟩
    filter_upwards [hdiv M _ (by rintro _ ⟨z, hz, rfl⟩; exact hmaps z (hKU hz))
      (hK.image e.symm.continuous)] with k hk z hz
    simpa [e.apply_symm_apply] using hk (e.symm z) (mem_image_of_mem e.symm hz)

private noncomputable def affineBallEquiv {n : ℕ} (z₀ : EuclideanSpace ℂ (Fin n)) {R : ℝ}
    (hR : 0 < R) : EuclideanSpace ℂ (Fin n) ≃ₜ EuclideanSpace ℂ (Fin n) where
  toFun w := z₀ + (R : ℂ) • w
  invFun z := (R : ℂ)⁻¹ • (z - z₀)
  left_inv w := by
    dsimp only; rw [add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne'), one_smul]
  right_inv z := by
    dsimp only; rw [smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne'), one_smul, add_sub_cancel]
  continuous_toFun := continuous_const.add (continuous_id.const_smul (R : ℂ))
  continuous_invFun := (continuous_id.sub continuous_const).const_smul (R : ℂ)⁻¹

private lemma affineBallEquiv_mem_ball {n : ℕ} (z₀ : EuclideanSpace ℂ (Fin n)) {R : ℝ}
    (hR : 0 < R) (w : EuclideanSpace ℂ (Fin n)) :
    affineBallEquiv z₀ hR w ∈ Metric.ball z₀ R ↔
      w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  change z₀ + (R : ℂ) • w ∈ Metric.ball z₀ R ↔ _
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_ofReal_pos hR, mem_ball_zero_iff]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma exp_ray_comp_tendstoUniformlyOn {n : ℕ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    {z_star : EuclideanSpace ℂ (Fin n)} {z_seq : ℕ → EuclideanSpace ℂ (Fin n)}
    {ρ : ℕ → ℝ} (hρ_pos : ∀ j, 0 < ρ j) (hρ_lim : Tendsto ρ atTop (𝓝 0))
    (hz_lim : Tendsto z_seq atTop (𝓝 z_star))
    {H_seq : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} {H : EuclideanSpace ℂ (Fin n) → ℂ}
    (hH : Continuous H) (hH_conv : TendstoLocallyUniformlyOn H_seq H atTop Set.univ) :
    let v_seq : ℕ → ℂ → EuclideanSpace ℂ (Fin n) :=
      fun j η ↦ ((Complex.exp ((ρ j : ℂ) * η) - 1) / ((R * ρ j : ℝ) : ℂ)) • z_seq j
    (∀ᶠ j in atTop, ∀ η ∈ Metric.closedBall (0 : ℂ) M,
        v_seq j η ∈ Metric.closedBall 0 ((M / R) * ‖z_star‖ + 1)) ∧
      TendstoUniformlyOn (fun j η ↦ H_seq j (v_seq j η))
        (fun η ↦ H ((η / (R : ℂ)) • z_star)) atTop (Metric.closedBall (0 : ℂ) M) := by
  intro v_seq
  let c : ℕ → ℂ → ℂ := fun j η ↦ (Complex.exp ((ρ j : ℂ) * η) - 1) / ((R * ρ j : ℝ) : ℂ)
  let v_lim : ℂ → EuclideanSpace ℂ (Fin n) := fun η ↦ (η / (R : ℂ)) • z_star
  have hv_unif : TendstoUniformlyOn v_seq v_lim atTop (Metric.closedBall (0 : ℂ) M) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hρM_lim : Tendsto (fun j ↦ ρ j * M) atTop (𝓝 0) := by simpa using hρ_lim.mul_const M
    have hbd : Tendsto (fun j ↦ ((ρ j * M ^ 2) / R) * (‖z_star‖ + 1) +
        (M / R) * ‖z_seq j - z_star‖) atTop (𝓝 0) := by
      simpa using (((hρ_lim.mul_const (M ^ 2)).div_const R).mul_const (‖z_star‖ + 1)).add
        ((tendsto_iff_norm_sub_tendsto_zero.mp hz_lim).const_mul (M / R))
    filter_upwards [hρM_lim.eventually (gt_mem_nhds one_pos),
      hz_lim.norm.eventually (gt_mem_nhds (lt_add_one ‖z_star‖)),
      hbd.eventually (gt_mem_nhds hε)] with j hj1 hjz hjε η hη
    have hηM : ‖η‖ ≤ M := mem_closedBall_zero_iff.mp hη
    have hρη : ‖(ρ j : ℂ) * η‖ ≤ ρ j * M := by
      rw [norm_mul, norm_ofReal_pos (hρ_pos j)]
      exact mul_le_mul_of_nonneg_left hηM (hρ_pos j).le
    have hnc : ‖c j η - η / (R : ℂ)‖ ≤ (ρ j * M ^ 2) / R := by
      rw [show c j η - η / (R : ℂ) =
          (Complex.exp ((ρ j : ℂ) * η) - 1 - (ρ j : ℂ) * η) / ((R * ρ j : ℝ) : ℂ) by
        dsimp [c]; push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hR.ne', Complex.ofReal_ne_zero.mpr (hρ_pos j).ne'],
        norm_div, norm_ofReal_pos (mul_pos hR (hρ_pos j))]
      calc _ ≤ (ρ j * M) ^ 2 / (R * ρ j) := div_le_div_of_nonneg_right
            ((Complex.norm_exp_sub_one_sub_id_le (hρη.trans hj1.le)).trans
              (pow_le_pow_left₀ (norm_nonneg _) hρη 2)) (mul_pos hR (hρ_pos j)).le
        _ = (ρ j * M ^ 2) / R := by field_simp [hR.ne', (hρ_pos j).ne']
    rw [dist_eq_norm, norm_sub_rev, show v_seq j η - v_lim η =
        (c j η - η / (R : ℂ)) • z_seq j + (η / (R : ℂ)) • (z_seq j - z_star) by
      dsimp [v_seq, v_lim, c]; rw [sub_smul, smul_sub]; abel]
    calc ‖_ + _‖ ≤ ‖c j η - η / (R : ℂ)‖ * ‖z_seq j‖ + ‖η / (R : ℂ)‖ * ‖z_seq j - z_star‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])
      _ ≤ ((ρ j * M ^ 2) / R) * (‖z_star‖ + 1) + (M / R) * ‖z_seq j - z_star‖ :=
          add_le_add
            (mul_le_mul hnc hjz.le (norm_nonneg _)
              (div_nonneg (mul_nonneg (hρ_pos j).le (sq_nonneg M)) hR.le))
            (mul_le_mul_of_nonneg_right (by rw [norm_div, norm_ofReal_pos hR]; gcongr)
              (norm_nonneg _))
      _ < ε := hjε
  let K' : Set (EuclideanSpace ℂ (Fin n)) := Metric.closedBall 0 ((M / R) * ‖z_star‖ + 1)
  have hv_mem : ∀ᶠ j in atTop, ∀ η ∈ Metric.closedBall (0 : ℂ) M, v_seq j η ∈ K' := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv_unif 1 one_pos] with j hj η hη
    rw [mem_closedBall_zero_iff]
    have hvb : ‖v_lim η‖ ≤ (M / R) * ‖z_star‖ := by
      dsimp [v_lim]; rw [norm_smul, norm_div, norm_ofReal_pos hR]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mem_closedBall_zero_iff.mp hη) hR.le) (norm_nonneg _)
    have htri := dist_triangle (v_seq j η) (v_lim η) 0
    rw [dist_zero_right, dist_zero_right, dist_comm] at htri; linarith [hj η hη]
  have hHv : TendstoUniformlyOn (fun j η ↦ H (v_seq j η)) (fun η ↦ H (v_lim η)) atTop
      (Metric.closedBall (0 : ℂ) M) :=
    ((isCompact_closedBall (0 : ℂ) M).image
      ((continuous_id.div_const (R : ℂ)).smul continuous_const)).comp_tendstoUniformlyOn
      (fun _ _ ↦ hH.continuousAt) hv_unif
  have hHK' := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hH_conv K'
    (subset_univ _) (isCompact_closedBall 0 _)
  refine ⟨hv_mem, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  filter_upwards [hv_mem, Metric.tendstoUniformlyOn_iff.mp hHv (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp hHK' (ε / 2) (half_pos hε)] with j hjK hjv hjH η hη
  exact (dist_triangle (H (v_lim η)) (H (v_seq j η)) (H_seq j (v_seq j η))).trans_lt
    (by linarith [hjv η hη, hjH (v_seq j η) (hjK η hη)])

end Helpers

/-! ### 2. Core Exponential-Ray Contradiction -/

section ExpRayContradiction

private lemma totalDiffMonomial_exp_ray_contradiction {n k : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) (hk : 1 ≤ k) (m : Fin k → ℕ)
    (hd : 1 ≤ totalDiffMonomialDeg m) (S : Finset ℂ) (hcard : S.card = totalDiffMonomialDeg m + 2)
    (C : ℝ) {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} (hF : ∀ t, DifferentiableOn ℂ (F t) U)
    (hbound : ∀ t, ∀ z ∈ U, F t z ∈ S → ‖totalDiffMonomial m (F t) z‖ ≤ C)
    {ψ : ℕ → ℕ} {z_seq : ℕ → EuclideanSpace ℂ (Fin n)} {ρ : ℕ → ℝ} (hρ : ∀ t, 0 < ρ t)
    (hρ_lim : Tendsto ρ atTop (𝓝 0)) {h : ℂ → ℂ} (hh_diff : Differentiable ℂ h)
    (hh_nc : ¬ ∃ c : ℂ, ∀ η : ℂ, h η = c)
    (hmaps : ∀ M : ℝ, ∀ᶠ t in atTop, ∀ η ∈ Metric.ball (0 : ℂ) M,
      Complex.exp ((ρ t : ℂ) * η) • z_seq t ∈ U)
    (hconv : TendstoLocallyUniformlyOn
      (fun t η ↦ F (ψ t) (Complex.exp ((ρ t : ℂ) * η) • z_seq t)) h atTop Set.univ)
    (hcase : (∀ t, ∀ z ∈ U, F t z ≠ 0) ∨ k = 1) : False := by
  let ht : ℕ → ℂ → ℂ := fun t η ↦ F (ψ t) (Complex.exp ((ρ t : ℂ) * η) • z_seq t)
  have hdiff_ball : ∀ M : ℝ, ∀ᶠ t in atTop, DifferentiableOn ℂ (ht t) (Metric.ball 0 M) :=
    fun M ↦ (hmaps M).mono fun t hmt η hη ↦ by
      have hmem := hmt η hη
      have hfat := (hF (ψ t) _ hmem).differentiableAt (hU.mem_nhds hmem)
      have hray := ((Complex.differentiable_exp.comp
        ((differentiable_id (𝕜 := ℂ)).const_mul (ρ t : ℂ))).smul_const (z_seq t)) η
      exact (hfat.comp η hray).differentiableWithinAt
  have hweight_pos : 1 ≤ totalDiffMonomialWeight m := hd.trans (totalDiffMonomialDeg_le_weight m)
  have hval : ∀ η₀ : ℂ, h η₀ ∈ S → ∏ j : Fin k, iteratedDeriv (j.1 + 1) h η₀ ^ m j = 0 := by
    intro η₀ hη₀S
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    let M : ℝ := ‖η₀‖ + 2
    have hM_pos : 0 < M := by positivity
    have hη₀_M : η₀ ∈ Metric.ball (0 : ℂ) M := by rw [mem_ball_zero_iff]; dsimp [M]; linarith
    have hprod_lim : Tendsto
        (fun p : ℕ × ℂ ↦ ‖∏ j : Fin k, iteratedDeriv (j.1 + 1) (ht p.1) p.2 ^ m j‖)
        (atTop ×ˢ 𝓝 η₀) (𝓝 ‖∏ j : Fin k, iteratedDeriv (j.1 + 1) h η₀ ^ m j‖) := by
      refine (tendsto_finset_prod_complex Finset.univ fun j _ ↦ ?_).norm
      have hj := (tendstoLocallyUniformlyOn_iteratedDeriv_complex isOpen_ball
        (hdiff_ball M) (hconv.mono (subset_univ _)) (j.1 + 1)).2
      have hg_cont : ContinuousAt (iteratedDeriv (j.1 + 1) h) η₀ :=
        ((hh_diff.contDiff (n := (j.1 + 1 : ℕ))).continuous_iteratedDeriv' (j.1 + 1)).continuousAt
      exact (tendsto_prod_nhds_of_tendstoLocallyUniformlyOn
        isOpen_ball hj hη₀_M hg_cont).pow (m j)
    have hprod_ev : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 η₀,
        ‖∏ j : Fin k, iteratedDeriv (j.1 + 1) h η₀ ^ m j‖ - ε / 2 <
          ‖∏ j : Fin k, iteratedDeriv (j.1 + 1) (ht p.1) p.2 ^ m j‖ :=
      hprod_lim.eventually (lt_mem_nhds (by linarith))
    obtain ⟨pa, hpa, pb, hpb, hprod_imp⟩ := Filter.eventually_prod_iff.mp hprod_ev
    obtain ⟨δ₁, hδ₁, hball_pb⟩ := Metric.eventually_nhds_iff_ball.mp hpb
    have hhurw := Complex.hurwitz_eventually_exists_eq isOpen_ball
      (convex_ball (0 : ℂ) M).isPreconnected (hdiff_ball M) (hconv.mono (subset_univ _))
      hη₀_M rfl (not_forall_eq_on_ball_of_not_const_entire hh_diff hh_nc hM_pos (h η₀)) hδ₁
    have hrpow_ev : ∀ᶠ t in atTop, ρ t ^ totalDiffMonomialWeight m * max C 0 < ε / 2 := by
      have hpow0 : Tendsto (fun t ↦ ρ t ^ totalDiffMonomialWeight m) atTop (𝓝 0) := by
        simpa [zero_pow (by omega : totalDiffMonomialWeight m ≠ 0)] using
          hρ_lim.pow (totalDiffMonomialWeight m)
      exact (by simpa using hpow0.mul_const (max C 0) :
        Tendsto (fun t ↦ ρ t ^ totalDiffMonomialWeight m * max C 0) atTop (𝓝 0)).eventually
        (gt_mem_nhds (half_pos hε))
    obtain ⟨t, ht_pa, ht_map, ht_rpow, ⟨η, ⟨hηM, hηδ₁⟩, hη_eq⟩⟩ :=
      (hpa.and ((hmaps M).and (hrpow_ev.and hhurw))).exists
    have hmemU : Complex.exp ((ρ t : ℂ) * η) • z_seq t ∈ U := ht_map η hηM
    have hlb : ‖∏ j : Fin k, iteratedDeriv (j.1 + 1) h η₀ ^ m j‖ - ε / 2 <
        ‖∏ j : Fin k, iteratedDeriv (j.1 + 1) (ht t) η ^ m j‖ :=
      hprod_imp ht_pa (hball_pb η hηδ₁)
    have hht_eq : ∏ j : Fin k, iteratedDeriv (j.1 + 1) (ht t) η ^ m j =
        (ρ t : ℂ) ^ totalDiffMonomialWeight m *
          totalDiffMonomial m (F (ψ t)) (Complex.exp ((ρ t : ℂ) * η) • z_seq t) :=
      (totalDiffMonomial_exp_ray m hU (hF (ψ t)) hmemU).symm
    have hbd_t : ‖totalDiffMonomial m (F (ψ t)) (Complex.exp ((ρ t : ℂ) * η) • z_seq t)‖ ≤
        max C 0 :=
      (hbound (ψ t) _ hmemU (by simpa [ht, hη_eq] using hη₀S)).trans (le_max_left C 0)
    have hub : ‖∏ j : Fin k, iteratedDeriv (j.1 + 1) (ht t) η ^ m j‖ < ε / 2 := by
      rw [hht_eq, norm_mul, norm_pow, norm_ofReal_pos (hρ t)]
      exact (mul_le_mul_of_nonneg_left hbd_t (pow_nonneg (hρ t).le _)).trans_lt ht_rpow
    linarith
  have hh_case : (∀ η : ℂ, h η ≠ 0) ∨ k = 1 := by
    rcases hcase with hnz | hk1
    · refine Or.inl fun η ↦ ?_
      let M : ℝ := ‖η‖ + 1
      have hM_pos : 0 < M := by positivity
      have hηM : η ∈ Metric.ball (0 : ℂ) M := by rw [mem_ball_zero_iff]; dsimp [M]; linarith
      have hnz_M : ∀ᶠ t in atTop, ∀ ζ ∈ Metric.ball (0 : ℂ) M, ht t ζ ≠ 0 :=
        (hmaps M).mono fun t hmt ζ hζ ↦ hnz (ψ t) _ (hmt ζ hζ)
      exact Complex.hurwitz_forall_ne isOpen_ball (convex_ball (0 : ℂ) M).isPreconnected
        (hdiff_ball M) (hconv.mono (subset_univ _)) hnz_M.frequently
        (not_forall_eq_on_ball_of_not_const_entire hh_diff hh_nc hM_pos 0) η hηM
    · exact Or.inr hk1
  exact not_entire_monomial_values_zero hh_diff hh_nc hk m
    (by rwa [← totalDiffMonomialDeg_eq]) S (by rwa [← totalDiffMonomialDeg_eq]) hh_case hval

end ExpRayContradiction

/-! ### 3. Star-Convex, Ball, and Entire-Space Normality Criteria -/

section StarConvexCriteria

/-- A family of non-vanishing holomorphic functions on an open star-convex domain `U ⊆ ℂⁿ`
containing the origin is normal on `U` if its total differential monomial `totalDiffMonomial m`
of positive degree `d = totalDiffMonomialDeg m ≥ 1` is uniformly bounded on the preimages of
`d + 2` distinct complex values. -/
theorem totalDiffMonomial_normal_of_zeroFree_starConvex {n k : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ U) (hk : 1 ≤ k) (m : Fin k → ℕ)
    (hd : 1 ≤ totalDiffMonomialDeg m) (S : Finset ℂ) (hcard : S.card = totalDiffMonomialDeg m + 2)
    (C : ℝ) {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} (hF : ∀ t, DifferentiableOn ℂ (F t) U)
    (hnz : ∀ t, ∀ z ∈ U, F t z ≠ 0)
    (hbound : ∀ t, ∀ z ∈ U, F t z ∈ S → ‖totalDiffMonomial m (F t) z‖ ≤ C) :
    Complex.IsNormalFamilyOn F U := by
  by_contra hnot
  obtain ⟨δ, hδ₀, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  obtain ⟨c, R, ψ, z_seq, ρ, h, _, hcb, _, _, hρ, hρ_lim, hh_diff, hh_nc, hmaps_ball, hconv0⟩ :=
    liu_cao_zalcman_starConvex hU hstar hδ₀ hball (k := 0) (by norm_num) (by norm_num) hF
      (fun t z hz ↦ hnz t z (hball hz)) hnot
  exact totalDiffMonomial_exp_ray_contradiction (ψ := ψ) hU hk m hd S hcard C hF hbound hρ hρ_lim
    hh_diff hh_nc
    (fun M ↦ (hmaps_ball M).mono fun _ hm η hη ↦ hcb (ball_subset_closedBall (hm η hη)))
    (hconv0.congr fun _ _ _ ↦ by simp) (Or.inl hnz)

/-- A family of holomorphic functions on an open star-convex domain `U ⊆ ℂⁿ` containing
`Metric.ball 0 δ` (`δ > 0`) that is non-vanishing on `Metric.ball 0 δ` is normal on `U` if the
order-one total differential monomial `(D_* f)^{m 0}` (`m 0 ≥ 1`) is uniformly bounded on the
preimages of `m 0 + 2` distinct complex values. -/
theorem totalDiffMonomial_normal_order_one_starConvex {n : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) {δ : ℝ}
    (hδ : 0 < δ) (hball : Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ ⊆ U) (m : Fin 1 → ℕ)
    (hd : 1 ≤ m 0) (S : Finset ℂ) (hcard : S.card = m 0 + 2) (C : ℝ)
    {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} (hF : ∀ t, DifferentiableOn ℂ (F t) U)
    (hnz : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ, F t z ≠ 0)
    (hbound : ∀ t, ∀ z ∈ U, F t z ∈ S → ‖totalDiffMonomial m (F t) z‖ ≤ C) :
    Complex.IsNormalFamilyOn F U := by
  by_contra hnot
  have hdeg : totalDiffMonomialDeg m = m 0 := by rw [totalDiffMonomialDeg_eq, Fin.sum_univ_one]
  obtain ⟨c, R, ψ, z_seq, ρ, h, _, hcb, _, _, hρ, hρ_lim, hh_diff, hh_nc, hmaps_ball, hconv0⟩ :=
    liu_cao_zalcman_starConvex hU hstar hδ hball (k := 0) (by norm_num) (by norm_num) hF hnz hnot
  exact totalDiffMonomial_exp_ray_contradiction (ψ := ψ) hU le_rfl m (hdeg.symm ▸ hd) S
    (hdeg.symm ▸ hcard) C hF hbound hρ hρ_lim hh_diff hh_nc
    (fun M ↦ (hmaps_ball M).mono fun _ hm η hη ↦ hcb (ball_subset_closedBall (hm η hη)))
    (hconv0.congr fun _ _ _ ↦ by simp) (Or.inr rfl)

/-- A family of non-vanishing holomorphic functions on `Metric.ball 0 R ⊆ ℂⁿ` (`R > 0`) whose total
differential monomial `totalDiffMonomial m` of degree `d ≥ 1` is uniformly bounded on the
preimages of `d + 2` distinct complex values is a normal family on `Metric.ball 0 R`. -/
theorem totalDiffMonomial_normal_of_zeroFree_ball {n k : ℕ} {R : ℝ} (hR : 0 < R) (hk : 1 ≤ k)
    (m : Fin k → ℕ) (hd : 1 ≤ totalDiffMonomialDeg m) (S : Finset ℂ)
    (hcard : S.card = totalDiffMonomialDeg m + 2) (C : ℝ)
    {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) (Metric.ball 0 R))
    (hnz : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R, F t z ≠ 0)
    (hbound : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R,
      F t z ∈ S → ‖totalDiffMonomial m (F t) z‖ ≤ C) :
    Complex.IsNormalFamilyOn F (Metric.ball 0 R) :=
  totalDiffMonomial_normal_of_zeroFree_starConvex isOpen_ball
    ((convex_ball (0 : EuclideanSpace ℂ (Fin n)) R).starConvex (mem_ball_self hR))
    (mem_ball_self hR) hk m hd S hcard C hF hnz hbound

/-- A family of non-vanishing entire functions on `ℂⁿ` whose total differential monomial
`totalDiffMonomial m` of degree `d ≥ 1` is uniformly bounded on the preimages of `d + 2` distinct
complex values is normal on `ℂⁿ`. -/
theorem totalDiffMonomial_normal_of_zeroFree_univ {n k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℕ)
    (hd : 1 ≤ totalDiffMonomialDeg m) (S : Finset ℂ) (hcard : S.card = totalDiffMonomialDeg m + 2)
    (C : ℝ) {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} (hF : ∀ t, Differentiable ℂ (F t))
    (hnz : ∀ t z, F t z ≠ 0)
    (hbound : ∀ t z, F t z ∈ S → ‖totalDiffMonomial m (F t) z‖ ≤ C) :
    Complex.IsNormalFamilyOn F Set.univ :=
  totalDiffMonomial_normal_of_zeroFree_starConvex isOpen_univ
    (convex_univ.starConvex (mem_univ 0)) (mem_univ 0) hk m hd S hcard C
    (fun t ↦ (hF t).differentiableOn) (fun t z _ ↦ hnz t z) (fun t z _ ↦ hbound t z)

/-- A holomorphic family on `Metric.ball 0 R ⊆ ℂⁿ` (`0 < δ < R`) that is non-vanishing on
`Metric.ball 0 δ` and satisfies a uniform bound on `(D_* f)^{m 0}` (`m 0 ≥ 1`) over `m 0 + 2`
distinct complex values is normal on `Metric.ball 0 R`. -/
theorem totalDiffMonomial_normal_order_one_ball {n : ℕ} {R δ : ℝ} (hR : 0 < R) (hδ₀ : 0 < δ)
    (hδR : δ < R) (m : Fin 1 → ℕ) (hd : 1 ≤ m 0) (S : Finset ℂ) (hcard : S.card = m 0 + 2)
    (C : ℝ) {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) (Metric.ball 0 R))
    (hnz : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ, F t z ≠ 0)
    (hbound : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R,
      F t z ∈ S → ‖totalDiffMonomial m (F t) z‖ ≤ C) :
    Complex.IsNormalFamilyOn F (Metric.ball 0 R) :=
  totalDiffMonomial_normal_order_one_starConvex isOpen_ball
    ((convex_ball (0 : EuclideanSpace ℂ (Fin n)) R).starConvex (mem_ball_self hR))
    hδ₀ (ball_subset_ball hδR.le) m hd S hcard C hF hnz hbound

/-- An entire family on `ℂⁿ` that is non-vanishing on `Metric.ball 0 δ` (`δ > 0`) and satisfies a
uniform bound on `(D_* f)^{m 0}` (`m 0 ≥ 1`) over `m 0 + 2` distinct complex values is normal on
`ℂⁿ`. -/
theorem totalDiffMonomial_normal_order_one_univ {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (m : Fin 1 → ℕ)
    (hd : 1 ≤ m 0) (S : Finset ℂ) (hcard : S.card = m 0 + 2) (C : ℝ)
    {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} (hF : ∀ t, Differentiable ℂ (F t))
    (hnz : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ, F t z ≠ 0)
    (hbound : ∀ t z, F t z ∈ S → ‖totalDiffMonomial m (F t) z‖ ≤ C) :
    Complex.IsNormalFamilyOn F Set.univ :=
  totalDiffMonomial_normal_order_one_starConvex isOpen_univ
    (convex_univ.starConvex (mem_univ 0)) hδ (subset_univ _) m hd S hcard C
    (fun t ↦ (hF t).differentiableOn) hnz (fun t z _ ↦ hbound t z)

/-- A family of non-vanishing holomorphic functions on an open star-convex domain `U ⊆ ℂⁿ`
containing the origin is normal on `U` if its `k`-th iterated total derivative (`k ≥ 1`) is
uniformly bounded on the preimages of three distinct complex values. -/
theorem iterTotalDeriv_normal_of_zeroFree_starConvex {n k : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ U) (hk : 1 ≤ k) {c₁ c₂ c₃ : ℂ} (h12 : c₁ ≠ c₂)
    (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) (C : ℝ) {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) U) (hnz : ∀ t, ∀ z ∈ U, F t z ≠ 0)
    (hbound : ∀ t, ∀ z ∈ U,
      (F t z = c₁ ∨ F t z = c₂ ∨ F t z = c₃) → ‖iterTotalDeriv k (F t) z‖ ≤ C) :
    Complex.IsNormalFamilyOn F U := by
  classical
  let idx : Fin k := ⟨k - 1, by omega⟩
  have hdeg : totalDiffMonomialDeg (Pi.single idx 1) = 1 := totalDiffMonomialDeg_single idx
  refine totalDiffMonomial_normal_of_zeroFree_starConvex hU hstar h0 hk (Pi.single idx 1)
    (by omega) {c₁, c₂, c₃} (by rw [card_triple_finset h12 h13 h23, hdeg]) C hF hnz
    fun t z hz hmem ↦ ?_
  rw [totalDiffMonomial_single idx, show idx.1 + 1 = k from Nat.sub_add_cancel hk]
  exact hbound t z hz (by simpa using hmem)

/-- A holomorphic family on an open star-convex domain `U ⊆ ℂⁿ` containing `Metric.ball 0 δ`
(`δ > 0`) that is non-vanishing on `Metric.ball 0 δ` and has total derivative `D_* f` uniformly
bounded on the preimages of three distinct complex values is normal on `U`. -/
theorem totalDeriv_normal_starConvex {n : ℕ} {U : Set (EuclideanSpace ℂ (Fin n))}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) {δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ ⊆ U) {c₁ c₂ c₃ : ℂ} (h12 : c₁ ≠ c₂)
    (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) (C : ℝ) {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) U)
    (hnz : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ, F t z ≠ 0)
    (hbound : ∀ t, ∀ z ∈ U,
      (F t z = c₁ ∨ F t z = c₂ ∨ F t z = c₃) → ‖totalDeriv (F t) z‖ ≤ C) :
    Complex.IsNormalFamilyOn F U := by
  classical
  refine totalDiffMonomial_normal_order_one_starConvex hU hstar hδ hball (fun _ : Fin 1 ↦ 1) le_rfl
    {c₁, c₂, c₃} (card_triple_finset h12 h13 h23) C hF hnz fun t z hz hmem ↦ ?_
  rw [show totalDiffMonomial (fun _ : Fin 1 ↦ 1) (F t) z = totalDeriv (F t) z by
    rw [totalDiffMonomial_def]; simp]
  exact hbound t z hz (by simpa using hmem)

/-- A family of non-vanishing holomorphic functions on `Metric.ball 0 R ⊆ ℂⁿ` (`R > 0`) whose
`k`-th iterated total derivative (`k ≥ 1`) is uniformly bounded on the preimages of three distinct
complex values is normal on `Metric.ball 0 R`. -/
theorem iterTotalDeriv_normal_of_zeroFree_ball {n k : ℕ} {R : ℝ} (hR : 0 < R) (hk : 1 ≤ k)
    {c₁ c₂ c₃ : ℂ} (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) (C : ℝ)
    {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) (Metric.ball 0 R))
    (hnz : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R, F t z ≠ 0)
    (hbound : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R,
      (F t z = c₁ ∨ F t z = c₂ ∨ F t z = c₃) → ‖iterTotalDeriv k (F t) z‖ ≤ C) :
    Complex.IsNormalFamilyOn F (Metric.ball 0 R) :=
  iterTotalDeriv_normal_of_zeroFree_starConvex isOpen_ball
    ((convex_ball (0 : EuclideanSpace ℂ (Fin n)) R).starConvex (mem_ball_self hR))
    (mem_ball_self hR) hk h12 h13 h23 C hF hnz hbound

/-- A family of non-vanishing entire functions on `ℂⁿ` whose `k`-th iterated total derivative
(`k ≥ 1`) is uniformly bounded on the preimages of three distinct complex values is normal on
`ℂⁿ`. -/
theorem iterTotalDeriv_normal_of_zeroFree_univ {n k : ℕ} (hk : 1 ≤ k) {c₁ c₂ c₃ : ℂ}
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) (C : ℝ)
    {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} (hF : ∀ t, Differentiable ℂ (F t))
    (hnz : ∀ t z, F t z ≠ 0)
    (hbound : ∀ t z,
      (F t z = c₁ ∨ F t z = c₂ ∨ F t z = c₃) → ‖iterTotalDeriv k (F t) z‖ ≤ C) :
    Complex.IsNormalFamilyOn F Set.univ :=
  iterTotalDeriv_normal_of_zeroFree_starConvex isOpen_univ
    (convex_univ.starConvex (mem_univ 0)) (mem_univ 0) hk h12 h13 h23 C
    (fun t ↦ (hF t).differentiableOn) (fun t z _ ↦ hnz t z) (fun t z _ ↦ hbound t z)

/-- A holomorphic family on `Metric.ball 0 R ⊆ ℂⁿ` (`0 < δ < R`) that is non-vanishing on
`Metric.ball 0 δ` and has total derivative `D_* f` uniformly bounded on the preimages of three
distinct complex values is normal on `Metric.ball 0 R`. -/
theorem totalDeriv_normal_ball {n : ℕ} {R δ : ℝ} (hR : 0 < R) (hδ₀ : 0 < δ) (hδR : δ < R)
    {c₁ c₂ c₃ : ℂ} (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) (C : ℝ)
    {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) (Metric.ball 0 R))
    (hnz : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ, F t z ≠ 0)
    (hbound : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R,
      (F t z = c₁ ∨ F t z = c₂ ∨ F t z = c₃) → ‖totalDeriv (F t) z‖ ≤ C) :
    Complex.IsNormalFamilyOn F (Metric.ball 0 R) :=
  totalDeriv_normal_starConvex isOpen_ball
    ((convex_ball (0 : EuclideanSpace ℂ (Fin n)) R).starConvex (mem_ball_self hR))
    hδ₀ (ball_subset_ball hδR.le) h12 h13 h23 C hF hnz hbound

/-- An entire family on `ℂⁿ` that is non-vanishing on `Metric.ball 0 δ` (`δ > 0`) and has total
derivative `D_* f` uniformly bounded on the preimages of three distinct complex values is normal
on `ℂⁿ`. -/
theorem totalDeriv_normal_univ {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {c₁ c₂ c₃ : ℂ} (h12 : c₁ ≠ c₂)
    (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) (C : ℝ) {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, Differentiable ℂ (F t))
    (hnz : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) δ, F t z ≠ 0)
    (hbound : ∀ t z, (F t z = c₁ ∨ F t z = c₂ ∨ F t z = c₃) → ‖totalDeriv (F t) z‖ ≤ C) :
    Complex.IsNormalFamilyOn F Set.univ :=
  totalDeriv_normal_starConvex isOpen_univ (convex_univ.starConvex (mem_univ 0))
    hδ (subset_univ _) h12 h13 h23 C (fun t ↦ (hF t).differentiableOn) hnz
    (fun t z _ ↦ hbound t z)

end StarConvexCriteria

/-! ### 4. One-Dimensional Unrestricted-Domain Normality Criteria -/

section DimOneCriteria

private lemma totalDiffMonomial_normal_ball_away_zero_dimOne {k : ℕ}
    {z₀ : EuclideanSpace ℂ (Fin 1)} {R : ℝ} (hR : 0 < R) (hR_lt : R < ‖z₀‖ / 2) (hk : 1 ≤ k)
    (m : Fin k → ℕ) (hd : 1 ≤ totalDiffMonomialDeg m) (S : Finset ℂ)
    (hcard : S.card = totalDiffMonomialDeg m + 2) (C : ℝ)
    {F : ℕ → EuclideanSpace ℂ (Fin 1) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) (Metric.ball z₀ R))
    (hcase : (∀ t, ∀ z ∈ Metric.ball z₀ R, F t z ≠ 0) ∨ k = 1)
    (hbound : ∀ t, ∀ z ∈ Metric.ball z₀ R,
      F t z ∈ S → ‖totalDiffMonomial m (F t) z‖ ≤ C) :
    Complex.IsNormalFamilyOn F (Metric.ball z₀ R) := by
  by_contra hnot
  let e := affineBallEquiv z₀ hR
  let g : ℕ → EuclideanSpace ℂ (Fin 1) → ℂ := fun t w ↦ F t (e w)
  have hg : ∀ t, DifferentiableOn ℂ (g t) (Metric.ball 0 1) := fun t ↦
    (hF t).comp
      ((differentiable_const z₀).add (differentiable_id.const_smul (R : ℂ))).differentiableOn
      fun w hw ↦ (affineBallEquiv_mem_ball z₀ hR w).mpr hw
  have hg_not : ¬ Complex.IsNormalFamilyOn g (Metric.ball 0 1) := fun hgnorm ↦
    hnot (isNormalFamilyOn_of_comp_equiv e
      ((differentiable_id.sub (differentiable_const z₀)).const_smul (R : ℂ)⁻¹)
      (fun z hz ↦ (affineBallEquiv_mem_ball z₀ hR _).mp (by rwa [e.apply_symm_apply])) hgnorm)
  obtain ⟨r, ψ, w, ρ, H, ⟨_, hr1⟩, _, hw, hρ, hρ_lim, hH_diff, hH_nc, hconv0⟩ :=
    zalcman_pang_ball (p := 0) (by norm_num) (by norm_num) hg hg_not
  have hconvH : TendstoLocallyUniformlyOn (fun j v ↦ g (ψ j) (w j + (ρ j : ℂ) • v)) H atTop
      Set.univ :=
    hconv0.congr fun _ _ _ ↦ by simp
  obtain ⟨w_star, hw_star_cb, σ, hσ, hw_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin 1)) r).tendsto_subseq
      fun j ↦ mem_closedBall_zero_iff.mpr (hw j).2.le
  let ψ' : ℕ → ℕ := fun j ↦ ψ (σ j)
  let w' : ℕ → EuclideanSpace ℂ (Fin 1) := fun j ↦ w (σ j)
  let ρ' : ℕ → ℝ := fun j ↦ ρ (σ j)
  let z_seq : ℕ → EuclideanSpace ℂ (Fin 1) := fun j ↦ e (w' j)
  let z_star : EuclideanSpace ℂ (Fin 1) := e w_star
  have hρ'_pos : ∀ j, 0 < ρ' j := fun j ↦ hρ (σ j)
  have hρ'_lim : Tendsto ρ' atTop (𝓝 0) := hρ_lim.comp hσ.tendsto_atTop
  have hz_lim : Tendsto z_seq atTop (𝓝 z_star) := (e.continuous.tendsto w_star).comp hw_lim
  have hz_star_ne : z_star 0 ≠ 0 := by
    intro h0
    have hz_eq0 : z_star = 0 := by ext i; fin_cases i; exact h0
    have hdist : ‖z_star - z₀‖ < ‖z₀‖ / 2 := by
      have hw_lt : ‖w_star‖ < 1 := (mem_closedBall_zero_iff.mp hw_star_cb).trans_lt hr1
      change ‖(z₀ + (R : ℂ) • w_star) - z₀‖ < ‖z₀‖ / 2
      rw [add_sub_cancel_left, norm_smul, norm_ofReal_pos hR]
      nlinarith
    rw [hz_eq0, zero_sub, norm_neg] at hdist
    linarith [norm_nonneg z₀]
  let v_seq : ℕ → ℂ → EuclideanSpace ℂ (Fin 1) := fun j η ↦
    ((Complex.exp ((ρ' j : ℂ) * η) - 1) / ((R * ρ' j : ℝ) : ℂ)) • z_seq j
  have hexp_eq : ∀ j η,
      Complex.exp ((ρ' j : ℂ) * η) • z_seq j = e (w' j + (ρ' j : ℂ) • v_seq j η) := fun j η ↦ by
    have hRρ : ((R * ρ' j : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos hR (hρ'_pos j)).ne'
    change _ = z₀ + (R : ℂ) • (w' j + (ρ' j : ℂ) • v_seq j η)
    rw [smul_add, ← add_assoc, smul_smul]; dsimp only [v_seq]
    rw [smul_smul, ← Complex.ofReal_mul, mul_div_cancel₀ _ hRρ, sub_smul, one_smul]
    change _ = z_seq j + (Complex.exp ((ρ' j : ℂ) * η) • z_seq j - z_seq j); abel
  have hconvH' : TendstoLocallyUniformlyOn (fun j v ↦ g (ψ' j) (w' j + (ρ' j : ℂ) • v)) H atTop
      Set.univ :=
    tendstoLocallyUniformlyOn_subseq hconvH hσ
  have hmaps : ∀ M : ℝ, ∀ᶠ j in atTop, ∀ η ∈ Metric.ball (0 : ℂ) M,
      Complex.exp ((ρ' j : ℂ) * η) • z_seq j ∈ Metric.ball z₀ R := by
    intro M
    let M' : ℝ := max M 1
    have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right M 1)
    obtain ⟨hv_mem, _⟩ :=
      exp_ray_comp_tendstoUniformlyOn hR hM' hρ'_pos hρ'_lim hz_lim hH_diff.continuous hconvH'
    let M_v : ℝ := (M' / R) * ‖z_star‖ + 1
    have hlim_M : Tendsto (fun j ↦ r + ρ' j * M_v) atTop (𝓝 r) := by
      simpa using tendsto_const_nhds.add (hρ'_lim.mul_const M_v)
    filter_upwards [hv_mem, hlim_M.eventually (gt_mem_nhds hr1)] with j hjK hjr η hη
    rw [hexp_eq j η]
    refine (affineBallEquiv_mem_ball z₀ hR _).mpr (mem_ball_zero_iff.mpr ?_)
    have hη' : η ∈ Metric.closedBall (0 : ℂ) M' :=
      ball_subset_closedBall (ball_subset_ball (le_max_left M 1) hη)
    calc ‖w' j + (ρ' j : ℂ) • v_seq j η‖ ≤ ‖w' j‖ + ρ' j * ‖v_seq j η‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_ofReal_pos (hρ'_pos j)])
      _ < r + ρ' j * M_v := add_lt_add_of_lt_of_le (hw (σ j)).2 <| mul_le_mul_of_nonneg_left
          (mem_closedBall_zero_iff.mp (hjK η hη')) (hρ'_pos j).le
      _ < 1 := hjr
  let h : ℂ → ℂ := fun η ↦ H ((η / (R : ℂ)) • z_star)
  have hh_diff : Differentiable ℂ h :=
    hH_diff.comp ((differentiable_id.div_const (R : ℂ)).smul_const z_star)
  have hh_nc : ¬ ∃ c : ℂ, ∀ η : ℂ, h η = c := by
    rintro ⟨c, hc⟩
    refine hH_nc ⟨c, fun v ↦ ?_⟩
    let η : ℂ := (R : ℂ) * (v 0 / z_star 0)
    have hv_eq : (η / (R : ℂ)) • z_star = v := by
      ext i; fin_cases i
      have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      simp [η, hRc, hz_star_ne]
    rw [← hv_eq]
    exact hc η
  have hconv : TendstoLocallyUniformlyOn
      (fun j η ↦ F (ψ' j) (Complex.exp ((ρ' j : ℂ) * η) • z_seq j)) h atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨M₀, hM₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    let M' : ℝ := max M₀ 1
    have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right M₀ 1)
    obtain ⟨_, hunif⟩ :=
      exp_ray_comp_tendstoUniformlyOn hR hM' hρ'_pos hρ'_lim hz_lim hH_diff.continuous hconvH'
    have hKsub : K ⊆ Metric.closedBall (0 : ℂ) M' :=
      hM₀.trans (closedBall_subset_closedBall (le_max_left M₀ 1))
    exact (hunif.mono hKsub).congr (Filter.Eventually.of_forall fun j η _ ↦ by
      dsimp only [g]; rw [hexp_eq j η])
  exact totalDiffMonomial_exp_ray_contradiction isOpen_ball hk m hd S hcard C hF hbound
    hρ'_pos hρ'_lim hh_diff hh_nc hmaps hconv hcase

/-- In dimension `n = 1`, a family of non-vanishing holomorphic functions on any open preconnected
domain `U ⊆ ℂ¹` whose total differential monomial `totalDiffMonomial m` of degree `d ≥ 1` is
uniformly bounded on the preimages of `d + 2` distinct complex values is normal on `U`. -/
theorem totalDiffMonomial_normal_of_zeroFree_dimOne {k : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin 1))} (hU : IsOpen U) (hconn : IsPreconnected U) (hk : 1 ≤ k)
    (m : Fin k → ℕ) (hd : 1 ≤ totalDiffMonomialDeg m) (S : Finset ℂ)
    (hcard : S.card = totalDiffMonomialDeg m + 2) (C : ℝ)
    {F : ℕ → EuclideanSpace ℂ (Fin 1) → ℂ} (hF : ∀ t, DifferentiableOn ℂ (F t) U)
    (hnz : ∀ t, ∀ z ∈ U, F t z ≠ 0)
    (hbound : ∀ t, ∀ z ∈ U, F t z ∈ S → ‖totalDiffMonomial m (F t) z‖ ≤ C) :
    Complex.IsNormalFamilyOn F U := by
  rw [Complex.isNormalFamilyOn_iff_forall_isNormalFamilyAt hU hconn hF]
  intro z₀ hz₀
  obtain ⟨R₀, hR₀, hball₀⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  by_cases hz : z₀ = 0
  · subst hz
    exact ⟨R₀, hR₀, hball₀, totalDiffMonomial_normal_of_zeroFree_ball hR₀ hk m hd S hcard C
      (fun t ↦ (hF t).mono hball₀) (fun t z hz ↦ hnz t z (hball₀ hz))
      (fun t z hz ↦ hbound t z (hball₀ hz))⟩
  · let R : ℝ := min R₀ (‖z₀‖ / 4)
    have hR : 0 < R := lt_min hR₀ (div_pos (norm_pos_iff.mpr hz) (by norm_num))
    have hR_lt : R < ‖z₀‖ / 2 :=
      (min_le_right R₀ (‖z₀‖ / 4)).trans_lt (by linarith [norm_pos_iff.mpr hz])
    have hball : Metric.ball z₀ R ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hball₀
    exact ⟨R, hR, hball, totalDiffMonomial_normal_ball_away_zero_dimOne hR hR_lt hk m hd S hcard C
      (fun t ↦ (hF t).mono hball) (Or.inl fun t z hz ↦ hnz t z (hball hz))
      (fun t z hz ↦ hbound t z (hball hz))⟩

/-- In dimension `n = 1`, a holomorphic family on any open preconnected domain `U ⊆ ℂ¹` containing
`Metric.ball 0 δ` (`δ > 0`) that is non-vanishing on `Metric.ball 0 δ` and satisfies a uniform
bound on `(D_* f)^{m 0}` (`m 0 ≥ 1`) over `m 0 + 2` distinct complex values is normal on `U`. -/
theorem totalDiffMonomial_normal_order_one_dimOne {U : Set (EuclideanSpace ℂ (Fin 1))}
    (hU : IsOpen U) (hconn : IsPreconnected U) {δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) δ ⊆ U) (m : Fin 1 → ℕ) (hd : 1 ≤ m 0)
    (S : Finset ℂ) (hcard : S.card = m 0 + 2) (C : ℝ)
    {F : ℕ → EuclideanSpace ℂ (Fin 1) → ℂ} (hF : ∀ t, DifferentiableOn ℂ (F t) U)
    (hnz : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) δ, F t z ≠ 0)
    (hbound : ∀ t, ∀ z ∈ U, F t z ∈ S → ‖totalDiffMonomial m (F t) z‖ ≤ C) :
    Complex.IsNormalFamilyOn F U := by
  have hdeg : totalDiffMonomialDeg m = m 0 := by rw [totalDiffMonomialDeg_eq, Fin.sum_univ_one]
  rw [Complex.isNormalFamilyOn_iff_forall_isNormalFamilyAt hU hconn hF]
  intro z₀ hz₀
  by_cases hz : z₀ = 0
  · subst hz
    exact ⟨δ, hδ, hball, totalDiffMonomial_normal_of_zeroFree_ball hδ le_rfl m
      (hdeg.symm ▸ hd) S (hdeg.symm ▸ hcard) C (fun t ↦ (hF t).mono hball) hnz
      (fun t z hz ↦ hbound t z (hball hz))⟩
  · obtain ⟨R₀, hR₀, hball₀⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
    let R : ℝ := min R₀ (‖z₀‖ / 4)
    have hR : 0 < R := lt_min hR₀ (div_pos (norm_pos_iff.mpr hz) (by norm_num))
    have hR_lt : R < ‖z₀‖ / 2 :=
      (min_le_right R₀ (‖z₀‖ / 4)).trans_lt (by linarith [norm_pos_iff.mpr hz])
    have hballR : Metric.ball z₀ R ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hball₀
    exact ⟨R, hR, hballR, totalDiffMonomial_normal_ball_away_zero_dimOne hR hR_lt le_rfl m
      (hdeg.symm ▸ hd) S (hdeg.symm ▸ hcard) C (fun t ↦ (hF t).mono hballR) (Or.inr rfl)
      (fun t z hz ↦ hbound t z (hballR hz))⟩

/-- In dimension `n = 1`, a family of non-vanishing holomorphic functions on any open preconnected
domain `U ⊆ ℂ¹` whose `k`-th iterated total derivative (`k ≥ 1`) is uniformly bounded on the
preimages of three distinct complex values is normal on `U`. -/
theorem iterTotalDeriv_normal_of_zeroFree_dimOne {k : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin 1))} (hU : IsOpen U) (hconn : IsPreconnected U) (hk : 1 ≤ k)
    {c₁ c₂ c₃ : ℂ} (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) (C : ℝ)
    {F : ℕ → EuclideanSpace ℂ (Fin 1) → ℂ} (hF : ∀ t, DifferentiableOn ℂ (F t) U)
    (hnz : ∀ t, ∀ z ∈ U, F t z ≠ 0)
    (hbound : ∀ t, ∀ z ∈ U,
      (F t z = c₁ ∨ F t z = c₂ ∨ F t z = c₃) → ‖iterTotalDeriv k (F t) z‖ ≤ C) :
    Complex.IsNormalFamilyOn F U := by
  classical
  let idx : Fin k := ⟨k - 1, by omega⟩
  have hdeg : totalDiffMonomialDeg (Pi.single idx 1) = 1 := totalDiffMonomialDeg_single idx
  refine totalDiffMonomial_normal_of_zeroFree_dimOne hU hconn hk (Pi.single idx 1) (by omega)
    {c₁, c₂, c₃} (by rw [card_triple_finset h12 h13 h23, hdeg]) C hF hnz fun t z hz hmem ↦ ?_
  rw [totalDiffMonomial_single idx, show idx.1 + 1 = k from Nat.sub_add_cancel hk]
  exact hbound t z hz (by simpa using hmem)

/-- In dimension `n = 1`, a holomorphic family on any open preconnected domain `U ⊆ ℂ¹` containing
`Metric.ball 0 δ` (`δ > 0`) that is non-vanishing on `Metric.ball 0 δ` and has total derivative
`D_* f` uniformly bounded on the preimages of three distinct complex values is normal on `U`. -/
theorem totalDeriv_normal_dimOne {U : Set (EuclideanSpace ℂ (Fin 1))} (hU : IsOpen U)
    (hconn : IsPreconnected U) {δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) δ ⊆ U) {c₁ c₂ c₃ : ℂ} (h12 : c₁ ≠ c₂)
    (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) (C : ℝ) {F : ℕ → EuclideanSpace ℂ (Fin 1) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) U)
    (hnz : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) δ, F t z ≠ 0)
    (hbound : ∀ t, ∀ z ∈ U,
      (F t z = c₁ ∨ F t z = c₂ ∨ F t z = c₃) → ‖totalDeriv (F t) z‖ ≤ C) :
    Complex.IsNormalFamilyOn F U := by
  classical
  refine totalDiffMonomial_normal_order_one_dimOne hU hconn hδ hball (fun _ : Fin 1 ↦ 1) le_rfl
    {c₁, c₂, c₃} (card_triple_finset h12 h13 h23) C hF hnz fun t z hz hmem ↦ ?_
  rw [show totalDiffMonomial (fun _ : Fin 1 ↦ 1) (F t) z = totalDeriv (F t) z by
    rw [totalDiffMonomial_def]; simp]
  exact hbound t z hz (by simpa using hmem)

end DimOneCriteria

/-! ### 5. Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuity

/-- Intended-domain joint non-vacuity witness for `totalDiffMonomial_normal_of_zeroFree_ball` on
`Metric.ball 0 1 ⊆ ℂ²`: with `k = 2`, `m = ![1, 1]` (degree `2`), `S = {1, 2, 3, 4}`, and the
non-constant zero-free family `F t z = exp (z 0 + z 1)`, all hypotheses hold with `C = 80` and
`Complex.IsNormalFamilyOn F (Metric.ball 0 1)`. -/
theorem exists_intended_domain_totalDiffMonomial_normal :
    let m : Fin 2 → ℕ := ![1, 1]
    let S : Finset ℂ := {1, 2, 3, 4}
    let F : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ := fun _ z ↦ Complex.exp (z 0 + z 1)
    totalDiffMonomialDeg m = 2 ∧ S.card = totalDiffMonomialDeg m + 2 ∧
      (∀ t, ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1, F t z = c) ∧
      (∀ t, DifferentiableOn ℂ (F t) (Metric.ball 0 1)) ∧
      (∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1, F t z ≠ 0) ∧
      (∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1,
        F t z ∈ S → ‖totalDiffMonomial m (F t) z‖ ≤ 80) ∧
      Complex.IsNormalFamilyOn F (Metric.ball 0 1) := by
  classical
  intro m S F
  have hdeg : totalDiffMonomialDeg m = 2 := by
    rw [totalDiffMonomialDeg_eq, Fin.sum_univ_two]; norm_num [m]
  have hcard : S.card = totalDiffMonomialDeg m + 2 := by
    rw [hdeg, show S = {1, 2, 3, 4} from rfl, Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_singleton]
  let s : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj 0 + EuclideanSpace.proj 1
  have hs_apply : ∀ z : EuclideanSpace ℂ (Fin 2), s z = z 0 + z 1 := fun _ ↦ rfl
  have hF_diff : ∀ t, Differentiable ℂ (F t) := fun _ ↦
    Complex.differentiable_exp.comp s.differentiable
  have hD1 : ∀ t z, totalDeriv (F t) z = s z * F t z := fun t z ↦ by
    have hhas := (Complex.hasDerivAt_exp (s z)).comp_hasFDerivAt z s.hasFDerivAt
    rw [totalDeriv_def]; dsimp only; rw [show F t = Complex.exp ∘ s from rfl, hhas.fderiv]
    simp [hs_apply, mul_comm]
  have hD2 : ∀ t z, iterTotalDeriv 2 (F t) z = (s z + s z ^ 2) * F t z := fun t z ↦ by
    rw [iterTotalDeriv_succ, iterTotalDeriv_succ, iterTotalDeriv_zero,
      show totalDeriv (F t) = fun w ↦ s w * F t w from funext (hD1 t)]
    have hhas_F : HasFDerivAt (F t) (Complex.exp (s z) • s) z :=
      (Complex.hasDerivAt_exp (s z)).comp_hasFDerivAt z s.hasFDerivAt
    rw [totalDeriv_def]; dsimp only; rw [(s.hasFDerivAt.fun_mul hhas_F).fderiv]
    simp [F, hs_apply]; ring
  have hnc : ∀ t, ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1, F t z = c := by
    rintro t ⟨c, hc⟩
    let z₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℂ)
    have hz₁ : z₁ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
      rw [mem_ball_zero_iff]; simp [z₁]; norm_num
    have hre := congrArg Complex.re (show Complex.exp (1 / 2 : ℂ) = 1 by
      simpa [F, z₁] using (hc z₁ hz₁).trans (hc 0 (mem_ball_self one_pos)).symm)
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp,
      Complex.ofReal_re, Complex.one_re] at hre
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have hbound : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1,
      F t z ∈ S → ‖totalDiffMonomial m (F t) z‖ ≤ 80 := by
    intro t z hz hmem
    have hmon : totalDiffMonomial m (F t) z = s z * (s z + s z ^ 2) * F t z ^ 2 := by
      rw [totalDiffMonomial_def]; dsimp only; rw [Fin.prod_univ_two]
      simp only [m, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, pow_one, Nat.zero_add, Nat.reduceAdd]
      rw [show iterTotalDeriv 1 (F t) z = totalDeriv (F t) z from rfl, hD1 t z, hD2 t z]; ring
    have hnorm_sq : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 < 1 := by
      have hsq : ‖z‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by
        simpa [Fin.sum_univ_two] using EuclideanSpace.norm_sq_eq z
      nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    have hs_sq : ‖s z‖ ^ 2 < 2 := by
      have htri : ‖s z‖ ≤ ‖z 0‖ + ‖z 1‖ := norm_add_le (z 0) (z 1)
      nlinarith [sq_nonneg (‖z 0‖ - ‖z 1‖), norm_nonneg (s z)]
    have hs_lt : ‖s z‖ < 3 / 2 := by nlinarith [norm_nonneg (s z)]
    have hs_cub : ‖s z‖ * ‖s z + s z ^ 2‖ ≤ 5 := by
      have h1 : ‖s z + s z ^ 2‖ ≤ ‖s z‖ + ‖s z‖ ^ 2 :=
        (norm_add_le (s z) (s z ^ 2)).trans_eq (by rw [norm_pow])
      nlinarith [norm_nonneg (s z)]
    have hFz_le : ‖F t z‖ ≤ 4 := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h <;> rw [h] <;> norm_num
    rw [hmon, norm_mul, norm_mul, norm_pow]
    nlinarith [norm_nonneg (s z), norm_nonneg (s z + s z ^ 2), norm_nonneg (F t z)]
  exact ⟨hdeg, hcard, hnc, fun t ↦ (hF_diff t).differentiableOn,
    fun _ z _ ↦ Complex.exp_ne_zero _, hbound,
    totalDiffMonomial_normal_of_zeroFree_ball one_pos (by norm_num) m (by omega) S hcard 80
      (fun t ↦ (hF_diff t).differentiableOn) (fun _ z _ ↦ Complex.exp_ne_zero _) hbound⟩

end NonVacuity

end Papers.arxiv_2606_24209
