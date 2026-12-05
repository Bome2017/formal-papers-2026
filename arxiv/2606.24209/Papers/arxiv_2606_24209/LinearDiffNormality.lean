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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.SeveralComplexVariables.Zalcman
public import Papers.arxiv_2606_24209.PartialAndTotalDeriv

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2606_24209.LiuCaoZalcman
import Papers.arxiv_2606_24209.RescalingLemmas
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Linear Differential Normality Criteria in One and Several Complex Variables

Formalization of the Manket--Nevo one-variable normality criterion, the multivariate total linear
differential polynomial normality criterion (on balls via the Cao--Liu exponential rescaling lemma
and on arbitrary open preconnected domains in $\mathbb{C}^n$), the sharpness example showing that
the zero-free hypothesis is essential, and a joint intended-domain non-vacuity witness, under
standard Lean axioms.

## Source correspondence

In `Pratiksha_paper_1.tex` (`arXiv:2606.24209v1`):
* Theorem 1.11: `manket_nevo_normal`.
* Theorem 1.13: `totalLinearDiffPoly_normal_ball`, `totalLinearDiffPoly_normal`.
* Example 1.13 (lines 344--346): `example_totalLinearDiffPoly_zeroFree_essential`.

## Formalization notes

* Minor prose typo in `Pratiksha_paper_1.tex:345`
  (`arXiv:2606.24209v1`): Example 1.13 refers to `{f_t(z) = t(z - 1)^2}` as a family of
  "non-vanishing" holomorphic functions on `U = {z ∈ ℂ : 7/10 < ‖z‖ < 3/2}`, whereas the point of
  the example is that `f_t(1) = 0` at `1 ∈ U` (showing that the non-vanishing hypothesis in
  Theorem 1.13 cannot be omitted), as formalized in
  `example_totalLinearDiffPoly_zeroFree_essential`. See `Papers/arxiv_2606_24209/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2606_24209

open Filter Metric Set
open scoped Topology

/-! ### 1. Shared Analytic and Rescaling Helpers -/

section Helpers

private lemma norm_ofReal_pos {x : ℝ} (hx : 0 < x) : ‖(x : ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]

private lemma differentiableOn_iteratedDeriv {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) : ∀ k, DifferentiableOn ℂ (iteratedDeriv k f) U
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | k + 1 => by rw [iteratedDeriv_succ]; exact (differentiableOn_iteratedDeriv hU hf k).deriv hU

private lemma tendstoLocallyUniformlyOn_iteratedDeriv {U : Set ℂ} (hU : IsOpen U)
    {h : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hh : ∀ᶠ j in atTop, DifferentiableOn ℂ (h j) U)
    (hconv : TendstoLocallyUniformlyOn h g atTop U) :
    ∀ k, TendstoLocallyUniformlyOn (fun j ↦ iteratedDeriv k (h j)) (iteratedDeriv k g) atTop U
  | 0 => by simpa [iteratedDeriv_zero] using hconv
  | k + 1 => by
    simpa [Function.comp_def, iteratedDeriv_succ] using
      (tendstoLocallyUniformlyOn_iteratedDeriv hU hh hconv k).deriv
        (hh.mono fun _ hj ↦ differentiableOn_iteratedDeriv hU hj k) hU

private lemma tendstoLocallyUniformlyOn_subseq {α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {F : ℕ → α → β} {g : α → β} {U : Set α}
    (hconv : TendstoLocallyUniformlyOn F g atTop U) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    TendstoLocallyUniformlyOn (fun j ↦ F (σ j)) g atTop U := fun u hu x hx ↦
  let ⟨t, ht, hev⟩ := hconv u hu x hx; ⟨t, ht, hσ.tendsto_atTop.eventually hev⟩

private lemma tendstoLocallyUniformlyOn_pow {E : Type*} [NormedAddCommGroup E]
    [LocallyCompactSpace E] {U : Set E} (hU : IsOpen U) {G : ℕ → E → ℂ} {u : E → ℂ}
    (hu : ContinuousOn u U) (hconv : TendstoLocallyUniformlyOn G u atTop U) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun j z ↦ G j z ^ m) (fun z ↦ u z ^ m) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hconv ⊢
  exact fun K hKU hK ↦ (hK.image_of_continuousOn (hu.mono hKU)).comp_tendstoUniformlyOn
    (fun _ _ ↦ (continuous_pow m).continuousAt) (hconv K hKU hK)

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

private lemma affineBall_transfer {n : ℕ} {U : Set (EuclideanSpace ℂ (Fin n))}
    {z₀ : EuclideanSpace ℂ (Fin n)} {R : ℝ} (hR : 0 < R) (hball : Metric.ball z₀ R ⊆ U)
    {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} (hF : ∀ t, DifferentiableOn ℂ (F t) U)
    (hnz : ∀ t, ∀ z ∈ U, F t z ≠ 0) (hnot : ¬ Complex.IsNormalFamilyOn F (Metric.ball z₀ R)) :
    (∀ t, DifferentiableOn ℂ (fun w ↦ F t (affineBallEquiv z₀ hR w)) (Metric.ball 0 1)) ∧
      (∀ t, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        F t (affineBallEquiv z₀ hR w) ≠ 0) ∧
      ¬ Complex.IsNormalFamilyOn (fun t w ↦ F t (affineBallEquiv z₀ hR w)) (Metric.ball 0 1) :=
  ⟨fun t ↦ (hF t).comp
      ((differentiable_const z₀).add (differentiable_id.const_smul (R : ℂ))).differentiableOn
      fun w hw ↦ hball ((affineBallEquiv_mem_ball z₀ hR w).mpr hw),
    fun t w hw ↦ hnz t _ (hball ((affineBallEquiv_mem_ball z₀ hR w).mpr hw)), fun hgnorm ↦
      hnot (isNormalFamilyOn_of_comp_equiv (affineBallEquiv z₀ hR)
        ((differentiable_id.sub (differentiable_const z₀)).const_smul (R : ℂ)⁻¹)
        (fun z hz ↦ (affineBallEquiv_mem_ball z₀ hR _).mp
          (by rwa [(affineBallEquiv z₀ hR).apply_symm_apply])) hgnorm)⟩

private lemma exists_rescaling_pow_ball {n l : ℕ} (hl : 1 ≤ l)
    {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) (Metric.ball 0 1))
    (hnz : ∀ t, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, F t w ≠ 0)
    (hnot : ¬ Complex.IsNormalFamilyOn F (Metric.ball 0 1)) :
    ∃ (r : ℝ) (ψ : ℕ → ℕ) (w : ℕ → EuclideanSpace ℂ (Fin n))
        (w_star : EuclideanSpace ℂ (Fin n)) (ρ : ℕ → ℝ) (H : EuclideanSpace ℂ (Fin n) → ℂ),
      (0 < r ∧ r < 1) ∧ StrictMono ψ ∧ (∀ j, ‖w j‖ < r) ∧ ‖w_star‖ ≤ r ∧
        Tendsto w atTop (𝓝 w_star) ∧ (∀ j, 0 < ρ j) ∧ Tendsto ρ atTop (𝓝 0) ∧
        Differentiable ℂ H ∧ TendstoLocallyUniformlyOn
          (fun j v ↦ F (ψ j) (w j + (ρ j : ℂ) • v) / ((ρ j : ℂ) ^ (l + 1)))
          H atTop Set.univ := by
  let m : ℕ := 2 * l + 1; have hm_ne : m ≠ 0 := Nat.succ_ne_zero _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos (2 * l)
  let p : ℝ := ((l + 1 : ℕ) : ℝ) / (m : ℝ)
  choose u hu hu_pow using fun t ↦ exists_differentiableOn_pow_eq_of_isSimplyConnected
    ((convex_ball 0 1).isSimplyConnected ⟨0, mem_ball_self zero_lt_one⟩)
    isOpen_ball (hF t) (hnz t) hm_ne
  have hu_not : ¬ Complex.IsNormalFamilyOn u (Metric.ball 0 1) := fun hunorm ↦ by
    apply hnot; rw [Complex.isNormalFamilyOn_iff] at hunorm ⊢
    intro ψ hψ; obtain ⟨φ, hφ, ⟨v, hv, hconv⟩ | hdiv⟩ := hunorm ψ hψ
    · exact ⟨φ, hφ, Or.inl ⟨fun w ↦ v w ^ m, hv.pow m,
        (tendstoLocallyUniformlyOn_pow isOpen_ball hv.continuousOn hconv m).congr
          fun j w hw ↦ hu_pow (ψ (φ j)) w hw⟩⟩
    · refine ⟨φ, hφ, Or.inr fun M K hKU hK ↦ ?_⟩
      filter_upwards [hdiv (max M 1) K hKU hK] with j hj w hw
      calc M ≤ ‖u (ψ (φ j)) w‖ := (le_max_left M 1).trans (hj w hw)
        _ ≤ ‖u (ψ (φ j)) w‖ ^ m := le_self_pow₀ ((le_max_right M 1).trans (hj w hw)) hm_ne
        _ = ‖F (ψ (φ j)) w‖ := by rw [← norm_pow, hu_pow (ψ (φ j)) w (hKU hw)]
  obtain ⟨r, ψ, w, ρ, U, ⟨hr0, hr1⟩, hψ, hw, hρ, hρ_lim, hU_diff, _, hconvU⟩ :=
    zalcman_pang_ball (p := p)
      (lt_trans (by norm_num) (div_pos (Nat.cast_pos.mpr (Nat.succ_pos l)) hm_pos))
      ((div_lt_one hm_pos).mpr (by exact_mod_cast (show l + 1 < 2 * l + 1 by omega))) hu hu_not
  obtain ⟨w_star, hw_star, σ, hσ, hw_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) r).tendsto_subseq
      fun j ↦ mem_closedBall_zero_iff.mpr (hw j).2.le
  refine ⟨r, ψ ∘ σ, w ∘ σ, w_star, ρ ∘ σ, fun v ↦ U v ^ m, ⟨hr0, hr1⟩, hψ.comp hσ,
    fun j ↦ (hw (σ j)).2, mem_closedBall_zero_iff.mp hw_star, hw_lim, fun j ↦ hρ (σ j),
    hρ_lim.comp hσ.tendsto_atTop, hU_diff.pow m, ?_⟩
  have hpow := tendstoLocallyUniformlyOn_pow isOpen_univ hU_diff.continuous.continuousOn
    (tendstoLocallyUniformlyOn_subseq hconvU hσ) m
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ] at hpow ⊢
  intro K _ hK; refine (hpow K (subset_univ _) hK).congr ?_
  obtain ⟨M_K, hMK⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℂ (Fin n))
  have hlim : Tendsto (fun j ↦ r + ρ (σ j) * max M_K 0) atTop (𝓝 r) := by
    simpa using tendsto_const_nhds.add ((hρ_lim.comp hσ.tendsto_atTop).mul_const (max M_K 0))
  filter_upwards [hlim.eventually (gt_mem_nhds hr1)] with j hj v hv
  have hmem : w (σ j) + (ρ (σ j) : ℂ) • v ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    rw [mem_ball_zero_iff]
    have hv_le : ‖v‖ ≤ max M_K 0 := (mem_closedBall_zero_iff.mp (hMK hv)).trans (le_max_left M_K 0)
    calc ‖w (σ j) + (ρ (σ j) : ℂ) • v‖ ≤ ‖w (σ j)‖ + ρ (σ j) * ‖v‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_ofReal_pos (hρ (σ j))])
      _ < r + ρ (σ j) * max M_K 0 :=
          add_lt_add_of_lt_of_le (hw (σ j)).2 (mul_le_mul_of_nonneg_left hv_le (hρ (σ j)).le)
      _ < 1 := hj
  dsimp only [Function.comp_def]
  rw [div_pow, hu_pow (ψ (σ j)) _ hmem, ← Complex.ofReal_cpow (hρ (σ j)).le,
    ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (hρ (σ j)).le]
  dsimp [p]
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm_ne), Real.rpow_natCast, Complex.ofReal_pow]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) : Tendsto (fun j ↦ ∑ i ∈ s, f i j) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma linear_diff_contradiction {l q : ℕ} (hq : 1 ≤ q) {ρ : ℕ → ℝ}
    (hρ_pos : ∀ j, 0 < ρ j) (hρ_lim : Tendsto ρ atTop (𝓝 0)) {h : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hderiv : ∀ k ≤ l, Tendsto (fun j ↦ iteratedDeriv k (h j) 0) atTop (𝓝 (iteratedDeriv k g 0)))
    {coeff : Fin l → ℕ → ℂ} {coeff₀ : Fin l → ℂ}
    (hcoeff : ∀ i, Tendsto (coeff i) atTop (𝓝 (coeff₀ i))) {s M : ℝ} (hM : 0 < M)
    (hineq : ∀ᶠ j in atTop, M / ρ j ^ q < ‖iteratedDeriv l (h j) 0 +
      ∑ i : Fin l, ((s * ρ j : ℝ) : ℂ) ^ (l - i.1) * coeff i j * iteratedDeriv i.1 (h j) 0‖) :
    False := by
  have hsum : Tendsto (fun j ↦ ∑ i : Fin l, ((s * ρ j : ℝ) : ℂ) ^ (l - i.1) * coeff i j *
      iteratedDeriv i.1 (h j) 0) atTop (𝓝 0) :=
    tendsto_finset_sum_zero Finset.univ fun i _ ↦ by
      have hsr : Tendsto (fun j ↦ ((s * ρ j : ℝ) : ℂ)) atTop (𝓝 0) := by
        simpa [Complex.ofReal_mul] using
          ((Complex.continuous_ofReal.tendsto 0).comp hρ_lim).const_mul (s : ℂ)
      simpa [zero_pow (Nat.sub_ne_zero_of_lt i.2)] using
        ((hsr.pow (l - i.1)).mul (hcoeff i)).mul (hderiv i.1 i.2.le)
  have hlhs := ((hderiv l le_rfl).add hsum).norm; simp only [add_zero] at hlhs
  have hrhs : Tendsto (fun j ↦ M / ρ j ^ q) atTop atTop := by
    simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [zero_pow (by omega : q ≠ 0)] using hρ_lim.pow q)
        (Filter.Eventually.of_forall fun j ↦ pow_pos (hρ_pos j) q))).const_mul_atTop hM
  obtain ⟨j, _, _, _⟩ := (hineq.and ((hlhs.eventually
    (gt_mem_nhds (lt_add_one ‖iteratedDeriv l g 0‖))).and
    (hrhs.eventually (eventually_ge_atTop (‖iteratedDeriv l g 0‖ + 1))))).exists
  linarith

private lemma totalLinearDiffPoly_exp_contradiction {n l q : ℕ} (hq : 1 ≤ q)
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {α : Fin l → EuclideanSpace ℂ (Fin n) → ℂ} (hα : ∀ i, DifferentiableOn ℂ (α i) U)
    {C : ℝ} (hC : 0 < C) {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) U)
    (hineq : ∀ t, ∀ z ∈ U, C < ‖totalLinearDiffPoly α (F t) z‖)
    {ψ : ℕ → ℕ} {z_seq : ℕ → EuclideanSpace ℂ (Fin n)} {z_star : EuclideanSpace ℂ (Fin n)}
    (hz_mem : ∀ j, z_seq j ∈ U) (hz_star : z_star ∈ U) (hz_lim : Tendsto z_seq atTop (𝓝 z_star))
    {ρ : ℕ → ℝ} (hρ_pos : ∀ j, 0 < ρ j) (hρ_lim : Tendsto ρ atTop (𝓝 0)) {h_lim : ℂ → ℂ}
    (hh_diff : ∀ᶠ j in atTop, DifferentiableOn ℂ
      (fun ζ : ℂ ↦ F (ψ j) (Complex.exp ((ρ j : ℂ) * ζ) • z_seq j) / ((ρ j : ℂ) ^ (l + q)))
      (Metric.ball 0 1))
    (hh_conv : TendstoLocallyUniformlyOn
      (fun j (ζ : ℂ) ↦ F (ψ j) (Complex.exp ((ρ j : ℂ) * ζ) • z_seq j) / ((ρ j : ℂ) ^ (l + q)))
      h_lim atTop (Metric.ball 0 1)) : False := by
  let h_seq : ℕ → ℂ → ℂ :=
    fun j ζ ↦ F (ψ j) (Complex.exp ((ρ j : ℂ) * ζ) • z_seq j) / ((ρ j : ℂ) ^ (l + q))
  refine linear_diff_contradiction (h := h_seq) (coeff := fun i j ↦ α i (z_seq j)) hq hρ_pos
    hρ_lim (fun k _ ↦ (tendstoLocallyUniformlyOn_iteratedDeriv isOpen_ball hh_diff
      hh_conv k).tendsto_at (mem_ball_self one_pos))
    (fun i ↦ ((hα i).continuousOn.continuousAt (hU.mem_nhds hz_star)).tendsto.comp hz_lim)
    (s := 1) (M := C) hC (Filter.Eventually.of_forall fun j ↦ ?_)
  have hray := totalLinearDiffPoly_exp_ray α hU (hF (ψ j)) (z := z_seq j) (ρ := (ρ j : ℂ))
    (η := 0) (by simpa using hz_mem j)
  simp only [mul_zero, Complex.exp_zero, one_smul] at hray
  have hiter : ∀ k, iteratedDeriv k (h_seq j) 0 = ((ρ j : ℂ) ^ (l + q))⁻¹ *
      iteratedDeriv k (fun ζ : ℂ ↦ F (ψ j) (Complex.exp ((ρ j : ℂ) * ζ) • z_seq j)) 0 := fun k ↦ by
    rw [show h_seq j = fun ζ ↦ ((ρ j : ℂ) ^ (l + q))⁻¹ *
      F (ψ j) (Complex.exp ((ρ j : ℂ) * ζ) • z_seq j) from funext fun _ ↦ div_eq_inv_mul _ _,
      iteratedDeriv_const_mul_field]
  have hid : iteratedDeriv l (h_seq j) 0 + ∑ i : Fin l, ((1 * ρ j : ℝ) : ℂ) ^ (l - i.1) *
      α i (z_seq j) * iteratedDeriv i.1 (h_seq j) 0 =
      ((ρ j : ℂ) ^ q)⁻¹ * totalLinearDiffPoly α (F (ψ j)) (z_seq j) := by
    simp only [one_mul]; rw [hiter l, show ∑ i : Fin l, (ρ j : ℂ) ^ (l - i.1) * α i (z_seq j) *
        iteratedDeriv i.1 (h_seq j) 0 = ((ρ j : ℂ) ^ (l + q))⁻¹ * ∑ i : Fin l,
        (ρ j : ℂ) ^ (l - i.1) * α i (z_seq j) *
        iteratedDeriv i.1 (fun ζ : ℂ ↦ F (ψ j) (Complex.exp ((ρ j : ℂ) * ζ) • z_seq j)) 0 by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hiter i.1]; ring,
      ← mul_add, ← hray, pow_add, mul_inv, mul_comm ((ρ j : ℂ) ^ l)⁻¹, mul_assoc,
      inv_mul_cancel_left₀ (pow_ne_zero l (Complex.ofReal_ne_zero.mpr (hρ_pos j).ne'))]
  rw [hid, norm_mul, norm_inv, norm_pow, norm_ofReal_pos (hρ_pos j), inv_mul_eq_div]
  exact div_lt_div_of_pos_right (hineq (ψ j) (z_seq j) (hz_mem j)) (pow_pos (hρ_pos j) q)

private lemma iteratedDeriv_comp_affine_on {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) (a c : ℂ) : ∀ k (η : ℂ), a + c * η ∈ Ω →
      iteratedDeriv k (fun t : ℂ ↦ f (a + c * t)) η = c ^ k * iteratedDeriv k f (a + c * η)
  | 0, _, _ => by simp [iteratedDeriv_zero]
  | k + 1, η, hη => by
    have hev : iteratedDeriv k (fun t : ℂ ↦ f (a + c * t)) =ᶠ[𝓝 η]
        fun t : ℂ ↦ c ^ k * iteratedDeriv k f (a + c * t) :=
      eventually_of_mem ((hΩ.preimage (continuous_const.add
        (continuous_const.mul continuous_id))).mem_nhds hη)
        (iteratedDeriv_comp_affine_on hΩ hf a c k)
    have haff : HasDerivAt (fun t : ℂ ↦ a + c * t) c η := by
      simpa using ((hasDerivAt_id η).const_mul c).const_add a
    have hcomp := ((differentiableOn_iteratedDeriv hΩ hf k _ hη).differentiableAt
      (hΩ.mem_nhds hη)).hasDerivAt.comp η haff
    rw [iteratedDeriv_succ, hev.deriv_eq, deriv_const_mul_field]
    change c ^ k * deriv (iteratedDeriv k f ∘ fun t ↦ a + c * t) η = _
    rw [hcomp.deriv, iteratedDeriv_succ]; ring

private lemma continuous_single_finOne :
    Continuous (fun c : ℂ ↦ EuclideanSpace.single (0 : Fin 1) c) := by
  rw [show (fun c : ℂ ↦ EuclideanSpace.single (0 : Fin 1) c) =
      fun c : ℂ ↦ c • EuclideanSpace.single (0 : Fin 1) (1 : ℂ) by ext c i; fin_cases i; simp]
  exact continuous_id.smul continuous_const

private lemma norm_finOne_eq (w : EuclideanSpace ℂ (Fin 1)) : ‖w‖ = ‖w 0‖ := by
  have hw : w = EuclideanSpace.single (0 : Fin 1) (w 0) := by ext i; fin_cases i; simp
  conv_lhs => rw [hw]; simp

private lemma exp_ray_comp_tendstoUniformlyOn {n : ℕ} {R : ℝ} (hR : 0 < R)
    {z_star : EuclideanSpace ℂ (Fin n)} {z_seq : ℕ → EuclideanSpace ℂ (Fin n)}
    {ρ : ℕ → ℝ} (hρ_pos : ∀ j, 0 < ρ j) (hρ_lim : Tendsto ρ atTop (𝓝 0))
    (hz_lim : Tendsto z_seq atTop (𝓝 z_star))
    {H_seq : ℕ → EuclideanSpace ℂ (Fin n) → ℂ} {H : EuclideanSpace ℂ (Fin n) → ℂ}
    (hH : Continuous H) (hH_conv : TendstoLocallyUniformlyOn H_seq H atTop Set.univ) :
    let v_seq : ℕ → ℂ → EuclideanSpace ℂ (Fin n) :=
      fun j ζ ↦ ((Complex.exp ((ρ j : ℂ) * ζ) - 1) / ((R * ρ j : ℝ) : ℂ)) • z_seq j
    (∀ᶠ j in atTop, ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1,
        v_seq j ζ ∈ Metric.closedBall 0 ((1 / R) * ‖z_star‖ + 1)) ∧
      TendstoUniformlyOn (fun j ζ ↦ H_seq j (v_seq j ζ))
        (fun ζ ↦ H ((ζ / (R : ℂ)) • z_star)) atTop (Metric.closedBall (0 : ℂ) 1) := by
  intro v_seq
  let c : ℕ → ℂ → ℂ := fun j ζ ↦ (Complex.exp ((ρ j : ℂ) * ζ) - 1) / ((R * ρ j : ℝ) : ℂ)
  let v_lim : ℂ → EuclideanSpace ℂ (Fin n) := fun ζ ↦ (ζ / (R : ℂ)) • z_star
  have hv_unif : TendstoUniformlyOn v_seq v_lim atTop (Metric.closedBall (0 : ℂ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hbd : Tendsto (fun j ↦ (ρ j / R) * (‖z_star‖ + 1) + (1 / R) * ‖z_seq j - z_star‖) atTop
        (𝓝 0) := by
      simpa using ((hρ_lim.div_const R).mul_const (‖z_star‖ + 1)).add
        ((tendsto_iff_norm_sub_tendsto_zero.mp hz_lim).const_mul (1 / R))
    filter_upwards [hρ_lim.eventually (gt_mem_nhds one_pos),
      hz_lim.norm.eventually (gt_mem_nhds (lt_add_one ‖z_star‖)),
      hbd.eventually (gt_mem_nhds hε)] with j hj1 hjz hjε ζ hζ
    have hζ1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
    have hρζ : ‖(ρ j : ℂ) * ζ‖ ≤ ρ j := by
      rw [norm_mul, norm_ofReal_pos (hρ_pos j)]; nlinarith [hρ_pos j]
    have hnc : ‖c j ζ - ζ / (R : ℂ)‖ ≤ ρ j / R := by
      rw [show c j ζ - ζ / (R : ℂ) =
          (Complex.exp ((ρ j : ℂ) * ζ) - 1 - (ρ j : ℂ) * ζ) / ((R * ρ j : ℝ) : ℂ) by
        dsimp [c]; push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hR.ne', Complex.ofReal_ne_zero.mpr (hρ_pos j).ne'],
        norm_div, norm_ofReal_pos (mul_pos hR (hρ_pos j))]
      calc _ ≤ ρ j ^ 2 / (R * ρ j) := div_le_div_of_nonneg_right
            ((Complex.norm_exp_sub_one_sub_id_le (hρζ.trans hj1.le)).trans
              (pow_le_pow_left₀ (norm_nonneg _) hρζ 2)) (mul_pos hR (hρ_pos j)).le
        _ = ρ j / R := by field_simp [hR.ne', (hρ_pos j).ne']
    rw [dist_eq_norm, norm_sub_rev, show v_seq j ζ - v_lim ζ =
        (c j ζ - ζ / (R : ℂ)) • z_seq j + (ζ / (R : ℂ)) • (z_seq j - z_star) by
      dsimp [v_seq, v_lim, c]; rw [sub_smul, smul_sub]; abel]
    calc ‖_ + _‖ ≤ ‖c j ζ - ζ / (R : ℂ)‖ * ‖z_seq j‖ + ‖ζ / (R : ℂ)‖ * ‖z_seq j - z_star‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])
      _ ≤ (ρ j / R) * (‖z_star‖ + 1) + (1 / R) * ‖z_seq j - z_star‖ :=
          add_le_add (mul_le_mul hnc hjz.le (norm_nonneg _) (div_nonneg (hρ_pos j).le hR.le))
            (mul_le_mul_of_nonneg_right (by rw [norm_div, norm_ofReal_pos hR]; gcongr)
              (norm_nonneg _))
      _ < ε := hjε
  let K' : Set (EuclideanSpace ℂ (Fin n)) := Metric.closedBall 0 ((1 / R) * ‖z_star‖ + 1)
  have hv_mem : ∀ᶠ j in atTop, ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, v_seq j ζ ∈ K' := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv_unif 1 one_pos] with j hj ζ hζ
    rw [mem_closedBall_zero_iff]
    have hvb : ‖v_lim ζ‖ ≤ (1 / R) * ‖z_star‖ := by
      dsimp [v_lim]; rw [norm_smul, norm_div, norm_ofReal_pos hR]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mem_closedBall_zero_iff.mp hζ) hR.le) (norm_nonneg _)
    have htri := dist_triangle (v_seq j ζ) (v_lim ζ) 0
    rw [dist_zero_right, dist_zero_right, dist_comm] at htri; linarith [hj ζ hζ]
  have hHv : TendstoUniformlyOn (fun j ζ ↦ H (v_seq j ζ)) (fun ζ ↦ H (v_lim ζ)) atTop
      (Metric.closedBall (0 : ℂ) 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image
      ((continuous_id.div_const (R : ℂ)).smul continuous_const)).comp_tendstoUniformlyOn
      (fun _ _ ↦ hH.continuousAt) hv_unif
  have hHK' := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hH_conv K'
    (subset_univ _) (isCompact_closedBall 0 _)
  refine ⟨hv_mem, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  filter_upwards [hv_mem, Metric.tendstoUniformlyOn_iff.mp hHv (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp hHK' (ε / 2) (half_pos hε)] with j hjK hjv hjH ζ hζ
  exact (dist_triangle (H (v_lim ζ)) (H (v_seq j ζ)) (H_seq j (v_seq j ζ))).trans_lt
    (by linarith [hjv ζ hζ, hjH (v_seq j ζ) (hjK ζ hζ)])

end Helpers

/-! ### 2. Manket--Nevo Normality Criterion in One Complex Variable -/

section ManketNevo

/-- One-dimensional Manket--Nevo normality criterion: if a family `F` of zero-free holomorphic
functions on an open preconnected set `Ω ⊆ ℂ` satisfies a uniform positive lower bound on
`‖f^{(l)} + ∑_{i < l} α_i f^{(i)}‖` (`l ≥ 1`) with holomorphic coefficients `α_i` on `Ω`, then
`F` is a normal family on `Ω`. -/
theorem manket_nevo_normal {Ω : Set ℂ} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {l : ℕ} (hl : 1 ≤ l) {α : Fin l → ℂ → ℂ} (hα : ∀ i, DifferentiableOn ℂ (α i) Ω)
    {M : ℝ} (hM : 0 < M) {F : ℕ → ℂ → ℂ} (hF : ∀ t, DifferentiableOn ℂ (F t) Ω)
    (hnz : ∀ t, ∀ ζ ∈ Ω, F t ζ ≠ 0)
    (hineq : ∀ t, ∀ ζ ∈ Ω,
      M < ‖iteratedDeriv l (F t) ζ + ∑ i : Fin l, α i ζ * iteratedDeriv i.1 (F t) ζ‖) :
    Complex.IsNormalFamilyOn F Ω := by
  rw [Complex.isNormalFamilyOn_iff_forall_isNormalFamilyAt hΩ hconn hF]; intro ζ₀ hζ₀
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hΩ ζ₀ hζ₀
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  refine ⟨R, hR, hball, ?_⟩; by_contra hnot
  let p₀ : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ := EuclideanSpace.proj 0
  let e : EuclideanSpace ℂ (Fin 1) ≃ₜ ℂ :=
    { toFun := fun w ↦ ζ₀ + (R : ℂ) * w 0
      invFun := fun ζ ↦ EuclideanSpace.single (0 : Fin 1) ((R : ℂ)⁻¹ * (ζ - ζ₀))
      left_inv := fun w ↦ by ext i; fin_cases i; simp [hRc]
      right_inv := fun ζ ↦ by simp [hRc]
      continuous_toFun := continuous_const.add (continuous_const.mul p₀.continuous)
      continuous_invFun := continuous_single_finOne.comp
        (continuous_const.mul (continuous_id.sub continuous_const)) }
  have he_mem : ∀ w, e w ∈ Metric.ball ζ₀ R ↔ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1 :=
    fun w ↦ by
      change ζ₀ + (R : ℂ) * w 0 ∈ Metric.ball ζ₀ R ↔ _
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_ofReal_pos hR,
        mem_ball_zero_iff, norm_finOne_eq]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have he_symm_diff : Differentiable ℂ e.symm := by
    rw [show (e.symm : ℂ → EuclideanSpace ℂ (Fin 1)) =
        fun ζ ↦ ((R : ℂ)⁻¹ * (ζ - ζ₀)) • EuclideanSpace.single (0 : Fin 1) (1 : ℂ) by
      ext ζ i; fin_cases i; simp [e]]
    exact ((differentiable_id.sub (differentiable_const ζ₀)).const_mul (R : ℂ)⁻¹).smul_const _
  let g : ℕ → EuclideanSpace ℂ (Fin 1) → ℂ := fun t w ↦ F t (e w)
  obtain ⟨r, ψ, w, w_star, ρ, H, ⟨_, hr1⟩, _, hw, hw_star, hw_lim, hρ, hρ_lim, _, hconvH⟩ :=
    exists_rescaling_pow_ball (F := g) hl
      (fun t ↦ (hF t).comp ((differentiable_const ζ₀).add
        (p₀.differentiable.const_mul (R : ℂ))).differentiableOn
        fun w hw ↦ hball ((he_mem w).mpr hw))
      (fun t w hw ↦ hnz t (e w) (hball ((he_mem w).mpr hw)))
      (fun hgnorm ↦ hnot (isNormalFamilyOn_of_comp_equiv e he_symm_diff
        (fun ζ hζ ↦ (he_mem (e.symm ζ)).mp (by rwa [e.apply_symm_apply])) hgnorm))
  let ζ_seq : ℕ → ℂ := fun j ↦ e (w j)
  have hζ_mem : ∀ j, ζ_seq j ∈ Ω := fun j ↦
    hball ((he_mem _).mpr (mem_ball_zero_iff.mpr ((hw j).trans hr1)))
  let h_seq : ℕ → ℂ → ℂ := fun j η ↦
    F (ψ j) (ζ_seq j + ((R * ρ j : ℝ) : ℂ) * η) / ((ρ j : ℂ) ^ (l + 1))
  have he_shift : ∀ j η, ζ_seq j + ((R * ρ j : ℝ) : ℂ) * η =
      e (w j + (ρ j : ℂ) • EuclideanSpace.single (0 : Fin 1) η) := fun j η ↦ by
    change (ζ₀ + (R : ℂ) * w j 0) + ((R * ρ j : ℝ) : ℂ) * η = _; simp [e]; ring
  have hh_conv : TendstoLocallyUniformlyOn h_seq (fun η ↦ H (EuclideanSpace.single 0 η)) atTop
      (Metric.ball (0 : ℂ) 1) :=
    ((hconvH.comp (EuclideanSpace.single 0) (mapsTo_univ _ _)
      continuous_single_finOne.continuousOn).congr fun j η _ ↦ by
        dsimp only [Function.comp_def, h_seq, g]; rw [he_shift j η]).mono (subset_univ _)
  have hh_diff : ∀ᶠ j in atTop, DifferentiableOn ℂ (h_seq j) (Metric.ball (0 : ℂ) 1) := by
    filter_upwards [hρ_lim.eventually (gt_mem_nhds (sub_pos.mpr hr1))] with j hj η hη
    have hmem : ζ_seq j + ((R * ρ j : ℝ) : ℂ) * η ∈ Ω := by
      rw [he_shift j η]; refine hball ((he_mem _).mpr (mem_ball_zero_iff.mpr ?_))
      calc ‖w j + (ρ j : ℂ) • EuclideanSpace.single (0 : Fin 1) η‖ ≤ ‖w j‖ + ρ j * ‖η‖ :=
            (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_ofReal_pos (hρ j)]; simp)
        _ < r + ρ j * 1 := add_lt_add (hw j)
            (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hη) (hρ j))
        _ < 1 := by linarith
    exact (((hF (ψ j) _ hmem).differentiableAt (hΩ.mem_nhds hmem)).comp η
      ((differentiableAt_const _).add (differentiableAt_id.const_mul _))).div_const
      _ |>.differentiableWithinAt
  have hζ_star : e w_star ∈ Ω :=
    hball ((he_mem _).mpr (mem_ball_zero_iff.mpr (hw_star.trans_lt hr1)))
  refine linear_diff_contradiction (h := h_seq) (coeff := fun i j ↦ α i (ζ_seq j)) (q := 1) le_rfl
    hρ hρ_lim (fun k _ ↦ (tendstoLocallyUniformlyOn_iteratedDeriv isOpen_ball hh_diff
      hh_conv k).tendsto_at (mem_ball_self one_pos))
    (fun i ↦ ((hα i).continuousOn.continuousAt (hΩ.mem_nhds hζ_star)).tendsto.comp
      ((e.continuous.tendsto w_star).comp hw_lim))
    (s := R) (M := R ^ l * M) (mul_pos (pow_pos hR l) hM) (Filter.Eventually.of_forall fun j ↦ ?_)
  have hρc : (ρ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hρ j).ne'
  have hiter : ∀ k, iteratedDeriv k (h_seq j) 0 = ((ρ j : ℂ) ^ (l + 1))⁻¹ *
      ((R * ρ j : ℝ) : ℂ) ^ k * iteratedDeriv k (F (ψ j)) (ζ_seq j) := fun k ↦ by
    rw [show h_seq j = fun η ↦ ((ρ j : ℂ) ^ (l + 1))⁻¹ *
        F (ψ j) (ζ_seq j + ((R * ρ j : ℝ) : ℂ) * η) from funext fun _ ↦ div_eq_inv_mul _ _,
      iteratedDeriv_const_mul_field, iteratedDeriv_comp_affine_on hΩ (hF (ψ j)) (ζ_seq j)
        ((R * ρ j : ℝ) : ℂ) k 0 (by simpa using hζ_mem j)]
    simp [mul_assoc]
  have hfac : ∀ k ≤ l, ((R * ρ j : ℝ) : ℂ) ^ (l - k) *
      (((ρ j : ℂ) ^ (l + 1))⁻¹ * ((R * ρ j : ℝ) : ℂ) ^ k) = (R : ℂ) ^ l / (ρ j : ℂ) := fun k hk ↦ by
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hk]; push_cast
    rw [mul_pow, pow_succ]; field_simp [hρc]
  have hcomb : iteratedDeriv l (h_seq j) 0 + ∑ i : Fin l, ((R * ρ j : ℝ) : ℂ) ^ (l - i.1) *
      α i (ζ_seq j) * iteratedDeriv i.1 (h_seq j) 0 = ((R : ℂ) ^ l / (ρ j : ℂ)) *
      (iteratedDeriv l (F (ψ j)) (ζ_seq j) +
        ∑ i : Fin l, α i (ζ_seq j) * iteratedDeriv i.1 (F (ψ j)) (ζ_seq j)) := by
    rw [hiter l, mul_add, Finset.mul_sum]; congr 1
    · simpa using congrArg (· * iteratedDeriv l (F (ψ j)) (ζ_seq j)) (hfac l le_rfl)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hiter i.1, ← hfac i.1 i.2.le]; ring
  rw [pow_one, hcomb, norm_mul, norm_div, norm_pow, norm_ofReal_pos hR, norm_ofReal_pos (hρ j),
    mul_div_right_comm]
  exact mul_lt_mul_of_pos_left (hineq (ψ j) (ζ_seq j) (hζ_mem j)) (div_pos (pow_pos hR l) (hρ j))

end ManketNevo

/-! ### 3. Multivariate Total Linear Differential Polynomial Normality Criteria -/

section TotalLinearDiffNormality

private lemma differentiableOn_exp_ray_div {n m : ℕ} {U : Set (EuclideanSpace ℂ (Fin n))}
    (hU : IsOpen U) {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f U)
    {z : EuclideanSpace ℂ (Fin n)} {ρ : ℂ}
    (hmem : ∀ η ∈ Metric.ball (0 : ℂ) 1, Complex.exp (ρ * η) • z ∈ U) :
    DifferentiableOn ℂ (fun η : ℂ ↦ f (Complex.exp (ρ * η) • z) / ρ ^ m) (Metric.ball 0 1) :=
  fun η hη ↦ (((hf _ (hmem η hη)).differentiableAt (hU.mem_nhds (hmem η hη))).comp η
    ((Complex.differentiableAt_exp.comp η
      (differentiableAt_id.const_mul _)).smul_const _)).div_const _ |>.differentiableWithinAt

/-- Ball-domain multivariate normality criterion via the Cao--Liu exponential rescaling lemma:
if a family `F` of zero-free holomorphic functions on `Metric.ball 0 R ⊆ ℂⁿ` satisfies
`C < ‖totalLinearDiffPoly α (F t) z‖` (`l ≥ 1`, `C > 0`), then `F` is normal on
`Metric.ball 0 R`. -/
theorem totalLinearDiffPoly_normal_ball {n l : ℕ} (hl : 1 ≤ l) {R : ℝ} (hR : 0 < R)
    {α : Fin l → EuclideanSpace ℂ (Fin n) → ℂ}
    (hα : ∀ i, DifferentiableOn ℂ (α i) (Metric.ball 0 R))
    {C : ℝ} (hC : 0 < C) {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) (Metric.ball 0 R))
    (hnz : ∀ t, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R, F t z ≠ 0)
    (hineq : ∀ t, ∀ z ∈ Metric.ball 0 R, C < ‖totalLinearDiffPoly α (F t) z‖) :
    Complex.IsNormalFamilyOn F (Metric.ball 0 R) := by
  by_contra hnot
  obtain ⟨hg, hgnz, hg_not⟩ := affineBall_transfer hR Subset.rfl hF hnz hnot
  obtain ⟨r, ψ, w, ρ, h_lim, ⟨_, hr1⟩, _, hw, hρ, hρ_lim, _, _, hconv⟩ :=
    liu_cao_zalcman_ball_zeroFree (k := ((l + l : ℕ) : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) (l + l)]) hg hgnz hg_not
  obtain ⟨w_star, hw_star_cb, σ, hσ, hw_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) r).tendsto_subseq
      fun j ↦ mem_closedBall_zero_iff.mpr (hw j).2.le
  let e := affineBallEquiv (0 : EuclideanSpace ℂ (Fin n)) hR
  let z_seq : ℕ → EuclideanSpace ℂ (Fin n) := fun j ↦ e (w (σ j))
  let ρ' : ℕ → ℝ := fun j ↦ ρ (σ j)
  have hρ'_lim : Tendsto ρ' atTop (𝓝 0) := hρ_lim.comp hσ.tendsto_atTop
  have hh_conv : TendstoLocallyUniformlyOn
      (fun j (η : ℂ) ↦
        F (ψ (σ j)) (Complex.exp ((ρ' j : ℂ) * η) • z_seq j) / ((ρ' j : ℂ) ^ (l + l)))
      h_lim atTop (Metric.ball 0 1) :=
    ((tendstoLocallyUniformlyOn_subseq hconv hσ).mono (subset_univ _)).congr fun j η _ ↦ by
      change F (ψ (σ j)) (0 + (R : ℂ) • (Complex.exp ((ρ' j : ℂ) * η) • w (σ j))) /
          ((ρ' j : ℂ) ^ ((((l + l : ℕ) : ℝ) : ℂ))) =
        F (ψ (σ j)) (Complex.exp ((ρ' j : ℂ) * η) • (0 + (R : ℂ) • w (σ j))) /
          ((ρ' j : ℂ) ^ (l + l))
      rw [zero_add, zero_add, smul_comm, Complex.ofReal_natCast, Complex.cpow_natCast]
  have hh_diff : ∀ᶠ j in atTop, DifferentiableOn ℂ
      (fun η : ℂ ↦ F (ψ (σ j)) (Complex.exp ((ρ' j : ℂ) * η) • z_seq j) / ((ρ' j : ℂ) ^ (l + l)))
      (Metric.ball 0 1) := by
    have hexp_lim : Tendsto (fun j ↦ Real.exp (ρ' j) * r) atTop (𝓝 r) := by
      simpa using ((Real.continuous_exp.tendsto 0).comp hρ'_lim).mul_const r
    filter_upwards [hexp_lim.eventually (gt_mem_nhds hr1)] with j hj
    refine differentiableOn_exp_ray_div isOpen_ball (hF (ψ (σ j))) fun η hη ↦ ?_
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hre : ρ' j * η.re ≤ ρ' j := by
      nlinarith [(Complex.re_le_norm η).trans (mem_ball_zero_iff.mp hη).le, hρ (σ j)]
    have hnz_w : ‖z_seq j‖ < R * r := by
      change ‖(0 : EuclideanSpace ℂ (Fin n)) + (R : ℂ) • w (σ j)‖ < R * r
      rw [zero_add, norm_smul, norm_ofReal_pos hR]; exact mul_lt_mul_of_pos_left (hw (σ j)).2 hR
    calc Real.exp (ρ' j * η.re) * ‖z_seq j‖ ≤ Real.exp (ρ' j) * (R * r) :=
          mul_le_mul (Real.exp_le_exp.mpr hre) hnz_w.le (norm_nonneg _) (Real.exp_pos _).le
      _ < R := by nlinarith
  exact totalLinearDiffPoly_exp_contradiction hl isOpen_ball hα hC hF hineq
    (fun j ↦ (affineBallEquiv_mem_ball 0 hR _).mpr (mem_ball_zero_iff.mpr ((hw (σ j)).2.trans hr1)))
    ((affineBallEquiv_mem_ball 0 hR _).mpr
      (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw_star_cb).trans_lt hr1)))
    ((e.continuous.tendsto w_star).comp hw_lim) (fun j ↦ hρ (σ j)) hρ'_lim hh_diff hh_conv

/-- Unrestricted multivariate normality criterion: if a family `F` of zero-free holomorphic
functions on an arbitrary open preconnected domain `U ⊆ ℂⁿ` satisfies
`C < ‖totalLinearDiffPoly α (F t) z‖` (`l ≥ 1`, `C > 0`) with holomorphic coefficients `α_i` on
`U`, then `F` is a normal family on `U`. -/
theorem totalLinearDiffPoly_normal {n l : ℕ} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) (hconn : IsPreconnected U)
    {α : Fin l → EuclideanSpace ℂ (Fin n) → ℂ} (hα : ∀ i, DifferentiableOn ℂ (α i) U)
    {C : ℝ} (hC : 0 < C) {F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : ∀ t, DifferentiableOn ℂ (F t) U) (hnz : ∀ t, ∀ z ∈ U, F t z ≠ 0)
    (hineq : ∀ t, ∀ z ∈ U, C < ‖totalLinearDiffPoly α (F t) z‖) :
    Complex.IsNormalFamilyOn F U := by
  rw [Complex.isNormalFamilyOn_iff_forall_isNormalFamilyAt hU hconn hF]; intro z₀ hz₀
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  refine ⟨R, hR, hball, ?_⟩; by_contra hnot
  obtain ⟨hg, hgnz, hg_not⟩ := affineBall_transfer hR hball hF hnz hnot
  obtain ⟨r, ψ, w, w_star, ρ, H, ⟨_, hr1⟩, _, hw, hw_star, hw_lim, hρ, hρ_lim, hH_diff, hconvH⟩ :=
    exists_rescaling_pow_ball hl hg hgnz hg_not
  let e := affineBallEquiv z₀ hR
  let z_seq : ℕ → EuclideanSpace ℂ (Fin n) := fun j ↦ e (w j)
  let z_star : EuclideanSpace ℂ (Fin n) := e w_star
  have hz_lim : Tendsto z_seq atTop (𝓝 z_star) := (e.continuous.tendsto w_star).comp hw_lim
  let v_seq : ℕ → ℂ → EuclideanSpace ℂ (Fin n) := fun j ζ ↦
    ((Complex.exp ((ρ j : ℂ) * ζ) - 1) / ((R * ρ j : ℝ) : ℂ)) • z_seq j
  have hexp_eq : ∀ j ζ,
      Complex.exp ((ρ j : ℂ) * ζ) • z_seq j = e (w j + (ρ j : ℂ) • v_seq j ζ) := fun j ζ ↦ by
    have hRρ : ((R * ρ j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hR (hρ j)).ne'
    change _ = z₀ + (R : ℂ) • (w j + (ρ j : ℂ) • v_seq j ζ)
    rw [smul_add, ← add_assoc, smul_smul]; dsimp only [v_seq]
    rw [smul_smul, ← Complex.ofReal_mul, mul_div_cancel₀ _ hRρ, sub_smul, one_smul]
    change _ = z_seq j + (Complex.exp ((ρ j : ℂ) * ζ) • z_seq j - z_seq j); abel
  obtain ⟨hv_mem, hh_unif_raw⟩ :=
    exp_ray_comp_tendstoUniformlyOn hR hρ hρ_lim hz_lim hH_diff.continuous hconvH
  have hh_conv : TendstoLocallyUniformlyOn
      (fun j (ζ : ℂ) ↦ F (ψ j) (Complex.exp ((ρ j : ℂ) * ζ) • z_seq j) / ((ρ j : ℂ) ^ (l + 1)))
      (fun ζ ↦ H ((ζ / (R : ℂ)) • z_star)) atTop (Metric.ball 0 1) :=
    (hh_unif_raw.congr (Filter.Eventually.of_forall fun j ζ _ ↦ by
      dsimp only; rw [hexp_eq j ζ])).tendstoLocallyUniformlyOn.mono ball_subset_closedBall
  have hh_diff : ∀ᶠ j in atTop, DifferentiableOn ℂ
      (fun ζ : ℂ ↦ F (ψ j) (Complex.exp ((ρ j : ℂ) * ζ) • z_seq j) / ((ρ j : ℂ) ^ (l + 1)))
      (Metric.ball 0 1) := by
    let M_v : ℝ := (1 / R) * ‖z_star‖ + 1
    have hlim_M : Tendsto (fun j ↦ r + ρ j * M_v) atTop (𝓝 r) := by
      simpa using tendsto_const_nhds.add (hρ_lim.mul_const M_v)
    filter_upwards [hv_mem, hlim_M.eventually (gt_mem_nhds hr1)] with j hjK hjr
    refine differentiableOn_exp_ray_div hU (hF (ψ j)) fun ζ hζ ↦ ?_
    rw [hexp_eq j ζ]
    refine hball ((affineBallEquiv_mem_ball z₀ hR _).mpr (mem_ball_zero_iff.mpr ?_))
    calc ‖w j + (ρ j : ℂ) • v_seq j ζ‖ ≤ ‖w j‖ + ρ j * ‖v_seq j ζ‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_ofReal_pos (hρ j)])
      _ < r + ρ j * M_v := add_lt_add_of_lt_of_le (hw j) <| mul_le_mul_of_nonneg_left
          (mem_closedBall_zero_iff.mp (hjK ζ (ball_subset_closedBall hζ))) (hρ j).le
      _ < 1 := hjr
  have he_U : ∀ u : EuclideanSpace ℂ (Fin n), ‖u‖ < 1 → e u ∈ U := fun u hu ↦
    hball ((affineBallEquiv_mem_ball z₀ hR u).mpr (mem_ball_zero_iff.mpr hu))
  exact totalLinearDiffPoly_exp_contradiction (q := 1) le_rfl hU hα hC hF hineq
    (fun j ↦ he_U _ ((hw j).trans hr1)) (he_U _ (hw_star.trans_lt hr1))
    hz_lim hρ hρ_lim hh_diff hh_conv

end TotalLinearDiffNormality

/-! ### 4. Sharpness Example and Intended-Domain Non-Vacuity Witness -/

section ExamplesAndWitness

private lemma totalDeriv_comp_proj {n : ℕ} (j : Fin n) {g : ℂ → ℂ} {g' : ℂ}
    {z : EuclideanSpace ℂ (Fin n)} (hg : HasDerivAt g g' (z j)) :
    totalDeriv (fun w : EuclideanSpace ℂ (Fin n) ↦ g (w j)) z = z j * g' := by
  let pj : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := EuclideanSpace.proj j
  rw [totalDeriv_def]; change fderiv ℂ (g ∘ ⇑pj) z z = z j * g'
  rw [(hg.hasFDerivAt.comp z pj.hasFDerivAt).fderiv]; simp [pj, mul_comm]

private lemma norm_quad_gt_one_fifth {w : ℂ} (hw : (7 : ℝ) / 10 < ‖w‖) :
    (1 : ℝ) / 5 < ‖7 * w ^ 2 - 6 * w + 1‖ := by
  let s : ℝ := Real.sqrt 2
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg 2
  let r₁ : ℝ := (3 + s) / 7; let r₂ : ℝ := (3 - s) / 7
  have hfact : 7 * w ^ 2 - 6 * w + 1 = 7 * (w - (r₁ : ℂ)) * (w - (r₂ : ℂ)) := by
    have hprod : (r₁ : ℂ) * (r₂ : ℂ) = 1 / 7 := by
      rw [← Complex.ofReal_mul, show r₁ * r₂ = 1 / 7 by dsimp [r₁, r₂]; nlinarith]; push_cast; rfl
    have hsum : (r₁ : ℂ) + (r₂ : ℂ) = 6 / 7 := by dsimp [r₁, r₂]; push_cast; ring
    rw [show 7 * w ^ 2 - 6 * w + 1 =
      7 * (w ^ 2 - ((r₁ : ℂ) + r₂) * w + (r₁ : ℂ) * r₂) by rw [hsum, hprod]; ring]; ring
  have h1 := norm_sub_norm_le w (r₁ : ℂ); rw [norm_ofReal_pos (by dsimp [r₁]; nlinarith)] at h1
  have h2 := norm_sub_norm_le w (r₂ : ℂ); rw [norm_ofReal_pos (by dsimp [r₂]; nlinarith)] at h2
  dsimp [r₁, r₂] at h1 h2
  have hmul := mul_lt_mul'' (by linarith : (19 - 10 * s) / 70 < ‖w - (r₁ : ℂ)‖)
    (by linarith : (19 + 10 * s) / 70 < ‖w - (r₂ : ℂ)‖) (by nlinarith) (by nlinarith)
  rw [hfact, norm_mul, norm_mul, show ‖(7 : ℂ)‖ = 7 by norm_num]; nlinarith

/-- Sharpness example on the annulus `U = {z ∈ ℂ¹ : 7/10 < ‖z‖ < 3/2}`: the family
`F t z = (t + 1) * (z 0 - 1)^2` vanishes at `z = (1) ∈ U`, satisfies
`1/5 < ‖D_*^2 (F t) + D_* (F t) + F t‖ → ∞` everywhere on `U`, yet fails to be normal on `U`. -/
theorem example_totalLinearDiffPoly_zeroFree_essential :
    let U : Set (EuclideanSpace ℂ (Fin 1)) := {z | (7 : ℝ) / 10 < ‖z‖ ∧ ‖z‖ < 3 / 2}
    let F : ℕ → EuclideanSpace ℂ (Fin 1) → ℂ := fun t z ↦ ((t : ℂ) + 1) * (z 0 - 1) ^ 2
    let α : Fin 2 → EuclideanSpace ℂ (Fin 1) → ℂ := fun _ _ ↦ 1
    IsOpen U ∧ IsPreconnected U ∧
      (∀ t, DifferentiableOn ℂ (F t) U) ∧
      (∀ t, F t (EuclideanSpace.single 0 1) = 0) ∧
      (EuclideanSpace.single (0 : Fin 1) (1 : ℂ) ∈ U) ∧
      (∀ t z, totalLinearDiffPoly α (F t) z =
        ((t : ℂ) + 1) * (7 * (z 0) ^ 2 - 6 * (z 0) + 1)) ∧
      (∀ t, ∀ z ∈ U, (1 : ℝ) / 5 < ‖totalLinearDiffPoly α (F t) z‖) ∧
      (∀ z ∈ U, Tendsto (fun t ↦ ‖totalLinearDiffPoly α (F t) z‖) atTop atTop) ∧
      ¬ Complex.IsNormalFamilyOn F U := by
  intro U F α
  have hU_conn : IsPreconnected U := by
    let f : ℝ × ℝ → EuclideanSpace ℂ (Fin 1) :=
      fun p ↦ EuclideanSpace.single 0 ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
    have himg : f '' (Set.Ioo ((7 : ℝ) / 10) (3 / 2) ×ˢ (Set.univ : Set ℝ)) = U := by
      ext z; refine ⟨?_, fun ⟨hz1, hz2⟩ ↦ ?_⟩
      · rintro ⟨⟨ρ, θ⟩, ⟨⟨hρ1, hρ2⟩, _⟩, rfl⟩
        have hn : ‖f (ρ, θ)‖ = ρ := by
          simp [f, Complex.norm_exp_ofReal_mul_I, abs_of_pos (by linarith : 0 < ρ)]
        exact ⟨hn.symm ▸ hρ1, hn.symm ▸ hρ2⟩
      · rw [norm_finOne_eq] at hz1 hz2
        refine ⟨(‖z 0‖, Complex.arg (z 0)), ⟨⟨hz1, hz2⟩, trivial⟩, ?_⟩
        ext i; fin_cases i; simp [f]
    rw [← himg]; exact (isPreconnected_Ioo.prod isPreconnected_univ).image f
      (continuous_single_finOne.comp <| (Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
          continuous_const))).continuousOn
  have h1_mem : EuclideanSpace.single (0 : Fin 1) (1 : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩ <;> simp <;> norm_num
  have hpoly : ∀ t z, totalLinearDiffPoly α (F t) z =
      ((t : ℂ) + 1) * (7 * (z 0) ^ 2 - 6 * (z 0) + 1) := fun t z ↦ by
    have hd1 : ∀ w : EuclideanSpace ℂ (Fin 1),
        iterTotalDeriv 1 (F t) w = ((t : ℂ) + 1) * (2 * (w 0) ^ 2 - 2 * w 0) := fun w ↦ by
      rw [iterTotalDeriv_succ, iterTotalDeriv_zero]
      exact (totalDeriv_comp_proj 0 ((((hasDerivAt_id (w 0)).sub_const 1).pow 2).const_mul
        ((t : ℂ) + 1))).trans (by simp only [id_eq]; ring)
    have hd2 : iterTotalDeriv 2 (F t) z = ((t : ℂ) + 1) * (4 * (z 0) ^ 2 - 2 * z 0) := by
      rw [iterTotalDeriv_succ, funext hd1]
      exact (totalDeriv_comp_proj 0 ((((hasDerivAt_pow 2 (z 0)).const_mul 2).sub
        ((hasDerivAt_id (z 0)).const_mul 2)).const_mul ((t : ℂ) + 1))).trans (by ring)
    change iterTotalDeriv 2 (F t) z + ∑ i : Fin 2, α i z * iterTotalDeriv i.1 (F t) z = _
    rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one]
    rw [hd2, hd1, iterTotalDeriv_zero]; dsimp only [α, F]; ring
  have hnorm_poly : ∀ t z, ‖totalLinearDiffPoly α (F t) z‖ =
      ((t : ℝ) + 1) * ‖7 * (z 0) ^ 2 - 6 * (z 0) + 1‖ := fun t z ↦ by
    rw [hpoly t z, norm_mul, show ((t : ℂ) + 1) = (((t : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      norm_ofReal_pos (by positivity)]
  refine ⟨(isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const), hU_conn, fun t ↦ by
        let p₀ : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ := EuclideanSpace.proj 0
        exact (((p₀.differentiable.sub (differentiable_const (1 : ℂ))).pow 2).const_mul
          ((t : ℂ) + 1)).differentiableOn,
      fun t ↦ by simp [F], h1_mem, hpoly, fun t z hz ↦ by
        rw [hnorm_poly t z]
        have := norm_quad_gt_one_fifth (by simpa [norm_finOne_eq] using hz.1)
        nlinarith [Nat.cast_nonneg (α := ℝ) t],
      fun z hz ↦ by
        simp_rw [hnorm_poly]
        exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
          (lt_trans (by norm_num) (norm_quad_gt_one_fifth (by simpa [norm_finOne_eq] using hz.1))),
      ?_⟩
  intro hnorm; obtain ⟨φ, hφ, ⟨g, _, hconv⟩ | hdiv⟩ := hnorm id strictMono_id
  · let z₁ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 (-1)
    have hz₁ : z₁ ∈ U := by refine ⟨?_, ?_⟩ <;> simp [z₁] <;> norm_num
    have hatTop : Tendsto (fun k ↦ ‖F (φ k) z₁‖) atTop atTop := by
      have hval : ∀ k, ‖F (φ k) z₁‖ = 4 * ((φ k : ℝ) + 1) := fun k ↦ by
        dsimp only [F]; rw [show z₁ 0 = -1 by simp [z₁], norm_mul,
          show ((φ k : ℂ) + 1) = (((φ k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          norm_ofReal_pos (by positivity), show ((-1 : ℂ) - 1) ^ 2 = (4 : ℂ) by ring,
          show ‖(4 : ℂ)‖ = 4 by norm_num, mul_comm]
      simpa only [hval, Function.comp_def] using
        ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add
          tendsto_const_nhds).const_mul_atTop (by norm_num)
    obtain ⟨k, hk1, hk2⟩ := (((hconv.tendsto_at hz₁).norm.eventually
      (gt_mem_nhds (lt_add_one ‖g z₁‖))).and
      (hatTop.eventually (eventually_ge_atTop (‖g z₁‖ + 1)))).exists
    dsimp only [id] at hk1; linarith
  · obtain ⟨k, hk⟩ := (hdiv 1 {EuclideanSpace.single (0 : Fin 1) (1 : ℂ)}
      (singleton_subset_iff.mpr h1_mem) isCompact_singleton).exists
    have h0 := hk (EuclideanSpace.single 0 1) (mem_singleton _); simp [F] at h0; linarith

/-- Intended-domain joint non-vacuity check for `totalLinearDiffPoly_normal` in dimension `n = 2`
and order `l = 2`: on `U = Metric.ball 0 1 ⊆ ℂ²`, `α = ![fun _ ↦ 10, fun _ ↦ 0]`, `C = 1`, and
`F t z = Complex.exp (z 0)` jointly satisfy every hypothesis and conclusion of
`totalLinearDiffPoly_normal`. -/
theorem exists_intended_domain_totalLinearDiffPoly_normal :
    ∃ (U : Set (EuclideanSpace ℂ (Fin 2)))
      (α : Fin 2 → EuclideanSpace ℂ (Fin 2) → ℂ) (C : ℝ)
      (F : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ),
      IsOpen U ∧ IsPreconnected U ∧ U.Nonempty ∧ (∀ i, DifferentiableOn ℂ (α i) U) ∧ 0 < C ∧
      (∀ t, DifferentiableOn ℂ (F t) U) ∧ (∀ t, ∀ z ∈ U, F t z ≠ 0) ∧
      (∀ t, ∀ z ∈ U, C < ‖totalLinearDiffPoly α (F t) z‖) ∧ Complex.IsNormalFamilyOn F U := by
  let U : Set (EuclideanSpace ℂ (Fin 2)) := Metric.ball 0 1
  let α : Fin 2 → EuclideanSpace ℂ (Fin 2) → ℂ := ![fun _ ↦ (10 : ℂ), fun _ ↦ 0]
  let F : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ := fun _ z ↦ Complex.exp (z 0)
  have hU_conn : IsPreconnected U := (convex_ball (0 : EuclideanSpace ℂ (Fin 2)) 1).isPreconnected
  have hα : ∀ i : Fin 2, DifferentiableOn ℂ (α i) U := fun i ↦ by
    fin_cases i <;> exact differentiableOn_const _
  have hF : ∀ t, DifferentiableOn ℂ (F t) U := fun _ ↦
    (Complex.differentiable_exp.comp
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable).differentiableOn
  have hnz : ∀ t, ∀ z ∈ U, F t z ≠ 0 := fun _ z _ ↦ Complex.exp_ne_zero (z 0)
  have hineq : ∀ t, ∀ z ∈ U, (1 : ℝ) < ‖totalLinearDiffPoly α (F t) z‖ := fun t z hz ↦ by
    have hd1 : ∀ w : EuclideanSpace ℂ (Fin 2),
        iterTotalDeriv 1 (F t) w = w 0 * Complex.exp (w 0) := fun w ↦ by
      rw [iterTotalDeriv_succ, iterTotalDeriv_zero]
      exact totalDeriv_comp_proj 0 (Complex.hasDerivAt_exp (w 0))
    have hd2 : iterTotalDeriv 2 (F t) z = ((z 0) ^ 2 + z 0) * Complex.exp (z 0) := by
      rw [iterTotalDeriv_succ, funext hd1]
      exact (totalDeriv_comp_proj 0
        ((hasDerivAt_id (z 0)).mul (Complex.hasDerivAt_exp (z 0)))).trans
          (by simp only [id_eq]; ring)
    have hpoly : totalLinearDiffPoly α (F t) z = ((z 0) ^ 2 + z 0 + 10) * Complex.exp (z 0) := by
      change iterTotalDeriv 2 (F t) z + ∑ i : Fin 2, α i z * iterTotalDeriv i.1 (F t) z = _
      rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hd2, hd1, iterTotalDeriv_zero]
      dsimp only [α, F]; simp; ring
    have hz0 : ‖z 0‖ < 1 := (PiLp.norm_apply_le z 0).trans_lt (mem_ball_zero_iff.mp hz)
    have hfac1 : (8 : ℝ) < ‖(z 0) ^ 2 + z 0 + 10‖ := by
      have hq : ‖(z 0) ^ 2 + z 0‖ < 2 := ((norm_add_le _ _).trans_eq (by rw [norm_pow])).trans_lt
        (by nlinarith [norm_nonneg (z 0)])
      have htri := norm_sub_norm_le (10 : ℂ) (-((z 0) ^ 2 + z 0))
      rw [sub_neg_eq_add, norm_neg, show ‖(10 : ℂ)‖ = 10 by norm_num,
        show (10 : ℂ) + ((z 0) ^ 2 + z 0) = (z 0) ^ 2 + z 0 + 10 by ring] at htri; linarith
    have hexp1 : Real.exp 1 ≤ 4 := by
      have := exp_le_one_add_two_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 / 2)]
    have hfac2 : (1 : ℝ) / 4 ≤ ‖Complex.exp (z 0)‖ := by
      rw [Complex.norm_exp, one_div]
      exact (inv_anti₀ (Real.exp_pos 1) hexp1).trans <| (Real.exp_neg 1).symm.trans_le <|
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp (Complex.abs_re_le_norm (z 0))).1])
    rw [hpoly, norm_mul]; nlinarith
  exact ⟨U, α, 1, F, isOpen_ball, hU_conn, ⟨0, mem_ball_self one_pos⟩, hα, one_pos, hF, hnz,
    hineq, totalLinearDiffPoly_normal (by norm_num : 1 ≤ 2) isOpen_ball hU_conn hα one_pos hF hnz
      hineq⟩

end ExamplesAndWitness

end Papers.arxiv_2606_24209
