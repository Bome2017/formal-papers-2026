module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicun Zhen, Shouxian Zhu, Shipeng Mao, "An
   efficient and rigorous criterion for the admissible time step of deforming grids in
   generalized Lagrangian and ALE methods", arXiv:2609.18308, https://arxiv.org/abs/2609.18308.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18308.Prokhorova
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Sard Skeleton Measure-Zero Lemma and Generic Single-Valuedness

This module formalizes Lemma 1 (`\label{thm: lemma1}`, lines 172–183 of `cas-sc-sample.tex`):
under the assumptions of Theorem 1 on a regular grid $K$ of $\Omega \subseteq \mathbb{R}^d$, the
image $\phi(s_0, K.\mathrm{skeleton})$ of the element boundaries has $d$-dimensional Lebesgue
measure zero, and consequently:

1. For every regular target point $y \in \Omega \setminus \phi(s_0, K.\mathrm{skeleton})$ (hence
   Lebesgue-almost every $y \in \Omega$), every preimage $x \in \Omega$ with $\phi(s_0, x) = y$
   lies in the interior $\mathrm{int}(K_i)$ of a grid element and is isolated in the fiber;
2. For every regular interior value
   $y \in \mathrm{int}(\Omega) \setminus \phi(s_0, K.\mathrm{skeleton})$ (hence for
   Lebesgue-almost every $y \in \Omega$), the fiber $\{x \in \Omega \mid \phi(s_0, x) = y\}$ has
   cardinality $1$;
3. For Lebesgue-almost every $x \in \Omega$,
   $|\{z \in \Omega \mid \phi(s_0, z) = \phi(s_0, x)\}| = 1$.

## Main declarations

- `Papers.arxiv_2609_18308.singularTargetSet`: the image $\phi(s_0, K.\mathrm{skeleton})$ of the
  grid skeleton.
- `Papers.arxiv_2609_18308.volume_skeleton_eq_zero`: the grid skeleton has Lebesgue measure zero.
- `Papers.arxiv_2609_18308.volume_singularTargetSet_eq_zero`: $\phi(s_0, K.\mathrm{skeleton})$ has
  Lebesgue measure zero.
- `Papers.arxiv_2609_18308.lemma1_isolated_interior`,
  `Papers.arxiv_2609_18308.lemma1_ae_isolated_interior`: Lemma 1(1) — for every
  $y \in \Omega \setminus \phi(s_0, K.\mathrm{skeleton})$ (and Lebesgue-a.e. $y \in \Omega$), all
  preimages lie in element interiors and are isolated.
- `Papers.arxiv_2609_18308.lemma1_card_preimage_eq_one`,
  `Papers.arxiv_2609_18308.lemma1_ae_card_preimage_eq_one`: Lemma 1(2) — for every
  $y \in \mathrm{int}(\Omega) \setminus \phi(s_0, K.\mathrm{skeleton})$ (and Lebesgue-a.e.
  $y \in \Omega$), `Nat.card {x ∈ Ω | ϕ s₀ x = y} = 1`.
- `Papers.arxiv_2609_18308.lemma1_ae_fiber_card_eq_one`: Lemma 1(3) — for almost every
  $x \in \Omega$, `Nat.card {z ∈ Ω | ϕ s₀ z = ϕ s₀ x} = 1`.

## Source correspondence

Corresponds to `cas-sc-sample.tex` (`arXiv:2609.18308`):

- Section 2, Lemma 1 (`\label{thm: lemma1}`, lines 172–183): `singularTargetSet`,
  `volume_skeleton_eq_zero`, `volume_singularTargetSet_eq_zero`, `lemma1_isolated_interior`,
  `lemma1_ae_isolated_interior`, `lemma1_card_preimage_eq_one`, `lemma1_ae_card_preimage_eq_one`,
  `lemma1_ae_fiber_card_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_18308

open Set Topology Metric Filter MeasureTheory

/-- The singular target set $\phi(s_0, K.\mathrm{skeleton}) \subseteq \Omega$ consisting of images
of element boundary points under $\phi(s_0, \cdot)$. -/
def singularTargetSet {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    (K : GridDecomposition d Ω ι) (s₀ : ℝ) (ϕ : ℝ → Euc d → Euc d) : Set (Euc d) :=
  ϕ s₀ '' K.skeleton

/-- Definitional unfolding of `singularTargetSet`. -/
theorem singularTargetSet_def {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    (K : GridDecomposition d Ω ι) (s₀ : ℝ) (ϕ : ℝ → Euc d → Euc d) :
    singularTargetSet K s₀ ϕ = ϕ s₀ '' K.skeleton :=
  rfl

/-- Orthogonal coordinate projection dropping the last coordinate in `Euc (m + 1)`. -/
private noncomputable def dropLastCoord (m : ℕ) : Euc (m + 1) →L[ℝ] Euc m :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 fun j : Fin m ↦ y j.castSucc
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun c x ↦ by ext j; simp }
    1
    (fun y ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      have hsq : ‖(WithLp.toLp 2 fun j : Fin m ↦ y j.castSucc : Euc m)‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
        simp only [Real.norm_eq_abs, sq_abs, le_add_iff_nonneg_right]
        exact sq_nonneg _
      nlinarith [norm_nonneg (WithLp.toLp 2 fun j : Fin m ↦ y j.castSucc : Euc m), norm_nonneg y])

/-- Under `HasNullSkeleton K`, the grid skeleton `K.skeleton` has $d$-dimensional Lebesgue
measure zero. -/
theorem volume_skeleton_eq_zero {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    {K : GridDecomposition d Ω ι} (hNull : HasNullSkeleton K) :
    volume K.skeleton = 0 := by
  cases d with
  | zero =>
    rw [hasNullSkeleton_def] at hNull
    rw [hNull, measure_empty]
  | succ m =>
    rw [hasNullSkeleton_def] at hNull
    obtain ⟨κ, hfin, S, g, C, hLip, hsub⟩ := hNull
    have : Finite κ := hfin
    refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
    let H : Submodule ℝ (Euc (m + 1)) :=
      { carrier := {y : Euc (m + 1) | y (Fin.last m) = 0}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          change (a + b).ofLp (Fin.last m) = 0
          simp only [WithLp.ofLp_add, Pi.add_apply]
          rw [(ha : a.ofLp (Fin.last m) = 0), (hb : b.ofLp (Fin.last m) = 0), add_zero]
        smul_mem' := fun c {a} ha ↦ by
          change (c • a).ofLp (Fin.last m) = 0
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          rw [(ha : a.ofLp (Fin.last m) = 0), mul_zero] }
    have hH_ne_top : H ≠ ⊤ := by
      intro htop
      have hmem : EuclideanSpace.single (Fin.last m) (1 : ℝ) ∈ H := by
        rw [htop]
        trivial
      change (EuclideanSpace.single (Fin.last m) (1 : ℝ)).ofLp (Fin.last m) = 0 at hmem
      simp [EuclideanSpace.single] at hmem
    have hH_null : volume (H : Set (Euc (m + 1))) = 0 :=
      Measure.addHaar_submodule volume H hH_ne_top
    let S' : Set (Euc (m + 1)) := {y : Euc (m + 1) | y (Fin.last m) = 0 ∧ dropLastCoord m y ∈ S k}
    have hS'_null : volume S' = 0 :=
      measure_mono_null (fun _ hy ↦ hy.1) hH_null
    have hproj_lip : LipschitzWith 1 (dropLastCoord m) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
        have hle := (dropLastCoord m).le_of_opNorm_le
          (LinearMap.mkContinuous_norm_le _ zero_le_one _) (a - b)
        linarith
    have hcomp_lip : LipschitzOnWith C (g k ∘ dropLastCoord m) S' := fun a ha b hb ↦ by
      have h1 := hLip k ha.2 hb.2
      have h2 := mul_le_mul_of_nonneg_left (hproj_lip a b) (bot_le : (0 : ENNReal) ≤ (C : ENNReal))
      simp only [ENNReal.coe_one, one_mul] at h2
      exact h1.trans h2
    have himg_sub : g k '' S k ⊆ (g k ∘ dropLastCoord m) '' S' := by
      rintro _ ⟨z, hz, rfl⟩
      let y : Euc (m + 1) := WithLp.toLp 2 (Fin.snoc z.ofLp 0)
      have hy_last : y (Fin.last m) = 0 := by simp [y]
      have hy_proj : dropLastCoord m y = z := by
        ext j
        simp [dropLastCoord, y]
      refine ⟨y, ⟨hy_last, hy_proj ▸ hz⟩, ?_⟩
      simp [hy_proj]
    exact measure_mono_null himg_sub
      (hcomp_lip.addHaar_image_eq_zero volume volume le_rfl hS'_null)

/-- A $C^1$ map on an open neighborhood `W` of a compact set `F` maps any Lebesgue-null subset
`A ⊆ F` to a Lebesgue-null set. -/
private lemma measure_image_eq_zero_of_contDiffOn_isCompact {d : ℕ} {F A W : Set (Euc d)}
    (hF : IsCompact F) (hAF : A ⊆ F) (hW : IsOpen W) (hFW : F ⊆ W)
    {f : Euc d → Euc d} (hf : ContDiffOn ℝ 1 f W) (hA_null : volume A = 0) :
    volume (f '' A) = 0 := by
  classical
  have hloc : ∀ x ∈ F, ∃ (C : NNReal) (U : Set (Euc d)),
      IsOpen U ∧ x ∈ U ∧ LipschitzOnWith C f U := by
    intro x hx
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hW x (hFW hx)
    have hll : LocallyLipschitzOn (Metric.ball x r) f :=
      (hf.mono hr_sub).locallyLipschitzOn (convex_ball x r)
    obtain ⟨C, s, hs_nhds, hLip_s⟩ := hll (Metric.mem_ball_self hr_pos)
    have hs_nhds' : s ∈ 𝓝 x := by
      rw [← nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))]
      exact hs_nhds
    obtain ⟨U, hUs, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hs_nhds'
    exact ⟨C, U, hU_open, hxU, hLip_s.mono hUs⟩
  choose C_of U_of hU_open hxU hLip_U using hloc
  let U_all : Euc d → Set (Euc d) := fun x ↦ if hx : x ∈ F then U_of x hx else univ
  have hU_all_open : ∀ x ∈ F, IsOpen (U_all x) := by
    intro x hx
    dsimp [U_all]
    rw [dite_eq_left hx]
    exact hU_open x hx
  have hxU_all : ∀ x ∈ F, x ∈ U_all x := by
    intro x hx
    dsimp [U_all]
    rw [dite_eq_left hx]
    exact hxU x hx
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hF.elim_finite_subcover_image hU_all_open
    (fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, hxU_all x hx⟩)
  have hA_cov : A ⊆ ⋃ x ∈ t, (A ∩ U_all x) := by
    intro z hz
    obtain ⟨x, hxt, hzU⟩ := mem_iUnion₂.mp (ht_cov (hAF hz))
    exact mem_iUnion₂.mpr ⟨x, hxt, hz, hzU⟩
  have himg_cov : f '' A ⊆ ⋃ x ∈ t, f '' (A ∩ U_all x) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hxt, hzAU⟩ := mem_iUnion₂.mp (hA_cov hz)
    exact mem_iUnion₂.mpr ⟨x, hxt, z, hzAU, rfl⟩
  have : Finite t := ht_fin.to_subtype
  refine measure_mono_null himg_cov ?_
  rw [Set.biUnion_eq_iUnion]
  refine measure_iUnion_null fun x : t ↦ ?_
  have hAU_null : volume (A ∩ U_all x.1) = 0 := measure_mono_null inter_subset_left hA_null
  have hLip_x : LipschitzOnWith (C_of x.1 (ht_sub x.2)) f (U_all x.1) := by
    dsimp [U_all]
    rw [dite_eq_left (ht_sub x.2)]
    exact hLip_U x.1 (ht_sub x.2)
  exact (hLip_x.mono inter_subset_right).addHaar_image_eq_zero volume volume le_rfl hAU_null

/-- Under `IsGridDeformation` and `HasNullSkeleton K`, the image `singularTargetSet K s₀ ϕ` of the
grid skeleton has $d$-dimensional Lebesgue measure zero. -/
theorem volume_singularTargetSet_eq_zero {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    {K : GridDecomposition d Ω ι} {s₀ : ℝ} {ϕ : ℝ → Euc d → Euc d}
    {ϕElem : ι → ℝ → Euc d → Euc d} (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    (hNull : HasNullSkeleton K) :
    volume (singularTargetSet K s₀ ϕ) = 0 := by
  rw [singularTargetSet_def, GridDecomposition.skeleton_def, image_iUnion]
  refine measure_iUnion_null fun i ↦ ?_
  have hs₀ : s₀ ∈ Set.Icc 0 s₀ := Set.right_mem_Icc.mpr hϕ.s₀_pos.le
  have hfr_sub : frontier (K.elem i) ⊆ K.elem i :=
    (K.isCompact_elem i).isClosed.frontier_subset
  have heq : ϕ s₀ '' frontier (K.elem i) = ϕElem i s₀ '' frontier (K.elem i) :=
    Set.EqOn.image_eq fun x hx ↦ hϕ.agrees_on_elem i s₀ hs₀ x (hfr_sub hx)
  rw [heq]
  obtain ⟨W, hW_open, hKiW, hCont⟩ := hϕ.elem_open_nbhd i
  have hfr_null : volume (frontier (K.elem i)) = 0 :=
    measure_mono_null ((subset_iUnion (fun j ↦ frontier (K.elem j)) i).trans
        K.skeleton_def.symm.subset)
      (volume_skeleton_eq_zero hNull)
  exact measure_image_eq_zero_of_contDiffOn_isCompact (K.isCompact_elem i) hfr_sub hW_open
    hKiW hCont hfr_null

/-- At any interior point `x ∈ interior (K.elem i)` of a grid element, `ϕ s₀` agrees on
`interior (K.elem i)` with `ϕElem i s₀` and has an invertible Fréchet derivative with positive
determinant. -/
theorem hasFDerivAt_of_mem_interior_elem {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    {K : GridDecomposition d Ω ι} {s₀ : ℝ} {ϕ : ℝ → Euc d → Euc d}
    {ϕElem : ι → ℝ → Euc d → Euc d} (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {i : ι} {x : Euc d} (hx : x ∈ interior (K.elem i)) :
    HasFDerivAt (ϕ s₀) (fderiv ℝ (ϕElem i s₀) x) x ∧
      0 < (fderiv ℝ (ϕElem i s₀) x).det := by
  have hs₀ : s₀ ∈ Set.Icc 0 s₀ := Set.right_mem_Icc.mpr hϕ.s₀_pos.le
  obtain ⟨W, hW_open, hKiW, hCont⟩ := hϕ.elem_open_nbhd i
  have hdiff : DifferentiableAt ℝ (ϕElem i s₀) x :=
    (hCont.differentiableOn one_ne_zero).differentiableAt
      (hW_open.mem_nhds (hKiW (interior_subset hx)))
  have hev : ϕ s₀ =ᶠ[𝓝 x] ϕElem i s₀ := by
    filter_upwards [isOpen_interior.mem_nhds hx] with z hz
    exact hϕ.agrees_on_elem i s₀ hs₀ z (interior_subset hz)
  exact ⟨hev.hasFDerivAt_iff.mpr hdiff.hasFDerivAt, hϕ.det_fderiv_pos i x (interior_subset hx)⟩

/-- Around any interior element point `x ∈ interior (K.elem i)`, there is a radius `r > 0`
such that `Metric.closedBall x r ⊆ interior (K.elem i)`, `ϕ s₀` is injective on
`Metric.closedBall x r`, `ϕ s₀` is an open embedding on `Metric.ball x r`, `ϕ s₀` admits a
Lipschitz local left inverse on `ϕ s₀ '' Metric.closedBall x r`, and `ϕ s₀` extends to an
`OpenPartialHomeomorph` on `Metric.ball x r`. -/
theorem exists_ball_isOpenEmbedding_of_mem_interior_elem {d : ℕ} {Ω : Set (Euc d)} {ι : Type*}
    [Finite ι] {K : GridDecomposition d Ω ι} {s₀ : ℝ} {ϕ : ℝ → Euc d → Euc d}
    {ϕElem : ι → ℝ → Euc d → Euc d} (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {i : ι} {x : Euc d} (hx : x ∈ interior (K.elem i)) :
    ∃ (r : ℝ) (C : NNReal) (e : OpenPartialHomeomorph (Euc d) (Euc d)),
      0 < r ∧ Metric.closedBall x r ⊆ interior (K.elem i) ∧
      Metric.ball x r ⊆ e.source ∧
      Set.EqOn (ϕ s₀) e (Metric.closedBall x r) ∧
      Set.InjOn (ϕ s₀) (Metric.closedBall x r) ∧
      IsOpenEmbedding ((Metric.ball x r).domRestrict (ϕ s₀)) ∧
      LipschitzOnWith C e.symm (ϕ s₀ '' Metric.closedBall x r) ∧
      ∀ z ∈ Metric.closedBall x r, e.symm (ϕ s₀ z) = z := by
  have hs₀ : s₀ ∈ Set.Icc 0 s₀ := Set.right_mem_Icc.mpr hϕ.s₀_pos.le
  obtain ⟨W, hW_open, hKiW, hCont⟩ := hϕ.elem_open_nbhd i
  have hdet_pos : 0 < (fderiv ℝ (ϕElem i s₀) x).det :=
    hϕ.det_fderiv_pos i x (interior_subset hx)
  let L : Euc d ≃L[ℝ] Euc d :=
    (fderiv ℝ (ϕElem i s₀) x).toContinuousLinearEquivOfDetNeZero hdet_pos.ne'
  have hstrict : HasStrictFDerivAt (ϕElem i s₀) (L : Euc d →L[ℝ] Euc d) x := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hCont.contDiffAt (hW_open.mem_nhds (hKiW (interior_subset hx)))).hasStrictFDerivAt_fderiv
      one_ne_zero
  let e := hstrict.toOpenPartialHomeomorph (ϕElem i s₀)
  have hx_src : x ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  obtain ⟨C, V', hV'_nhds, hLip_inv⟩ := hstrict.to_localInverse.exists_lipschitzOnWith
  have he_pre_nhds : e ⁻¹' V' ∈ 𝓝 x :=
    (e.continuousAt hx_src).preimage_mem_nhds hV'_nhds
  have hnhds_all : e.source ∩ interior (K.elem i) ∩ e ⁻¹' V' ∈ 𝓝 x :=
    Filter.inter_mem (Filter.inter_mem (e.open_source.mem_nhds hx_src)
      (isOpen_interior.mem_nhds hx)) he_pre_nhds
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds_all
  let r := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hcb_sub_ball : Metric.closedBall x r ⊆ Metric.ball x r₀ :=
    Metric.closedBall_subset_ball (half_lt_self hr₀_pos)
  have hcb_sub_all : Metric.closedBall x r ⊆ e.source ∩ interior (K.elem i) ∩ e ⁻¹' V' :=
    hcb_sub_ball.trans hr₀_sub
  have hcb_sub_src : Metric.closedBall x r ⊆ e.source := fun _ hz ↦ (hcb_sub_all hz).1.1
  have hcb_sub_int : Metric.closedBall x r ⊆ interior (K.elem i) := fun _ hz ↦ (hcb_sub_all hz).1.2
  have hcb_sub_V' : Metric.closedBall x r ⊆ e ⁻¹' V' := fun _ hz ↦ (hcb_sub_all hz).2
  have hball_sub_src : Metric.ball x r ⊆ e.source :=
    Metric.ball_subset_closedBall.trans hcb_sub_src
  have hball_sub_int : Metric.ball x r ⊆ interior (K.elem i) :=
    Metric.ball_subset_closedBall.trans hcb_sub_int
  have hcb_eq : Set.EqOn (ϕ s₀) e (Metric.closedBall x r) := fun z hz ↦
    hϕ.agrees_on_elem i s₀ hs₀ z (interior_subset (hcb_sub_int hz))
  have hcb_inj : Set.InjOn (ϕ s₀) (Metric.closedBall x r) := fun a ha b hb hab ↦
    e.injOn (hcb_sub_src ha) (hcb_sub_src hb) ((hcb_eq ha).symm.trans (hab.trans (hcb_eq hb)))
  have hemb_ball : IsOpenEmbedding ((Metric.ball x r).domRestrict (ϕ s₀)) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuousOn_iff_continuous_domRestrict.mp
        ((e.continuousOn.mono hball_sub_src).congr fun z hz ↦
          hcb_eq (Metric.ball_subset_closedBall hz))) ?_ ?_
    · exact fun a b hab ↦ Subtype.ext (hcb_inj (Metric.ball_subset_closedBall a.2)
        (Metric.ball_subset_closedBall b.2) hab)
    · intro S hS_open
      have hS_euc : IsOpen (Subtype.val '' S : Set (Euc d)) :=
        Metric.isOpen_ball.isOpenMap_subtype_val S hS_open
      have hS_sub_src : (Subtype.val '' S : Set (Euc d)) ⊆ e.source := by
        rintro _ ⟨a, _, rfl⟩
        exact hball_sub_src a.2
      have himg_eq : ((Metric.ball x r).domRestrict (ϕ s₀)) '' S =
          e '' (Subtype.val '' S : Set (Euc d)) := by
        ext w
        constructor
        · rintro ⟨⟨a, ha⟩, haS, rfl⟩
          exact ⟨a, ⟨⟨a, ha⟩, haS, rfl⟩, (hcb_eq (Metric.ball_subset_closedBall ha)).symm⟩
        · rintro ⟨_, ⟨⟨a, ha⟩, haS, rfl⟩, rfl⟩
          exact ⟨⟨a, ha⟩, haS, hcb_eq (Metric.ball_subset_closedBall ha)⟩
      rw [himg_eq]
      exact e.isOpen_image_of_subset_source hS_euc hS_sub_src
  have himg_sub_V' : ϕ s₀ '' Metric.closedBall x r ⊆ V' := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hcb_eq hz]
    exact hcb_sub_V' hz
  refine ⟨r, C, e, hr_pos, hcb_sub_int, hball_sub_src, hcb_eq, hcb_inj, hemb_ball,
    hLip_inv.mono himg_sub_V', fun z hz ↦ ?_⟩
  rw [hcb_eq hz]
  exact e.left_inv (hcb_sub_src hz)

/-- **Lemma 1, part (1)** (`\label{thm: lemma1}`, item 1, line 176): for every regular target point
`y ∈ Ω \ singularTargetSet K s₀ ϕ` (hence for Lebesgue-almost every `y ∈ Ω`), every preimage
`x ∈ Ω` with `ϕ s₀ x = y` belongs to `interior (K.elem i)` for a unique `i : ι`, is isolated in
the fiber, and the fiber `{x ∈ Ω | ϕ s₀ x = y}` is finite. -/
theorem lemma1_isolated_interior {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    {K : GridDecomposition d Ω ι} {s₀ : ℝ} {ϕ : ℝ → Euc d → Euc d}
    {ϕElem : ι → ℝ → Euc d → Euc d} (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {y : Euc d} (hy : y ∈ Ω \ singularTargetSet K s₀ ϕ) :
    (∀ x ∈ Ω, ϕ s₀ x = y →
      (∃! i : ι, x ∈ interior (K.elem i)) ∧
      ∃ r > 0, ∀ z ∈ Ω, ϕ s₀ z = y → z ∈ Metric.ball x r → z = x) ∧
    {x ∈ Ω | ϕ s₀ x = y}.Finite := by
  have hpre : ∀ x ∈ Ω, ϕ s₀ x = y →
      (∃! i : ι, x ∈ interior (K.elem i)) ∧
      ∃ r > 0, ∀ z ∈ Ω, ϕ s₀ z = y → z ∈ Metric.ball x r → z = x := by
    intro x hxΩ hfx
    have hxS : x ∉ K.skeleton := fun hx_mem ↦ hy.2 ⟨x, hx_mem, hfx⟩
    obtain ⟨i, hxi, hi_uniq⟩ := K.existsUnique_mem_interior_of_notMem_skeleton hxΩ hxS
    obtain ⟨r, _, _, hr_pos, _, _, _, hinj, _, _, _⟩ :=
      exists_ball_isOpenEmbedding_of_mem_interior_elem hϕ hxi
    refine ⟨⟨i, hxi, hi_uniq⟩, r, hr_pos, fun z _ hfz hz_ball ↦ ?_⟩
    exact hinj (Metric.ball_subset_closedBall hz_ball)
      (Metric.mem_closedBall_self hr_pos.le) (hfz.trans hfx.symm)
  refine ⟨hpre, ?_⟩
  have hΩ_comp : IsCompact Ω := by
    rw [← K.iUnion_elem]
    exact isCompact_iUnion K.isCompact_elem
  let S : Set (Euc d) := {x ∈ Ω | ϕ s₀ x = y}
  have hS_closed : IsClosed S :=
    isClosed_iff_clusterPt.mpr fun x hx ↦ by
      have : (𝓝[S] x).NeBot := hx
      by_cases hxΩ : x ∈ Ω
      · have hfx : ϕ s₀ x = y := by
          have hlim : Tendsto (ϕ s₀) (𝓝[S] x) (𝓝 (ϕ s₀ x)) :=
            (hϕ.continuousOn_s₀ x hxΩ).mono fun z hz ↦ hz.1
          have hconst : Tendsto (ϕ s₀) (𝓝[S] x) (𝓝 y) :=
            tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hz ↦ hz.2.symm)
          exact tendsto_nhds_unique hlim hconst
        exact ⟨hxΩ, hfx⟩
      · exfalso
        have hnot_nhds : Ωᶜ ∈ 𝓝 x := (isOpen_compl_iff.mpr hΩ_comp.isClosed).mem_nhds hxΩ
        refine hx.ne (Filter.empty_mem_iff_bot.mp (Filter.mem_of_superset
          (Filter.inter_mem (nhdsWithin_le_nhds hnot_nhds) self_mem_nhdsWithin)
          fun z hz ↦ ?_))
        have hzS : z ∈ Ω ∧ ϕ s₀ z = y := hz.2
        exact hz.1 hzS.1
  have hS_comp : IsCompact S := hΩ_comp.of_isClosed_subset hS_closed fun _ hx ↦ hx.1
  have hS_disc : DiscreteTopology S := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨x, hxΩ, hfx⟩
    obtain ⟨_, r, hr_pos, hrad⟩ := hpre x hxΩ hfx
    have heq : (Subtype.val ⁻¹' Metric.ball x r : Set S) = {⟨x, hxΩ, hfx⟩} := by
      ext ⟨z, hzΩ, hfz⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
      exact ⟨fun hzb ↦ hrad z hzΩ hfz hzb, fun hzx ↦ hzx ▸ Metric.mem_ball_self hr_pos⟩
    rw [← heq]
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  exact hS_comp.finite (isDiscrete_iff_discreteTopology.mpr hS_disc)

/-- **Lemma 1, part (2)** (`\label{thm: lemma1}`, item 2, line 177): for every regular interior
value `y ∈ interior Ω \ singularTargetSet K s₀ ϕ` (hence for Lebesgue-almost every `y ∈ Ω`), the
fiber `{x ∈ Ω | ϕ s₀ x = y}` has cardinality `1`. -/
theorem lemma1_card_preimage_eq_one {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    (hΩ : IsCompactDomain Ω) {K : GridDecomposition d Ω ι} {s₀ : ℝ}
    {ϕ : ℝ → Euc d → Euc d} {ϕElem : ι → ℝ → Euc d → Euc d}
    (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {y : Euc d} (hy : y ∈ interior Ω \ singularTargetSet K s₀ ϕ) :
    Nat.card {x ∈ Ω | ϕ s₀ x = y} = 1 := by
  classical
  have hy_reg : y ∈ Ω \ singularTargetSet K s₀ ϕ := ⟨interior_subset hy.1, hy.2⟩
  obtain ⟨hpre, _⟩ := lemma1_isolated_interior hϕ hy_reg
  let U : Set (Euc d) := interior Ω
  have hU_open : IsOpen U := isOpen_interior
  have hU_bdd : Bornology.IsBounded U := hΩ.isCompact.isBounded.subset interior_subset
  have hclU : closure U = Ω := hΩ.closure_interior
  have hfrU : frontier U = frontier Ω := by
    rw [frontier, hclU, interior_interior, ← hΩ.frontier_eq_diff_interior]
  have hy_nfr : y ∉ frontier Ω := by
    rw [hΩ.frontier_eq_diff_interior]
    exact fun h ↦ h.2 hy.1
  let H : ℝ × Euc d → Euc d := fun p ↦ ϕ (p.1 * s₀) p.2
  have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ closure U) := by
    rw [hclU]
    refine hϕ.continuousOn_homotopy.comp
      ((continuousOn_fst.mul continuousOn_const).prodMk continuousOn_snd) ?_
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨⟨mul_nonneg ht.1 hϕ.s₀_pos.le, mul_le_of_le_one_left hϕ.s₀_pos.le ht.2⟩, hx⟩
  have hH_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier U, H (t, x) ≠ y := by
    intro t ht x hx heq
    rw [hfrU] at hx
    have hts : t * s₀ ∈ Set.Icc 0 s₀ :=
      ⟨mul_nonneg ht.1 hϕ.s₀_pos.le, mul_le_of_le_one_left hϕ.s₀_pos.le ht.2⟩
    exact hy_nfr (heq ▸ hϕ.mapsTo_frontier (t * s₀) hts hx)
  have hhom := TauCeti.brouwerDegree_eq_of_homotopyOn hU_open hU_bdd hH_cont hH_ne
  have h0_deg : TauCeti.brouwerDegree (fun x ↦ H (0, x)) U y = 1 := by
    have h0_eq : Set.EqOn (fun x ↦ H (0, x)) id U := fun x hx ↦ by
      simp [H, hϕ.id_at_zero x (interior_subset hx)]
    rw [TauCeti.brouwerDegree_congr_on h0_eq]
    exact TauCeti.brouwerDegree_id_of_mem hU_open hy.1
  have h1_eq : Set.EqOn (fun x ↦ H (1, x)) (ϕ s₀) U := fun x _ ↦ by simp [H]
  have hdeg_total : TauCeti.brouwerDegree (ϕ s₀) U y = 1 := by
    rw [← TauCeti.brouwerDegree_congr_on h1_eq, ← hhom, h0_deg]
  have hy_nfr_img : y ∉ ϕ s₀ '' frontier U := by
    rintro ⟨x, hx, rfl⟩
    rw [hfrU] at hx
    exact hy_nfr (hϕ.mapsTo_frontier_s₀ hx)
  have hcl_cont : ContinuousOn (ϕ s₀) (closure U) := hclU ▸ hϕ.continuousOn_s₀
  have hderiv : ∀ x ∈ U, ϕ s₀ x = y → HasFDerivAt (ϕ s₀) (fderiv ℝ (ϕ s₀) x) x := by
    intro x hxU hfx
    obtain ⟨⟨i, hxi, _⟩, _⟩ := hpre x (interior_subset hxU) hfx
    obtain ⟨hd, _⟩ := hasFDerivAt_of_mem_interior_elem hϕ hxi
    exact hd.fderiv ▸ hd
  have hdet : ∀ x ∈ U, ϕ s₀ x = y → (fderiv ℝ (ϕ s₀) x).det ≠ 0 := by
    intro x hxU hfx
    obtain ⟨⟨i, hxi, _⟩, _⟩ := hpre x (interior_subset hxU) hfx
    obtain ⟨hd, hdet_pos⟩ := hasFDerivAt_of_mem_interior_elem hϕ hxi
    rw [hd.fderiv]
    exact hdet_pos.ne'
  let hfinU := TauCeti.finite_zeros_of_hasFDerivAt hU_open hU_bdd hcl_cont hy_nfr_img hderiv hdet
  have hsum := TauCeti.brouwerDegree_eq_sum_sign_det hU_open hU_bdd hcl_cont hy_nfr_img hderiv hdet
  have hsign_one : ∀ x ∈ hfinU.toFinset, (SignType.sign (fderiv ℝ (ϕ s₀) x).det : ℤ) = 1 := by
    intro x hx
    rw [hfinU.mem_toFinset] at hx
    obtain ⟨⟨i, hxi, _⟩, _⟩ := hpre x (interior_subset hx.1) hx.2
    obtain ⟨hd, hdet_pos⟩ := hasFDerivAt_of_mem_interior_elem hϕ hxi
    rw [hd.fderiv, sign_pos hdet_pos]
    rfl
  rw [hdeg_total, Finset.sum_congr rfl hsign_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hcard_one : hfinU.toFinset.card = 1 := by omega
  obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp hcard_one
  have hfib_eq : ({x ∈ Ω | ϕ s₀ x = y} : Set (Euc d)) = {x₁} := by
    ext x
    constructor
    · intro ⟨hxΩ, hfx⟩
      obtain ⟨⟨i, hxi, _⟩, _⟩ := hpre x hxΩ hfx
      have hx_mem : x ∈ hfinU.toFinset :=
        hfinU.mem_toFinset.mpr ⟨K.interior_elem_subset_interior i hxi, hfx⟩
      rwa [hx₁, Finset.mem_singleton] at hx_mem
    · intro hx_eq
      rw [hx_eq]
      have hx₁_mem : x₁ ∈ hfinU.toFinset := by rw [hx₁]; exact Finset.mem_singleton_self x₁
      rw [hfinU.mem_toFinset] at hx₁_mem
      exact ⟨interior_subset hx₁_mem.1, hx₁_mem.2⟩
  exact (congrArg (fun S : Set (Euc d) ↦ Nat.card S) hfib_eq).trans Nat.card_unique

/-- **Lemma 1, part (1) (a.e. form)** (`\label{thm: lemma1}`, item 1, line 176): for
Lebesgue-almost every `y ∈ Ω`, every preimage `x ∈ Ω` with `ϕ s₀ x = y` belongs to
`interior (K.elem i)` for a unique `i : ι`, is isolated in the fiber, and the fiber is finite. -/
theorem lemma1_ae_isolated_interior {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    {K : GridDecomposition d Ω ι} (hNull : HasNullSkeleton K) {s₀ : ℝ}
    {ϕ : ℝ → Euc d → Euc d} {ϕElem : ι → ℝ → Euc d → Euc d}
    (hϕ : IsGridDeformation K s₀ ϕ ϕElem) :
    ∀ᵐ y ∂volume, y ∈ Ω →
      (∀ x ∈ Ω, ϕ s₀ x = y →
        (∃! i : ι, x ∈ interior (K.elem i)) ∧
        ∃ r > 0, ∀ z ∈ Ω, ϕ s₀ z = y → z ∈ Metric.ball x r → z = x) ∧
      {x ∈ Ω | ϕ s₀ x = y}.Finite := by
  have hS_null : volume (singularTargetSet K s₀ ϕ) = 0 :=
    volume_singularTargetSet_eq_zero hϕ hNull
  have hS_ae : ∀ᵐ y ∂volume, y ∉ singularTargetSet K s₀ ϕ := by
    rw [ae_iff]
    simpa using hS_null
  filter_upwards [hS_ae] with y hy hyΩ
  exact lemma1_isolated_interior hϕ ⟨hyΩ, hy⟩

/-- **Lemma 1, part (2) (a.e. form)** (`\label{thm: lemma1}`, item 2, line 177): for
Lebesgue-almost every `y ∈ Ω`, the fiber `{x ∈ Ω | ϕ s₀ x = y}` has cardinality `1`. -/
theorem lemma1_ae_card_preimage_eq_one {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    (hΩ : IsCompactDomain Ω) {K : GridDecomposition d Ω ι} (hNull : HasNullSkeleton K)
    {s₀ : ℝ} {ϕ : ℝ → Euc d → Euc d} {ϕElem : ι → ℝ → Euc d → Euc d}
    (hϕ : IsGridDeformation K s₀ ϕ ϕElem) :
    ∀ᵐ y ∂volume, y ∈ Ω → Nat.card {x ∈ Ω | ϕ s₀ x = y} = 1 := by
  let N : Set (Euc d) := frontier Ω ∪ singularTargetSet K s₀ ϕ
  have hN_null : volume N = 0 := by
    refine measure_union_null ?_ (volume_singularTargetSet_eq_zero hϕ hNull)
    exact measure_mono_null (K.frontier_subset_skeleton hΩ) (volume_skeleton_eq_zero hNull)
  have hN_ae : ∀ᵐ y ∂volume, y ∉ N := by
    rw [ae_iff]
    simpa using hN_null
  filter_upwards [hN_ae] with y hy hyΩ
  have hy_int : y ∈ interior Ω := by
    by_contra hy_nint
    exact hy (Or.inl (hΩ.frontier_eq_diff_interior ▸ ⟨hyΩ, hy_nint⟩))
  exact lemma1_card_preimage_eq_one hΩ hϕ ⟨hy_int, fun hmem ↦ hy (Or.inr hmem)⟩

/-- **Lemma 1, part (3)** (`\label{thm: lemma1}`, item 3, line 178): for Lebesgue-almost every
`x ∈ Ω`, the fiber `{z ∈ Ω | ϕ s₀ z = ϕ s₀ x}` has cardinality `1`. -/
theorem lemma1_ae_fiber_card_eq_one {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    (hΩ : IsCompactDomain Ω) {K : GridDecomposition d Ω ι} (hNull : HasNullSkeleton K)
    {s₀ : ℝ} {ϕ : ℝ → Euc d → Euc d} {ϕElem : ι → ℝ → Euc d → Euc d}
    (hϕ : IsGridDeformation K s₀ ϕ ϕElem) :
    ∀ᵐ x ∂volume, x ∈ Ω → Nat.card {z ∈ Ω | ϕ s₀ z = ϕ s₀ x} = 1 := by
  let N : Set (Euc d) := frontier Ω ∪ singularTargetSet K s₀ ϕ
  have hN_null : volume N = 0 := by
    refine measure_union_null ?_ (volume_singularTargetSet_eq_zero hϕ hNull)
    exact measure_mono_null (K.frontier_subset_skeleton hΩ) (volume_skeleton_eq_zero hNull)
  let Bad : Set (Euc d) := {x ∈ Ω | Nat.card {z ∈ Ω | ϕ s₀ z = ϕ s₀ x} ≠ 1}
  suffices hBad_null : volume Bad = 0 by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hBad_null
    push Not at hx
    exact hx
  have hBad_sub : Bad ⊆ K.skeleton ∪ ⋃ i : ι, (interior (K.elem i) ∩ (ϕ s₀) ⁻¹' N) := by
    intro x ⟨hxΩ, hx_ne⟩
    by_cases hxS : x ∈ K.skeleton
    · exact Or.inl hxS
    · refine Or.inr ?_
      obtain ⟨i, hxi, _⟩ := K.existsUnique_mem_interior_of_notMem_skeleton hxΩ hxS
      refine mem_iUnion.mpr ⟨i, hxi, ?_⟩
      by_contra hy_nN
      have hy_int : ϕ s₀ x ∈ interior Ω \ singularTargetSet K s₀ ϕ := by
        refine ⟨?_, fun hmem ↦ hy_nN (Or.inr hmem)⟩
        have hyΩ : ϕ s₀ x ∈ Ω := hϕ.mapsTo_domain_s₀ hxΩ
        by_contra hy_nint
        apply hy_nN
        left
        rw [hΩ.frontier_eq_diff_interior]
        exact ⟨hyΩ, hy_nint⟩
      exact hx_ne (lemma1_card_preimage_eq_one hΩ hϕ hy_int)
  refine measure_mono_null hBad_sub (measure_union_null (volume_skeleton_eq_zero hNull) ?_)
  refine measure_iUnion_null fun i ↦ ?_
  have hcover : ∀ q : interior (K.elem i), ∃ (r : ℝ) (C : NNReal) (g : Euc d → Euc d),
      0 < r ∧ Metric.closedBall q.1 r ⊆ interior (K.elem i) ∧
      LipschitzOnWith C g (ϕ s₀ '' Metric.closedBall q.1 r) ∧
      ∀ z ∈ Metric.closedBall q.1 r, g (ϕ s₀ z) = z := by
    rintro ⟨q, hq⟩
    obtain ⟨r, C, _, hr_pos, hcb_int, _, _, _, _, hLip, hleft⟩ :=
      exists_ball_isOpenEmbedding_of_mem_interior_elem hϕ hq
    exact ⟨r, C, _, hr_pos, hcb_int, hLip, hleft⟩
  choose r_q C_q g_q hr_q_pos hcb_q_int hLip_q hleft_q using hcover
  have hU_eq : interior (K.elem i) = ⋃ q : interior (K.elem i), Metric.ball q.1 (r_q q) := by
    ext z
    simp only [mem_iUnion, Metric.mem_ball]
    refine ⟨fun hz ↦ ⟨⟨z, hz⟩, by simp [hr_q_pos ⟨z, hz⟩]⟩, ?_⟩
    rintro ⟨q, hzq⟩
    exact hcb_q_int q (Metric.ball_subset_closedBall hzq)
  obtain ⟨T, hT_count, hT_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable
      (fun q : interior (K.elem i) ↦ Metric.ball q.1 (r_q q))
      (fun _ ↦ Metric.isOpen_ball)
  have : Countable T := hT_count.to_subtype
  rw [← hU_eq] at hT_cov
  refine measure_mono_null (Set.inter_subset_inter_left _ hT_cov.ge) ?_
  rw [Set.iUnion₂_inter, Set.biUnion_eq_iUnion]
  refine measure_iUnion_null fun q : T ↦ ?_
  let K_q : Set (Euc d) := ϕ s₀ '' Metric.closedBall q.1.1 (r_q q.1)
  have hsub_img : Metric.ball q.1.1 (r_q q.1) ∩ (ϕ s₀) ⁻¹' N ⊆ g_q q.1 '' (K_q ∩ N) := by
    intro z ⟨hz_ball, hz_N⟩
    have hz_cb : z ∈ Metric.closedBall q.1.1 (r_q q.1) := Metric.ball_subset_closedBall hz_ball
    exact ⟨ϕ s₀ z, ⟨⟨z, hz_cb, rfl⟩, hz_N⟩, hleft_q q.1 z hz_cb⟩
  have hKN_null : volume (K_q ∩ N) = 0 :=
    measure_mono_null inter_subset_right hN_null
  exact measure_mono_null hsub_img
    (((hLip_q q.1).mono inter_subset_left).addHaar_image_eq_zero volume volume le_rfl hKN_null)

end Papers.arxiv_2609_18308
