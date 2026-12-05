module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuntal Banerjee, Anubrato Bhattacharyya,
   Krishnendu Gongopadhyay, Subhamoy Mondal, "Reversibility and symmetry of affine toral
   automorphisms", arXiv:2601.15827 (v2), https://arxiv.org/abs/2601.15827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15827.Preliminaries
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Charted-Space Structure and Homological Orientation of the 2-Torus

This module constructs a `ChartedSpace (EuclideanSpace ℝ (Fin 2)) Torus2` atlas from quarter-ball
quotient charts (`torus2QuarterBall`), shows that every transition map has derivative `id`
(`hasFDerivAt_torus2QuarterBall_transition`), and glues local orientations across the cover to
show that `Torus2` admits a degree-`2` homological orientation (`TauCeti.HomologicalOrientation`).

## Main declarations

* `Papers.arxiv_2601_15827.exists_torus2_homologicalOrientation`

## Source correspondence

* `main.tex` (`arXiv:2601.15827v2`, Section 4, Lemma 4.1): existence of a homological
  orientation on `Torus2`
  (`exists_torus2_homologicalOrientation`).
-/

public section

noncomputable section

open CategoryTheory Topology

namespace Papers.arxiv_2601_15827

/-! ### Quarter-Ball Atlas and Homological Orientation on `Torus2` -/

private def eucToTorus2Hom : EuclideanSpace ℝ (Fin 2) →+ Torus2 where
  toFun v i := (v.ofLp i : UnitAddCircle)
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp

private lemma eucToTorus2Hom_surjective : Function.Surjective eucToTorus2Hom := fun q ↦ by
  obtain ⟨v, rfl⟩ := toTorus2_surjective q
  exact ⟨WithLp.toLp 2 v, rfl⟩

private lemma eucToTorus2Hom_isOpenQuotientMap : IsOpenQuotientMap eucToTorus2Hom := by
  have hcomp : eucToTorus2Hom = toTorus2 ∘ (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)) := rfl
  rw [hcomp]
  exact toTorus2_isOpenQuotientMap.comp
    (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).isOpenQuotientMap

private lemma eucToTorus2Hom_eq_zero_iff (v : EuclideanSpace ℝ (Fin 2)) :
    eucToTorus2Hom v = 0 ↔ ∃ k : Fin 2 → ℤ, v.ofLp = fun i ↦ (k i : ℝ) := by
  change toTorus2 v.ofLp = 0 ↔ _
  exact toTorus2_eq_zero_iff v.ofLp

private lemma eucToTorus2Hom_injOn_ball (x : EuclideanSpace ℝ (Fin 2)) :
    Set.InjOn eucToTorus2Hom (Metric.ball x (1 / 4)) := by
  intro u hu v hv huv
  have hsub : eucToTorus2Hom (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  obtain ⟨k, hk⟩ := (eucToTorus2Hom_eq_zero_iff (u - v)).mp hsub
  have huv_lt : dist u v < 1 / 2 := by
    linarith [dist_triangle u x v, dist_comm x v, Metric.mem_ball.mp hu, Metric.mem_ball.mp hv]
  have hk0 : k = 0 := by
    ext i
    have hki : |(k i : ℝ)| < 1 / 2 := by
      have hi : (k i : ℝ) = u.ofLp i - v.ofLp i := (congrFun hk i).symm
      rw [hi]
      exact (PiLp.norm_apply_le (u - v) i).trans_lt (by simpa [dist_eq_norm] using huv_lt)
    have hki' : |k i| < 1 := by
      have : |(k i : ℝ)| < 1 := hki.trans (by norm_num)
      exact_mod_cast this
    have hlt := abs_lt.mp hki'
    simp only [Pi.zero_apply]
    omega
  rw [hk0] at hk
  ext i
  have hi := congrFun hk i
  have hi' : u.ofLp i - v.ofLp i = 0 := by
    simpa only [PiLp.sub_apply, Pi.zero_apply, Int.cast_zero] using hi
  exact sub_eq_zero.mp hi'

private def torus2QuarterBall (x : EuclideanSpace ℝ (Fin 2)) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) Torus2 :=
  OpenPartialHomeomorph.ofContinuousOpen
    ((eucToTorus2Hom_injOn_ball x).bijOn_image).toPartialEquiv
    eucToTorus2Hom_isOpenQuotientMap.continuous.continuousOn
    eucToTorus2Hom_isOpenQuotientMap.isOpenMap Metric.isOpen_ball

private lemma torus2QuarterBall_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    torus2QuarterBall x y = eucToTorus2Hom y :=
  rfl

private lemma torus2QuarterBall_symm_apply_mk {x y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ Metric.ball x (1 / 4)) :
    (torus2QuarterBall x).symm (eucToTorus2Hom y) = y :=
  (torus2QuarterBall x).left_inv hy

private lemma hasFDerivAt_torus2QuarterBall_transition (x y : EuclideanSpace ℝ (Fin 2))
    {q : Torus2}
    (hqx : q ∈ (torus2QuarterBall x).symm.source)
    (hqy : q ∈ (torus2QuarterBall y).symm.source) :
    HasFDerivAt ((torus2QuarterBall y).symm ∘ (torus2QuarterBall x))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      ((torus2QuarterBall x).symm q) := by
  set u := (torus2QuarterBall x).symm q
  set v := (torus2QuarterBall y).symm q
  have hu : u ∈ Metric.ball x (1 / 4) := (torus2QuarterBall x).symm.map_source hqx
  have hv : v ∈ Metric.ball y (1 / 4) := (torus2QuarterBall y).symm.map_source hqy
  have hπu : eucToTorus2Hom u = q := (torus2QuarterBall x).symm.left_inv hqx
  have hπv : eucToTorus2Hom v = q := (torus2QuarterBall y).symm.left_inv hqy
  obtain ⟨k, hk⟩ := (eucToTorus2Hom_eq_zero_iff (u - v)).mp
    (by rw [map_sub, hπu, hπv, sub_self])
  let r := min (1 / 4 - dist u x) (1 / 4 - dist v y)
  have hr : 0 < r := lt_min (sub_pos.mpr (Metric.mem_ball.mp hu))
    (sub_pos.mpr (Metric.mem_ball.mp hv))
  have hball_v : ∀ z ∈ Metric.ball u r, z + (v - u) ∈ Metric.ball y (1 / 4) := fun z hz ↦
    Metric.mem_ball.mpr <| by
      have hzu : dist z u < 1 / 4 - dist v y :=
        (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
      have htri : dist (z + (v - u)) y ≤ dist (z + (v - u)) v + dist v y := dist_triangle _ _ _
      have hdz : dist (z + (v - u)) v = dist z u := by
        rw [dist_eq_norm, dist_eq_norm]
        congr 1
        abel
      linarith
  have hev : ((torus2QuarterBall y).symm ∘ (torus2QuarterBall x)) =ᶠ[𝓝 u]
      fun z ↦ z + (v - u) := by
    filter_upwards [Metric.ball_mem_nhds u hr] with z hz
    simp only [Function.comp_apply, torus2QuarterBall_apply]
    have hπeq : eucToTorus2Hom z = eucToTorus2Hom (z + (v - u)) := by
      have hk' : eucToTorus2Hom (u - v) = 0 := (eucToTorus2Hom_eq_zero_iff (u - v)).mpr ⟨k, hk⟩
      have hadd : z + (v - u) = z - (u - v) := by abel
      rw [hadd, map_sub, hk', sub_zero]
    rw [hπeq]
    exact torus2QuarterBall_symm_apply_mk (hball_v z hz)
  exact ((hasFDerivAt_id u).add_const (v - u)).congr_of_eventuallyEq hev

private lemma torus2QuarterBall_localOrientationOfOrientedChart_eq
    (stdO : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 2)) {q : Torus2}
    (hqx : q ∈ (torus2QuarterBall x).symm.source)
    (hqy : q ∈ (torus2QuarterBall y).symm.source) :
    (torus2QuarterBall y).symm.localOrientationOfOrientedChart hqy stdO
        finrank_euclideanSpace_fin =
      (torus2QuarterBall x).symm.localOrientationOfOrientedChart hqx stdO
        finrank_euclideanSpace_fin := by
  have hderiv := hasFDerivAt_torus2QuarterBall_transition x y hqx hqy
  have hdet : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).det = 1 := by
    simp [ContinuousLinearMap.det]
  have hdet_ne : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).det ≠ 0 := by
    rw [hdet]; exact one_ne_zero
  apply Subtype.ext
  have h := (torus2QuarterBall x).symm.coe_localOrientationOfOrientedChart_eq_sign_det_smul stdO
    finrank_euclideanSpace_fin (torus2QuarterBall y).symm hqx hqy hderiv hdet_ne
  rw [hdet, sign_one, SignType.coe_one, one_zsmul] at h
  exact h

/-- `Torus2` admits a `ChartedSpace (EuclideanSpace ℝ (Fin 2)) Torus2` structure and a
homological orientation in degree `2`. -/
theorem exists_torus2_homologicalOrientation :
    ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Torus2,
      Nonempty (@TauCeti.HomologicalOrientation Torus2 (EuclideanSpace ℝ (Fin 2))
        _ _ _ _ _ cs 2) := by
  let chooseLift : Torus2 → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ (eucToTorus2Hom_surjective q).choose
  have hchooseLift : ∀ q : Torus2, eucToTorus2Hom (chooseLift q) = q :=
    fun q ↦ (eucToTorus2Hom_surjective q).choose_spec
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Torus2 :=
    { atlas := Set.range fun x ↦ (torus2QuarterBall x).symm
      chartAt := fun q ↦ (torus2QuarterBall (chooseLift q)).symm
      mem_chart_source := fun q ↦ by
        change q ∈ eucToTorus2Hom '' Metric.ball (chooseLift q) (1 / 4)
        exact ⟨chooseLift q, Metric.mem_ball_self (by norm_num), hchooseLift q⟩
      chart_mem_atlas := fun q ↦ ⟨chooseLift q, rfl⟩ }
  let stdO : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  let _ := cs
  let z : ∀ q : Torus2, TauCeti.LocalOrientation Torus2 q 2 := fun q ↦
    (chartAt (EuclideanSpace ℝ (Fin 2)) q).localOrientationOfOrientedChart
      (mem_chart_source _ q) stdO finrank_euclideanSpace_fin
  let U (b : Torus2) : Set Torus2 :=
    (chartAt (EuclideanSpace ℝ (Fin 2)) b).symm ''
      Metric.ball (chartAt (EuclideanSpace ℝ (Fin 2)) b b) (1 / 8)
  have hball_sub (b : Torus2) :
      Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin 2)) b b) (1 / 8) ⊆
        (chartAt (EuclideanSpace ℝ (Fin 2)) b).target := by
    have hcenter : chartAt (EuclideanSpace ℝ (Fin 2)) b b = chooseLift b := by
      change (torus2QuarterBall (chooseLift b)).symm b = chooseLift b
      have hq := (torus2QuarterBall (chooseLift b)).left_inv
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))
      rw [torus2QuarterBall_apply, hchooseLift b] at hq
      exact hq
    rw [hcenter]
    change Metric.closedBall (chooseLift b) (1 / 8) ⊆ Metric.ball (chooseLift b) (1 / 4)
    exact Metric.closedBall_subset_ball (by norm_num)
  have hU (b : Torus2) : U b ∈ 𝓝 b := by
    have h := (chartAt (EuclideanSpace ℝ (Fin 2)) b).symm.image_mem_nhds
      (mem_chart_target (EuclideanSpace ℝ (Fin 2)) b)
      (Metric.ball_mem_nhds (chartAt (EuclideanSpace ℝ (Fin 2)) b b)
        (by norm_num : (0 : ℝ) < 1 / 8))
    rwa [(chartAt (EuclideanSpace ℝ (Fin 2)) b).left_inv (mem_chart_source _ b)] at h
  have hpath (b : Torus2) {c c' : Torus2} (γ : Path c c') (hγ : ∀ t, γ t ∈ U b) :
      TauCeti.localOrientationTransport Torus2 (EuclideanSpace ℝ (Fin 2)) 2
        (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk c ⟶ FundamentalGroupoid.mk c')
        (z c) = z c' := by
    set φ := chartAt (EuclideanSpace ℝ (Fin 2)) b
    have hγK (t) : γ t ∈ φ.symm '' Metric.closedBall (φ b) (1 / 8) :=
      Set.image_mono Metric.ball_subset_closedBall (hγ t)
    have hmem {e : Torus2} (he : e ∈ φ.symm '' Metric.closedBall (φ b) (1 / 8)) :
        ∃ h : e ∈ φ.source,
          z e = φ.localOrientationOfOrientedChart h stdO finrank_euclideanSpace_fin := by
      obtain ⟨q, hq, rfl⟩ := he
      have hq' : φ.symm q ∈ φ.source := φ.map_target (hball_sub b hq)
      refine ⟨hq', ?_⟩
      exact torus2QuarterBall_localOrientationOfOrientedChart_eq stdO
        (chooseLift b) (chooseLift (φ.symm q)) hq'
        (mem_chart_source (EuclideanSpace ℝ (Fin 2)) (φ.symm q))
    obtain ⟨hc, hzc⟩ := hmem (γ.source ▸ hγK 0)
    obtain ⟨hc', hzc'⟩ := hmem (γ.target ▸ hγK 1)
    rw [hzc, hzc']
    exact φ.localOrientationTransport_localOrientationOfOrientedChart stdO
      finrank_euclideanSpace_fin (convex_closedBall _ _) (isCompact_closedBall _ _)
      (hball_sub b) γ hγK hc hc'
  let S : Subgroupoid (FundamentalGroupoid Torus2) :=
    { arrows c c' :=
        {g | TauCeti.localOrientationTransport Torus2 (EuclideanSpace ℝ (Fin 2)) 2 g
          (z c.as) = z c'.as}
      inv {c c' g} hg := by
        rw [Set.mem_ofPred_eq, ← hg, ← Equiv.trans_apply, ← TauCeti.localOrientationTransport_comp]
        simp
      mul {c c' e g} hg {g'} hg' := by
        rw [Set.mem_ofPred_eq, TauCeti.localOrientationTransport_comp, Equiv.trans_apply, hg, hg'] }
  have hS : S = ⊤ := by
    rw [eq_top_iff,
      ← TauCeti.FundamentalGroupoid.iSup_im_map_subtypeVal_eq_top (U := U) fun b ↦ ⟨b, hU b⟩]
    refine iSup_le fun b ↦ ?_
    rw [Subgroupoid.im, Subgroupoid.map_le_iff_le_comap]
    rintro ⟨⟨c⟩, ⟨c'⟩, g⟩ -
    induction g using Path.Homotopic.Quotient.ind with
    | mk γ => exact hpath b (γ.map continuous_subtype_val) fun t ↦ (γ t).2
  exact ⟨cs, ⟨⟨z, fun f ↦ (hS ▸ trivial : f ∈ S.arrows _ _)⟩⟩⟩

end Papers.arxiv_2601_15827
