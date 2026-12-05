module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Papamichalis, Regina Ruane, "Which
   Question Is Your Attention Metric Answering? Attention Rows as Compositional Data",
   arXiv:2608.14712 (v1), https://arxiv.org/abs/2608.14712. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import PaperLib.MeasureTheory.Geometric.SubspaceBall
public import Papers.arxiv_2608_14712.SimplexCarriers

import Mathlib.Basic.Real.Basic

/-!
# Triple Simplex Product Space and Affine Hausdorff Measure

Provides the canonical Euclidean carrier `tripleSpace D := EuclideanSpace ℝ (Fin 3 × Fin D)` for
triples of simplex rows, its direction subspace `tripleDir D` of dimension `3 * (D - 1)`, the
continuous embedding `tripleEmbed`, and the positive `3 * (D - 1)`-dimensional Euclidean
Hausdorff measure criterion for nonempty relatively open subsets of `(OpenSimplex D)³`.

## Main declarations

* `tripleSpace`, `tripleEmbed`: Euclidean embedding of `(OpenSimplex D)³` into
  `EuclideanSpace ℝ (Fin 3 × Fin D)`.
* `tripleDir`, `finrank_tripleDir`: sum-zero direction subspace of `tripleSpace D` with exact
  dimension `3 * (D - 1)` for `1 ≤ D`.
* `pos_euclideanHausdorffMeasure_of_isOpen_triple`: any nonempty open subset of
  `OpenSimplex D × OpenSimplex D × OpenSimplex D` has strictly positive
  `3 * (D - 1)`-dimensional Euclidean Hausdorff measure under `tripleEmbed`.

## Source correspondence

Supports the positive-measure openness conclusions in `thm:reversal` (iii)
(`main.tex:118-125`, `appendix.tex:380-410`) and `prop:taxonomy` (ii) (`main.tex:222-225`,
`appendix.tex:2465-2485`) in `arXiv:2608.14712v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_14712

open MeasureTheory Metric
open scoped Pointwise

/-- Ambient Euclidean space `EuclideanSpace ℝ (Fin 3 × Fin D)` containing
`(simplexAffineHull D)³`. -/
abbrev tripleSpace (D : ℕ) : Type :=
  EuclideanSpace ℝ (Fin 3 × Fin D)

private noncomputable def tripleVecFun {D : ℕ}
    (x : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D))
    (k : Fin 3 × Fin D) : ℝ :=
  match k.1 with
  | 0 => x.1 k.2
  | 1 => x.2.1 k.2
  | 2 => x.2.2 k.2

private noncomputable def tripleFromAmbient {D : ℕ} (w : tripleSpace D) :
    EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) :=
  (WithLp.toLp 2 (fun i ↦ w (0, i)),
   WithLp.toLp 2 (fun i ↦ w (1, i)),
   WithLp.toLp 2 (fun i ↦ w (2, i)))

private noncomputable def tripleToAmbient {D : ℕ}
    (x : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) :
    tripleSpace D :=
  WithLp.toLp 2 (tripleVecFun x)

private lemma continuous_tripleFromAmbient {D : ℕ} :
    Continuous (tripleFromAmbient (D := D)) := by
  refine (EuclideanSpace.equiv (Fin D) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_) |>.prodMk
    ((EuclideanSpace.equiv (Fin D) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_) |>.prodMk
      ((EuclideanSpace.equiv (Fin D) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)))
  · exact (EuclideanSpace.proj (0, i)).continuous
  · exact (EuclideanSpace.proj (1, i)).continuous
  · exact (EuclideanSpace.proj (2, i)).continuous

private lemma continuous_tripleToAmbient {D : ℕ} :
    Continuous (tripleToAmbient (D := D)) := by
  refine (EuclideanSpace.equiv (Fin 3 × Fin D) ℝ).symm.continuous.comp (continuous_pi fun k ↦ ?_)
  rcases k with ⟨c, i⟩
  fin_cases c
  · exact (EuclideanSpace.proj i).continuous.comp continuous_fst
  · exact (EuclideanSpace.proj i).continuous.comp (continuous_fst.comp continuous_snd)
  · exact (EuclideanSpace.proj i).continuous.comp (continuous_snd.comp continuous_snd)

private noncomputable def tripleAmbientHomeomorph (D : ℕ) :
    (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) ≃ₜ
      tripleSpace D where
  toFun := tripleToAmbient
  invFun := tripleFromAmbient
  left_inv x := by
    rcases x with ⟨x0, x1, x2⟩
    ext <;> simp [tripleToAmbient, tripleFromAmbient, tripleVecFun, PiLp.toLp_apply]
  right_inv w := by
    ext ⟨c, i⟩
    fin_cases c <;> simp [tripleToAmbient, tripleFromAmbient, tripleVecFun, PiLp.toLp_apply]
  continuous_toFun := continuous_tripleToAmbient
  continuous_invFun := continuous_tripleFromAmbient

/-- Canonical embedding of `(OpenSimplex D)³` into `tripleSpace D`. -/
noncomputable def tripleEmbed {D : ℕ}
    (t : OpenSimplex D × OpenSimplex D × OpenSimplex D) : tripleSpace D :=
  tripleAmbientHomeomorph D (t.1.1, t.2.1.1, t.2.2.1)

/-- Coordinate formula for `tripleEmbed` at first slot `0`. -/
@[simp]
theorem tripleEmbed_apply_zero {D : ℕ}
    (t : OpenSimplex D × OpenSimplex D × OpenSimplex D) (i : Fin D) :
    tripleEmbed t (0, i) = t.1.1 i := by
  rw [tripleEmbed, tripleAmbientHomeomorph]
  simp [tripleToAmbient, tripleVecFun, PiLp.toLp_apply]

/-- Coordinate formula for `tripleEmbed` at second slot `1`. -/
@[simp]
theorem tripleEmbed_apply_one {D : ℕ}
    (t : OpenSimplex D × OpenSimplex D × OpenSimplex D) (i : Fin D) :
    tripleEmbed t (1, i) = t.2.1.1 i := by
  rw [tripleEmbed, tripleAmbientHomeomorph]
  simp [tripleToAmbient, tripleVecFun, PiLp.toLp_apply]

/-- Coordinate formula for `tripleEmbed` at third slot `2`. -/
@[simp]
theorem tripleEmbed_apply_two {D : ℕ}
    (t : OpenSimplex D × OpenSimplex D × OpenSimplex D) (i : Fin D) :
    tripleEmbed t (2, i) = t.2.2.1 i := by
  rw [tripleEmbed, tripleAmbientHomeomorph]
  simp [tripleToAmbient, tripleVecFun, PiLp.toLp_apply]

/-- `tripleEmbed` is injective. -/
theorem tripleEmbed_injective {D : ℕ} : Function.Injective (tripleEmbed (D := D)) := by
  intro a b h
  have h0 : a.1 = b.1 := OpenSimplex.ext fun i ↦ by
    simpa using congrArg (fun w : tripleSpace D ↦ w (0, i)) h
  have h1 : a.2.1 = b.2.1 := OpenSimplex.ext fun i ↦ by
    simpa using congrArg (fun w : tripleSpace D ↦ w (1, i)) h
  have h2 : a.2.2 = b.2.2 := OpenSimplex.ext fun i ↦ by
    simpa using congrArg (fun w : tripleSpace D ↦ w (2, i)) h
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Continuity of `tripleEmbed`. -/
@[fun_prop]
theorem continuous_tripleEmbed {D : ℕ} : Continuous (tripleEmbed (D := D)) := by
  have hval : Continuous (fun t : OpenSimplex D × OpenSimplex D × OpenSimplex D ↦
      (t.1.1, t.2.1.1, t.2.2.1)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  exact (tripleAmbientHomeomorph D).continuous.comp hval

/-- `tripleEmbed` is a topological embedding (`IsInducing`). -/
theorem isInducing_tripleEmbed {D : ℕ} : Topology.IsInducing (tripleEmbed (D := D)) := by
  have hsub : Topology.IsInducing (Subtype.val : OpenSimplex D → EuclideanSpace ℝ (Fin D)) := ⟨rfl⟩
  have hind : Topology.IsInducing
      (Prod.map (Subtype.val : OpenSimplex D → EuclideanSpace ℝ (Fin D))
        (Prod.map (Subtype.val : OpenSimplex D → EuclideanSpace ℝ (Fin D))
          (Subtype.val : OpenSimplex D → EuclideanSpace ℝ (Fin D)))) :=
    hsub.prodMap (hsub.prodMap hsub)
  exact (tripleAmbientHomeomorph D).isInducing.comp hind

/-- Direction subspace $\mathcal{H}_D^3 \le \mathrm{tripleSpace}(D)$ of coordinatewise sum-zero
triples. -/
def tripleDir (D : ℕ) : Submodule ℝ (tripleSpace D) where
  carrier := { w | ∀ c : Fin 3, ∑ i : Fin D, w (c, i) = 0 }
  zero_mem' := by simp
  add_mem' hx hy c := by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, Finset.sum_add_distrib] at hx hy ⊢
    rw [hx c, hy c, add_zero]
  smul_mem' a x hx c := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hx ⊢
    rw [hx c, mul_zero]

/-- Membership characterization for `tripleDir D`. -/
@[simp]
theorem mem_tripleDir_iff {D : ℕ} (w : tripleSpace D) :
    w ∈ tripleDir D ↔ ∀ c : Fin 3, ∑ i : Fin D, w (c, i) = 0 :=
  Iff.rfl

private def tripleCoordSumLinear (D : ℕ) : tripleSpace D →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun w c := ∑ i : Fin D, w (c, i)
  map_add' x y := by
    ext c
    simp [Finset.sum_add_distrib]
  map_smul' a x := by
    ext c
    simp [Finset.mul_sum]

/-- Dimension of `tripleDir D`: $\dim \mathcal{H}_D^3 = 3(D - 1)$ for $1 \le D$. -/
theorem finrank_tripleDir {D : ℕ} (hD : 1 ≤ D) :
    Module.finrank ℝ (tripleDir D) = 3 * (D - 1) := by
  have hker : tripleDir D = LinearMap.ker (tripleCoordSumLinear D) := by
    ext w
    simp [tripleCoordSumLinear, funext_iff]
  rw [hker]
  have hsurj : Function.Surjective (tripleCoordSumLinear D) := by
    intro r
    refine ⟨WithLp.toLp 2 (fun k : Fin 3 × Fin D ↦ if k.2 = ⟨0, hD⟩ then r k.1 else 0), ?_⟩
    ext c
    simp [tripleCoordSumLinear]
  have hrk := (tripleCoordSumLinear D).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun ℝ,
    finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hrk
  omega

/-- Any nonempty open set `U` in `(OpenSimplex D)³` has strictly positive `3 * (D - 1)`-dimensional
Euclidean Hausdorff measure in `tripleSpace D`. -/
theorem pos_euclideanHausdorffMeasure_of_isOpen_triple {D : ℕ} (hD : 1 ≤ D)
    {U : Set (OpenSimplex D × OpenSimplex D × OpenSimplex D)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < MeasureTheory.Measure.euclideanHausdorffMeasure (3 * (D - 1)) (tripleEmbed '' U) := by
  rcases hne with ⟨t₀, ht₀⟩
  rcases isInducing_tripleEmbed.isOpen_iff.mp hU with ⟨V, hVopen, hVeq⟩
  let posSet : Set (tripleSpace D) := ⋂ k : Fin 3 × Fin D, { w : tripleSpace D | 0 < w k }
  have hposOpen : IsOpen posSet :=
    isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const (EuclideanSpace.proj k).continuous
  let W₀ : Set (tripleSpace D) := V ∩ posSet
  have hW₀open : IsOpen W₀ := hVopen.inter hposOpen
  have hc₀_mem_V : tripleEmbed t₀ ∈ V := by
    change t₀ ∈ tripleEmbed ⁻¹' V
    rw [hVeq]
    exact ht₀
  have hc₀_mem_pos : tripleEmbed t₀ ∈ posSet := by
    simp only [posSet, Set.mem_iInter, Set.mem_ofPred_eq]
    rintro ⟨c, i⟩
    fin_cases c
    · simpa using t₀.1.pos i
    · simpa using t₀.2.1.pos i
    · simpa using t₀.2.2.pos i
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hW₀open.mem_nhds ⟨hc₀_mem_V, hc₀_mem_pos⟩)
  let R : ℝ := r / 2
  have hR_pos : 0 < R := half_pos hr_pos
  have hball_sub :
      tripleEmbed t₀ +ᵥ ((tripleDir D : Set (tripleSpace D)) ∩ Metric.closedBall 0 R) ⊆
        tripleEmbed '' U := by
    rintro y ⟨v, ⟨hv_dir, hv_ball⟩, rfl⟩
    have hy_ball : v +ᵥ tripleEmbed t₀ ∈ Metric.ball (tripleEmbed t₀) r := by
      rw [Metric.mem_ball, vadd_eq_add, dist_eq_norm, add_sub_cancel_right]
      have hvR : ‖v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hv_ball
      have hRr : R < r := half_lt_self hr_pos
      linarith
    have hy_W₀ : tripleEmbed t₀ +ᵥ v ∈ W₀ := by
      rw [vadd_eq_add, add_comm]
      exact hr_sub (by simpa [vadd_eq_add] using hy_ball)
    rcases hy_W₀ with ⟨hy_V, hy_pos⟩
    have hy_pos_coord : ∀ k : Fin 3 × Fin D, 0 < (tripleEmbed t₀ +ᵥ v) k := by
      simpa [posSet] using hy_pos
    have hy_sum : ∀ c : Fin 3, ∑ i : Fin D, (tripleEmbed t₀ +ᵥ v) (c, i) = 1 := by
      intro c
      have hv_sum : ∑ i : Fin D, v (c, i) = 0 := (mem_tripleDir_iff v).mp hv_dir c
      have hc₀_sum : ∑ i : Fin D, tripleEmbed t₀ (c, i) = 1 := by
        fin_cases c
        · simp [t₀.1.sum_eq_one]
        · simp [t₀.2.1.sum_eq_one]
        · simp [t₀.2.2.sum_eq_one]
      simp only [vadd_eq_add, PiLp.add_apply, Finset.sum_add_distrib]
      rw [hc₀_sum, hv_sum, add_zero]
    let comp := tripleFromAmbient (tripleEmbed t₀ +ᵥ v)
    let p : OpenSimplex D := ⟨comp.1, ⟨fun i ↦ by
      simpa [comp, tripleFromAmbient, PiLp.toLp_apply] using hy_pos_coord (0, i),
      by simpa [comp, tripleFromAmbient, PiLp.toLp_apply] using hy_sum 0⟩⟩
    let q : OpenSimplex D := ⟨comp.2.1, ⟨fun i ↦ by
      simpa [comp, tripleFromAmbient, PiLp.toLp_apply] using hy_pos_coord (1, i),
      by simpa [comp, tripleFromAmbient, PiLp.toLp_apply] using hy_sum 1⟩⟩
    let r' : OpenSimplex D := ⟨comp.2.2, ⟨fun i ↦ by
      simpa [comp, tripleFromAmbient, PiLp.toLp_apply] using hy_pos_coord (2, i),
      by simpa [comp, tripleFromAmbient, PiLp.toLp_apply] using hy_sum 2⟩⟩
    have ht_eq : tripleEmbed (p, q, r') = tripleEmbed t₀ +ᵥ v := by
      change tripleAmbientHomeomorph D (tripleFromAmbient (tripleEmbed t₀ +ᵥ v)) =
        tripleEmbed t₀ +ᵥ v
      exact (tripleAmbientHomeomorph D).apply_symm_apply _
    have ht_mem : (p, q, r') ∈ U := by
      rw [← hVeq]
      change tripleEmbed (p, q, r') ∈ V
      rw [ht_eq]
      exact hy_V
    exact ⟨(p, q, r'), ht_mem, ht_eq⟩
  have hmeas_eq :=
    EuclideanSpace.euclideanHausdorffMeasure_vadd_subspace_inter_closedBall
      (tripleDir D) (finrank_tripleDir hD) (tripleEmbed t₀) hR_pos.le
  have hvol_pos :
      (0 : ENNReal) <
        ENNReal.ofReal (EuclideanSpace.unitBallVolume (3 * (D - 1)) * R ^ (3 * (D - 1))) :=
    ENNReal.ofReal_pos.mpr
      (mul_pos (EuclideanSpace.unitBallVolume_pos _) (pow_pos hR_pos _))
  exact lt_of_lt_of_le (hmeas_eq ▸ hvol_pos) (MeasureTheory.measure_mono hball_sub)

end Papers.arxiv_2608_14712

end
