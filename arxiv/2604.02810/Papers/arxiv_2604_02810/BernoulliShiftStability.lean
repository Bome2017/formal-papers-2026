module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Crisóstomo Parejas and Richard Javier
   Cubas Becerra, "Invariant measures with full support and approximation by zero-entropy systems
   in the $C^0$-Gromov--Hausdorff topology", arXiv:2604.02810 (v1),
   https://arxiv.org/abs/2604.02810v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.BowenWalters
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2604_02810.Preliminaries

import PaperLib.Dynamics.Ergodic.ErgodicBasin
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.MetricSpace.Kuratowski

/-!
# $GH$ Topological Stability, the Arbieto--Morales Criterion, and Shift and Rotation Witnesses

This module formalizes $GH$ topological stability (`IsTopologicallyGHStable`) from Section 4.1 of
Jorge Crisóstomo and Richard Cubas (`arXiv:2604.02810v1`), proves universe-polymorphic stability
elimination via Kuratowski isometric embedding into $\ell^\infty(\mathbb{N}, \mathbb{R})$, proves
the Arbieto--Morales stability theorem that every topological Anosov homeomorphism on a nonempty
compact metric space is topologically $GH$-stable, and establishes the infinite intended-domain
benchmark systems used across the paper under standard Lean axioms:

- **$GH$ topological stability and universe-polymorphic transfer**: definition and `@[simp]`
  characterization of `IsTopologicallyGHStable`, universe-polymorphic semiconjugacy extraction
  `IsTopologicallyGHStable.exists_semiconj_of_lt` across arbitrary universes via
  `kuratowskiEmbedding` and `ULift`, and negative benchmark
  `not_isTopologicallyGHStable_refl_unitInterval` on $[0, 1]$.
- **Arbieto--Morales stability criterion**: every topological Anosov homeomorphism
  (`Dynamics.IsTopologicalAnosov`, i.e., two-sided expansive with two-sided shadowing) on a
  nonempty compact metric space satisfies `IsTopologicallyGHStable`
  (`isTopologicallyGHStable_of_isTopologicalAnosov`).
- **Two-sided fair binary Bernoulli shift on $\mathbb{Z} \to \mathrm{Bool}$**: fair coin product
  measure `fairBernoulliMeasure`, shift invariance, ergodicity, full support, topological
  transitivity, $GH$ topological stability (`isTopologicallyGHStable_twoSidedShift_bool`), and
  strictly positive Bowen--Dinaburg topological entropy $\log 2 > 0$
  (`coverEntropy_twoSidedShift_bool`, `coverEntropy_twoSidedShift_bool_pos`).
- **Irrational circle rotation on $\mathrm{AddCircle}(1)$**: irrational rotation homeomorphism
  `irrationalCircleRotation` by $\sqrt{2} \bmod 1$, infinitude of $\mathrm{AddCircle}(1)$
  (`infinite_addCircle_one`), strict and unique ergodicity, minimality of the ambient phase space
  (`isMinimalSubset_univ_irrationalCircleRotation`), and zero topological entropy.

## Main declarations

- `Papers.arxiv_2604_02810.IsTopologicallyGHStable`,
  `Papers.arxiv_2604_02810.isTopologicallyGHStable_def`,
  `Papers.arxiv_2604_02810.isTopologicallyGHStable_iff`,
  `Papers.arxiv_2604_02810.IsTopologicallyGHStable.exists_semiconj_of_lt`: $GH$ topological
  stability of a compact-metric homeomorphism and universe-polymorphic semiconjugacy transfer.
- `Papers.arxiv_2604_02810.not_isTopologicallyGHStable_refl_unitInterval`: the identity
  homeomorphism on $[0, 1]$ is not topologically $GH$-stable.
- `Papers.arxiv_2604_02810.isTopologicallyGHStable_of_isTopologicalAnosov`: Arbieto--Morales
  criterion deducing `IsTopologicallyGHStable` from `Dynamics.IsTopologicalAnosov`.
- `Papers.arxiv_2604_02810.fairBoolCoin`, `Papers.arxiv_2604_02810.fairBernoulliMeasure`,
  `Papers.arxiv_2604_02810.measurePreserving_twoSidedShift_fairBernoulliMeasure`,
  `Papers.arxiv_2604_02810.ergodic_twoSidedShift_fairBernoulliMeasure`,
  `Papers.arxiv_2604_02810.support_fairBernoulliMeasure`,
  `Papers.arxiv_2604_02810.isTopologicallyTransitive_twoSidedShift_bool`,
  `Papers.arxiv_2604_02810.isTopologicallyGHStable_twoSidedShift_bool`,
  `Papers.arxiv_2604_02810.coverEntropy_twoSidedShift_bool`,
  `Papers.arxiv_2604_02810.coverEntropy_twoSidedShift_bool_pos`: infinite symbolic shift witness
  realizing every hypothesis of the periodic-point density and $C^0$-Gromov--Hausdorff
  zero-entropy approximation theorems with positive topological entropy.
- `Papers.arxiv_2604_02810.irrationalCircleRotation`,
  `Papers.arxiv_2604_02810.infinite_addCircle_one`,
  `Papers.arxiv_2604_02810.isStrictlyErgodic_irrationalCircleRotation`,
  `Papers.arxiv_2604_02810.isMinimalSubset_univ_irrationalCircleRotation`,
  `Papers.arxiv_2604_02810.coverEntropy_irrationalCircleRotation`: infinite minimal circle
  rotation witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.02810v1`, Section 4.1, lines
646--662) together with the canonical infinite-space witnesses for Theorems 3.1 and 4.2,
Corollaries 4.3 and 4.6, and Proposition 4.5:

- Section 4.1 ($GH$ topological stability, Arbieto--Morales `[arbieto2017topological]`):
  `IsTopologicallyGHStable`, `isTopologicallyGHStable_def`, `isTopologicallyGHStable_iff`,
  `IsTopologicallyGHStable.exists_semiconj_of_lt`,
  `not_isTopologicallyGHStable_refl_unitInterval`,
  `isTopologicallyGHStable_of_isTopologicalAnosov`.
- Infinite symbolic shift witness ($\sigma : \{0, 1\}^{\mathbb{Z}} \to \{0, 1\}^{\mathbb{Z}}$):
  `fairBoolCoin`, `fairBernoulliMeasure`, `measurePreserving_twoSidedShift_fairBernoulliMeasure`,
  `ergodic_twoSidedShift_fairBernoulliMeasure`, `support_fairBernoulliMeasure`,
  `isTopologicallyTransitive_twoSidedShift_bool`, `isTopologicallyGHStable_twoSidedShift_bool`,
  `coverEntropy_twoSidedShift_bool`, `coverEntropy_twoSidedShift_bool_pos`.
- Infinite minimal rotation witness ($R_{\sqrt{2}} : \mathbb{R}/\mathbb{Z} \to
  \mathbb{R}/\mathbb{Z}$): `irrationalCircleRotation`, `infinite_addCircle_one`,
  `isStrictlyErgodic_irrationalCircleRotation`, `isMinimalSubset_univ_irrationalCircleRotation`,
  `coverEntropy_irrationalCircleRotation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_02810

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

universe u v

/-! ### Section 4.1: $GH$ topological stability and universe-polymorphic transfer -/

section GHStability

/-- A homeomorphism $f : X \simeq_t X$ of a metric space is topologically $GH$-stable if for every
$\varepsilon > 0$ there exists $\eta > 0$ such that every homeomorphism $g : Y \simeq_t Y$ of a
nonempty compact metric space with $d_{GH^0}(f, g) < \eta$ admits a continuous
$\varepsilon$-isometry $h : Y \to X$ satisfying $f \circ h = h \circ g$. -/
def IsTopologicallyGHStable {X : Type u} [MetricSpace X] (f : X ≃ₜ X) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (g : Y ≃ₜ Y),
    c0GromovHausdorffDist (⇑f) (⇑g) < η →
      ∃ h : C(Y, X), IsDeltaIsometry ε (⇑h) ∧ Function.Semiconj (⇑h) (⇑g) (⇑f)

/-- Definitional unfolding of `IsTopologicallyGHStable`. -/
theorem isTopologicallyGHStable_def {X : Type u} [MetricSpace X] (f : X ≃ₜ X) :
    IsTopologicallyGHStable f =
      (∀ ε > 0, ∃ η > 0,
        ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (g : Y ≃ₜ Y),
          c0GromovHausdorffDist (⇑f) (⇑g) < η →
            ∃ h : C(Y, X), IsDeltaIsometry ε (⇑h) ∧ Function.Semiconj (⇑h) (⇑g) (⇑f)) :=
  rfl

/-- Logical characterization of `IsTopologicallyGHStable`. -/
@[simp, grind =]
theorem isTopologicallyGHStable_iff {X : Type u} [MetricSpace X] {f : X ≃ₜ X} :
    IsTopologicallyGHStable f ↔
      ∀ ε > 0, ∃ η > 0,
        ∀ (Y : Type u) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (g : Y ≃ₜ Y),
          c0GromovHausdorffDist (⇑f) (⇑g) < η →
            ∃ h : C(Y, X), IsDeltaIsometry ε (⇑h) ∧ Function.Semiconj (⇑h) (⇑g) (⇑f) :=
  Iff.rfl

private noncomputable def kuratowskiRangeULiftIsometryEquiv (Y : Type v) [MetricSpace Y]
    [CompactSpace Y] :
    let R := Set.range (kuratowskiEmbedding Y)
    let _ : MetricSpace (ULift.{u} ↥R) :=
      (Homeomorph.ulift.{u, 0} (X := ↥R)).isEmbedding.comapMetricSpace ULift.down
    Y ≃ᵢ ULift.{u} ↥R :=
  let R := Set.range (kuratowskiEmbedding Y)
  let _ : MetricSpace (ULift.{u} ↥R) :=
    (Homeomorph.ulift.{u, 0} (X := ↥R)).isEmbedding.comapMetricSpace ULift.down
  let e₁ : Y ≃ᵢ ↥R := (kuratowskiEmbedding.isometry Y).isometryEquivOnRange
  let e₂ : ↥R ≃ᵢ ULift.{u} ↥R :=
    { toEquiv := Equiv.ulift.{u, 0}.symm
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  e₁.trans e₂

/-- Universe-polymorphic elimination for `IsTopologicallyGHStable`: via Kuratowski isometric
embedding into $\ell^\infty(\mathbb{N}, \mathbb{R})$ lifted to `Type u`, the stability threshold
$\eta > 0$ applies to compact metric perturbations $g : Y \simeq_t Y$ in any universe `Type v`. -/
theorem IsTopologicallyGHStable.exists_semiconj_of_lt {X : Type u} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {f : X ≃ₜ X} (hf : IsTopologicallyGHStable f) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ η > 0, ∀ {Y : Type v} [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (g : Y ≃ₜ Y),
      c0GromovHausdorffDist (⇑f) (⇑g) < η →
        ∃ h : C(Y, X), IsDeltaIsometry ε (⇑h) ∧ Function.Semiconj (⇑h) (⇑g) (⇑f) := by
  obtain ⟨η, hη_pos, hstab⟩ := hf ε hε
  refine ⟨η, hη_pos, fun {Y} _ _ _ g hdist ↦ ?_⟩
  let R := Set.range (kuratowskiEmbedding Y)
  let Y₀ : Type u := ULift.{u} ↥R
  let _ : MetricSpace Y₀ :=
    (Homeomorph.ulift.{u, 0} (X := ↥R)).isEmbedding.comapMetricSpace ULift.down
  let e : Y ≃ᵢ Y₀ := kuratowskiRangeULiftIsometryEquiv.{u, v} Y
  have _ : CompactSpace Y₀ := e.toHomeomorph.compactSpace
  have _ : Nonempty Y₀ := Nonempty.map (⇑e) ‹Nonempty Y›
  let g₀ : Y₀ ≃ₜ Y₀ := e.toHomeomorph.symm.trans (g.trans e.toHomeomorph)
  have hconj : ∀ y : Y, g₀ (e y) = e (g y) := fun y ↦ by
    change e (g (e.symm (e y))) = e (g y)
    rw [e.symm_apply_apply]
  have hdist₀ : c0GromovHausdorffDist (⇑f) (⇑g₀) < η := by
    rwa [c0GromovHausdorffDist_eq_of_isometryEquiv (⇑f) e hconj]
  obtain ⟨h₀, hh₀_iso, hh₀_conj⟩ := hstab Y₀ g₀ hdist₀
  let h : C(Y, X) := ⟨⇑h₀ ∘ ⇑e, h₀.continuous.comp e.continuous⟩
  refine ⟨h, ?_, fun y ↦ ?_⟩
  · have hrange : Set.range (⇑h) = Set.range (⇑h₀) := e.surjective.range_comp (⇑h₀)
    refine isDeltaIsometry_of_bounds (hrange ▸ hh₀_iso.hausdorffDist_lt) hh₀_iso.mapDistortion_lt
      fun y₁ y₂ ↦ ?_
    change |dist (h₀ (e y₁)) (h₀ (e y₂)) - dist y₁ y₂| ≤ mapDistortion (⇑h₀)
    rw [← e.dist_eq y₁ y₂]
    exact abs_dist_sub_le_mapDistortion (⇑h₀) (e y₁) (e y₂)
  · change h₀ (e (g y)) = f (h₀ (e y))
    rw [← hconj y]
    exact hh₀_conj (e y)

private noncomputable def unitIntervalPerturb {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1 := by
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let φ : ℝ → ℝ := fun x ↦ (1 - t) * x + t * x ^ 2
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_maps : ∀ x ∈ I, φ x ∈ I := by
    rintro x ⟨hx0, hx1⟩
    dsimp only [φ]
    have hlo1 : 0 ≤ (1 - t) * x := mul_nonneg (by linarith) hx0
    have hlo2 : 0 ≤ t * x ^ 2 := mul_nonneg ht0.le (sq_nonneg x)
    have hhi_fac : 1 - ((1 - t) * x + t * x ^ 2) = (1 - x) * (1 + t * x) := by ring
    have hhi_nn : 0 ≤ (1 - x) * (1 + t * x) :=
      mul_nonneg (by linarith) (by linarith [mul_nonneg ht0.le hx0])
    exact ⟨by linarith, by linarith⟩
  have hφ_mono : StrictMonoOn φ I := by
    rintro x ⟨hx0, _⟩ y ⟨hy0, _⟩ hxy
    have hdiff : φ y - φ x = (y - x) * ((1 - t) + t * (x + y)) := by dsimp only [φ]; ring
    have hpos1 : 0 < y - x := sub_pos.mpr hxy
    have hpos2 : 0 < (1 - t) + t * (x + y) := by
      linarith [mul_nonneg ht0.le (add_nonneg hx0 hy0)]
    linarith [mul_pos hpos1 hpos2]
  let F : ↥I → ↥I := fun x ↦ ⟨φ x.1, hφ_maps x.1 x.2⟩
  have hF_cont : Continuous F := (hφ_cont.comp continuous_subtype_val).subtype_mk _
  have hF_inj : Function.Injective F := fun x y hxy ↦ by
    apply Subtype.ext
    exact hφ_mono.injOn x.2 y.2 (congrArg Subtype.val hxy)
  have hF_surj : Function.Surjective F := by
    rintro ⟨y, hy0, hy1⟩
    have hy_mem : y ∈ Set.Icc (φ 0) (φ 1) := by
      have h0 : φ 0 = 0 := by dsimp only [φ]; ring
      have h1 : φ 1 = 1 := by dsimp only [φ]; ring
      rw [h0, h1]
      exact ⟨hy0, hy1⟩
    obtain ⟨x, hxI, rfl⟩ := intermediate_value_Icc zero_le_one hφ_cont.continuousOn hy_mem
    exact ⟨⟨x, hxI⟩, rfl⟩
  exact hF_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hF_inj, hF_surj⟩)

private lemma unitIntervalPerturb_coe {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (x : Set.Icc (0 : ℝ) 1) :
    ((unitIntervalPerturb ht0 ht1 x : Set.Icc (0 : ℝ) 1) : ℝ) =
      (1 - t) * (x : ℝ) + t * (x : ℝ) ^ 2 :=
  rfl

/-- Negative benchmark: the identity homeomorphism on the compact unit interval $[0, 1]$ is not
topologically $GH$-stable. -/
theorem not_isTopologicallyGHStable_refl_unitInterval :
    ¬ IsTopologicallyGHStable (Homeomorph.refl (Set.Icc (0 : ℝ) 1)) := by
  intro hf
  let I := Set.Icc (0 : ℝ) 1
  have _ : Nonempty I := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  obtain ⟨η, hη_pos, hstab⟩ := hf (1 / 5) (by norm_num)
  let t : ℝ := min (η / 2) (1 / 2)
  have ht0 : 0 < t := lt_min (half_pos hη_pos) (by norm_num)
  have ht1 : t < 1 := (min_le_right (η / 2) (1 / 2)).trans_lt (by norm_num)
  have ht_lt_η : t < η := (min_le_left (η / 2) (1 / 2)).trans_lt (half_lt_self hη_pos)
  let g : I ≃ₜ I := unitIntervalPerturb ht0 ht1
  have hfg_dist : ∀ x : I, dist (g x) x ≤ t := fun x ↦ by
    rw [Subtype.dist_eq, Real.dist_eq, unitIntervalPerturb_coe]
    have hx0 : 0 ≤ (x : ℝ) := x.2.1
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    have hsub : (1 - t) * (x : ℝ) + t * (x : ℝ) ^ 2 - (x : ℝ) = -(t * (x : ℝ) * (1 - (x : ℝ))) :=
      by ring
    have hprod_nn : 0 ≤ t * (x : ℝ) * (1 - (x : ℝ)) :=
      mul_nonneg (mul_nonneg ht0.le hx0) (sub_nonneg.mpr hx1)
    have hquad_le1 : (x : ℝ) * (1 - (x : ℝ)) ≤ 1 := by nlinarith
    rw [hsub, abs_neg, abs_of_nonneg hprod_nn, mul_assoc]
    exact mul_le_of_le_one_right ht0.le hquad_le1
  have hd_lt : c0GromovHausdorffDist (⇑(Homeomorph.refl I)) (⇑g) < η := by
    refine c0GromovHausdorffDist_lt_iff.mpr
      ⟨id, id, isDeltaIsometry_id hη_pos, isDeltaIsometry_id hη_pos, ?_, ?_⟩
    · exact uniformDist_lt_of_forall_le_of_lt (fun x ↦ hfg_dist x) ht_lt_η
    · exact uniformDist_lt_of_forall_le_of_lt (fun x ↦ hfg_dist x) ht_lt_η
  obtain ⟨h, hh_iso, hh_conj⟩ := hstab I g hd_lt
  let p₀ : I := ⟨0, le_rfl, zero_le_one⟩
  let p₁ : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let p₂ : I := ⟨1, zero_le_one, le_rfl⟩
  have hh_iter : ∀ (n : ℕ) (y : I), h ((⇑g)^[n] y) = h y := by
    intro n y
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', hh_conj ((⇑g)^[n] y)]
      exact ih
  have hh_two : ∀ y : I, h y = h p₀ ∨ h y = h p₂ := by
    intro y
    rcases eq_or_lt_of_le y.2.2 with hy1 | hy_lt
    · right
      exact congrArg h (Subtype.ext hy1)
    · left
      let u : ℕ → ℝ := fun n ↦ (((⇑g)^[n] y : I) : ℝ)
      have hu_anti : Antitone u := antitone_nat_of_succ_le fun n ↦ by
        dsimp only [u]
        rw [Function.iterate_succ_apply', unitIntervalPerturb_coe]
        set z : ℝ := (((⇑g)^[n] y : I) : ℝ)
        have h0 : 0 ≤ z := ((⇑g)^[n] y).2.1
        have h1 : z ≤ 1 := ((⇑g)^[n] y).2.2
        have hdiff : z - ((1 - t) * z + t * z ^ 2) = t * z * (1 - z) := by ring
        have hnn : 0 ≤ t * z * (1 - z) := mul_nonneg (mul_nonneg ht0.le h0) (sub_nonneg.mpr h1)
        linarith
      have hu_bdd : BddBelow (Set.range u) := ⟨0, by rintro _ ⟨n, rfl⟩; exact ((⇑g)^[n] y).2.1⟩
      have hu_tend : Tendsto u atTop (nhds (⨅ n, u n)) := tendsto_atTop_ciInf hu_anti hu_bdd
      have hL0 : 0 ≤ ⨅ n, u n := le_ciInf fun n ↦ ((⇑g)^[n] y).2.1
      have hL_le_y : ⨅ n, u n ≤ (y : ℝ) := ciInf_le hu_bdd 0
      let L : I := ⟨⨅ n, u n, hL0, hL_le_y.trans y.2.2⟩
      have hI_tend : Tendsto (fun n : ℕ ↦ (⇑g)^[n] y) atTop (nhds L) :=
        tendsto_subtype_rng.mpr hu_tend
      have hgL_tend : Tendsto (fun n : ℕ ↦ g ((⇑g)^[n] y)) atTop (nhds (g L)) :=
        g.continuous.continuousAt.tendsto.comp hI_tend
      have hgL_tend' : Tendsto (fun n : ℕ ↦ g ((⇑g)^[n] y)) atTop (nhds L) :=
        (hI_tend.comp (tendsto_add_atTop_nat 1)).congr fun n ↦
          Function.iterate_succ_apply' (⇑g) n y
      have hgL_eq : g L = L := tendsto_nhds_unique hgL_tend hgL_tend'
      have hL_val : (L : ℝ) = 0 := by
        have hval := congrArg Subtype.val hgL_eq
        rw [unitIntervalPerturb_coe] at hval
        have hmul : t * (L : ℝ) * (1 - (L : ℝ)) = 0 := by linarith
        have hL_lt1 : (L : ℝ) < 1 := hL_le_y.trans_lt hy_lt
        rcases mul_eq_zero.mp hmul with htz | h1L
        · rcases mul_eq_zero.mp htz with ht_zero | hL_zero
          · linarith
          · exact hL_zero
        · linarith
      have hLP0 : L = p₀ := Subtype.ext hL_val
      have hh_tend : Tendsto (fun n : ℕ ↦ h ((⇑g)^[n] y)) atTop (nhds (h p₀)) :=
        hLP0 ▸ (h.continuous.continuousAt.tendsto.comp hI_tend)
      have hh_const : Tendsto (fun n : ℕ ↦ h ((⇑g)^[n] y)) atTop (nhds (h y)) := by
        simpa only [hh_iter] using (tendsto_const_nhds (x := h y))
      exact tendsto_nhds_unique hh_const hh_tend
  obtain ⟨y₀, hy₀⟩ := hh_iso.exists_dist_lt p₀
  obtain ⟨y₁, hy₁⟩ := hh_iso.exists_dist_lt p₁
  obtain ⟨y₂, hy₂⟩ := hh_iso.exists_dist_lt p₂
  have hd01 : dist p₀ p₁ = 1 / 2 := by
    rw [Subtype.dist_eq, Real.dist_eq]; norm_num [p₀, p₁]
  have hd12 : dist p₁ p₂ = 1 / 2 := by
    rw [Subtype.dist_eq, Real.dist_eq]; norm_num [p₁, p₂]
  have hd02 : dist p₀ p₂ = 1 := by
    rw [Subtype.dist_eq, Real.dist_eq]; norm_num [p₀, p₂]
  rcases hh_two y₀ with h0a | h0b <;> rcases hh_two y₁ with h1a | h1b <;>
    rcases hh_two y₂ with h2a | h2b
  · rw [h0a] at hy₀; rw [h1a] at hy₁
    linarith [dist_triangle_right p₀ p₁ (h p₀)]
  · rw [h0a] at hy₀; rw [h1a] at hy₁
    linarith [dist_triangle_right p₀ p₁ (h p₀)]
  · rw [h0a] at hy₀; rw [h2a] at hy₂
    linarith [dist_triangle_right p₀ p₂ (h p₀)]
  · rw [h1b] at hy₁; rw [h2b] at hy₂
    linarith [dist_triangle_right p₁ p₂ (h p₂)]
  · rw [h1a] at hy₁; rw [h2a] at hy₂
    linarith [dist_triangle_right p₁ p₂ (h p₀)]
  · rw [h0b] at hy₀; rw [h2b] at hy₂
    linarith [dist_triangle_right p₀ p₂ (h p₂)]
  · rw [h0b] at hy₀; rw [h1b] at hy₁
    linarith [dist_triangle_right p₀ p₁ (h p₂)]
  · rw [h0b] at hy₀; rw [h1b] at hy₁
    linarith [dist_triangle_right p₀ p₁ (h p₂)]

/-! ### Section 4.1 (cont.): Arbieto--Morales topological Anosov stability criterion -/

/-- **Arbieto--Morales Stability Criterion**: every topological Anosov homeomorphism
(`Dynamics.IsTopologicalAnosov`, i.e., two-sided expansive with two-sided shadowing) on a nonempty
compact metric space is topologically $GH$-stable. -/
theorem isTopologicallyGHStable_of_isTopologicalAnosov {X : Type u} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {f : X ≃ₜ X} (hf : Dynamics.IsTopologicalAnosov f) :
    IsTopologicallyGHStable f := by
  obtain ⟨c, hfc⟩ := hf.isTwoSidedExpansive
  have hc_pos : 0 < c := hfc.1
  intro ε hε
  let ε₀ : ℝ := min (ε / 4) (c / 4)
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have hε₀_le_ε4 : ε₀ ≤ ε / 4 := min_le_left _ _
  have hε₀_le_c4 : ε₀ ≤ c / 4 := min_le_right _ _
  obtain ⟨δ₀, hδ₀_pos, hshad⟩ := hf.hasTwoSidedShadowing ε₀ hε₀_pos
  let η : ℝ := min δ₀ ε₀
  have hη_pos : 0 < η := lt_min hδ₀_pos hε₀_pos
  have hη_le_δ₀ : η ≤ δ₀ := min_le_left _ _
  have hη_le_ε₀ : η ≤ ε₀ := min_le_right _ _
  refine ⟨η, hη_pos, fun Y _ _ _ g hfg ↦ ?_⟩
  obtain ⟨_, j, -, hj, -, hjg⟩ := c0GromovHausdorffDist_lt_iff.mp hfg
  let ξ : Y → ℤ → X := fun y n ↦ j ((g ^ n) y)
  have hξ : ∀ y : Y, Dynamics.IsTwoSidedPseudoOrbit f δ₀ (ξ y) := fun y ↦ ⟨hδ₀_pos, fun n ↦ by
    dsimp only [ξ]
    have hgn : (g ^ (n + 1)) y = g ((g ^ n) y) := by
      rw [add_comm n 1, Dynamics.homeomorph_zpow_add_apply, zpow_one]
    rw [hgn, dist_comm]
    exact (dist_le_uniformDist (j ∘ ⇑g) (⇑f ∘ j) ((g ^ n) y)).trans_lt (hjg.trans_le hη_le_δ₀)⟩
  have huniq : ∀ {ζ : ℤ → X} {z₁ z₂ : X},
      Dynamics.TwoSidedShadows f ε₀ z₁ ζ → Dynamics.TwoSidedShadows f ε₀ z₂ ζ → z₁ = z₂ :=
    fun {ζ} {z₁} {z₂} hz₁ hz₂ ↦ hfc.2 fun n ↦ by
      linarith [dist_triangle_right ((f ^ n) z₁) ((f ^ n) z₂) (ζ n), hz₁.2 n, hz₂.2 n]
  let hFun : Y → X := fun y ↦ Classical.choose (hshad (ξ y) (hξ y))
  have hh_shad : ∀ y : Y, Dynamics.TwoSidedShadows f ε₀ (hFun y) (ξ y) :=
    fun y ↦ Classical.choose_spec (hshad (ξ y) (hξ y))
  have hh_conj : Function.Semiconj hFun (⇑g) (⇑f) := fun y ↦ by
    refine huniq (hh_shad (g y)) ⟨hε₀_pos, fun n ↦ ?_⟩
    dsimp only [ξ]
    have hfn : (f ^ n) (f (hFun y)) = (f ^ (n + 1)) (hFun y) := by
      rw [Dynamics.homeomorph_zpow_add_apply, zpow_one]
    have hgn : (g ^ n) (g y) = (g ^ (n + 1)) y := by
      rw [Dynamics.homeomorph_zpow_add_apply, zpow_one]
    rw [hfn, hgn]
    exact (hh_shad y).2 (n + 1)
  have hh_cont : Continuous hFun := Metric.continuous_iff.mpr fun y₀ γ hγ ↦ by
    obtain ⟨N, hN⟩ := hfc.exists_dist_lt_of_forall_abs_le (le_refl c) hγ
    let K_fin : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hnhds : (⋂ k ∈ K_fin, (g ^ k) ⁻¹' Metric.ball ((g ^ k) y₀) (c / 4)) ∈ nhds y₀ :=
      (Filter.biInter_finset_mem K_fin).mpr fun k _ ↦
        (g ^ k).continuous.continuousAt (Metric.ball_mem_nhds ((g ^ k) y₀) (by positivity))
    obtain ⟨δ_Y, hδ_Y_pos, hδ_Y⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨δ_Y, hδ_Y_pos, fun y hy ↦ hN (hFun y) (hFun y₀) fun k hk ↦ ?_⟩
    have hy_mem := hδ_Y hy
    simp only [Set.mem_iInter, Finset.mem_Icc, K_fin, Set.mem_preimage, Metric.mem_ball] at hy_mem
    have hgk : dist ((g ^ k) y) ((g ^ k) y₀) < c / 4 := hy_mem k (abs_le.mp hk)
    have hjk : dist (j ((g ^ k) y)) (j ((g ^ k) y₀)) < c / 4 + η := by
      have habs := (abs_lt.mp (hj.abs_dist_sub_lt ((g ^ k) y) ((g ^ k) y₀))).2
      linarith
    have hs1 : dist ((f ^ k) (hFun y)) (j ((g ^ k) y)) < ε₀ := (hh_shad y).2 k
    have hs2 : dist ((f ^ k) (hFun y₀)) (j ((g ^ k) y₀)) < ε₀ := (hh_shad y₀).2 k
    linarith [dist_triangle4 ((f ^ k) (hFun y)) (j ((g ^ k) y)) (j ((g ^ k) y₀))
      ((f ^ k) (hFun y₀)), dist_comm ((f ^ k) (hFun y₀)) (j ((g ^ k) y₀))]
  let h : C(Y, X) := ⟨hFun, hh_cont⟩
  have hh0 : ∀ y : Y, dist (h y) (j y) < ε₀ := fun y ↦ by
    change dist (hFun y) (j y) < ε₀
    simpa only [ξ, zpow_zero, Homeomorph.one_apply] using (hh_shad y).2 0
  refine ⟨h, ?_, hh_conj⟩
  have hhd : Metric.hausdorffDist (Set.range (⇑h)) Set.univ < ε := by
    have hbd_nn : 0 ≤ η + ε₀ := by positivity
    have hbd_lt : η + ε₀ < ε := by linarith
    refine (Metric.hausdorffDist_le_of_mem_dist hbd_nn
      (fun z _ ↦ ⟨z, Set.mem_univ z, by simpa only [dist_self] using hbd_nn⟩)
      fun x _ ↦ ?_).trans_lt hbd_lt
    obtain ⟨y, hy⟩ := hj.exists_dist_lt x
    refine ⟨h y, Set.mem_range_self y, ?_⟩
    linarith [dist_triangle x (j y) (h y), dist_comm (h y) (j y), hh0 y]
  refine isDeltaIsometry_of_bounds hhd (show 2 * ε₀ + η < ε by linarith) fun y₁ y₂ ↦ ?_
  have hhj_sub : |dist (h y₁) (h y₂) - dist (j y₁) (j y₂)| ≤ 2 * ε₀ := by
    rw [abs_sub_le_iff]
    exact ⟨by linarith [dist_triangle4 (h y₁) (j y₁) (j y₂) (h y₂),
        dist_comm (j y₂) (h y₂), hh0 y₁, hh0 y₂],
      by linarith [dist_triangle4 (j y₁) (h y₁) (h y₂) (j y₂),
        dist_comm (j y₁) (h y₁), hh0 y₁, hh0 y₂]⟩
  have hj_sub : |dist (j y₁) (j y₂) - dist y₁ y₂| ≤ η := (hj.abs_dist_sub_lt y₁ y₂).le
  linarith [abs_sub_le (dist (h y₁) (h y₂)) (dist (j y₁) (j y₂)) (dist y₁ y₂)]

end GHStability

/-! ### Infinite intended-domain witness 1: two-sided fair binary Bernoulli shift -/

section FairBernoulliShift

attribute [local instance] Dynamics.twoSidedShiftMetricSpace

/-- The fair coin Borel probability measure $\frac{1}{2}\delta_{\mathrm{true}} +
\frac{1}{2}\delta_{\mathrm{false}}$ on `Bool`. -/
noncomputable def fairBoolCoin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `fairBoolCoin`. -/
theorem fairBoolCoin_def :
    fairBoolCoin =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false :=
  rfl

/-- Every singleton `{b}` in `Bool` has `fairBoolCoin` mass `1 / 2`. -/
@[simp, grind =]
theorem fairBoolCoin_singleton (b : Bool) : fairBoolCoin {b} = 1 / 2 := by
  cases b <;> simp [fairBoolCoin]

/-- `fairBoolCoin` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairBoolCoin : IsProbabilityMeasure fairBoolCoin :=
  ⟨by simp [fairBoolCoin, ENNReal.inv_two_add_inv_two]⟩

/-- The two-sided fair binary Bernoulli product measure $\bigotimes_{k \in \mathbb{Z}}
(\frac{1}{2}\delta_{\mathrm{true}} + \frac{1}{2}\delta_{\mathrm{false}})$ on `ℤ → Bool`. -/
noncomputable def fairBernoulliMeasure : Measure (ℤ → Bool) :=
  Measure.infinitePi fun _ : ℤ ↦ fairBoolCoin

/-- Definitional unfolding of `fairBernoulliMeasure`. -/
theorem fairBernoulliMeasure_def :
    fairBernoulliMeasure = Measure.infinitePi fun _ : ℤ ↦ fairBoolCoin :=
  rfl

/-- `fairBernoulliMeasure` is a Borel probability measure on `ℤ → Bool`. -/
instance instIsProbabilityMeasureFairBernoulliMeasure :
    IsProbabilityMeasure fairBernoulliMeasure := by
  rw [fairBernoulliMeasure_def]
  infer_instance

private lemma coe_twoSidedShift_bool_eq_coordShift :
    (⇑(Dynamics.twoSidedShift Bool) : (ℤ → Bool) → (ℤ → Bool)) =
      MeasureTheory.coordShift (α := Bool) (· + (1 : ℤ)) := by
  ext ω k
  rw [Dynamics.twoSidedShift_apply, MeasureTheory.coordShift_apply]

/-- The two-sided binary shift `Dynamics.twoSidedShift Bool` preserves `fairBernoulliMeasure`. -/
theorem measurePreserving_twoSidedShift_fairBernoulliMeasure :
    MeasurePreserving (⇑(Dynamics.twoSidedShift Bool)) fairBernoulliMeasure
      fairBernoulliMeasure := by
  rw [coe_twoSidedShift_bool_eq_coordShift, fairBernoulliMeasure_def]
  exact (MeasureTheory.isBernoulli_coordShift_add_one fairBoolCoin).measurePreserving

/-- The two-sided binary shift `Dynamics.twoSidedShift Bool` is ergodic with respect to
`fairBernoulliMeasure`. -/
theorem ergodic_twoSidedShift_fairBernoulliMeasure :
    Ergodic (⇑(Dynamics.twoSidedShift Bool)) fairBernoulliMeasure := by
  rw [coe_twoSidedShift_bool_eq_coordShift, fairBernoulliMeasure_def]
  exact (MeasureTheory.isBernoulli_coordShift_add_one fairBoolCoin).ergodic

/-- `fairBernoulliMeasure` assigns strictly positive measure to every nonempty open subset of
`ℤ → Bool`. -/
theorem isOpenPosMeasure_fairBernoulliMeasure : fairBernoulliMeasure.IsOpenPosMeasure := by
  refine ⟨fun U hU hUne ↦ ?_⟩
  obtain ⟨ω, hω⟩ := hUne
  have hnhds : U ∈ @nhds (ℤ → Bool) Pi.topologicalSpace ω := hU.mem_nhds hω
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨I, t, ht, hsub⟩ := hnhds
  have hcyl_sub : (I : Set ℤ).pi (fun i ↦ ({ω i} : Set Bool)) ⊆ U :=
    (Set.pi_mono fun i _ ↦ Set.singleton_subset_iff.mpr (mem_of_mem_nhds (ht i))).trans hsub
  have hcyl_meas : ∀ i ∈ I, MeasurableSet ({ω i} : Set Bool) :=
    fun i _ ↦ measurableSet_singleton (ω i)
  have hcyl_pos : fairBernoulliMeasure ((I : Set ℤ).pi fun i ↦ ({ω i} : Set Bool)) ≠ 0 := by
    rw [fairBernoulliMeasure_def, Measure.infinitePi_pi (fun _ : ℤ ↦ fairBoolCoin) hcyl_meas]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by simp
  exact fun h0 ↦ hcyl_pos (measure_mono_null hcyl_sub h0)

/-- The fair binary Bernoulli measure on `ℤ → Bool` has full topological support `Set.univ`. -/
theorem support_fairBernoulliMeasure : fairBernoulliMeasure.support = Set.univ :=
  (support_eq_univ_iff_isOpenPosMeasure fairBernoulliMeasure).mpr
    isOpenPosMeasure_fairBernoulliMeasure

/-- The two-sided binary shift `Dynamics.twoSidedShift Bool` is topologically transitive. -/
theorem isTopologicallyTransitive_twoSidedShift_bool :
    Dynamics.IsTopologicallyTransitive (⇑(Dynamics.twoSidedShift Bool)) := by
  have _ : fairBernoulliMeasure.IsOpenPosMeasure := isOpenPosMeasure_fairBernoulliMeasure
  exact MeasureTheory.isTopologicallyTransitive_of_ergodic
    (Dynamics.twoSidedShift Bool).continuous ergodic_twoSidedShift_fairBernoulliMeasure

/-- The two-sided binary shift `Dynamics.twoSidedShift Bool` equipped with
`Dynamics.twoSidedShiftMetricSpace Bool` is topologically $GH$-stable. -/
theorem isTopologicallyGHStable_twoSidedShift_bool :
    IsTopologicallyGHStable (Dynamics.twoSidedShift Bool) :=
  isTopologicallyGHStable_of_isTopologicalAnosov (Dynamics.isTopologicalAnosov_twoSidedShift Bool)

private def embedWordBool (n : ℕ) (w : Fin n → Bool) : ℤ → Bool :=
  fun k ↦ if h : 0 ≤ k ∧ k < (n : ℤ) then w ⟨k.toNat, by omega⟩ else false

private lemma embedWordBool_apply_fin {n : ℕ} (w : Fin n → Bool) (i : Fin n) :
    embedWordBool n w (i.1 : ℤ) = w i := by
  have h : 0 ≤ (i.1 : ℤ) ∧ (i.1 : ℤ) < (n : ℤ) := ⟨Nat.cast_nonneg i.1, Nat.cast_lt.mpr i.2⟩
  simp only [embedWordBool, dite_eq_left h, Int.toNat_natCast, Fin.eta]

private lemma injective_embedWordBool (n : ℕ) : Function.Injective (embedWordBool n) := by
  intro w₁ w₂ heq
  funext i
  simpa only [embedWordBool_apply_fin] using congrFun heq (i.1 : ℤ)

private lemma dist_twoSidedShift_bool_eq_one_of_zero_ne {x y : ℤ → Bool} (h0 : x 0 ≠ y 0) :
    dist x y = 1 := by
  let _ : MetricSpace (ℕ → Bool) := Dynamics.oneSidedShiftMetricSpace Bool
  let φ : (ℤ → Bool) → (ℕ → Bool) := fun z m ↦ z (Dynamics.intNatEquiv.symm m)
  have hφ0 : φ x 0 ≠ φ y 0 := by simpa only [φ, Dynamics.intNatEquiv_symm_zero] using h0
  have hne : φ x ≠ φ y := fun h ↦ hφ0 (congrFun h 0)
  have hfd : PiNat.firstDiff (φ x) (φ y) = 0 := by
    by_contra hpos
    exact hφ0 (PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hpos))
  change dist (φ x) (φ y) = 1
  rw [PiNat.dist_eq_of_ne hne, hfd, pow_zero]

private lemma apply_zero_ne_of_dist_twoSidedShift_bool_gt_half {x y : ℤ → Bool}
    (hd : (1 / 2 : ℝ) < dist x y) : x 0 ≠ y 0 := by
  intro h0
  let _ : MetricSpace (ℕ → Bool) := Dynamics.oneSidedShiftMetricSpace Bool
  let φ : (ℤ → Bool) → (ℕ → Bool) := fun z m ↦ z (Dynamics.intNatEquiv.symm m)
  have hle : dist (φ x) (φ y) ≤ (1 / 2 : ℝ) ^ (1 : ℕ) :=
    PiNat.mem_cylinder_iff_dist_le.mp (PiNat.mem_cylinder_iff.mpr fun m hm ↦ by
      obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
      simpa only [φ, Dynamics.intNatEquiv_symm_zero] using h0)
  have hle' : dist x y ≤ 1 / 2 := by
    change dist (φ x) (φ y) ≤ 1 / 2
    simpa only [pow_one] using hle
  linarith

/-- The Bowen--Dinaburg topological entropy of the two-sided binary shift
`Dynamics.twoSidedShift Bool` on `ℤ → Bool` (with respect to
`Dynamics.twoSidedShiftMetricSpace Bool`) equals $\log 2$. -/
theorem coverEntropy_twoSidedShift_bool :
    @Dynamics.coverEntropy (ℤ → Bool) (Dynamics.twoSidedShiftMetricSpace Bool).toUniformSpace
      (⇑(Dynamics.twoSidedShift Bool)) Set.univ = ENNReal.log 2 := by
  have hexp : Dynamics.IsTwoSidedExpansiveWith (3 / 4) (Dynamics.twoSidedShift Bool) :=
    Dynamics.isTwoSidedExpansiveWith_twoSidedShift_of_mem_Ioo Bool ⟨by norm_num, by norm_num⟩
  rw [Dynamics.coverEntropy_eq_metricSep_of_isTwoSidedExpansiveWith hexp
    ⟨by norm_num, le_rfl⟩]
  have hcard : ∀ n : ℕ, 1 ≤ n →
      Dynamics.metricSepMaxcard (⇑(Dynamics.twoSidedShift Bool)) Set.univ n (3 / 4) =
        ((2 ^ n : ℕ) : ℕ∞) := fun n _ ↦ by
    classical
    apply le_antisymm
    · refine iSup₂_le fun s hs ↦ ?_
      let r : (ℤ → Bool) → (Fin n → Bool) := fun x i ↦ x (i.1 : ℤ)
      have hrinj : Set.InjOn r (s : Set (ℤ → Bool)) := fun x hx y hy hxy ↦ by
        by_contra hne
        obtain ⟨k, hk, hge⟩ := hs.2 hx hy hne
        have h0_ne : (⇑(Dynamics.twoSidedShift Bool))^[k] x 0 ≠
            (⇑(Dynamics.twoSidedShift Bool))^[k] y 0 :=
          apply_zero_ne_of_dist_twoSidedShift_bool_gt_half (by linarith)
        rw [Dynamics.twoSidedShift_iterate_apply, Dynamics.twoSidedShift_iterate_apply,
          zero_add] at h0_ne
        exact h0_ne (congrFun hxy ⟨k, hk⟩)
      have hle_nat : s.card ≤ 2 ^ n := by
        calc s.card = (s.image r).card := (Finset.card_image_of_injOn hrinj).symm
          _ ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ _
          _ = 2 ^ n := by simp
      exact Nat.cast_le.mpr hle_nat
    · let s : Finset (ℤ → Bool) := Finset.univ.image (embedWordBool n)
      have hs_card : s.card = 2 ^ n := by
        rw [Finset.card_image_of_injective _ (injective_embedWordBool n), Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      have hs_sep : Dynamics.IsMetricSeparated (⇑(Dynamics.twoSidedShift Bool)) Set.univ n (3 / 4)
          (s : Set (ℤ → Bool)) := by
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
        refine ⟨Set.subset_univ _, ?_⟩
        rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ hne
        have hw_ne : w₁ ≠ w₂ := fun h ↦ hne (congrArg (embedWordBool n) h)
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hw_ne
        refine ⟨i.1, i.2, ?_⟩
        have h0 : (⇑(Dynamics.twoSidedShift Bool))^[i.1] (embedWordBool n w₁) 0 ≠
            (⇑(Dynamics.twoSidedShift Bool))^[i.1] (embedWordBool n w₂) 0 := by
          simpa only [Dynamics.twoSidedShift_iterate_apply, zero_add,
            embedWordBool_apply_fin] using hi
        rw [dist_twoSidedShift_bool_eq_one_of_zero_ne h0]
        norm_num
      rw [← hs_card, Dynamics.metricSepMaxcard_def]
      exact le_iSup₂ (f := fun (t : Finset (ℤ → Bool))
        (_ : Dynamics.IsMetricSeparated (⇑(Dynamics.twoSidedShift Bool)) Set.univ n (3 / 4) t) ↦
        (t.card : ℕ∞)) s hs_sep
  have hev : (fun n : ℕ ↦
      (Dynamics.metricSepMaxcard (⇑(Dynamics.twoSidedShift Bool)) Set.univ n (3 / 4) : ℝ≥0∞))
      =ᶠ[atTop] fun n : ℕ ↦ (2 : ℝ≥0∞) ^ n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hcard n hn]
    norm_cast
  rw [ExpGrowth.expGrowthSup_congr hev, ExpGrowth.expGrowthSup_pow]

/-- The two-sided binary shift `Dynamics.twoSidedShift Bool` on `ℤ → Bool` has strictly positive
Bowen--Dinaburg topological entropy. -/
theorem coverEntropy_twoSidedShift_bool_pos :
    @Dynamics.coverEntropy (ℤ → Bool) (Dynamics.twoSidedShiftMetricSpace Bool).toUniformSpace
      (⇑(Dynamics.twoSidedShift Bool)) Set.univ > 0 := by
  rw [coverEntropy_twoSidedShift_bool]
  exact ENNReal.zero_lt_log_iff.mpr (by norm_num)

/-- Compactness of `ℤ → Bool` identifies the metric uniformity of
`Dynamics.twoSidedShiftMetricSpace Bool` with the product uniformity `Pi.uniformSpace`. -/
theorem twoSidedShiftUniformSpace_bool_eq :
    (Dynamics.twoSidedShiftMetricSpace Bool).toUniformSpace =
      Pi.uniformSpace (fun _ : ℤ ↦ Bool) :=
  unique_uniformity_of_compact (t := Pi.topologicalSpace) rfl rfl

/-- With respect to the default product uniformity on `ℤ → Bool`, the Bowen--Dinaburg topological
entropy of `Dynamics.twoSidedShift Bool` equals $\log 2$. -/
theorem coverEntropy_twoSidedShift_bool_pi :
    Dynamics.coverEntropy (⇑(Dynamics.twoSidedShift Bool)) Set.univ = ENNReal.log 2 :=
  twoSidedShiftUniformSpace_bool_eq ▸ coverEntropy_twoSidedShift_bool

/-- With respect to the default product uniformity on `ℤ → Bool`, `Dynamics.twoSidedShift Bool`
has strictly positive Bowen--Dinaburg topological entropy. -/
theorem coverEntropy_twoSidedShift_bool_pi_pos :
    Dynamics.coverEntropy (⇑(Dynamics.twoSidedShift Bool)) Set.univ > 0 :=
  twoSidedShiftUniformSpace_bool_eq ▸ coverEntropy_twoSidedShift_bool_pos

/-- The symbolic shift phase space `ℤ → Bool` is infinite. -/
theorem infinite_twoSidedShift_bool : Infinite (ℤ → Bool) :=
  inferInstance

end FairBernoulliShift

/-! ### Infinite intended-domain witness 2: irrational rotation on `AddCircle (1 : ℝ)` -/

section IrrationalCircleRotation

/-- Irrational left rotation homeomorphism $x \mapsto \sqrt{2} + x \pmod{1}$ on the compact metric
circle `AddCircle (1 : ℝ)`. -/
noncomputable def irrationalCircleRotation : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) :=
  Homeomorph.addLeft (↑(Real.sqrt 2) : AddCircle (1 : ℝ))

/-- Definitional unfolding of `irrationalCircleRotation`. -/
theorem irrationalCircleRotation_def :
    irrationalCircleRotation = Homeomorph.addLeft (↑(Real.sqrt 2) : AddCircle (1 : ℝ)) :=
  rfl

/-- Pointwise evaluation of `irrationalCircleRotation`. -/
@[simp, grind =]
theorem irrationalCircleRotation_apply (x : AddCircle (1 : ℝ)) :
    irrationalCircleRotation x = (↑(Real.sqrt 2) : AddCircle (1 : ℝ)) + x :=
  rfl

/-- Pointwise evaluation of `irrationalCircleRotation.symm`. -/
@[simp, grind =]
theorem irrationalCircleRotation_symm_apply (x : AddCircle (1 : ℝ)) :
    irrationalCircleRotation.symm x = -(↑(Real.sqrt 2) : AddCircle (1 : ℝ)) + x :=
  rfl

/-- The angle $(\sqrt{2} \bmod 1) \in \mathrm{AddCircle}(1)$ has infinite additive order. -/
theorem addOrderOf_sqrt_two_addCircle_one :
    addOrderOf (↑(Real.sqrt 2) : AddCircle (1 : ℝ)) = 0 := by
  rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff, div_one]
  exact irrational_sqrt_two

/-- The unit circle `AddCircle (1 : ℝ)` is infinite. -/
theorem infinite_addCircle_one : Infinite (AddCircle (1 : ℝ)) := by
  let a : AddCircle (1 : ℝ) := ↑(Real.sqrt 2)
  have ha : addOrderOf a = 0 := addOrderOf_sqrt_two_addCircle_one
  have hinj : Function.Injective fun n : ℕ ↦ n • a := by
    intro m n hmn
    dsimp only at hmn
    by_contra hne
    wlog hlt : m < n generalizing m n
    · exact this hmn.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hsub : (n - m) • a = 0 := by
      have hadd : (n - m) • a + m • a = 0 + m • a := by
        rw [← add_nsmul, Nat.sub_add_cancel hlt.le, zero_add, hmn]
      exact add_right_cancel hadd
    have hfin : IsOfFinAddOrder a :=
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n - m, Nat.sub_pos_of_lt hlt, hsub⟩
    exact (addOrderOf_pos_iff.mpr hfin).ne' ha
  exact Infinite.of_injective (fun n : ℕ ↦ n • a) hinj

/-- The irrational circle rotation `irrationalCircleRotation` is strictly ergodic. -/
theorem isStrictlyErgodic_irrationalCircleRotation :
    MeasureTheory.IsStrictlyErgodic (⇑irrationalCircleRotation) := by
  have heq : (⇑irrationalCircleRotation : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) =
      ((↑(Real.sqrt 2) : AddCircle (1 : ℝ)) + ·) :=
    funext irrationalCircleRotation_apply
  rw [heq, AddCircle.isStrictlyErgodic_add_left_iff]
  exact addOrderOf_sqrt_two_addCircle_one

/-- The irrational circle rotation `irrationalCircleRotation` is uniquely ergodic. -/
theorem isUniquelyErgodic_irrationalCircleRotation :
    MeasureTheory.IsUniquelyErgodic (⇑irrationalCircleRotation) :=
  isStrictlyErgodic_irrationalCircleRotation.isUniquelyErgodic

/-- The ambient circle `Set.univ` is a minimal subset for `irrationalCircleRotation`. -/
theorem isMinimalSubset_univ_irrationalCircleRotation :
    Dynamics.IsMinimalSubset (⇑irrationalCircleRotation) Set.univ :=
  isStrictlyErgodic_irrationalCircleRotation.isMinimalSubset_univ

/-- As an isometric rotation, `irrationalCircleRotation` has zero Bowen--Dinaburg topological
entropy. -/
theorem coverEntropy_irrationalCircleRotation :
    Dynamics.coverEntropy (⇑irrationalCircleRotation) Set.univ = 0 := by
  have heq : (⇑irrationalCircleRotation : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) =
      ((↑(Real.sqrt 2) : AddCircle (1 : ℝ)) + ·) :=
    funext irrationalCircleRotation_apply
  rw [heq]
  exact Dynamics.coverEntropy_eq_zero_of_isometry Set.univ_nonempty
    isCompact_univ.totallyBounded (isometry_add_left (↑(Real.sqrt 2) : AddCircle (1 : ℝ)))

end IrrationalCircleRotation

end Papers.arxiv_2604_02810
