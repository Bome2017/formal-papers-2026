module

/- Source paper attribution (adapted work):
Adapted as an AI-generated Lean 4 formalization (with formalization modifications) from:
Eva Kopecká and Luděk Zajíček, "The Fréchet derivative is in the first Baire class",
arXiv:2608.02233 (v1, arXiv:2608.02233v1), https://arxiv.org/abs/2608.02233v1.
Copyright © 2026 Eva Kopecká and Luděk Zajíček. Licensed under Creative Commons Attribution
4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties per
Section 5 disclaimer of warranties; no endorsement by the original authors is implied). -/

public import PaperLib.Topology.Baire.SigmaDiscreteMap
public import Papers.arxiv_2608_02233.BasicLemma

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Polish

/-!
# First Baire Class of the Fréchet Derivative on Open Subsets of Banach Spaces

This module formalizes Section 2 of Eva Kopecká and Luděk Zajíček, *The Fréchet derivative is in
the first Baire class* (`arXiv:2608.02233v1`, Section 2), establishing the Matoušková--Stegall
theorem when the domain space $X$ is a real Banach space and $f$ is Fréchet differentiable at every
point of an open set $G \subseteq X$:

1. **Closed-subset small-oscillation fragmentation**: for every open subset $G$ of a real Banach
   space $X$, every Fréchet differentiable map $f : X \to Y$ on $G$ into a real normed space $Y$,
   every $\varepsilon > 0$, and every nonempty closed subset $C$ of the subspace $G$, complete
   metrizability of $G$ and $C$ together with the Baire category theorem applied to the countable
   closed cover $C = \bigcup_{m \in \mathbb{N}^+} (C \cap \overline{A_{n,m}})$ produce an open
   subset $U \subseteq G$ meeting $C$ on which $f'$ has extended diameter strictly less than
   $\varepsilon$.
2. **First Baire class of the Fréchet derivative**: combining the closed-subset small-oscillation
   property with Stegall's oscillation criterion
   (`isBaireClassOne_of_forall_isClosed_exists_isOpen_ediam_lt`) yields that $x \mapsto f'(x)$ is
   of the first Baire class on $G$ (and, in particular, on all of $X$ when $f$ is everywhere
   Fréchet differentiable). Completeness of the codomain $Y$ is not required by the proof, so the
   results are stated for arbitrary real normed codomains $Y$.

## Main declarations

- `FrechetBaireOne.exists_isOpen_ediam_image_fderiv_lt_of_differentiableOn`,
  `FrechetBaireOne.exists_isOpen_ediam_image_fderivWithin_lt_of_differentiableOn`: every nonempty
  closed subset $C$ of an open subset $G$ of a real Banach space $X$ meets a relative open subset
  $U \subseteq G$ on which the Fréchet derivative of a map differentiable on $G$ has extended
  diameter strictly less than $\varepsilon$.
- `FrechetBaireOne.isBaireClassOne_fderiv_of_differentiableOn`,
  `FrechetBaireOne.isBaireClassOne_fderivWithin_of_differentiableOn`: the Fréchet derivative map
  $G \to (X \to_L[\mathbb{R}] Y)$ of a map differentiable on an open subset $G$ of a real Banach
  space $X$ belongs to the first Baire class.
- `FrechetBaireOne.isBaireClassOne_fderiv_of_differentiable`: global specialization showing that
  the Fréchet derivative $f' : X \to (X \to_L[\mathbb{R}] Y)$ of an everywhere Fréchet
  differentiable map on a real Banach space $X$ belongs to the first Baire class.

## Source correspondence

- Proposition 2.2 (`\label{S}`, `FrechB1.tex:268-275`):
  `isBaireClassOne_of_forall_isClosed_exists_isOpen_ediam_lt`
  (imported from `PaperLib.Topology.Baire.SigmaDiscreteMap`).
- Theorem 2.1 (`\label{MS}`, `FrechB1.tex:261-264, 280-291`):
  `FrechetBaireOne.exists_isOpen_ediam_image_fderiv_lt_of_differentiableOn`,
  `FrechetBaireOne.exists_isOpen_ediam_image_fderivWithin_lt_of_differentiableOn`,
  `FrechetBaireOne.isBaireClassOne_fderiv_of_differentiableOn`,
  `FrechetBaireOne.isBaireClassOne_fderivWithin_of_differentiableOn`,
  `FrechetBaireOne.isBaireClassOne_fderiv_of_differentiable`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace FrechetBaireOne

/-- Let `X` be a real Banach space, `Y` a real normed space, `G ⊆ X` an open subset, and
`f : X → Y` Fréchet differentiable on `G`. For every `ε > 0` and every nonempty closed subset `C`
of the subspace `G`, there exists an open subset `U` of `G` meeting `C` such that the image of
`U ∩ C` under `x ↦ fderiv ℝ f x.1` has extended diameter strictly less than `ENNReal.ofReal ε`. -/
theorem exists_isOpen_ediam_image_fderiv_lt_of_differentiableOn
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set X} (hG : IsOpen G) {f : X → Y} (hf : DifferentiableOn ℝ f G)
    {ε : ℝ} (hε : 0 < ε) {C : Set G} (hCc : IsClosed C) (hCne : C.Nonempty) :
    ∃ U : Set G, IsOpen U ∧ (U ∩ C).Nonempty ∧
      Metric.ediam ((fun x : G ↦ fderiv ℝ f x.1) '' (U ∩ C)) < ENNReal.ofReal ε := by
  have hG_cm : IsCompletelyMetrizableSpace G := hG.isCompletelyMetrizableSpace
  have hC_cm : IsCompletelyMetrizableSpace C := hCc.isCompletelyMetrizableSpace
  have hC_nonempty : Nonempty C := hCne.to_subtype
  obtain ⟨k, hk⟩ := exists_nat_gt (12 / ε)
  let n : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have h12_lt_n : 12 / ε < (n : ℝ) :=
    hk.trans (by exact_mod_cast Nat.lt_succ_self k)
  have h12_lt_ε : 12 / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hn_pos]
    rw [div_lt_iff₀ hε] at h12_lt_n
    linarith
  let K : ℕ+ → Set C := fun m ↦ (fun z : C ↦ z.1.1) ⁻¹' closure (approxDiffSet f G n m)
  have hK_closed (m : ℕ+) : IsClosed (K m) :=
    isClosed_closure.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hD_eq : differentiabilitySet f G = G :=
    differentiabilitySet_eq_self_of_differentiableOn hf
  have hK_cov : (⋃ m : ℕ+, K m) = Set.univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    have hzD : z.1.1 ∈ differentiabilitySet f G := hD_eq.symm ▸ z.1.2
    rw [differentiabilitySet_eq_iUnion_approxDiffSet hG f n, mem_iUnion] at hzD
    rcases hzD with ⟨m, hzm⟩
    exact mem_iUnion.mpr ⟨m, subset_closure hzm⟩
  obtain ⟨m, z₀, hz₀⟩ := nonempty_interior_of_iUnion_of_closed hK_closed hK_cov
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₀)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast m.pos
  let δ : ℝ := min δ₀ (1 / (5 * (m : ℝ)))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
  let B : Set X := Metric.ball z₀.1.1 δ
  let U : Set G := (Subtype.val : G → X) ⁻¹' B
  have hB_ediam_le : Metric.ediam B ≤ ENNReal.ofReal (2 * δ) := by
    refine Metric.ediam_le fun x hx y hy ↦ ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx' : dist x z₀.1.1 < δ := Metric.mem_ball.mp hx
    have hy' : dist z₀.1.1 y < δ := by
      rw [dist_comm]
      exact Metric.mem_ball.mp hy
    linarith [dist_triangle x z₀.1.1 y]
  have h2δ_lt : 2 * δ < 1 / (2 * (m : ℝ)) := by
    have hδ_le : δ ≤ 1 / (5 * (m : ℝ)) := min_le_right _ _
    have h5_lt_2 : 2 * (1 / (5 * (m : ℝ))) < 1 / (2 * (m : ℝ)) := by
      field_simp
      norm_num
    linarith
  have hB_diam : Metric.ediam B < ENNReal.ofReal (1 / (2 * (m : ℝ))) :=
    hB_ediam_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h2δ_lt)
  have hsub :
      (Subtype.val : G → X) '' (U ∩ C) ⊆
        differentiabilitySet f G ∩ B ∩ closure (approxDiffSet f G n m) := by
    rintro _ ⟨x, ⟨hxU, hxC⟩, rfl⟩
    refine ⟨⟨hD_eq.symm ▸ x.2, hxU⟩, ?_⟩
    have hz_ball : (⟨x, hxC⟩ : C) ∈ Metric.ball z₀ δ₀ := by
      rw [Metric.mem_ball]
      change dist x.1 z₀.1.1 < δ₀
      exact (Metric.mem_ball.mp hxU).trans_le (min_le_left _ _)
    exact hδ₀ hz_ball
  refine ⟨U, Metric.isOpen_ball.preimage continuous_subtype_val,
    ⟨z₀.1, Metric.mem_ball_self hδ_pos, z₀.2⟩, ?_⟩
  have himg :
      (fun x : G ↦ fderiv ℝ f x.1) '' (U ∩ C) =
        (fderiv ℝ f) '' ((Subtype.val : G → X) '' (U ∩ C)) := by
    rw [image_image]
  rw [himg]
  calc
    Metric.ediam ((fderiv ℝ f) '' ((Subtype.val : G → X) '' (U ∩ C)))
      ≤ Metric.ediam ((fderiv ℝ f) ''
          (differentiabilitySet f G ∩ B ∩ closure (approxDiffSet f G n m))) :=
        Metric.ediam_mono (image_mono hsub)
    _ ≤ ENNReal.ofReal (12 / (n : ℝ)) :=
        ediam_image_fderiv_le_of_isOpen hG f n m Metric.isOpen_ball hB_diam
    _ < ENNReal.ofReal ε :=
        (ENNReal.ofReal_lt_ofReal_iff hε).mpr h12_lt_ε

/-- Relative-derivative counterpart of
`FrechetBaireOne.exists_isOpen_ediam_image_fderiv_lt_of_differentiableOn` stated for
`fun x : G ↦ fderivWithin ℝ f G x.1`. -/
theorem exists_isOpen_ediam_image_fderivWithin_lt_of_differentiableOn
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set X} (hG : IsOpen G) {f : X → Y} (hf : DifferentiableOn ℝ f G)
    {ε : ℝ} (hε : 0 < ε) {C : Set G} (hCc : IsClosed C) (hCne : C.Nonempty) :
    ∃ U : Set G, IsOpen U ∧ (U ∩ C).Nonempty ∧
      Metric.ediam ((fun x : G ↦ fderivWithin ℝ f G x.1) '' (U ∩ C)) < ENNReal.ofReal ε := by
  have hfun : (fun x : G ↦ fderivWithin ℝ f G x.1) = fun x : G ↦ fderiv ℝ f x.1 :=
    funext fun x ↦ fderivWithin_of_isOpen hG x.2
  rw [hfun]
  exact exists_isOpen_ediam_image_fderiv_lt_of_differentiableOn hG hf hε hCc hCne

/-- If `X` is a real Banach space, `Y` is a real normed space, `G ⊆ X` is open, and `f : X → Y` is
Fréchet differentiable on `G`, then the Fréchet derivative map `fun x : G ↦ fderiv ℝ f x.1` into
`X →L[ℝ] Y` is of the first Baire class. -/
theorem isBaireClassOne_fderiv_of_differentiableOn
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set X} (hG : IsOpen G) {f : X → Y} (hf : DifferentiableOn ℝ f G) :
    IsBaireClassOne (fun x : G ↦ fderiv ℝ f x.1) :=
  isBaireClassOne_of_forall_isClosed_exists_isOpen_ediam_lt fun _ hε _ hCc hCne ↦
    exists_isOpen_ediam_image_fderiv_lt_of_differentiableOn hG hf hε hCc hCne

/-- Relative-derivative counterpart of `FrechetBaireOne.isBaireClassOne_fderiv_of_differentiableOn`:
if `X` is a real Banach space, `Y` is a real normed space, `G ⊆ X` is open, and `f : X → Y` is
Fréchet differentiable on `G`, then `fun x : G ↦ fderivWithin ℝ f G x.1` is of the first Baire
class. -/
theorem isBaireClassOne_fderivWithin_of_differentiableOn
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set X} (hG : IsOpen G) {f : X → Y} (hf : DifferentiableOn ℝ f G) :
    IsBaireClassOne (fun x : G ↦ fderivWithin ℝ f G x.1) := by
  have hfun : (fun x : G ↦ fderivWithin ℝ f G x.1) = fun x : G ↦ fderiv ℝ f x.1 :=
    funext fun x ↦ fderivWithin_of_isOpen hG x.2
  rw [hfun]
  exact isBaireClassOne_fderiv_of_differentiableOn hG hf

/-- Global specialization of `FrechetBaireOne.isBaireClassOne_fderiv_of_differentiableOn`: if `X`
is a real Banach space, `Y` is a real normed space, and `f : X → Y` is everywhere Fréchet
differentiable, then `fderiv ℝ f : X → (X →L[ℝ] Y)` is of the first Baire class. -/
theorem isBaireClassOne_fderiv_of_differentiable
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} (hf : Differentiable ℝ f) :
    IsBaireClassOne (fderiv ℝ f) :=
  (isBaireClassOne_fderiv_of_differentiableOn isOpen_univ hf.differentiableOn).comp_continuous
    (continuous_id.subtype_mk fun _ ↦ Set.mem_univ _)

end FrechetBaireOne
