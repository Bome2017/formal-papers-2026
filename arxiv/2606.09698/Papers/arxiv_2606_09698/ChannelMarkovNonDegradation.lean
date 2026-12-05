module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, "Optimal Feedback Communication
   with Information Maximization and Distortion Minimization", arXiv:2606.09698 (v1),
   https://arxiv.org/abs/2606.09698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09698.ChannelIdentifiability
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Channel Markov Chains, Markov Non-Degradation, and Independence Recovery

This module formalizes channel Markov chains $Z - X - Y$, the data-processing inequality,
Lemma 1 (`\label{lm:ch_non_degrade}`), and Lemma 2 (`\label{lm:ch_identif}`) from Section 3 of
Aolin Xu, *Optimal Feedback Communication with Information Maximization and Distortion
Minimization*, `arXiv:2606.09698v1`.

## Main declarations

* `Papers.«arxiv-2606.09698».IsChannelMarkovChain`: Markov chain $Z - X - Y$ governed by
  $\kappa : \mathrm{Kernel}\,X\,Y$, together with `IsChannelMarkovChain.mutualInfoRV_prod_left_eq`,
  `IsChannelMarkovChain.mutualInfoRV_le`, `IsChannelMarkovChain.mutualInfoRV_eq_of_ae_eq_comp`,
  and `IsChannelMarkovChain.indepFun_right_of_indepFun_left`.
* `Papers.«arxiv-2606.09698».exists_eq_comp_ae_of_mutualInfoRV_eq`,
  `Papers.«arxiv-2606.09698».exists_eq_comp_ae_of_mutualInfoRV_eq_of_channelCapacity_ne_top`,
  `Papers.«arxiv-2606.09698».exists_eq_comp_ae_of_mutualInfoRV_eq_of_constrainedCapacity_ne_top`,
  `Papers.«arxiv-2606.09698».exists_eq_comp_ae_of_mutualInfoRV_eq_fintype`: if $Z - X - Y$
  across an injective Markov channel satisfies $I(Z; Y) = I(X; Y) < \infty$, then $X = g(Z)$
  almost surely for a measurable map $g : Z \to X$.
* `Papers.«arxiv-2606.09698».indepFun_left_of_indepFun_right_of_isLawIdentifiableChannel`,
  `Papers.«arxiv-2606.09698».indepFun_left_of_indepFun_right_of_isInputIdentifiableChannel`:
  if $Z - X - Y$ across a law-identifiable (or finite-input input-identifiable) channel satisfies
  $Y \perp Z$, then $X \perp Z$.

## Source correspondence

* Lemma 1, `\label{lm:ch_non_degrade}` (`arXiv:2606.09698v1`, lines 230–232):
  `exists_eq_comp_ae_of_mutualInfoRV_eq`,
  `exists_eq_comp_ae_of_mutualInfoRV_eq_of_channelCapacity_ne_top`,
  `exists_eq_comp_ae_of_mutualInfoRV_eq_of_constrainedCapacity_ne_top`,
  `exists_eq_comp_ae_of_mutualInfoRV_eq_fintype`.
* Lemma 2, `\label{lm:ch_identif}` (`arXiv:2606.09698v1`, lines 234–236):
  `indepFun_left_of_indepFun_right_of_isLawIdentifiableChannel`,
  `indepFun_left_of_indepFun_right_of_isInputIdentifiableChannel`.

## Formalization notes

* Lemma 1 assumes $I(X; Y) < \infty$ implicitly via the Section 3 standing assumption $C < \infty$
  (line 196); `exists_eq_comp_ae_of_mutualInfoRV_eq` records `mutualInfoRV fX fY P ≠ ∞` explicitly
  (and `_of_channelCapacity_ne_top`, `_of_constrainedCapacity_ne_top`, and `_fintype` discharge it
  automatically).
* On infinite input alphabets, Lemma 2 requires `IsLawIdentifiableChannel` rather than finite
  algebraic `LinearIndependent` (`IsInputIdentifiableChannel`); on finite input alphabets the two
  coincide (`indepFun_left_of_indepFun_right_of_isInputIdentifiableChannel`). See
  `IdentifiabilityCounterexample.lean`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_09698

section ChannelMarkovChain

variable {Ω Z X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace Y]

private lemma measure_fintype_eq_sum_aux [Fintype X] [DiscreteMeasurableSpace X]
    (μ : Measure X) (s : Set X) :
    μ s = ∑ x : X, s.indicator (fun x ↦ μ {x}) x := by
  classical
  have hs : s = ⋃ x : X, if x ∈ s then ({x} : Set X) else ∅ := by ext x; simp
  have hdisj : Pairwise fun x₁ x₂ : X ↦
      Disjoint (if x₁ ∈ s then ({x₁} : Set X) else ∅) (if x₂ ∈ s then {x₂} else ∅) := by
    intro x₁ x₂ hne
    by_cases h₁ : x₁ ∈ s <;> by_cases h₂ : x₂ ∈ s <;> simp [h₁, h₂, hne]
  conv_lhs => rw [hs]
  rw [measure_iUnion hdisj (fun _ ↦ MeasurableSet.of_discrete), tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxs : x ∈ s <;> simp [hxs]

/-- Three random variables $(f_Z, f_X, f_Y)$ on $(\Omega, P)$ form a **channel Markov chain**
$Z - X - Y$ governed by $\kappa : \mathrm{Kernel}\,X\,Y$ if they are almost-everywhere measurable
and the joint law of $((f_Z, f_X), f_Y)$ factors as $P_{(f_Z, f_X)} \otimes_m \kappa(X, \cdot)$. -/
def IsChannelMarkovChain (P : Measure Ω) (κ : Kernel X Y)
    (fZ : Ω → Z) (fX : Ω → X) (fY : Ω → Y) : Prop :=
  AEMeasurable fZ P ∧ AEMeasurable fX P ∧ AEMeasurable fY P ∧
    P.map (fun ω ↦ ((fZ ω, fX ω), fY ω)) =
      P.map (fun ω ↦ (fZ ω, fX ω)) ⊗ₘ κ.comap Prod.snd measurable_snd

/-- Definitional unfolding of `IsChannelMarkovChain`. -/
theorem isChannelMarkovChain_def (P : Measure Ω) (κ : Kernel X Y)
    (fZ : Ω → Z) (fX : Ω → X) (fY : Ω → Y) :
    IsChannelMarkovChain P κ fZ fX fY = (AEMeasurable fZ P ∧ AEMeasurable fX P ∧
      AEMeasurable fY P ∧ P.map (fun ω ↦ ((fZ ω, fX ω), fY ω)) =
        P.map (fun ω ↦ (fZ ω, fX ω)) ⊗ₘ κ.comap Prod.snd measurable_snd) := by rfl

/-- Characterization of `IsChannelMarkovChain`. -/
@[simp, grind =]
theorem isChannelMarkovChain_iff {P : Measure Ω} {κ : Kernel X Y}
    {fZ : Ω → Z} {fX : Ω → X} {fY : Ω → Y} :
    IsChannelMarkovChain P κ fZ fX fY ↔ AEMeasurable fZ P ∧ AEMeasurable fX P ∧
      AEMeasurable fY P ∧ P.map (fun ω ↦ ((fZ ω, fX ω), fY ω)) =
        P.map (fun ω ↦ (fZ ω, fX ω)) ⊗ₘ κ.comap Prod.snd measurable_snd := by rfl

/-- In a channel Markov chain $Z - X - Y$ governed by $\kappa$, the joint law of $(f_X, f_Y)$
equals $(P.\mathrm{map}\,f_X) \otimes_m \kappa$. -/
theorem IsChannelMarkovChain.map_prod_right {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Kernel X Y} [IsMarkovKernel κ] {fZ : Ω → Z} {fX : Ω → X} {fY : Ω → Y}
    (hM : IsChannelMarkovChain P κ fZ fX fY) :
    P.map (fun ω ↦ (fX ω, fY ω)) = P.map fX ⊗ₘ κ := by
  obtain ⟨hfZ, hfX, hfY, htriple⟩ := isChannelMarkovChain_iff.1 hM
  let κ₂ : Kernel (Z × X) Y := κ.comap Prod.snd measurable_snd
  have : IsProbabilityMeasure (P.map (fun ω ↦ (fZ ω, fX ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hfZ.prodMk hfX)).2 inferInstance
  have : IsProbabilityMeasure (P.map fX) :=
    (Measure.isProbabilityMeasure_map_iff hfX).2 inferInstance
  have hmap : P.map (fun ω ↦ (fX ω, fY ω)) =
      (P.map (fun ω ↦ ((fZ ω, fX ω), fY ω))).map (Prod.map Prod.snd id) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_snd.prodMap measurable_id).aemeasurable
      ((hfZ.prodMk hfX).prodMk hfY)).symm
  rw [hmap, htriple]
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  have hsnd_ZX : (P.map (fun ω ↦ (fZ ω, fX ω))).map Prod.snd = P.map fX :=
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hfZ.prodMk hfX)
  rw [Measure.map_apply (measurable_snd.prodMap measurable_id) (hA.prod hB),
    show Prod.map (Prod.snd (α := Z) (β := X)) (id (α := Y)) ⁻¹' (A ×ˢ B) = (Set.univ ×ˢ A) ×ˢ B
      by ext ⟨⟨_, _⟩, _⟩; simp,
    Measure.compProd_apply_prod (MeasurableSet.univ.prod hA) hB,
    Measure.compProd_apply_prod hA hB, ← hsnd_ZX,
    ← lintegral_indicator (MeasurableSet.univ.prod hA), ← lintegral_indicator hA,
    show ((Set.univ ×ˢ A).indicator fun p : Z × X ↦ κ₂ p B) =
      (A.indicator fun x : X ↦ κ x B) ∘ Prod.snd by ext ⟨_, x⟩; by_cases hx : x ∈ A <;>
        simp [κ₂, hx],
    lintegral_map ((Kernel.measurable_coe κ hB).indicator hA) measurable_snd]
  rfl

/-- In a channel Markov chain $Z - X - Y$ governed by $\kappa$, the marginal law of $f_Y$ equals
$\kappa \circ_m (P.\mathrm{map}\,f_X)$. -/
theorem IsChannelMarkovChain.map_right {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Kernel X Y} [IsMarkovKernel κ] {fZ : Ω → Z} {fX : Ω → X} {fY : Ω → Y}
    (hM : IsChannelMarkovChain P κ fZ fX fY) : P.map fY = κ ∘ₘ P.map fX := by
  obtain ⟨_, hfX, hfY, _⟩ := isChannelMarkovChain_iff.1 hM
  have hsnd := congrArg Measure.snd hM.map_prod_right
  rwa [Measure.snd_map_prodMk₀ hfX hfY, Measure.snd_compProd] at hsnd

/-- Post-composing $f_Z$ with any measurable map $g : Z \to Z'$ preserves `IsChannelMarkovChain`. -/
theorem IsChannelMarkovChain.comp_left {Z' : Type*} [MeasurableSpace Z'] {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : Kernel X Y} [IsMarkovKernel κ]
    {fZ : Ω → Z} {fX : Ω → X} {fY : Ω → Y} (hM : IsChannelMarkovChain P κ fZ fX fY)
    {g : Z → Z'} (hg : Measurable g) : IsChannelMarkovChain P κ (g ∘ fZ) fX fY := by
  obtain ⟨hfZ, hfX, hfY, htriple⟩ := isChannelMarkovChain_iff.1 hM
  rw [isChannelMarkovChain_iff]
  refine ⟨hg.comp_aemeasurable hfZ, hfX, hfY, ?_⟩
  let κ₂ : Kernel (Z × X) Y := κ.comap Prod.snd measurable_snd
  let κ₂' : Kernel (Z' × X) Y := κ.comap Prod.snd measurable_snd
  have : IsProbabilityMeasure (P.map (fun ω ↦ (fZ ω, fX ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hfZ.prodMk hfX)).2 inferInstance
  have : IsProbabilityMeasure (P.map (fun ω ↦ ((g ∘ fZ) ω, fX ω))) :=
    (Measure.isProbabilityMeasure_map_iff ((hg.comp_aemeasurable hfZ).prodMk hfX)).2 inferInstance
  have hmap_lhs := AEMeasurable.map_map_of_aemeasurable
    ((hg.prodMap measurable_id).prodMap measurable_id).aemeasurable ((hfZ.prodMk hfX).prodMk hfY)
  have hmap_rhs := AEMeasurable.map_map_of_aemeasurable
    (hg.prodMap measurable_id).aemeasurable (hfZ.prodMk hfX)
  change P.map ((Prod.map (Prod.map g id) id) ∘ fun ω ↦ ((fZ ω, fX ω), fY ω)) =
    P.map (Prod.map g id ∘ fun ω ↦ (fZ ω, fX ω)) ⊗ₘ κ₂'
  rw [← hmap_lhs, ← hmap_rhs, htriple]
  refine Measure.ext_prod fun {S B} hS hB ↦ ?_
  rw [Measure.map_apply ((hg.prodMap measurable_id).prodMap measurable_id) (hS.prod hB),
    show Prod.map (Prod.map g (id (α := X))) (id (α := Y)) ⁻¹' (S ×ˢ B) =
      (Prod.map g id ⁻¹' S) ×ˢ B by ext ⟨⟨_, _⟩, _⟩; simp,
    Measure.compProd_apply_prod ((hg.prodMap measurable_id) hS) hB,
    Measure.compProd_apply_prod hS hB, ← lintegral_indicator ((hg.prodMap measurable_id) hS),
    ← lintegral_indicator hS,
    show ((Prod.map g id ⁻¹' S).indicator fun p : Z × X ↦ κ₂ p B) =
      (S.indicator fun p' : Z' × X ↦ κ₂' p' B) ∘ Prod.map g id by
        ext ⟨z, x⟩; by_cases hp : (g z, x) ∈ S <;> simp [κ₂, κ₂', hp],
    lintegral_map ((Kernel.measurable_coe κ₂' hB).indicator hS) (hg.prodMap measurable_id)]
  rfl

/-- In a channel Markov chain $Z - X - Y$, the mutual information $I(X; Y)$ equals
`channelMutualInfo (P.map fX) κ`. -/
theorem IsChannelMarkovChain.mutualInfoRV_right_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Kernel X Y} [IsMarkovKernel κ] {fZ : Ω → Z} {fX : Ω → X} {fY : Ω → Y}
    (hM : IsChannelMarkovChain P κ fZ fX fY) :
    mutualInfoRV fX fY P = channelMutualInfo (P.map fX) κ := by
  rw [mutualInfoRV_def, hM.map_prod_right, channelMutualInfo_def]

/-- **Markov chain-rule identity** for $Z - X - Y$: $I((Z, X); Y) = I(X; Y)$. -/
theorem IsChannelMarkovChain.mutualInfoRV_prod_left_eq
    [MeasurableSpace.CountableOrCountablyGenerated (Z × X) Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : Kernel X Y} [IsMarkovKernel κ]
    {fZ : Ω → Z} {fX : Ω → X} {fY : Ω → Y} (hM : IsChannelMarkovChain P κ fZ fX fY) :
    mutualInfoRV (fun ω ↦ (fZ ω, fX ω)) fY P = mutualInfoRV fX fY P := by
  by_cases hΩ : IsEmpty Ω
  · exfalso; exact IsProbabilityMeasure.ne_zero P (Subsingleton.elim _ _)
  rw [not_isEmpty_iff] at hΩ; obtain ⟨ω₀⟩ := hΩ
  have : Nonempty Z := ⟨fZ ω₀⟩
  have : MeasurableSpace.CountableOrCountablyGenerated X Y :=
    MeasurableSpace.countableOrCountablyGenerated_right_of_prod_left_of_nonempty
      (α := Z) (β := X) (γ := Y)
  obtain ⟨hfZ, hfX, _, htriple⟩ := isChannelMarkovChain_iff.1 hM
  let ρZX : Measure (Z × X) := P.map (fun ω ↦ (fZ ω, fX ω))
  let ρX : Measure X := P.map fX
  let ρY : Measure Y := κ ∘ₘ ρX
  let κ₂ : Kernel (Z × X) Y := κ.comap Prod.snd measurable_snd
  have : IsProbabilityMeasure ρZX :=
    (Measure.isProbabilityMeasure_map_iff (hfZ.prodMk hfX)).2 inferInstance
  have : IsProbabilityMeasure ρX := (Measure.isProbabilityMeasure_map_iff hfX).2 inferInstance
  have hsnd_ZX : ρZX.map Prod.snd = ρX :=
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hfZ.prodMk hfX)
  have hsnd_triple : (ρZX ⊗ₘ κ₂).snd = ρY := by
    rw [Measure.snd_compProd]; ext B hB
    rw [Measure.bind_apply hB κ₂.aemeasurable, Measure.bind_apply hB κ.aemeasurable, ← hsnd_ZX,
      lintegral_map (Kernel.measurable_coe κ hB) measurable_snd]; rfl
  rw [mutualInfoRV_def, htriple]
  change mutualInfo (ρZX ⊗ₘ κ₂) = mutualInfoRV fX fY P
  rw [mutualInfo_def, Measure.fst_compProd, hsnd_triple, ← Measure.compProd_const,
    TauCeti.klDiv_compProd_right]
  have hmeas : Measurable fun x : X ↦ klDiv (κ x) ρY := by
    simpa only [Kernel.const_apply] using Kernel.measurable_klDiv κ (Kernel.const X ρY)
  change ∫⁻ p : Z × X, klDiv (κ p.2) ρY ∂ρZX = mutualInfoRV fX fY P
  rw [← lintegral_map hmeas measurable_snd]
  rw [show Measure.map Prod.snd ρZX = ρX from hsnd_ZX]
  exact (channelMutualInfo_eq_lintegral_klDiv (P.map fX) κ).symm.trans hM.mutualInfoRV_right_eq.symm

/-- **Data-processing inequality** along a channel Markov chain $Z - X - Y$:
$I(Z; Y) \le I(X; Y)$. -/
theorem IsChannelMarkovChain.mutualInfoRV_le
    [MeasurableSpace.CountableOrCountablyGenerated (Z × X) Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : Kernel X Y} [IsMarkovKernel κ]
    {fZ : Ω → Z} {fX : Ω → X} {fY : Ω → Y} (hM : IsChannelMarkovChain P κ fZ fX fY) :
    mutualInfoRV fZ fY P ≤ mutualInfoRV fX fY P := by
  obtain ⟨hfZ, hfX, hfY, _⟩ := isChannelMarkovChain_iff.1 hM
  rw [← hM.mutualInfoRV_prod_left_eq]
  exact mutualInfoRV_comp_le (hfZ.prodMk hfX) hfY measurable_fst measurable_id

/-- If $f_X = g \circ f_Z$ almost everywhere for a measurable map $g : Z \to X$ in a channel Markov
chain $Z - X - Y$, then $I(Z; Y) = I(X; Y)$. -/
theorem IsChannelMarkovChain.mutualInfoRV_eq_of_ae_eq_comp
    [MeasurableSpace.CountableOrCountablyGenerated (Z × X) Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : Kernel X Y} [IsMarkovKernel κ]
    {fZ : Ω → Z} {fX : Ω → X} {fY : Ω → Y} (hM : IsChannelMarkovChain P κ fZ fX fY)
    {g : Z → X} (hg : Measurable g) (hae : fX =ᵐ[P] g ∘ fZ) :
    mutualInfoRV fZ fY P = mutualInfoRV fX fY P := by
  obtain ⟨hfZ, _, hfY, _⟩ := isChannelMarkovChain_iff.1 hM
  refine le_antisymm hM.mutualInfoRV_le ?_
  have hmap_eq : P.map (fun ω ↦ (fX ω, fY ω)) = P.map (fun ω ↦ ((g ∘ fZ) ω, fY ω)) :=
    Measure.map_congr (hae.mono fun _ hω ↦ Prod.ext hω rfl)
  calc mutualInfoRV fX fY P
      = mutualInfoRV (g ∘ fZ) fY P := by rw [mutualInfoRV_def, mutualInfoRV_def, hmap_eq]
    _ ≤ mutualInfoRV fZ (id ∘ fY) P := mutualInfoRV_comp_le hfZ hfY hg measurable_id
    _ = mutualInfoRV fZ fY P := rfl

private lemma map_ZY_eq_map_triple_aux {P : Measure Ω} {fZ : Ω → Z} {fX : Ω → X} {fY : Ω → Y}
    (hfZ : AEMeasurable fZ P) (hfX : AEMeasurable fX P) (hfY : AEMeasurable fY P) :
    P.map (fun ω ↦ (fZ ω, fY ω)) =
      (P.map (fun ω ↦ ((fZ ω, fX ω), fY ω))).map (fun q ↦ (q.1.1, q.2)) := by
  let proj : (Z × X) × Y → Z × Y := fun q ↦ (q.1.1, q.2)
  have hproj : Measurable proj := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  exact (AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable ((hfZ.prodMk hfX).prodMk hfY)).symm

private lemma map_prod_outer_eq_compProd [StandardBorelSpace X] [Nonempty X]
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Kernel X Y} [IsMarkovKernel κ]
    {fZ : Ω → Z} {fX : Ω → X} {fY : Ω → Y} (hM : IsChannelMarkovChain P κ fZ fX fY) :
    P.map (fun ω ↦ (fZ ω, fY ω)) =
      P.map fZ ⊗ₘ (κ ∘ₖ (P.map (fun ω ↦ (fZ ω, fX ω))).condKernel) := by
  obtain ⟨hfZ, hfX, hfY, htriple⟩ := isChannelMarkovChain_iff.1 hM
  let ρZX : Measure (Z × X) := P.map (fun ω ↦ (fZ ω, fX ω))
  have : IsProbabilityMeasure ρZX :=
    (Measure.isProbabilityMeasure_map_iff (hfZ.prodMk hfX)).2 inferInstance
  have : IsProbabilityMeasure (P.map fZ) :=
    (Measure.isProbabilityMeasure_map_iff hfZ).2 inferInstance
  let η : Kernel Z X := ρZX.condKernel
  let κ₂ : Kernel (Z × X) Y := κ.comap Prod.snd measurable_snd
  let proj : (Z × X) × Y → Z × Y := fun q ↦ (q.1.1, q.2)
  have hproj : Measurable proj := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hdis : P.map fZ ⊗ₘ η = ρZX := by
    rw [← Measure.fst_map_prodMk₀ hfZ hfX]; exact Measure.disintegrate ρZX η
  rw [map_ZY_eq_map_triple_aux hfZ hfX hfY, htriple]
  change ((ρZX ⊗ₘ κ₂).map proj) = P.map fZ ⊗ₘ (κ ∘ₖ η)
  rw [← hdis]
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  have h_ind_meas : Measurable ((A ×ˢ Set.univ).indicator fun p : Z × X ↦ κ₂ p B) :=
    (Kernel.measurable_coe κ₂ hB).indicator (hA.prod MeasurableSet.univ)
  rw [Measure.map_apply hproj (hA.prod hB),
    show proj ⁻¹' (A ×ˢ B) = (A ×ˢ Set.univ) ×ˢ B by ext ⟨⟨_, _⟩, _⟩; simp [proj],
    Measure.compProd_apply_prod (hA.prod MeasurableSet.univ) hB,
    Measure.compProd_apply_prod hA hB, ← lintegral_indicator (hA.prod MeasurableSet.univ),
    Measure.lintegral_compProd h_ind_meas, ← lintegral_indicator hA]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ A
  · simp only [hz, Set.indicator_of_mem]
    simp_rw [show ∀ x : X, ((A ×ˢ Set.univ).indicator (fun p : Z × X ↦ κ₂ p B)) (z, x) = κ x B
      from fun _ ↦ by simp [κ₂, hz]]
    rw [Kernel.comp_apply' _ _ _ hB]
  · simp [hz]

/-- In a channel Markov chain $Z - X - Y$, statistical independence $X \perp Z$ implies
$Y \perp Z$. -/
theorem IsChannelMarkovChain.indepFun_right_of_indepFun_left {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : Kernel X Y} [IsMarkovKernel κ]
    {fZ : Ω → Z} {fX : Ω → X} {fY : Ω → Y} (hM : IsChannelMarkovChain P κ fZ fX fY)
    (hind : fX ⟂ᵢ[P] fZ) : fY ⟂ᵢ[P] fZ := by
  obtain ⟨hfZ, hfX, hfY, htriple⟩ := isChannelMarkovChain_iff.1 hM
  refine ((indepFun_iff_map_prod_eq_prod_map_map hfZ hfY).2 ?_).symm
  let proj : (Z × X) × Y → Z × Y := fun q ↦ (q.1.1, q.2)
  let κ₂ : Kernel (Z × X) Y := κ.comap Prod.snd measurable_snd
  have hproj : Measurable proj := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have : IsProbabilityMeasure (P.map fZ) :=
    (Measure.isProbabilityMeasure_map_iff hfZ).2 inferInstance
  have : IsProbabilityMeasure (P.map fX) :=
    (Measure.isProbabilityMeasure_map_iff hfX).2 inferInstance
  rw [map_ZY_eq_map_triple_aux hfZ hfX hfY, htriple,
    (indepFun_iff_map_prod_eq_prod_map_map hfZ hfX).1 hind.symm, hM.map_right]
  change (((P.map fZ).prod (P.map fX) ⊗ₘ κ₂).map proj) =
    (P.map fZ).prod (κ ∘ₘ P.map fX)
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply hproj (hA.prod hB),
    show proj ⁻¹' (A ×ˢ B) = (A ×ˢ Set.univ) ×ˢ B by ext ⟨⟨_, _⟩, _⟩; simp [proj],
    Measure.compProd_apply_prod (hA.prod MeasurableSet.univ) hB, Measure.prod_prod,
    Measure.bind_apply hB κ.aemeasurable, ← Measure.prod_restrict A Set.univ,
    Measure.restrict_univ, lintegral_prod _ (Kernel.measurable_coe κ₂ hB).aemeasurable]
  simp only [κ₂, Kernel.comap_apply, lintegral_const, Measure.restrict_apply_univ, mul_comm]

private lemma eq_dirac_of_ae_eq_const {μ : Measure X} [IsProbabilityMeasure μ] {x₀ : X}
    (h : ∀ᵐ x ∂μ, x = x₀) : μ = Measure.dirac x₀ := by
  have hnull : μ {x : X | x ≠ x₀} = 0 := ae_iff.1 h
  ext s hs
  by_cases hx₀ : x₀ ∈ s
  · have hsub : sᶜ ⊆ {x : X | x ≠ x₀} := fun x hxs heq ↦ hxs (heq ▸ hx₀)
    have hsc : μ sᶜ = 0 := measure_mono_null hsub hnull
    have hsum := measure_add_measure_compl (μ := μ) hs
    rw [hsc, add_zero, measure_univ] at hsum
    rw [hsum, Measure.dirac_apply_of_mem hx₀]
  · have hsub : s ⊆ {x : X | x ≠ x₀} := fun x hxs heq ↦ hx₀ (heq ▸ hxs)
    have hs0 : μ s = 0 := measure_mono_null hsub hnull
    rw [hs0, Measure.dirac_apply' x₀ hs, Set.indicator_of_notMem hx₀]

/-- **Lemma 1 (`\label{lm:ch_non_degrade}`, Markov non-degradation across injective channels)**:
if $(f_Z, f_X, f_Y)$ forms a channel Markov chain $Z - X - Y$ across an injective Markov channel
$\kappa$ with $X$ standard Borel and $I(Z; Y) = I(X; Y) < \infty$, then there exists a measurable
function $g : Z \to X$ such that $f_X = g \circ f_Z$ almost everywhere under $P$. -/
theorem exists_eq_comp_ae_of_mutualInfoRV_eq [StandardBorelSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated (Z × X) Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Kernel X Y} [IsMarkovKernel κ]
    {fZ : Ω → Z} {fX : Ω → X} {fY : Ω → Y} (hM : IsChannelMarkovChain P κ fZ fX fY)
    (hInj : IsInjectiveChannel κ) (hfin : mutualInfoRV fX fY P ≠ ∞)
    (heq : mutualInfoRV fZ fY P = mutualInfoRV fX fY P) :
    ∃ g : Z → X, Measurable g ∧ fX =ᵐ[P] g ∘ fZ := by
  by_cases hΩ : IsEmpty Ω
  · exfalso; exact IsProbabilityMeasure.ne_zero P (Subsingleton.elim _ _)
  rw [not_isEmpty_iff] at hΩ; obtain ⟨ω₀⟩ := hΩ
  have : Nonempty X := ⟨fX ω₀⟩
  have : Nonempty Z := ⟨fZ ω₀⟩
  have : MeasurableSpace.CountableOrCountablyGenerated Z Y :=
    MeasurableSpace.countableOrCountablyGenerated_left_of_prod_left_of_nonempty
      (α := Z) (β := X) (γ := Y)
  have : MeasurableSpace.CountableOrCountablyGenerated X Y :=
    MeasurableSpace.countableOrCountablyGenerated_right_of_prod_left_of_nonempty
      (α := Z) (β := X) (γ := Y)
  obtain ⟨hfZ, hfX, _, _⟩ := isChannelMarkovChain_iff.1 hM
  let ρZ : Measure Z := P.map fZ
  let ρZX : Measure (Z × X) := P.map (fun ω ↦ (fZ ω, fX ω))
  have : IsProbabilityMeasure ρZ := (Measure.isProbabilityMeasure_map_iff hfZ).2 inferInstance
  have : IsProbabilityMeasure ρZX :=
    (Measure.isProbabilityMeasure_map_iff (hfZ.prodMk hfX)).2 inferInstance
  have : IsProbabilityMeasure (P.map fX) :=
    (Measure.isProbabilityMeasure_map_iff hfX).2 inferInstance
  let η : Kernel Z X := ρZX.condKernel
  have hdis : ρZ ⊗ₘ η = ρZX := by
    dsimp [ρZ, ρZX, η]; rw [← Measure.fst_map_prodMk₀ hfZ hfX]; exact Measure.disintegrate _ _
  have hη_bind : η ∘ₘ ρZ = P.map fX := by
    have hsnd := congrArg Measure.snd hdis
    rwa [Measure.snd_compProd, Measure.snd_map_prodMk₀ hfZ hfX] at hsnd
  let ρY : Measure Y := κ ∘ₘ P.map fX
  have hcomp_outer : (κ ∘ₖ η) ∘ₘ ρZ = ρY := by rw [← Measure.comp_assoc, hη_bind]
  have hkl_meas : Measurable fun x : X ↦ klDiv (κ x) ρY := by
    simpa only [Kernel.const_apply] using Kernel.measurable_klDiv κ (Kernel.const X ρY)
  let F : Z → ℝ≥0∞ := fun z ↦ ∫⁻ x, klDiv (κ x) ρY ∂(η z)
  let G : Z → ℝ≥0∞ := fun z ↦ klDiv ((κ ∘ₖ η) z) ρY
  have hF_meas : Measurable F :=
    Measurable.lintegral_kernel_prod_right (hkl_meas.comp measurable_snd)
  have hG_meas : Measurable G := by
    simpa only [G, Kernel.const_apply] using
      Kernel.measurable_klDiv (κ ∘ₖ η) (Kernel.const Z ρY)
  have hpt : ∀ z : Z, channelMutualInfo (η z) κ + G z = F z := fun z ↦ by
    simpa only [F, G, Kernel.comp_apply] using channelMutualInfo_add_klDiv_comp (η z) κ ρY
  have hGF : ∀ z : Z, G z ≤ F z := fun z ↦ le_add_self.trans_eq (hpt z)
  have hintF : ∫⁻ z, F z ∂ρZ = mutualInfoRV fX fY P := by
    rw [hM.mutualInfoRV_right_eq, channelMutualInfo_eq_lintegral_klDiv (P.map fX) κ,
      show κ ∘ₘ P.map fX = ρY from rfl, ← hη_bind,
      Measure.lintegral_bind η.aemeasurable hkl_meas.aemeasurable]
  have hintG : ∫⁻ z, G z ∂ρZ = mutualInfoRV fZ fY P := by
    rw [mutualInfoRV_def, map_prod_outer_eq_compProd hM,
      show P.map fZ ⊗ₘ (κ ∘ₖ (P.map (fun ω ↦ (fZ ω, fX ω))).condKernel) = ρZ ⊗ₘ (κ ∘ₖ η) from rfl,
      ← channelMutualInfo_def, channelMutualInfo_eq_lintegral_klDiv ρZ (κ ∘ₖ η), hcomp_outer]
  have hG_fin : ∫⁻ z, G z ∂ρZ ≠ ∞ := hintG.symm ▸ (heq.symm ▸ hfin)
  have hFG_meas : Measurable fun z ↦ F z - G z := hF_meas.sub hG_meas
  have hae_sub : ∀ᵐ z ∂ρZ, F z - G z = 0 := (lintegral_eq_zero_iff hFG_meas).1 <| by
    rw [lintegral_sub hG_meas hG_fin (Eventually.of_forall hGF), hintF, hintG, heq, tsub_self]
  have hae_cmi : ∀ᵐ z ∂ρZ, channelMutualInfo (η z) κ = 0 := by
    filter_upwards [hae_sub, ae_lt_top hG_meas hG_fin] with z hz_sub hz_lt
    have h0 := le_antisymm (tsub_eq_zero_iff_le.1 hz_sub) (hGF z) ▸ hpt z
    nth_rw 2 [← zero_add (G z)] at h0
    exact (ENNReal.add_left_inj hz_lt.ne).1 h0
  let he := measurableEmbedding_embeddingReal X
  let φ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.arctan (embeddingReal X x) + 2)
  have hφ_meas : Measurable φ := ENNReal.measurable_ofReal.comp
    ((Real.continuous_arctan.measurable.comp he.measurable).add measurable_const)
  have htan_meas : Measurable Real.tan := by
    rw [show Real.tan = fun x ↦ Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  have hint_φ_meas : Measurable fun z : Z ↦ ∫⁻ x, φ x ∂(η z) :=
    Measurable.lintegral_kernel_prod_right
      (f := fun (_ : Z) (x : X) ↦ φ x) (hφ_meas.comp measurable_snd)
  let g : Z → X := fun z ↦ he.invFun (Real.tan ((∫⁻ x, φ x ∂(η z)).toReal - 2))
  have hg_meas : Measurable g :=
    he.measurable_invFun.comp (htan_meas.comp (hint_φ_meas.ennreal_toReal.sub measurable_const))
  have hg_dirac : ∀ x₀ : X, he.invFun (Real.tan ((∫⁻ x, φ x ∂Measure.dirac x₀).toReal - 2)) =
      x₀ := fun x₀ ↦ by
    have hpos : 0 ≤ Real.arctan (embeddingReal X x₀) + 2 := by
      linarith [Real.neg_pi_div_two_lt_arctan (embeddingReal X x₀), Real.pi_le_four]
    rw [lintegral_dirac' x₀ hφ_meas]
    simp only [φ, ENNReal.toReal_ofReal hpos, add_sub_cancel_right, Real.tan_arctan]
    exact he.leftInverse_invFun x₀
  have hae_dirac : ∀ᵐ z ∂ρZ, η z = Measure.dirac (g z) := by
    filter_upwards [hae_cmi] with z hz
    have hae_κ : ∀ᵐ x ∂(η z), κ x = κ ∘ₘ η z := channelMutualInfo_eq_zero_iff_ae_eq.1 hz
    have : NeBot (ae (η z)) := ae_neBot.2 (IsProbabilityMeasure.ne_zero (η z))
    obtain ⟨x₀, hx₀⟩ := hae_κ.exists
    have hηz : η z = Measure.dirac x₀ :=
      eq_dirac_of_ae_eq_const
        (hae_κ.mono fun x hx ↦ isInjectiveChannel_iff.1 hInj (hx.trans hx₀.symm))
    have hgz : g z = x₀ := by simp only [g, hηz, hg_dirac]
    rw [hηz, hgz]
  let bad : Set (Z × X) := {p | p.2 ≠ g p.1}
  have hbad_meas : MeasurableSet bad := by
    have heq_set : {p : Z × X | p.2 = g p.1} =
        {p : Z × X | embeddingReal X p.2 = embeddingReal X (g p.1)} := by
      ext p; exact ⟨fun h ↦ congrArg (embeddingReal X) h, fun h ↦ he.injective h⟩
    rw [show bad = {p : Z × X | p.2 = g p.1}ᶜ by ext; simp [bad], heq_set]
    exact (measurableSet_eq_fun (he.measurable.comp measurable_snd)
      (he.measurable.comp (hg_meas.comp measurable_fst))).compl
  have hbad_zero : ρZX bad = 0 := by
    rw [← hdis, Measure.compProd_apply hbad_meas]
    refine lintegral_eq_zero_of_ae_eq_zero (hae_dirac.mono fun z hz ↦ ?_)
    change η z (Prod.mk z ⁻¹' bad) = 0
    rw [hz, Measure.dirac_apply' (g z) (measurable_prodMk_left hbad_meas)]; simp [bad]
  refine ⟨g, hg_meas, ?_⟩
  change ∀ᵐ ω ∂P, fX ω = g (fZ ω)
  rw [ae_iff, show {ω : Ω | ¬ fX ω = g (fZ ω)} = (fun ω ↦ (fZ ω, fX ω)) ⁻¹' bad from rfl,
    ← Measure.map_apply_of_aemeasurable (hfZ.prodMk hfX) hbad_meas]; exact hbad_zero

/-- Unconstrained-capacity variant of `exists_eq_comp_ae_of_mutualInfoRV_eq`: finiteness
$I(X; Y) < \infty$ follows from `channelCapacity κ ≠ ∞`. -/
theorem exists_eq_comp_ae_of_mutualInfoRV_eq_of_channelCapacity_ne_top
    [StandardBorelSpace X] [MeasurableSpace.CountableOrCountablyGenerated (Z × X) Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Kernel X Y} [IsMarkovKernel κ]
    {fZ : Ω → Z} {fX : Ω → X} {fY : Ω → Y} (hM : IsChannelMarkovChain P κ fZ fX fY)
    (hInj : IsInjectiveChannel κ) (hcap : channelCapacity κ ≠ ∞)
    (heq : mutualInfoRV fZ fY P = mutualInfoRV fX fY P) :
    ∃ g : Z → X, Measurable g ∧ fX =ᵐ[P] g ∘ fZ :=
  have : IsProbabilityMeasure (P.map fX) :=
    (Measure.isProbabilityMeasure_map_iff (isChannelMarkovChain_iff.1 hM).2.1).2 inferInstance
  exists_eq_comp_ae_of_mutualInfoRV_eq hM hInj (hM.mutualInfoRV_right_eq ▸
    ne_top_of_le_ne_top hcap (channelMutualInfo_le_channelCapacity κ (P.map fX))) heq

/-- Constrained-capacity variant of `exists_eq_comp_ae_of_mutualInfoRV_eq`: finiteness
$I(X; Y) < \infty$ follows from $P.\mathrm{map}\,f_X \in S$ and
`constrainedChannelCapacity S κ ≠ ∞`. -/
theorem exists_eq_comp_ae_of_mutualInfoRV_eq_of_constrainedCapacity_ne_top
    [StandardBorelSpace X] [MeasurableSpace.CountableOrCountablyGenerated (Z × X) Y]
    {S : Set (Measure X)} {P : Measure Ω} [IsProbabilityMeasure P] {κ : Kernel X Y}
    [IsMarkovKernel κ] {fZ : Ω → Z} {fX : Ω → X} {fY : Ω → Y}
    (hM : IsChannelMarkovChain P κ fZ fX fY) (hInj : IsInjectiveChannel κ)
    (hmem : P.map fX ∈ S) (hcap : constrainedChannelCapacity S κ ≠ ∞)
    (heq : mutualInfoRV fZ fY P = mutualInfoRV fX fY P) :
    ∃ g : Z → X, Measurable g ∧ fX =ᵐ[P] g ∘ fZ :=
  have : IsProbabilityMeasure (P.map fX) :=
    (Measure.isProbabilityMeasure_map_iff (isChannelMarkovChain_iff.1 hM).2.1).2 inferInstance
  exists_eq_comp_ae_of_mutualInfoRV_eq hM hInj (hM.mutualInfoRV_right_eq ▸
    ne_top_of_le_ne_top hcap (channelMutualInfo_le_constrainedChannelCapacity κ hmem)) heq

/-- Finite-input specialization of `exists_eq_comp_ae_of_mutualInfoRV_eq`: both
`StandardBorelSpace X` and finiteness $I(X; Y) < \infty$ hold automatically on any finite
discrete input alphabet $X$. -/
theorem exists_eq_comp_ae_of_mutualInfoRV_eq_fintype [Finite X] [DiscreteMeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated (Z × X) Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Kernel X Y} [IsMarkovKernel κ]
    {fZ : Ω → Z} {fX : Ω → X} {fY : Ω → Y} (hM : IsChannelMarkovChain P κ fZ fX fY)
    (hInj : IsInjectiveChannel κ) (heq : mutualInfoRV fZ fY P = mutualInfoRV fX fY P) :
    ∃ g : Z → X, Measurable g ∧ fX =ᵐ[P] g ∘ fZ :=
  exists_eq_comp_ae_of_mutualInfoRV_eq_of_channelCapacity_ne_top hM hInj
    (channelCapacity_ne_top κ) heq

/-- **Lemma 2 (`\label{lm:ch_identif}`, Markov independence recovery across law-identifiable
channels)**: if $(f_Z, f_X, f_Y)$ forms a channel Markov chain $Z - X - Y$ across a
law-identifiable Markov channel $\kappa$ with $X$ standard Borel and $f_Y \perp f_Z$, then
$f_X \perp f_Z$. -/
theorem indepFun_left_of_indepFun_right_of_isLawIdentifiableChannel
    [StandardBorelSpace X] [MeasurableSpace.CountableOrCountablyGenerated Z Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Kernel X Y} [IsMarkovKernel κ]
    {fZ : Ω → Z} {fX : Ω → X} {fY : Ω → Y} (hM : IsChannelMarkovChain P κ fZ fX fY)
    (hId : IsLawIdentifiableChannel κ) (hind : fY ⟂ᵢ[P] fZ) : fX ⟂ᵢ[P] fZ := by
  by_cases hX : IsEmpty X
  · have : IsEmpty Ω := Function.isEmpty fX
    exfalso; exact IsProbabilityMeasure.ne_zero P (Subsingleton.elim _ _)
  rw [not_isEmpty_iff] at hX
  obtain ⟨hfZ, hfX, hfY, _⟩ := isChannelMarkovChain_iff.1 hM
  let ρZ : Measure Z := P.map fZ
  let ρZX : Measure (Z × X) := P.map (fun ω ↦ (fZ ω, fX ω))
  have : IsProbabilityMeasure ρZ := (Measure.isProbabilityMeasure_map_iff hfZ).2 inferInstance
  have : IsProbabilityMeasure ρZX :=
    (Measure.isProbabilityMeasure_map_iff (hfZ.prodMk hfX)).2 inferInstance
  have hX_prob : IsProbabilityMeasure (P.map fX) :=
    (Measure.isProbabilityMeasure_map_iff hfX).2 inferInstance
  let η : Kernel Z X := ρZX.condKernel
  have hdis : ρZ ⊗ₘ η = ρZX := by
    dsimp [ρZ, ρZX, η]; rw [← Measure.fst_map_prodMk₀ hfZ hfX]; exact Measure.disintegrate _ _
  have hZY_indep : P.map (fun ω ↦ (fZ ω, fY ω)) = ρZ ⊗ₘ Kernel.const Z (κ ∘ₘ P.map fX) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hfZ hfY).1 hind.symm, hM.map_right,
      Measure.compProd_const]
  have hae_η : η =ᵐ[ρZ] Kernel.const Z (P.map fX) := by
    filter_upwards [Kernel.ae_eq_of_compProd_eq
      ((map_prod_outer_eq_compProd hM).symm.trans hZY_indep)] with z hz
    rw [Kernel.comp_apply, Kernel.const_apply] at hz
    exact isLawIdentifiableChannel_iff.1 hId inferInstance hX_prob hz
  refine ((indepFun_iff_map_prod_eq_prod_map_map hfZ hfX).2 ?_).symm
  change ρZX = ρZ.prod (P.map fX)
  rw [← hdis, Measure.compProd_congr hae_η, Measure.compProd_const]

/-- **Lemma 2 (`\label{lm:ch_identif}`, finite-input input-identifiable specialization)**: on any
finite discrete input space $X$ (without standard Borel or countably generated assumptions on
$\Omega$, $Z$, or $Y$), if $(f_Z, f_X, f_Y)$ forms a channel Markov chain $Z - X - Y$ across an
input-identifiable Markov channel $\kappa$ and $f_Y \perp f_Z$, then $f_X \perp f_Z$. -/
theorem indepFun_left_of_indepFun_right_of_isInputIdentifiableChannel [Finite X]
    [DiscreteMeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Kernel X Y} [IsMarkovKernel κ] {fZ : Ω → Z} {fX : Ω → X} {fY : Ω → Y}
    (hM : IsChannelMarkovChain P κ fZ fX fY) (hId : IsInputIdentifiableChannel κ)
    (hind : fY ⟂ᵢ[P] fZ) : fX ⟂ᵢ[P] fZ := by
  cases nonempty_fintype X
  classical
  obtain ⟨hfZ, hfX, hfY, htriple⟩ := isChannelMarkovChain_iff.1 hM
  rw [isInputIdentifiableChannel_iff, Fintype.linearIndependent_iff] at hId
  have : IsProbabilityMeasure (P.map fZ) :=
    (Measure.isProbabilityMeasure_map_iff hfZ).2 inferInstance
  have : IsProbabilityMeasure (P.map fX) :=
    (Measure.isProbabilityMeasure_map_iff hfX).2 inferInstance
  have : IsProbabilityMeasure (P.map (fun ω ↦ (fZ ω, fX ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hfZ.prodMk hfX)).2 inferInstance
  let κ₂ : Kernel (Z × X) Y := κ.comap Prod.snd measurable_snd
  have hZY_eq : ∀ {A : Set Z} {B : Set Y}, MeasurableSet A → MeasurableSet B →
      (P.map (fun ω ↦ (fZ ω, fY ω))).real (A ×ˢ B) =
        ∑ x : X, (P.map (fun ω ↦ (fZ ω, fX ω))).real (A ×ˢ {x}) * (κ x).real B := by
    intro A B hA hB
    let proj : (Z × X) × Y → Z × Y := fun q ↦ (q.1.1, q.2)
    have hproj : Measurable proj := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    rw [Measure.real, map_ZY_eq_map_triple_aux hfZ hfX hfY, htriple]
    change (((P.map (fun ω ↦ (fZ ω, fX ω)) ⊗ₘ κ₂).map proj)
      (A ×ˢ B)).toReal = _
    rw [Measure.map_apply hproj (hA.prod hB),
      show proj ⁻¹' (A ×ˢ B) = (A ×ˢ Set.univ) ×ˢ B by ext ⟨⟨_, _⟩, _⟩; simp [proj],
      Measure.compProd_apply_prod (hA.prod MeasurableSet.univ) hB]
    have hdisj : Pairwise fun x₁ x₂ : X ↦ Disjoint (A ×ˢ ({x₁} : Set X)) (A ×ˢ {x₂}) :=
      fun _ _ hne ↦ Set.disjoint_left.2 fun _ hp₁ hp₂ ↦
        hne ((Set.mem_singleton_iff.1 hp₁.2).symm.trans (Set.mem_singleton_iff.1 hp₂.2))
    rw [show (A ×ˢ (Set.univ : Set X)) = ⋃ x : X, A ×ˢ ({x} : Set X) by ext ⟨_, _⟩; simp,
      lintegral_iUnion (fun x ↦ hA.prod (measurableSet_singleton x)) hdisj, tsum_fintype]
    have hterm (x : X) : (∫⁻ p in A ×ˢ ({x} : Set X), κ₂ p B ∂P.map (fun ω ↦ (fZ ω, fX ω))) =
        (P.map (fun ω ↦ (fZ ω, fX ω))) (A ×ˢ {x}) * κ x B := by
      rw [setLIntegral_congr_fun (hA.prod (measurableSet_singleton x)) (g := fun _ ↦ κ x B)
        fun p hp ↦ by simp only [κ₂, Kernel.comap_apply, Set.mem_singleton_iff.1 hp.2],
        setLIntegral_const, mul_comm]
    simp_rw [hterm]
    rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [ENNReal.toReal_mul, Measure.real, Measure.real]
  have hY_sum {B : Set Y} (hB : MeasurableSet B) :
      (P.map fY).real B = ∑ x : X, (P.map fX).real {x} * (κ x).real B := by
    rw [hM.map_right, Measure.real, Measure.bind_apply hB κ.aemeasurable, lintegral_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [ENNReal.toReal_mul, mul_comm, Measure.real, Measure.real]
  have hrect_singleton {A : Set Z} (hA : MeasurableSet A) (x : X) :
      (P.map (fun ω ↦ (fZ ω, fX ω))) (A ×ˢ {x}) = (P.map fZ) A * (P.map fX) {x} := by
    have hlin : ∑ x' : X, ((P.map (fun ω ↦ (fZ ω, fX ω))).real (A ×ˢ {x'}) -
        (P.map fZ).real A * (P.map fX).real {x'}) •
        (fun B : {B : Set Y // MeasurableSet B} ↦ (κ x').real B.1) = 0 := by
      ext ⟨B, hB⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
        Finset.sum_sub_distrib, ← hZY_eq hA hB]
      simp_rw [mul_assoc, ← Finset.mul_sum, ← hY_sum hB]
      rw [(indepFun_iff_map_prod_eq_prod_map_map hfZ hfY).1 hind.symm, Measure.real,
        Measure.prod_prod, ENNReal.toReal_mul, Measure.real, Measure.real, sub_self]
    have hreal_eq : (P.map (fun ω ↦ (fZ ω, fX ω))).real (A ×ˢ {x}) =
        (P.map fZ).real A * (P.map fX).real {x} := sub_eq_zero.1 (hId _ hlin x)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (P.map (fun ω ↦ (fZ ω, fX ω))) (A ×ˢ {x})),
      ← Measure.real, hreal_eq, ENNReal.ofReal_mul measureReal_nonneg, Measure.real, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine ((indepFun_iff_map_prod_eq_prod_map_map hfZ hfX).2
    (Measure.ext_prod fun {A S} hA _ ↦ ?_)).symm
  let T : X → Set (Z × X) := fun x ↦ if x ∈ S then A ×ˢ ({x} : Set X) else ∅
  have hT_meas (x : X) : MeasurableSet (T x) := by
    by_cases hx : x ∈ S <;> simp [T, hx, hA.prod (measurableSet_singleton x)]
  have hT_disj : Pairwise fun x₁ x₂ : X ↦ Disjoint (T x₁) (T x₂) := fun x₁ x₂ hne ↦ by
    dsimp [T]; split_ifs with h₁ h₂
    · exact Set.disjoint_left.2 fun _ hp₁ hp₂ ↦
        hne ((Set.mem_singleton_iff.1 hp₁.2).symm.trans (Set.mem_singleton_iff.1 hp₂.2))
    all_goals simp
  have hAS : A ×ˢ S = ⋃ x : X, T x := by ext ⟨z, x⟩; dsimp [T]; by_cases hx : x ∈ S <;> simp [hx]
  rw [Measure.prod_prod, hAS, measure_iUnion hT_disj hT_meas, tsum_fintype,
    measure_fintype_eq_sum_aux (P.map fX) S, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    dsimp [T]; by_cases hx : x ∈ S <;> simp [hx, hrect_singleton hA x]

end ChannelMarkovChain

end Papers.arxiv_2606_09698
