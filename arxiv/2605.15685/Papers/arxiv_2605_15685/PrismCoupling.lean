module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiki Yamada, "Forman--Ricci Curvature on
   Contact-Sequence Temporal Networks via Spatiotemporal Prism Complexes", arXiv:2605.15685,
   https://arxiv.org/abs/2605.15685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15685.ContactPrism
public import Papers.arxiv_2605_15685.WeightedForman

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prism-Origin Curvature Coupling Decomposition for Spatial Edges

Formalization of the prism-origin `2`-coface and parallel-edge sets (`cof₂Prism`, `parallelPrism`),
the prism-coupling curvature decomposition separating intra-snapshot and
prism-origin contributions to the Forman–Ricci curvature of any spatial edge, and the unconditional
uniform-weight curvature difference identity, from Taiki Yamada,
*Forman--Ricci Curvature on Contact-Sequence Temporal Networks via Spatiotemporal Prism Complexes*
(`arXiv:2605.15685`), under standard Lean axioms.

## Main declarations

- `cof₂Prism`, `cof₂Prism_def`, `mem_cof₂Prism`.
- `parallelPrism`, `parallelPrism_def`, `mem_parallelPrism`.
- `omegaPrism`, `omegaPrism_def`, `omegaPrism_eq_sum`.
- `deltaPrism`, `deltaPrism_def`.
- `mem_spacetimeFlagComplex_of_forall_snd_eq`, `notMem_spacetimeFlagComplex_of_mem_cof₂`.
- `formanCurvature_spacetimeFlagComplex_eq_spatialFlagComplex`.
- `formanCurvature_spatialEdge_eq_add_deltaPrism`,
  `formanCurvature_spacetimeEdge_eq_add_deltaPrism`,
  `formanCurvature_spatialEdge_sub_eq_card_sub`.

## Source correspondence

- `main.tex`:
  - Prism-origin sets and coupling decomposition: `cof₂Prism`, `parallelPrism`,
    `omegaPrism`, `deltaPrism`, `formanCurvature_spatialEdge_eq_add_deltaPrism`,
    `formanCurvature_spacetimeEdge_eq_add_deltaPrism`.
  - Unconditional uniform-weight difference (`\label{eq:monotonicity_main}`, first equality):
    `formanCurvature_spatialEdge_sub_eq_card_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_15685

open PreAbstractSimplicialComplex ContactSequence

/-! ### Prism-origin coface and parallel sets and coupling quantities -/

section PrismCouplingDefs

variable {V : Type*} [LinearOrder V]

/-- Finite set of prism-origin `2`-cofaces of the spatial edge `e` embedded at time `t` in
`C.spatiotemporalPrismComplex K` lying outside `C.spacetimeFlagComplex t`. -/
noncomputable def cof₂Prism (C : ContactSequence V) (K : ℕ) (t : ℝ) (e : Finset V) :
    Finset (Finset (V × ℝ)) := by
  classical
  exact (cof₂Finset (C.spatiotemporalPrismComplex K)
    (C.finite_faces_spatiotemporalPrismComplex K) (e.image (fun x ↦ (x, t)))).filter
    (fun T ↦ T ∉ C.spacetimeFlagComplex t)

/-- Definitional equation for `cof₂Prism`. -/
lemma cof₂Prism_def (C : ContactSequence V) (K : ℕ) (t : ℝ) (e : Finset V) :
    cof₂Prism C K t e = by
      classical
      exact (cof₂Finset (C.spatiotemporalPrismComplex K)
        (C.finite_faces_spatiotemporalPrismComplex K) (e.image (fun x ↦ (x, t)))).filter
        (fun T ↦ T ∉ C.spacetimeFlagComplex t) :=
  (rfl)

/-- Membership characterization for `cof₂Prism`. -/
@[simp, grind =]
theorem mem_cof₂Prism {C : ContactSequence V} {K : ℕ} {t : ℝ} {e : Finset V}
    {T : Finset (V × ℝ)} :
    T ∈ cof₂Prism C K t e ↔
      T ∈ C.spatiotemporalPrismComplex K ∧ e.image (fun x ↦ (x, t)) ⊂ T ∧ T.card = 3 ∧
        T ∉ C.spacetimeFlagComplex t := by
  classical
  change T ∈ (cof₂Finset (C.spatiotemporalPrismComplex K)
    (C.finite_faces_spatiotemporalPrismComplex K) (e.image (fun x ↦ (x, t)))).filter
    (fun T ↦ T ∉ C.spacetimeFlagComplex t) ↔ _
  simp only [Finset.mem_filter, mem_cof₂Finset]
  exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, h4⟩⟩

/-- Finite set of prism-origin parallel `1`-simplices of the spatial edge `e` embedded at time
`t` in `C.spatiotemporalPrismComplex K` lying outside `C.spacetimeFlagComplex t`. -/
noncomputable def parallelPrism (C : ContactSequence V) (K : ℕ) (t : ℝ) (e : Finset V) :
    Finset (Finset (V × ℝ)) := by
  classical
  exact (parallelFinset (C.spatiotemporalPrismComplex K)
    (C.finite_faces_spatiotemporalPrismComplex K) (e.image (fun x ↦ (x, t)))).filter
    (fun e' ↦ e' ∉ C.spacetimeFlagComplex t)

/-- Definitional equation for `parallelPrism`. -/
lemma parallelPrism_def (C : ContactSequence V) (K : ℕ) (t : ℝ) (e : Finset V) :
    parallelPrism C K t e = by
      classical
      exact (parallelFinset (C.spatiotemporalPrismComplex K)
        (C.finite_faces_spatiotemporalPrismComplex K) (e.image (fun x ↦ (x, t)))).filter
        (fun e' ↦ e' ∉ C.spacetimeFlagComplex t) :=
  (rfl)

/-- Membership characterization for `parallelPrism`. -/
@[simp, grind =]
theorem mem_parallelPrism {C : ContactSequence V} {K : ℕ} {t : ℝ} {e : Finset V}
    {e' : Finset (V × ℝ)} :
    e' ∈ parallelPrism C K t e ↔
      IsParallel (C.spatiotemporalPrismComplex K) (e.image (fun x ↦ (x, t))) e' ∧
        e' ∉ C.spacetimeFlagComplex t := by
  classical
  change e' ∈ (parallelFinset (C.spatiotemporalPrismComplex K)
    (C.finite_faces_spatiotemporalPrismComplex K) (e.image (fun x ↦ (x, t)))).filter
    (fun e' ↦ e' ∉ C.spacetimeFlagComplex t) ↔ _
  simp only [Finset.mem_filter, mem_parallelFinset]

/-- Prism-origin parallel-edge sum $\Omega(e^{(k)})$ normalized by the edge-weight geometric
means. -/
noncomputable def omegaPrism (C : ContactSequence V) (K : ℕ) (w : Finset (V × ℝ) → ℝ)
    (t : ℝ) (e : Finset V) : ℝ := by
  classical
  exact if hV : Nonempty V then
    have : Nonempty (V × ℝ) := ⟨(hV.some, t)⟩
    ∑ e' ∈ parallelPrism C K t e,
      w {sharedVertex (e.image (fun x ↦ (x, t))) e'} /
        Real.sqrt (w (e.image (fun x ↦ (x, t))) * w e')
  else 0

/-- Definitional equation for `omegaPrism`. -/
lemma omegaPrism_def (C : ContactSequence V) (K : ℕ) (w : Finset (V × ℝ) → ℝ)
    (t : ℝ) (e : Finset V) :
    omegaPrism C K w t e = by
      classical
      exact if hV : Nonempty V then
        have : Nonempty (V × ℝ) := ⟨(hV.some, t)⟩
        ∑ e' ∈ parallelPrism C K t e,
          w {sharedVertex (e.image (fun x ↦ (x, t))) e'} /
            Real.sqrt (w (e.image (fun x ↦ (x, t))) * w e')
      else 0 :=
  (rfl)

/-- Evaluation of `omegaPrism` as a finite sum over `parallelPrism` when `V` is nonempty. -/
theorem omegaPrism_eq_sum [Nonempty V] (C : ContactSequence V) (K : ℕ)
    (w : Finset (V × ℝ) → ℝ) (t : ℝ) (e : Finset V) :
    omegaPrism C K w t e =
      ∑ e' ∈ parallelPrism C K t e,
        w {sharedVertex (e.image (fun x ↦ (x, t))) e'} /
          Real.sqrt (w (e.image (fun x ↦ (x, t))) * w e') := by
  classical
  change (if hV : Nonempty V then
    have : Nonempty (V × ℝ) := ⟨(hV.some, t)⟩
    ∑ e' ∈ parallelPrism C K t e,
      w {sharedVertex (e.image (fun x ↦ (x, t))) e'} /
        Real.sqrt (w (e.image (fun x ↦ (x, t))) * w e')
    else 0) = _
  rw [dite_eq_left ‹Nonempty V›]

/-- Prism correction term $\Delta_{\mathrm{prism}}(e^{(k)})$ splitting the spatiotemporal Forman
curvature from the static snapshot Forman curvature. -/
noncomputable def deltaPrism (C : ContactSequence V) (K : ℕ) (w : Finset (V × ℝ) → ℝ)
    (t : ℝ) (e : Finset V) : ℝ :=
  w (e.image (fun x ↦ (x, t))) *
      (∑ T ∈ cof₂Prism C K t e, w (e.image (fun x ↦ (x, t))) / w T) -
    w (e.image (fun x ↦ (x, t))) * omegaPrism C K w t e

/-- Definitional equation for `deltaPrism`. -/
lemma deltaPrism_def (C : ContactSequence V) (K : ℕ) (w : Finset (V × ℝ) → ℝ)
    (t : ℝ) (e : Finset V) :
    deltaPrism C K w t e =
      w (e.image (fun x ↦ (x, t))) *
          (∑ T ∈ cof₂Prism C K t e, w (e.image (fun x ↦ (x, t))) / w T) -
        w (e.image (fun x ↦ (x, t))) * omegaPrism C K w t e :=
  (rfl)

end PrismCouplingDefs

/-! ### Structural separation between snapshot slices and prism faces -/

section SliceSeparation

variable {V : Type*} [LinearOrder V]

omit [LinearOrder V] in
private lemma prodMk_snd_inj (t : ℝ) : Function.Injective (fun x : V ↦ (x, t)) :=
  fun _ _ h ↦ (Prod.ext_iff.mp h).1

private lemma image_prodMk_fst (σ : Finset V) (t : ℝ) :
    (σ.image (fun x ↦ (x, t))).image Prod.fst = σ := by
  ext x; simp

private lemma image_fst_prodMk_of_forall {τ : Finset (V × ℝ)} {t : ℝ}
    (hsnd : ∀ p ∈ τ, p.2 = t) :
    (τ.image Prod.fst).image (fun x ↦ (x, t)) = τ := by
  ext ⟨x, s⟩
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨⟨z, r⟩, hzr, rfl⟩, hxy⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    exact (hsnd (z, r) hzr) ▸ hzr
  · intro hxs
    exact ⟨x, ⟨(x, s), hxs, rfl⟩, Prod.ext rfl (hsnd (x, s) hxs).symm⟩

private lemma card_image_fst_of_forall {τ : Finset (V × ℝ)} {t : ℝ}
    (hsnd : ∀ p ∈ τ, p.2 = t) :
    (τ.image Prod.fst).card = τ.card := by
  conv_rhs => rw [← image_fst_prodMk_of_forall hsnd]
  exact (Finset.card_image_of_injective _ (prodMk_snd_inj t)).symm

private lemma mem_spacetimeFlag_image {C : ContactSequence V} {t : ℝ} {σ : Finset V}
    (hσ : σ ∈ C.spatialFlagComplex t) :
    σ.image (fun x ↦ (x, t)) ∈ C.spacetimeFlagComplex t := by
  rw [mem_spacetimeFlagComplex_iff, image_prodMk_fst]
  exact ⟨hσ, fun p hp ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp; rfl⟩

/-- A simplex of `C.spatiotemporalPrismComplex K` whose vertices all lie at time `t` belongs to
the static snapshot `C.spacetimeFlagComplex t`. -/
theorem mem_spacetimeFlagComplex_of_forall_snd_eq {C : ContactSequence V} {K : ℕ} {t : ℝ}
    {τ : Finset (V × ℝ)} (hτ : τ ∈ C.spatiotemporalPrismComplex K)
    (hsnd : ∀ p ∈ τ, p.2 = t) : τ ∈ C.spacetimeFlagComplex t := by
  rcases mem_spatiotemporalPrismComplex_iff.mp hτ with ⟨s, _, hτs⟩ | ⟨⟨t₁, t₂⟩, _, hτp⟩
  · have hfst := (mem_spacetimeFlagComplex_iff.mp hτs).1
    obtain ⟨p, hp⟩ := Finset.image_nonempty.mp (mem_spatialFlagComplex_iff.mp hfst).1
    have hst : s = t := ((mem_spacetimeFlagComplex_iff.mp hτs).2 p hp).symm.trans (hsnd p hp)
    exact hst ▸ hτs
  · obtain ⟨σ, hσ, hτh⟩ := mem_prismStack_iff.mp hτp
    obtain ⟨hne, _⟩ := mem_hatcherPrism_iff.mp hτh
    have ⟨p, hp⟩ := hne
    have hsub := fst_image_subset_of_mem_hatcherPrism hτh
    have ht_eq : t = t₁ ∨ t = t₂ :=
      (snd_subset_pair_of_mem_hatcherPrism hτh hp).imp
        (fun h ↦ (hsnd p hp).symm.trans h) (fun h ↦ (hsnd p hp).symm.trans h)
    refine mem_spacetimeFlagComplex_iff.mpr ⟨?_, hsnd⟩
    rcases ht_eq with rfl | rfl
    · exact ((C.spatialFlagComplex t).isRelLowerSet_faces (mem_inf.mp hσ).1).2 hsub
        (Finset.Nonempty.image hne Prod.fst)
    · exact ((C.spatialFlagComplex t).isRelLowerSet_faces (mem_inf.mp hσ).2).2 hsub
        (Finset.Nonempty.image hne Prod.fst)

/-- Any `2`-coface of `e.image (fun x ↦ (x, t))` in `C.spatiotemporalPrismComplex K` lying
outside `C.spacetimeFlagComplex t` cannot contain a distinct spatial `1`-simplex at time `t`. -/
theorem notMem_spacetimeFlagComplex_of_mem_cof₂ {C : ContactSequence V} {K : ℕ} {t : ℝ}
    {e : Finset V} {T e' : Finset (V × ℝ)} (he : e.card = 2)
    (hT : T ∈ cof₂Finset (C.spatiotemporalPrismComplex K)
      (C.finite_faces_spatiotemporalPrismComplex K) (e.image (fun x ↦ (x, t))))
    (hnot : T ∉ C.spacetimeFlagComplex t) (he' : e' ∈ C.spacetimeFlagComplex t)
    (he'2 : e'.card = 2) (hne : e' ≠ e.image (fun x ↦ (x, t))) : ¬ (e' ⊂ T) := by
  intro hsub
  rw [mem_cof₂Finset] at hT
  have hest2 : (e.image (fun x ↦ (x, t))).card = 2 := by
    rw [Finset.card_image_of_injective _ (prodMk_snd_inj t), he]
  have hunion_sub : e.image (fun x ↦ (x, t)) ∪ e' ⊆ T :=
    Finset.union_subset hT.2.1.subset hsub.subset
  have hssub : e.image (fun x ↦ (x, t)) ⊂ e.image (fun x ↦ (x, t)) ∪ e' := by
    rw [Finset.ssubset_iff_subset_ne]
    exact ⟨Finset.subset_union_left, fun heq ↦ hne
      (Finset.eq_of_subset_of_card_le (heq ▸ Finset.subset_union_right) (by omega))⟩
  have hcard_lt : 2 < (e.image (fun x ↦ (x, t)) ∪ e').card :=
    hest2 ▸ Finset.card_lt_card hssub
  have hTeq := Finset.eq_of_subset_of_card_le hunion_sub (by omega)
  apply hnot
  refine mem_spacetimeFlagComplex_of_forall_snd_eq hT.1 fun p hp ↦ ?_
  rw [← hTeq, Finset.mem_union] at hp
  rcases hp with hp | hp
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp; rfl
  · exact (mem_spacetimeFlagComplex_iff.mp he').2 p hp

private lemma cof₂_filter_spacetimeFlag_eq {C : ContactSequence V} (K : ℕ) (t : ℝ)
    (e : Finset V) (p : Finset (V × ℝ) → Prop) [DecidablePred p]
    (hp : ∀ T, p T ↔ T ∈ C.spacetimeFlagComplex t) :
    (cof₂Finset (C.spatiotemporalPrismComplex K)
      (C.finite_faces_spatiotemporalPrismComplex K) (e.image (fun x ↦ (x, t)))).filter p =
      (cof₂Finset (C.spatialFlagComplex t) (C.finite_faces_spatialFlagComplex t) e).image
        (fun T₀ ↦ T₀.image (fun x ↦ (x, t))) := by
  ext T
  simp only [Finset.mem_filter, mem_cof₂Finset, Finset.mem_image, hp]
  constructor
  · rintro ⟨⟨_, heT, hT3⟩, hTst⟩
    have hsnd := (mem_spacetimeFlagComplex_iff.mp hTst).2
    refine ⟨T.image Prod.fst, ⟨(mem_spacetimeFlagComplex_iff.mp hTst).1, ?_, ?_⟩,
      image_fst_prodMk_of_forall hsnd⟩
    · rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx ↦ Finset.mem_image.mpr ⟨(x, t), heT.subset (Finset.mem_image_of_mem _ hx),
          rfl⟩, fun heq ↦ heT.ne ?_⟩
      rw [← image_fst_prodMk_of_forall hsnd, ← heq]
    · rw [card_image_fst_of_forall hsnd, hT3]
  · rintro ⟨T₀, ⟨hT₀, heT₀, hT₀3⟩, rfl⟩
    have hTst := mem_spacetimeFlag_image hT₀
    refine ⟨⟨C.spacetimeFlagComplex_le_spatiotemporalPrismComplex K t hTst, ?_, ?_⟩, hTst⟩
    · rw [Finset.ssubset_iff_subset_ne]
      exact ⟨Finset.image_subset_image heT₀.subset,
        fun heq ↦ heT₀.ne (Finset.image_injective (prodMk_snd_inj t) heq)⟩
    · rw [Finset.card_image_of_injective _ (prodMk_snd_inj t), hT₀3]

private lemma parallel_filter_spacetimeFlag_eq {C : ContactSequence V} (K : ℕ) {t : ℝ}
    {e : Finset V} (he : e ∈ C.spatialFlagComplex t) (he2 : e.card = 2)
    (p : Finset (V × ℝ) → Prop) [DecidablePred p]
    (hp : ∀ e', p e' ↔ e' ∈ C.spacetimeFlagComplex t) :
    (parallelFinset (C.spatiotemporalPrismComplex K)
      (C.finite_faces_spatiotemporalPrismComplex K) (e.image (fun x ↦ (x, t)))).filter p =
      (parallelFinset (C.spatialFlagComplex t) (C.finite_faces_spatialFlagComplex t) e).image
        (fun e₀ ↦ e₀.image (fun x ↦ (x, t))) := by
  have hest := mem_spacetimeFlag_image he
  have hest_K := C.spacetimeFlagComplex_le_spatiotemporalPrismComplex K t hest
  have hest2 : (e.image (fun x ↦ (x, t))).card = 2 := by
    rw [Finset.card_image_of_injective _ (prodMk_snd_inj t), he2]
  ext e'
  simp only [Finset.mem_filter, mem_parallelFinset, Finset.mem_image, hp]
  constructor
  · rintro ⟨hpar, he'st⟩
    have hsnd := (mem_spacetimeFlagComplex_iff.mp he'st).2
    have he'2 : e'.card = 2 := by rw [← hpar.card_eq, hest2]
    have hred := (isParallel_one_simplex_iff hest_K hpar.mem_right hest2 he'2 hpar.ne').mp hpar
    refine ⟨e'.image Prod.fst, ?_, image_fst_prodMk_of_forall hsnd⟩
    have he₀ := (mem_spacetimeFlagComplex_iff.mp he'st).1
    have he₀2 : (e'.image Prod.fst).card = 2 := by rw [card_image_fst_of_forall hsnd, he'2]
    have hne₀ : e ≠ e'.image Prod.fst := fun heq ↦ hpar.ne'
      (by rw [← image_fst_prodMk_of_forall hsnd, ← heq])
    rw [isParallel_one_simplex_iff he he₀ he2 he₀2 hne₀]
    refine ⟨?_, ?_⟩
    · obtain ⟨q, hq⟩ := hred.1
      rw [Finset.mem_inter] at hq
      obtain ⟨x, hx, hqx⟩ := Finset.mem_image.mp hq.1
      exact ⟨q.1, Finset.mem_inter.mpr ⟨(congrArg Prod.fst hqx) ▸ hx,
        Finset.mem_image_of_mem _ hq.2⟩⟩
    · rintro ⟨β, hβF, hβ3, heβ, he'β⟩
      have hTst := mem_spacetimeFlag_image hβF
      refine hred.2 ⟨β.image (fun x ↦ (x, t)),
        C.spacetimeFlagComplex_le_spatiotemporalPrismComplex K t hTst, ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (prodMk_snd_inj t), hβ3]
      · rw [Finset.ssubset_iff_subset_ne]
        exact ⟨Finset.image_subset_image heβ.subset,
          fun heq ↦ heβ.ne (Finset.image_injective (prodMk_snd_inj t) heq)⟩
      · rw [Finset.ssubset_iff_subset_ne]
        refine ⟨(image_fst_prodMk_of_forall hsnd) ▸ Finset.image_subset_image he'β.subset,
          fun heq ↦ he'β.ne ?_⟩
        rw [← image_fst_prodMk_of_forall hsnd] at heq
        exact Finset.image_injective (prodMk_snd_inj t) heq
  · rintro ⟨e₀, hpar₀, rfl⟩
    have he₀2 : e₀.card = 2 := by rw [← hpar₀.card_eq, he2]
    have hred₀ := (isParallel_one_simplex_iff he hpar₀.mem_right he2 he₀2 hpar₀.ne').mp hpar₀
    have he'st := mem_spacetimeFlag_image hpar₀.mem_right
    have he'K := C.spacetimeFlagComplex_le_spatiotemporalPrismComplex K t he'st
    have he'2 : (e₀.image (fun x ↦ (x, t))).card = 2 := by
      rw [Finset.card_image_of_injective _ (prodMk_snd_inj t), he₀2]
    have hne' : e.image (fun x ↦ (x, t)) ≠ e₀.image (fun x ↦ (x, t)) :=
      fun heq ↦ hpar₀.ne' (Finset.image_injective (prodMk_snd_inj t) heq)
    refine ⟨?_, he'st⟩
    rw [isParallel_one_simplex_iff hest_K he'K hest2 he'2 hne']
    refine ⟨?_, ?_⟩
    · obtain ⟨v, hv⟩ := hred₀.1
      rw [Finset.mem_inter] at hv
      exact ⟨(v, t), Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem _ hv.1, Finset.mem_image_of_mem _ hv.2⟩⟩
    · rintro ⟨T, hTK, hT3, heT, he'T⟩
      by_cases hTst : T ∈ C.spacetimeFlagComplex t
      · have hsnd := (mem_spacetimeFlagComplex_iff.mp hTst).2
        refine hred₀.2 ⟨T.image Prod.fst, (mem_spacetimeFlagComplex_iff.mp hTst).1, ?_, ?_, ?_⟩
        · rw [card_image_fst_of_forall hsnd, hT3]
        · rw [Finset.ssubset_iff_subset_ne]
          refine ⟨(image_prodMk_fst e t) ▸ Finset.image_subset_image heT.subset,
            fun heq ↦ heT.ne ?_⟩
          rw [← image_fst_prodMk_of_forall hsnd, ← heq]
        · rw [Finset.ssubset_iff_subset_ne]
          refine ⟨(image_prodMk_fst e₀ t) ▸ Finset.image_subset_image he'T.subset,
            fun heq ↦ he'T.ne ?_⟩
          rw [← image_fst_prodMk_of_forall hsnd, ← heq]
      · exact notMem_spacetimeFlagComplex_of_mem_cof₂ he2
          (mem_cof₂Finset.mpr ⟨hTK, heT, hT3⟩) hTst he'st he'2 hne'.symm he'T

end SliceSeparation

/-! ### Prism coupling lemma and uniform-weight curvature difference -/

section CouplingAndDifference

variable {V : Type*} [LinearOrder V]

/-- Forman–Ricci curvature of an embedded spatial edge in `C.spacetimeFlagComplex t` equals the
Forman–Ricci curvature of the underlying edge in `C.spatialFlagComplex t` with pulled-back weights.
-/
theorem formanCurvature_spacetimeFlagComplex_eq_spatialFlagComplex (C : ContactSequence V)
    (w : Finset (V × ℝ) → ℝ) {t : ℝ} {e : Finset V}
    (hw : ∀ σ ∈ C.spacetimeFlagComplex t, 0 < w σ)
    (he : e ∈ C.spatialFlagComplex t) (he2 : e.card = 2) :
    formanCurvature (C.spacetimeFlagComplex t) w (e.image (fun x ↦ (x, t))) =
      formanCurvature (C.spatialFlagComplex t) (fun σ ↦ w (σ.image (fun x ↦ (x, t)))) e := by
  classical
  have hne_V : Nonempty V := ⟨(Finset.card_pos.mp (by omega : 0 < e.card)).choose⟩
  have hne_VR : Nonempty (V × ℝ) := ⟨(hne_V.some, t)⟩
  let e_st : Finset (V × ℝ) := e.image (fun x ↦ (x, t))
  let w_sp : Finset V → ℝ := fun σ ↦ w (σ.image (fun x ↦ (x, t)))
  have hest : e_st ∈ C.spacetimeFlagComplex t := mem_spacetimeFlag_image he
  have hest2 : e_st.card = 2 := by
    rw [Finset.card_image_of_injective _ (prodMk_snd_inj t), he2]
  have hw_sp : ∀ σ ∈ C.spatialFlagComplex t, 0 < w_sp σ := fun _ hσ ↦
    hw _ (mem_spacetimeFlag_image hσ)
  rw [formanCurvature_one_simplex_eq (C.spacetimeFlagComplex t)
      (C.finite_faces_spacetimeFlagComplex t) w hw hest hest2,
    formanCurvature_one_simplex_eq (C.spatialFlagComplex t)
      (C.finite_faces_spatialFlagComplex t) w_sp hw_sp he he2]
  have hv_sum : (∑ p ∈ e_st, w {p} / w e_st) = ∑ v ∈ e, w_sp {v} / w_sp e := by
    change (∑ p ∈ e.image (fun x ↦ (x, t)), w {p} / w e_st) = _
    rw [Finset.sum_image (fun _ _ _ _ h ↦ prodMk_snd_inj t h)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [w_sp, e_st]
  have hcof_eq :
      cof₂Finset (C.spacetimeFlagComplex t) (C.finite_faces_spacetimeFlagComplex t) e_st =
        (cof₂Finset (C.spatialFlagComplex t) (C.finite_faces_spatialFlagComplex t) e).image
          (fun T₀ ↦ T₀.image (fun x ↦ (x, t))) := by
    ext T
    simp only [mem_cof₂Finset, Finset.mem_image]
    constructor
    · rintro ⟨hTst, heT, hT3⟩
      have hsnd := (mem_spacetimeFlagComplex_iff.mp hTst).2
      refine ⟨T.image Prod.fst, ⟨(mem_spacetimeFlagComplex_iff.mp hTst).1, ?_, ?_⟩,
        image_fst_prodMk_of_forall hsnd⟩
      · rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx ↦ Finset.mem_image.mpr
            ⟨(x, t), heT.subset (Finset.mem_image_of_mem _ hx), rfl⟩, fun heq ↦ heT.ne ?_⟩
        change e.image (fun x ↦ (x, t)) = T
        rw [← image_fst_prodMk_of_forall hsnd, ← heq]
      · rw [card_image_fst_of_forall hsnd, hT3]
    · rintro ⟨T₀, ⟨hT₀, heT₀, hT₀3⟩, rfl⟩
      refine ⟨mem_spacetimeFlag_image hT₀, ?_, ?_⟩
      · rw [Finset.ssubset_iff_subset_ne]
        exact ⟨Finset.image_subset_image heT₀.subset,
          fun heq ↦ heT₀.ne (Finset.image_injective (prodMk_snd_inj t) heq)⟩
      · rw [Finset.card_image_of_injective _ (prodMk_snd_inj t), hT₀3]
  have hpar_eq : parallelFinset (C.spacetimeFlagComplex t)
        (C.finite_faces_spacetimeFlagComplex t) e_st =
      (parallelFinset (C.spatialFlagComplex t) (C.finite_faces_spatialFlagComplex t) e).image
        (fun e₀ ↦ e₀.image (fun x ↦ (x, t))) := by
    ext e'
    simp only [mem_parallelFinset, Finset.mem_image]
    constructor
    · intro hpar
      have hsnd := (mem_spacetimeFlagComplex_iff.mp hpar.mem_right).2
      have he'2 : e'.card = 2 := by rw [← hpar.card_eq, hest2]
      have hred := (isParallel_one_simplex_iff hest hpar.mem_right hest2 he'2 hpar.ne').mp hpar
      have he₀ := (mem_spacetimeFlagComplex_iff.mp hpar.mem_right).1
      have he₀2 : (e'.image Prod.fst).card = 2 := by rw [card_image_fst_of_forall hsnd, he'2]
      have hne₀ : e ≠ e'.image Prod.fst := fun heq ↦ hpar.ne'
        (by change e.image (fun x ↦ (x, t)) = e'; rw [← image_fst_prodMk_of_forall hsnd, ← heq])
      refine ⟨e'.image Prod.fst, (isParallel_one_simplex_iff he he₀ he2 he₀2 hne₀).mpr ⟨?_, ?_⟩,
        image_fst_prodMk_of_forall hsnd⟩
      · obtain ⟨q, hq⟩ := hred.1; rw [Finset.mem_inter] at hq
        obtain ⟨x, hx, hqx⟩ := Finset.mem_image.mp hq.1
        exact ⟨q.1, Finset.mem_inter.mpr ⟨(congrArg Prod.fst hqx) ▸ hx,
          Finset.mem_image_of_mem _ hq.2⟩⟩
      · rintro ⟨β, hβF, hβ3, heβ, he'β⟩
        refine hred.2 ⟨β.image (fun x ↦ (x, t)), mem_spacetimeFlag_image hβF, ?_, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ (prodMk_snd_inj t), hβ3]
        · rw [Finset.ssubset_iff_subset_ne]
          exact ⟨Finset.image_subset_image heβ.subset,
            fun heq ↦ heβ.ne (Finset.image_injective (prodMk_snd_inj t) heq)⟩
        · rw [Finset.ssubset_iff_subset_ne]
          refine ⟨(image_fst_prodMk_of_forall hsnd) ▸ Finset.image_subset_image he'β.subset,
            fun heq ↦ he'β.ne ?_⟩
          rw [← image_fst_prodMk_of_forall hsnd] at heq
          exact Finset.image_injective (prodMk_snd_inj t) heq
    · rintro ⟨e₀, hpar₀, rfl⟩
      have he₀2 : e₀.card = 2 := by rw [← hpar₀.card_eq, he2]
      have hred₀ := (isParallel_one_simplex_iff he hpar₀.mem_right he2 he₀2 hpar₀.ne').mp hpar₀
      have he'st := mem_spacetimeFlag_image hpar₀.mem_right
      have he'2 : (e₀.image (fun x ↦ (x, t))).card = 2 := by
        rw [Finset.card_image_of_injective _ (prodMk_snd_inj t), he₀2]
      have hne' : e_st ≠ e₀.image (fun x ↦ (x, t)) :=
        fun heq ↦ hpar₀.ne' (Finset.image_injective (prodMk_snd_inj t) heq)
      refine (isParallel_one_simplex_iff hest he'st hest2 he'2 hne').mpr ⟨?_, ?_⟩
      · obtain ⟨v, hv⟩ := hred₀.1; rw [Finset.mem_inter] at hv
        exact ⟨(v, t), Finset.mem_inter.mpr
          ⟨Finset.mem_image_of_mem _ hv.1, Finset.mem_image_of_mem _ hv.2⟩⟩
      · rintro ⟨T, hTst, hT3, heT, he'T⟩
        have hsnd := (mem_spacetimeFlagComplex_iff.mp hTst).2
        refine hred₀.2 ⟨T.image Prod.fst, (mem_spacetimeFlagComplex_iff.mp hTst).1, ?_, ?_, ?_⟩
        · rw [card_image_fst_of_forall hsnd, hT3]
        · rw [Finset.ssubset_iff_subset_ne]
          refine ⟨(image_prodMk_fst e t) ▸ Finset.image_subset_image heT.subset,
            fun heq ↦ heT.ne ?_⟩
          change e.image (fun x ↦ (x, t)) = T
          rw [← image_fst_prodMk_of_forall hsnd, ← heq]
        · rw [Finset.ssubset_iff_subset_ne]
          refine ⟨(image_prodMk_fst e₀ t) ▸ Finset.image_subset_image he'T.subset,
            fun heq ↦ he'T.ne ?_⟩
          rw [← image_fst_prodMk_of_forall hsnd, ← heq]
  rw [hv_sum, hcof_eq,
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.image_injective (prodMk_snd_inj t) h), hpar_eq,
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.image_injective (prodMk_snd_inj t) h)]
  congr 2
  refine Finset.sum_congr rfl fun e₀ he₀ ↦ ?_
  rw [mem_parallelFinset] at he₀
  have hpar_st : IsParallel (C.spacetimeFlagComplex t) e_st (e₀.image (fun x ↦ (x, t))) := by
    have hm : e₀.image (fun x ↦ (x, t)) ∈ parallelFinset (C.spacetimeFlagComplex t)
        (C.finite_faces_spacetimeFlagComplex t) e_st := by
      rw [hpar_eq]
      exact Finset.mem_image_of_mem _ (mem_parallelFinset.mpr he₀)
    exact mem_parallelFinset.mp hm
  have hc0 := card_inter_eq_one_of_isParallel he₀ he2
  have hc1 := card_inter_eq_one_of_isParallel hpar_st hest2
  have hinter_eq : e_st ∩ e₀.image (fun x ↦ (x, t)) = (e ∩ e₀).image (fun x ↦ (x, t)) := by
    ext ⟨x, r⟩; simp only [e_st, Finset.mem_inter, Finset.mem_image]
    exact ⟨fun ⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩ ↦ ⟨a, ⟨ha, (prodMk_snd_inj t
        (hae.trans hbe.symm)) ▸ hb⟩, hae⟩,
      fun ⟨a, ⟨ha, hb⟩, hae⟩ ↦ ⟨⟨a, ha, hae⟩, ⟨a, hb, hae⟩⟩⟩
  have hsing : ({sharedVertex e_st (e₀.image (fun x ↦ (x, t)))} : Finset (V × ℝ)) =
      ({sharedVertex e e₀} : Finset V).image (fun x ↦ (x, t)) := by
    rw [singleton_sharedVertex_eq_inter hc1, singleton_sharedVertex_eq_inter hc0, hinter_eq]
  rw [hsing]

/-- Coupling decomposition for the original Forman–Ricci curvature of a spatial edge embedded at
time `t`: `formanCurvature` in `C.spatiotemporalPrismComplex K` splits into the static snapshot
`formanCurvature` in `C.spatialFlagComplex t` plus `deltaPrism C K w t e`. -/
theorem formanCurvature_spatialEdge_eq_add_deltaPrism (C : ContactSequence V) (K : ℕ)
    (w : Finset (V × ℝ) → ℝ) (hw : ∀ σ ∈ C.spatiotemporalPrismComplex K, 0 < w σ)
    {t : ℝ} {e : Finset V} (he : e ∈ C.spatialFlagComplex t) (he2 : e.card = 2) :
    formanCurvature (C.spatiotemporalPrismComplex K) w (e.image (fun x ↦ (x, t))) =
      formanCurvature (C.spatialFlagComplex t) (fun σ ↦ w (σ.image (fun x ↦ (x, t)))) e +
        deltaPrism C K w t e := by
  classical
  have hne_V : Nonempty V := ⟨(Finset.card_pos.mp (by omega : 0 < e.card)).choose⟩
  have hne_VR : Nonempty (V × ℝ) := ⟨(hne_V.some, t)⟩
  let e_st : Finset (V × ℝ) := e.image (fun x ↦ (x, t))
  let w_sp : Finset V → ℝ := fun σ ↦ w (σ.image (fun x ↦ (x, t)))
  have hest : e_st ∈ C.spatiotemporalPrismComplex K :=
    C.spacetimeFlagComplex_le_spatiotemporalPrismComplex K t (mem_spacetimeFlag_image he)
  have hest2 : e_st.card = 2 := by
    rw [Finset.card_image_of_injective _ (prodMk_snd_inj t), he2]
  have hw_sp : ∀ σ ∈ C.spatialFlagComplex t, 0 < w_sp σ := fun _ hσ ↦
    hw _ (C.spacetimeFlagComplex_le_spatiotemporalPrismComplex K t (mem_spacetimeFlag_image hσ))
  rw [formanCurvature_one_simplex_eq (C.spatiotemporalPrismComplex K)
      (C.finite_faces_spatiotemporalPrismComplex K) w hw hest hest2,
    formanCurvature_one_simplex_eq (C.spatialFlagComplex t)
      (C.finite_faces_spatialFlagComplex t) w_sp hw_sp he he2]
  have hv_sum : (∑ p ∈ e_st, w {p} / w e_st) = ∑ v ∈ e, w_sp {v} / w_sp e := by
    change (∑ p ∈ e.image (fun x ↦ (x, t)), w {p} / w e_st) = _
    rw [Finset.sum_image (fun _ _ _ _ h ↦ prodMk_snd_inj t h)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [w_sp, e_st]
  have hcof_split :
      (∑ T ∈ cof₂Finset (C.spatiotemporalPrismComplex K)
        (C.finite_faces_spatiotemporalPrismComplex K) e_st, w e_st / w T) =
        (∑ T₀ ∈ cof₂Finset (C.spatialFlagComplex t) (C.finite_faces_spatialFlagComplex t) e,
          w_sp e / w_sp T₀) +
        ∑ T ∈ cof₂Prism C K t e, w e_st / w T := by
    rw [← Finset.sum_filter_add_sum_filter_not (cof₂Finset (C.spatiotemporalPrismComplex K)
      (C.finite_faces_spatiotemporalPrismComplex K) e_st) (fun T ↦ T ∈ C.spacetimeFlagComplex t),
      cof₂Prism_def]
    congr 1
    rw [cof₂_filter_spacetimeFlag_eq K t e _ (fun _ ↦ Iff.rfl),
      Finset.sum_image (fun _ _ _ _ h ↦ Finset.image_injective (prodMk_snd_inj t) h)]
  have hpar_split :
      (∑ e' ∈ parallelFinset (C.spatiotemporalPrismComplex K)
        (C.finite_faces_spatiotemporalPrismComplex K) e_st,
          w {sharedVertex e_st e'} / Real.sqrt (w e_st * w e')) =
        (∑ e₀ ∈ parallelFinset (C.spatialFlagComplex t) (C.finite_faces_spatialFlagComplex t) e,
          w_sp {sharedVertex e e₀} / Real.sqrt (w_sp e * w_sp e₀)) +
        omegaPrism C K w t e := by
    rw [← Finset.sum_filter_add_sum_filter_not (parallelFinset (C.spatiotemporalPrismComplex K)
      (C.finite_faces_spatiotemporalPrismComplex K) e_st) (fun e' ↦ e' ∈ C.spacetimeFlagComplex t)]
    congr 1
    · rw [parallel_filter_spacetimeFlag_eq K he he2 _ (fun _ ↦ Iff.rfl),
        Finset.sum_image (fun _ _ _ _ h ↦ Finset.image_injective (prodMk_snd_inj t) h)]
      refine Finset.sum_congr rfl fun e₀ he₀ ↦ ?_
      rw [mem_parallelFinset] at he₀
      have hpar_st :
          IsParallel (C.spatiotemporalPrismComplex K) e_st (e₀.image (fun x ↦ (x, t))) := by
        have hmem := (parallel_filter_spacetimeFlag_eq K he he2 _ (fun _ ↦ Iff.rfl)).symm ▸
          Finset.mem_image_of_mem (fun s : Finset V ↦ s.image (fun x ↦ (x, t)))
            (mem_parallelFinset.mpr he₀)
        exact mem_parallelFinset.mp (Finset.mem_filter.mp hmem).1
      have hc0 := card_inter_eq_one_of_isParallel he₀ he2
      have hc1 := card_inter_eq_one_of_isParallel hpar_st hest2
      have hinter_eq : e_st ∩ e₀.image (fun x ↦ (x, t)) =
          (e ∩ e₀).image (fun x ↦ (x, t)) := by
        ext ⟨x, r⟩; simp only [e_st, Finset.mem_inter, Finset.mem_image]
        exact ⟨fun ⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩ ↦ ⟨a, ⟨ha, (prodMk_snd_inj t
            (hae.trans hbe.symm)) ▸ hb⟩, hae⟩,
          fun ⟨a, ⟨ha, hb⟩, hae⟩ ↦ ⟨⟨a, ha, hae⟩, ⟨a, hb, hae⟩⟩⟩
      have hsing : ({sharedVertex e_st (e₀.image (fun x ↦ (x, t)))} : Finset (V × ℝ)) =
          ({sharedVertex e e₀} : Finset V).image (fun x ↦ (x, t)) := by
        rw [singleton_sharedVertex_eq_inter hc1, singleton_sharedVertex_eq_inter hc0, hinter_eq]
      rw [hsing]
    · rw [omegaPrism_eq_sum C K w t e, parallelPrism_def]
  rw [hv_sum, hcof_split, hpar_split, deltaPrism_def]
  change w_sp e * _ = w_sp e * _ + _
  ring

/-- Spacetime-slice form of the prism-coupling decomposition for a spatial `1`-simplex
`e_st ∈ C.spacetimeFlagComplex t`. -/
theorem formanCurvature_spacetimeEdge_eq_add_deltaPrism (C : ContactSequence V) (K : ℕ)
    (w : Finset (V × ℝ) → ℝ) (hw : ∀ σ ∈ C.spatiotemporalPrismComplex K, 0 < w σ)
    {t : ℝ} {e_st : Finset (V × ℝ)} (he : e_st ∈ C.spacetimeFlagComplex t)
    (he2 : e_st.card = 2) :
    formanCurvature (C.spatiotemporalPrismComplex K) w e_st =
      formanCurvature (C.spacetimeFlagComplex t) w e_st +
        deltaPrism C K w t (e_st.image Prod.fst) := by
  have hsnd := (mem_spacetimeFlagComplex_iff.mp he).2
  have hfst_mem := (mem_spacetimeFlagComplex_iff.mp he).1
  have hfst_card : (e_st.image Prod.fst).card = 2 := by
    rw [card_image_fst_of_forall hsnd, he2]
  have hw_st : ∀ σ ∈ C.spacetimeFlagComplex t, 0 < w σ := fun σ hσ ↦
    hw σ (C.spacetimeFlagComplex_le_spatiotemporalPrismComplex K t hσ)
  conv_lhs => rw [← image_fst_prodMk_of_forall hsnd]
  rw [formanCurvature_spatialEdge_eq_add_deltaPrism C K w hw hfst_mem hfst_card,
    ← formanCurvature_spacetimeFlagComplex_eq_spatialFlagComplex C w hw_st hfst_mem hfst_card,
    image_fst_prodMk_of_forall hsnd]

/-- Unconditional uniform-weight curvature difference between `C.spatiotemporalPrismComplex K` and
`C.spatialFlagComplex t` on a spatial `1`-simplex `e`: the difference equals
`(cof₂Prism C K t e).card - (parallelPrism C K t e).card`. -/
theorem formanCurvature_spatialEdge_sub_eq_card_sub (C : ContactSequence V) (K : ℕ)
    {t : ℝ} {e : Finset V} (he : e ∈ C.spatialFlagComplex t) (he2 : e.card = 2) :
    formanCurvature (C.spatiotemporalPrismComplex K) (fun _ ↦ 1) (e.image (fun x ↦ (x, t))) -
        formanCurvature (C.spatialFlagComplex t) (fun _ ↦ 1) e =
      ((cof₂Prism C K t e).card : ℝ) - ((parallelPrism C K t e).card : ℝ) := by
  have hcoupling := formanCurvature_spatialEdge_eq_add_deltaPrism C K (fun _ ↦ 1)
    (fun _ _ ↦ one_pos) he he2
  have hne_V : Nonempty V := ⟨(Finset.card_pos.mp (by omega : 0 < e.card)).choose⟩
  have hdelta :
      deltaPrism C K (fun _ ↦ 1) t e =
        ((cof₂Prism C K t e).card : ℝ) - ((parallelPrism C K t e).card : ℝ) := by
    rw [deltaPrism_def, omegaPrism_eq_sum]
    simp
  linarith

end CouplingAndDifference

end Papers.arxiv_2605_15685

end
