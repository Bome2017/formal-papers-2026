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
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring

/-!
# Discrete Gauss–Bonnet and Euler Characteristic of Spatiotemporal Prism Complexes

Formalization of the alternating Forman sum $\mathfrak{F}(K)$, binary and general
inclusion–exclusion for the combinatorial Euler characteristic, cone and Euler characteristic
identities for Hatcher prisms and ordered cylinders, prism–snapshot intersections, and the exact
Euler characteristic decomposition of the spatiotemporal prism complex
$\mathcal{K}_{\mathrm{ST}}(C)$ from Taiki Yamada, *Forman--Ricci Curvature on Contact-Sequence
Temporal Networks via Spatiotemporal Prism Complexes* (`arXiv:2605.15685`), under standard Lean
axioms.

## Main declarations

- `formanAlternatingSum`, `formanAlternatingSum_def`, `formanAlternatingSum_eq_sum_toFinset`,
  `formanAlternatingSum_unit_eq_neg_sum_parallel`.
- `eulerChar_sup_eq_add_sub_inf`, `eulerChar_biSup_eq`, `eulerChar_map_of_injective`.
- `isCone_hatcherPrism`, `eulerChar_hatcherPrism`,
  `hatcherPrism_inf_spacetimeFlagComplex_eq`, `eulerChar_hatcherPrism_inf_spacetimeFlagComplex`,
  `eulerChar_orderedProd_top_eq`.
- `ContactSequence.activeTimePairsFinset`, `ContactSequence.eulerChar_spacetimeFlagComplex_eq`,
  `ContactSequence.prismStack_eq_map_orderedProd`, `ContactSequence.eulerChar_prismStack_eq`,
  `ContactSequence.eulerChar_spatiotemporalPrismComplex_eq`,
  `ContactSequence.eulerChar_spatiotemporalPrismComplex_eq_spatial`.
- `gaussBonnet_nonvacuity_witness`.

## Source correspondence

- `main.tex`:
  - `\label{eq:GB_lhs}`: `formanAlternatingSum`.
  - `\label{lem:incl_excl}`: `eulerChar_sup_eq_add_sub_inf`,
    `eulerChar_biSup_eq`.
  - `\label{lem:prism_euler}`: `isCone_hatcherPrism`, `eulerChar_hatcherPrism`.
  - `\label{lem:prism_snapshot}`:
    `hatcherPrism_inf_spacetimeFlagComplex_eq`, `eulerChar_hatcherPrism_inf_spacetimeFlagComplex`.
  - `\label{prop:gauss_bonnet}`, `\label{app:GB_proof}`:
    `ContactSequence.eulerChar_prismStack_eq`,
    `ContactSequence.eulerChar_spatiotemporalPrismComplex_eq`,
    `ContactSequence.eulerChar_spatiotemporalPrismComplex_eq_spatial`.

## Formalization Notes

- In `main.tex`, `\label{prop:gauss_bonnet}`
  writes $-\sum_{(t,t') \in \mathcal{T}_K} \chi(F_t \cap F_{t'}) + \mathcal{R}(\mathcal{C})$, while
  `\label{app:GB_proof}` derives $-2\sum_{(t,t') \in \mathcal{T}_K} \chi(F_t \cap F_{t'}) +
  \mathcal{R}(\mathcal{C})$ because distinct snapshot complexes $F_{t_{i_1}}$ and $F_{t_{i_2}}$
  in spacetime are treated as having nontrivial intersection, whereas in spacetime
  $V \times \mathbb{R}$ they are disjoint ($F_{t_1} \cap F_{t_2} = \emptyset$ for $t_1 \neq t_2$).
  Moreover, all pairwise intersections of prism stacks and all higher-order ($|A| \ge 3$)
  intersections lie inside the snapshot subcomplexes, so the inclusion–exclusion remainder
  $\mathcal{R}(\mathcal{C})$ vanishes identically and the exact identity
  `ContactSequence.eulerChar_spatiotemporalPrismComplex_eq` holds with
  $\mathcal{R}(\mathcal{C}) = 0$.
- In addition, `\label{lem:forman_GB}` ($\mathfrak{F}(K) = \chi(K)$ for the alternating sum of
  `formanCurvature` under unit weights) fails in general on complexes with boundary (already on a
  single `1`-simplex or `2`-simplex), so `GaussBonnet.lean` defines `formanAlternatingSum` and
  formalizes the exact Euler characteristic decomposition.
-/

public section

namespace Papers.arxiv_2605_15685

open PreAbstractSimplicialComplex

/-! ### Alternating Forman sum -/

section AlternatingFormanSum

variable {ι : Type*}

/-- The alternating Forman curvature sum over all faces of a simplicial precomplex `K`. -/
noncomputable def formanAlternatingSum (K : PreAbstractSimplicialComplex ι)
    (w : Finset ι → ℝ) : ℝ :=
  ∑ᶠ σ : TauCeti.SetLike.Face K, (-1 : ℝ) ^ (σ.1.card - 1) * formanCurvature K w σ.1

/-- Definitional equation for `formanAlternatingSum`. -/
lemma formanAlternatingSum_def (K : PreAbstractSimplicialComplex ι) (w : Finset ι → ℝ) :
    formanAlternatingSum K w =
      ∑ᶠ σ : TauCeti.SetLike.Face K, (-1 : ℝ) ^ (σ.1.card - 1) * formanCurvature K w σ.1 := by
  rfl

/-- On a finite simplicial precomplex `K`, `formanAlternatingSum K w` evaluates as a finite sum
over `hK.toFinset`. -/
theorem formanAlternatingSum_eq_sum_toFinset {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (w : Finset ι → ℝ) :
    formanAlternatingSum K w =
      ∑ σ ∈ hK.toFinset, (-1 : ℝ) ^ (σ.card - 1) * formanCurvature K w σ := by
  have : Finite (TauCeti.SetLike.Face K) := hK
  let _inst : Fintype (TauCeti.SetLike.Face K) := Fintype.ofFinite (TauCeti.SetLike.Face K)
  rw [formanAlternatingSum_def, finsum_eq_sum_of_fintype]
  exact Finset.sum_bij (fun (σ : TauCeti.SetLike.Face K) _ ↦ σ.1)
    (fun σ _ ↦ hK.mem_toFinset.mpr σ.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun σ hσ ↦ ⟨⟨σ, hK.mem_toFinset.mp hσ⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Under uniform unit weights `w ≡ 1`, the codimension-one coface and face contributions in
`formanAlternatingSum` cancel pairwise across incidences, leaving only the signed sum of
parallel-cell contributions. -/
theorem formanAlternatingSum_unit_eq_neg_sum_parallel {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) :
    formanAlternatingSum K (fun _ ↦ 1) =
      -∑ σ ∈ hK.toFinset, (-1 : ℝ) ^ (σ.card - 1) *
        ∑ α' ∈ parallelFinset K hK σ,
          |((commonCodimOneCofacesFinset K hK σ α').card : ℝ) -
            ((commonCodimOneFacesFinset K hK σ α').card : ℝ)| := by
  classical
  rw [formanAlternatingSum_eq_sum_toFinset hK]
  have hcurv (σ : Finset ι) :
      formanCurvature K (fun _ ↦ 1) σ =
        ((codimOneCofacesFinset K hK σ).card : ℝ) + ((codimOneFacesFinset K hK σ).card : ℝ) -
          ∑ α' ∈ parallelFinset K hK σ,
            |((commonCodimOneCofacesFinset K hK σ α').card : ℝ) -
              ((commonCodimOneFacesFinset K hK σ α').card : ℝ)| := by
    rw [formanCurvature_eq_sum K hK (fun _ ↦ 1) σ]
    simp
  have hrew :
      (∑ σ ∈ hK.toFinset, (-1 : ℝ) ^ (σ.card - 1) * formanCurvature K (fun _ ↦ 1) σ) =
        ((∑ γ ∈ hK.toFinset, (-1 : ℝ) ^ (γ.card - 1) *
            ((codimOneCofacesFinset K hK γ).card : ℝ)) +
          (∑ β ∈ hK.toFinset, (-1 : ℝ) ^ (β.card - 1) *
            ((codimOneFacesFinset K hK β).card : ℝ))) -
          ∑ σ ∈ hK.toFinset, (-1 : ℝ) ^ (σ.card - 1) *
            ∑ α' ∈ parallelFinset K hK σ,
              |((commonCodimOneCofacesFinset K hK σ α').card : ℝ) -
                ((commonCodimOneFacesFinset K hK σ α').card : ℝ)| := by
    simp only [hcurv, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcof (γ : Finset ι) :
      ((-1 : ℝ) ^ (γ.card - 1) * ((codimOneCofacesFinset K hK γ).card : ℝ)) =
        ∑ β ∈ hK.toFinset,
          if γ ⊂ β ∧ β.card = γ.card + 1 then (-1 : ℝ) ^ (γ.card - 1) else 0 := by
    have hf : codimOneCofacesFinset K hK γ =
        hK.toFinset.filter (fun β ↦ γ ⊂ β ∧ β.card = γ.card + 1) := by
      ext β
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_codimOneCofacesFinset]
      exact Iff.rfl
    rw [hf, ← Finset.sum_boole, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    split_ifs <;> simp
  have hfac (β : Finset ι) :
      ((-1 : ℝ) ^ (β.card - 1) * ((codimOneFacesFinset K hK β).card : ℝ)) =
        ∑ γ ∈ hK.toFinset,
          if γ ⊂ β ∧ γ.card + 1 = β.card then (-1 : ℝ) ^ (β.card - 1) else 0 := by
    have hf : codimOneFacesFinset K hK β =
        hK.toFinset.filter (fun γ ↦ γ ⊂ β ∧ γ.card + 1 = β.card) := by
      ext γ
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_codimOneFacesFinset]
      exact Iff.rfl
    rw [hf, ← Finset.sum_boole, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    split_ifs <;> simp
  have hcancel :
      (∑ γ ∈ hK.toFinset, (-1 : ℝ) ^ (γ.card - 1) *
          ((codimOneCofacesFinset K hK γ).card : ℝ)) +
        (∑ β ∈ hK.toFinset, (-1 : ℝ) ^ (β.card - 1) *
          ((codimOneFacesFinset K hK β).card : ℝ)) = 0 := by
    simp only [hcof, hfac]
    rw [Finset.sum_comm (s := hK.toFinset) (t := hK.toFinset)
      (f := fun β γ ↦ if γ ⊂ β ∧ γ.card + 1 = β.card then (-1 : ℝ) ^ (β.card - 1) else 0),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    have hγne : γ.Nonempty := (K.isRelLowerSet_faces (hK.mem_toFinset.mp hγ)).1
    have hγpos : 1 ≤ γ.card := Finset.card_pos.mpr hγne
    by_cases hinc : γ ⊂ β ∧ β.card = γ.card + 1
    · have hinc' : γ ⊂ β ∧ γ.card + 1 = β.card := ⟨hinc.1, hinc.2.symm⟩
      rw [ite_eq_left hinc, ite_eq_left hinc', show β.card - 1 = (γ.card - 1) + 1 by omega,
        pow_succ]
      ring
    · have hinc' : ¬ (γ ⊂ β ∧ γ.card + 1 = β.card) := fun h ↦ hinc ⟨h.1, h.2.symm⟩
      rw [ite_eq_right hinc, ite_eq_right hinc', add_zero]
  rw [hrew, hcancel, zero_sub]

end AlternatingFormanSum

/-! ### Inclusion–exclusion and injective map invariance for Euler characteristic -/

section InclusionExclusion

variable {ι α β : Type*}

/-- Binary additivity of the combinatorial Euler characteristic on finite simplicial precomplexes:
`χ(K ⊔ L) = χ(K) + χ(L) - χ(K ⊓ L)`. -/
theorem eulerChar_sup_eq_add_sub_inf {K L : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (hL : L.faces.Finite) :
    (K ⊔ L).eulerChar = K.eulerChar + L.eulerChar - (K ⊓ L).eulerChar := by
  classical
  have hsup : (K ⊔ L).faces.Finite := hK.union hL
  have hinf : (K ⊓ L).faces.Finite := hK.subset Set.inter_subset_left
  have hsup_eq : hsup.toFinset = hK.toFinset ∪ hL.toFinset := by
    ext σ
    simp only [Set.Finite.mem_toFinset, Finset.mem_union]
    exact PreAbstractSimplicialComplex.mem_sup
  have hinf_eq : hinf.toFinset = hK.toFinset ∩ hL.toFinset := by
    ext σ
    simp only [Set.Finite.mem_toFinset, Finset.mem_inter]
    exact Iff.rfl
  rw [eulerChar_eq_sum_toFinset hsup, eulerChar_eq_sum_toFinset hK,
    eulerChar_eq_sum_toFinset hL, eulerChar_eq_sum_toFinset hinf, hsup_eq, hinf_eq]
  have hadd := Finset.sum_union_inter (s₁ := hK.toFinset) (s₂ := hL.toFinset)
    (f := fun σ : Finset ι ↦ (-1 : ℤ) ^ (σ.card + 1))
  omega

private lemma mem_biSup_finset_iff {s : Finset α}
    {X : α → PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    σ ∈ (⨆ a ∈ s, X a) ↔ ∃ a ∈ s, σ ∈ X a := by
  constructor
  · intro hσ
    change σ ∈ sSup (Set.range fun a ↦ ⨆ (_ : a ∈ s), X a) at hσ
    obtain ⟨_, ⟨a, rfl⟩, hσK⟩ := Set.mem_iUnion₂.mp hσ
    obtain ⟨_, ⟨ha, rfl⟩, hσL⟩ := Set.mem_iUnion₂.mp hσK
    exact ⟨a, ha, hσL⟩
  · rintro ⟨a, ha, hσ⟩
    exact le_iSup₂ (f := fun a _ ↦ X a) a ha hσ

private lemma finite_faces_biSup_finset {s : Finset α}
    {X : α → PreAbstractSimplicialComplex ι} (hX : ∀ a ∈ s, (X a).faces.Finite) :
    (⨆ a ∈ s, X a).faces.Finite :=
  (show (⨆ a ∈ s, X a).faces = ⋃ a ∈ s, (X a).faces from by
    ext σ; simp only [Set.mem_iUnion, exists_prop]; exact mem_biSup_finset_iff) ▸
    s.finite_toSet.biUnion hX

private lemma mem_biInf_finset_iff {A : Finset α} (hA : A.Nonempty)
    {X : α → PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    σ ∈ (⨅ a ∈ A, X a) ↔ ∀ a ∈ A, σ ∈ X a := by
  constructor
  · intro hσ a ha
    exact (iInf_le (fun a ↦ ⨅ (_ : a ∈ A), X a) a |>.trans (iInf_le _ ha)) hσ
  · intro hσ
    obtain ⟨a₀, ha₀⟩ := hA
    have hne : σ.Nonempty := ((X a₀).isRelLowerSet_faces (hσ a₀ ha₀)).1
    have hle : PreAbstractSimplicialComplex.simplex σ ≤ ⨅ a ∈ A, X a :=
      le_iInf fun a ↦ le_iInf fun ha ↦
        PreAbstractSimplicialComplex.simplex_le_iff.mpr fun _ ↦ hσ a ha
    exact hle (PreAbstractSimplicialComplex.self_mem_simplex.mpr hne)

private lemma sum_powerset_neg_one_pow_insert [DecidableEq α] {x : α} {u : Finset α}
    (hx : x ∉ u) : ∑ A ∈ (insert x u).powerset, (-1 : ℤ) ^ A.card = 0 := by
  have hdis : Disjoint u.powerset (u.powerset.image (insert x)) := by
    rw [Finset.disjoint_left]
    intro A hA₁ hA₂
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA₂
    exact hx (Finset.mem_powerset.mp hA₁ (Finset.mem_insert_self x B))
  have hinj : ∀ A₁ ∈ u.powerset, ∀ A₂ ∈ u.powerset, insert x A₁ = insert x A₂ → A₁ = A₂ := by
    intro A₁ hA₁ A₂ hA₂ heq
    have hx₁ : x ∉ A₁ := fun h ↦ hx (Finset.mem_powerset.mp hA₁ h)
    have hx₂ : x ∉ A₂ := fun h ↦ hx (Finset.mem_powerset.mp hA₂ h)
    have her := congrArg (fun s : Finset α ↦ s.erase x) heq
    simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using her
  rw [Finset.powerset_insert, Finset.sum_union hdis, Finset.sum_image hinj]
  have hneg : ∑ A ∈ u.powerset, (-1 : ℤ) ^ (insert x A).card =
      -∑ A ∈ u.powerset, (-1 : ℤ) ^ A.card := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hxA : x ∉ A := fun h ↦ hx (Finset.mem_powerset.mp hA h)
    rw [Finset.card_insert_of_notMem hxA, pow_succ]
    ring
  rw [hneg, add_neg_cancel]

private lemma sum_powerset_nonempty_neg_one_pow {t : Finset α} (ht : t.Nonempty) :
    ∑ A ∈ t.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (A.card + 1) = 1 := by
  classical
  obtain ⟨x, hx⟩ := ht
  have hzero : ∑ A ∈ t.powerset, (-1 : ℤ) ^ A.card = 0 := by
    rw [← Finset.insert_erase hx]
    exact sum_powerset_neg_one_pow_insert (Finset.notMem_erase x t)
  have hfilt : t.powerset.filter Finset.Nonempty = t.powerset.erase ∅ := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.nonempty_iff_ne_empty, and_comm]
  have herase := Finset.add_sum_erase t.powerset (fun A : Finset α ↦ (-1 : ℤ) ^ A.card)
    (Finset.empty_mem_powerset t)
  rw [hzero, Finset.card_empty, pow_zero] at herase
  have hsum : ∑ A ∈ t.powerset.erase ∅, (-1 : ℤ) ^ A.card = -1 := by omega
  have hrew : (∑ A ∈ t.powerset.erase ∅, (-1 : ℤ) ^ (A.card + 1)) =
      ∑ A ∈ t.powerset.erase ∅, -((-1 : ℤ) ^ A.card) :=
    Finset.sum_congr rfl fun A _ ↦ by rw [pow_succ]; ring
  rw [hfilt, hrew, Finset.sum_neg_distrib, hsum]; norm_num

/-- General inclusion–exclusion formula for the combinatorial Euler characteristic of a finite
union of finite simplicial precomplexes. -/
theorem eulerChar_biSup_eq {s : Finset α} {X : α → PreAbstractSimplicialComplex ι}
    (hX : ∀ a ∈ s, (X a).faces.Finite) :
    (⨆ a ∈ s, X a).eulerChar =
      ∑ A ∈ s.powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (A.card + 1) * (⨅ a ∈ A, X a).eulerChar := by
  classical
  let F := ⨆ a ∈ s, X a
  have hF : F.faces.Finite := finite_faces_biSup_finset hX
  have hterm : ∀ A ∈ s.powerset.filter Finset.Nonempty,
      (-1 : ℤ) ^ (A.card + 1) * (⨅ a ∈ A, X a).eulerChar =
        ∑ σ ∈ hF.toFinset, if σ ∈ (⨅ a ∈ A, X a) then
          (-1 : ℤ) ^ (A.card + 1) * (-1 : ℤ) ^ (σ.card + 1) else 0 := by
    intro A hA
    obtain ⟨hAs, hAne⟩ := Finset.mem_filter.mp hA
    obtain ⟨a₀, ha₀⟩ := hAne
    have hleF : (⨅ a ∈ A, X a) ≤ F :=
      (iInf_le (fun a ↦ ⨅ (_ : a ∈ A), X a) a₀ |>.trans (iInf_le _ ha₀)).trans
        (le_iSup₂ (f := fun a _ ↦ X a) a₀ (Finset.mem_powerset.mp hAs ha₀))
    have hXA : (⨅ a ∈ A, X a).faces.Finite := hF.subset hleF
    have hto : hXA.toFinset = hF.toFinset.filter (fun σ ↦ σ ∈ (⨅ a ∈ A, X a)) := by
      ext σ
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨fun h ↦ ⟨hleF h, h⟩, fun h ↦ h.2⟩
    rw [eulerChar_eq_sum_toFinset hXA, hto, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, eulerChar_eq_sum_toFinset hF]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hσF : σ ∈ F := hF.mem_toFinset.mp hσ
  obtain ⟨a₀, ha₀, hσa₀⟩ := mem_biSup_finset_iff.mp hσF
  let t := s.filter (fun a ↦ σ ∈ X a)
  have ht : t.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, hσa₀⟩⟩
  have hfilt : (s.powerset.filter Finset.Nonempty).filter
      (fun A ↦ σ ∈ (⨅ a ∈ A, X a)) = t.powerset.filter Finset.Nonempty := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hAs, hAne⟩, hσA⟩
      refine ⟨fun a ha ↦ Finset.mem_filter.mpr
        ⟨hAs ha, (mem_biInf_finset_iff hAne).mp hσA a ha⟩, hAne⟩
    · rintro ⟨hAt, hAne⟩
      refine ⟨⟨fun a ha ↦ (Finset.mem_filter.mp (hAt ha)).1, hAne⟩,
        (mem_biInf_finset_iff hAne).mpr fun a ha ↦ (Finset.mem_filter.mp (hAt ha)).2⟩
  rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, sum_powerset_nonempty_neg_one_pow ht, one_mul]

/-- An injective vertex relabeling preserves the combinatorial Euler characteristic of a finite
simplicial precomplex. -/
theorem eulerChar_map_of_injective [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    (hK : K.faces.Finite) {f : α → β} (hf : Function.Injective f) :
    (K.map f).eulerChar = K.eulerChar := by
  classical
  have hmap : (K.map f).faces.Finite := (K.finite_faces_map_iff_of_injective f hf).mpr hK
  have hto : hmap.toFinset = hK.toFinset.image (fun σ : Finset α ↦ σ.image f) := by
    ext τ
    simp only [Set.Finite.mem_toFinset, Finset.mem_image]
    exact PreAbstractSimplicialComplex.mem_map_iff
  rw [eulerChar_eq_sum_toFinset hmap, eulerChar_eq_sum_toFinset hK, hto,
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.image_injective hf h)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.card_image_of_injective σ hf]

end InclusionExclusion

/-! ### Cones, Hatcher prisms, prism–snapshot intersections, and ordered cylinders -/

section PrismAndProductEuler

variable {V : Type*} [LinearOrder V]

/-- Every nonempty Hatcher prism `hatcherPrism σ t t'` is a cone with apex `(σ.min' hσ, t)`. -/
theorem isCone_hatcherPrism {σ : Finset V} (hσ : σ.Nonempty) (t t' : ℝ) :
    PreAbstractSimplicialComplex.IsCone (hatcherPrism σ t t') (σ.min' hσ, t) where
  apex_mem := by
    refine mem_hatcherPrism_iff.mpr ⟨Finset.singleton_nonempty _, σ.min' hσ,
      Finset.min'_mem σ hσ, fun p hp ↦ ?_⟩
    rw [Finset.mem_singleton.mp hp]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨σ.min' hσ, Finset.mem_filter.mpr ⟨Finset.min'_mem σ hσ, le_rfl⟩, rfl⟩)
  insert_mem τ hτ := by
    obtain ⟨_, k, hk, hsub⟩ := mem_hatcherPrism_iff.mp hτ
    refine mem_hatcherPrism_iff.mpr ⟨Finset.insert_nonempty _ _, k, hk, fun p hp ↦ ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hpτ
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨σ.min' hσ, Finset.mem_filter.mpr ⟨Finset.min'_mem σ hσ, Finset.min'_le σ k hk⟩, rfl⟩)
    · exact hsub hpτ

/-- Every nonempty Hatcher prism `hatcherPrism σ t t'` has combinatorial Euler characteristic
`1`. -/
theorem eulerChar_hatcherPrism {σ : Finset V} (hσ : σ.Nonempty) (t t' : ℝ) :
    (hatcherPrism σ t t').eulerChar = 1 :=
  (isCone_hatcherPrism hσ t t').eulerChar_eq_one (finite_faces_hatcherPrism σ t t')

private lemma hatcherPrism_inf_spacetimeFlagComplex_of {C : ContactSequence V}
    {σ : Finset V} {t t' s : ℝ} (hs : σ ∈ C.spatialFlagComplex s)
    (hprism : ∀ ⦃τ : Finset (V × ℝ)⦄, τ.Nonempty → τ ⊆ σ.image (fun v ↦ (v, s)) →
      τ ∈ hatcherPrism σ t t') :
    hatcherPrism σ t t' ⊓ C.spacetimeFlagComplex s =
      PreAbstractSimplicialComplex.simplex (σ.image (fun v ↦ (v, s))) := by
  apply le_antisymm
  · intro τ hτ
    obtain ⟨hτ_prism, hτ_snap⟩ := PreAbstractSimplicialComplex.mem_inf.mp hτ
    have hτne : τ.Nonempty := (mem_hatcherPrism_iff.mp hτ_prism).1
    have hfst : τ.image Prod.fst ⊆ σ := fst_image_subset_of_mem_hatcherPrism hτ_prism
    have hsnd : ∀ p ∈ τ, p.2 = s := (ContactSequence.mem_spacetimeFlagComplex_iff.mp hτ_snap).2
    exact PreAbstractSimplicialComplex.mem_simplex.mpr ⟨hτne, fun p hp ↦
      Finset.mem_image.mpr ⟨p.1, hfst (Finset.mem_image_of_mem _ hp),
        Prod.ext rfl (hsnd p hp).symm⟩⟩
  · intro τ hτ
    obtain ⟨hτne, hτsub⟩ := PreAbstractSimplicialComplex.mem_simplex.mp hτ
    have hsnd : ∀ p ∈ τ, p.2 = s := fun p hp ↦ by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (hτsub hp); rfl
    have hfst : τ.image Prod.fst ⊆ σ := fun v hv ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp (hτsub hp)
      exact (congrArg Prod.fst hweq) ▸ hw
    exact PreAbstractSimplicialComplex.mem_inf.mpr ⟨hprism hτne hτsub,
      ContactSequence.mem_spacetimeFlagComplex_iff.mpr
        ⟨((C.spatialFlagComplex s).isRelLowerSet_faces hs).2 hfst (hτne.image _), hsnd⟩⟩

private lemma hatcherPrism_inf_spacetimeFlagComplex_left {C : ContactSequence V}
    {σ : Finset V} {t t' : ℝ} (hσ : σ ∈ C.spatialFlagComplex t ⊓ C.spatialFlagComplex t') :
    hatcherPrism σ t t' ⊓ C.spacetimeFlagComplex t =
      PreAbstractSimplicialComplex.simplex (σ.image (fun v ↦ (v, t))) := by
  have hσt := (PreAbstractSimplicialComplex.mem_inf.mp hσ).1
  have hσne := ((C.spatialFlagComplex t).isRelLowerSet_faces hσt).1
  refine hatcherPrism_inf_spacetimeFlagComplex_of hσt fun τ hτne hτsub ↦
    mem_hatcherPrism_iff.mpr ⟨hτne, σ.max' hσne, Finset.max'_mem σ hσne, fun p hp ↦ ?_⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hτsub hp)
  exact Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨v, Finset.mem_filter.mpr ⟨hv, Finset.le_max' σ v hv⟩, rfl⟩)

private lemma hatcherPrism_inf_spacetimeFlagComplex_right {C : ContactSequence V}
    {σ : Finset V} {t t' : ℝ} (hσ : σ ∈ C.spatialFlagComplex t ⊓ C.spatialFlagComplex t') :
    hatcherPrism σ t t' ⊓ C.spacetimeFlagComplex t' =
      PreAbstractSimplicialComplex.simplex (σ.image (fun v ↦ (v, t'))) := by
  have hσt' := (PreAbstractSimplicialComplex.mem_inf.mp hσ).2
  have hσne := ((C.spatialFlagComplex t').isRelLowerSet_faces hσt').1
  refine hatcherPrism_inf_spacetimeFlagComplex_of hσt' fun τ hτne hτsub ↦
    mem_hatcherPrism_iff.mpr ⟨hτne, σ.min' hσne, Finset.min'_mem σ hσne, fun p hp ↦ ?_⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hτsub hp)
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨v, Finset.mem_filter.mpr ⟨hv, Finset.min'_le σ v hv⟩, rfl⟩)

private lemma hatcherPrism_inf_spacetimeFlagComplex_ne {C : ContactSequence V}
    {σ : Finset V} {t t' t_l : ℝ} (ht : t_l ≠ t) (ht' : t_l ≠ t') :
    hatcherPrism σ t t' ⊓ C.spacetimeFlagComplex t_l = ⊥ := by
  refine SetLike.ext fun τ ↦ ⟨fun hτ ↦ ?_, False.elim⟩
  obtain ⟨hτ_prism, hτ_snap⟩ := PreAbstractSimplicialComplex.mem_inf.mp hτ
  obtain ⟨p, hp⟩ := (mem_hatcherPrism_iff.mp hτ_prism).1
  have hp_tl : p.2 = t_l := (ContactSequence.mem_spacetimeFlagComplex_iff.mp hτ_snap).2 p hp
  rcases snd_subset_pair_of_mem_hatcherPrism hτ_prism hp with hpt | hpt'
  · exact ht (hp_tl.symm.trans hpt)
  · exact ht' (hp_tl.symm.trans hpt')

/-- Intersection of a Hatcher prism `hatcherPrism σ t t'` with a snapshot spacetime flag complex
`C.spacetimeFlagComplex t_l` equals the embedded simplex of `σ` at `t_l` when `t_l ∈ {t, t'}`,
and `⊥` otherwise. -/
theorem hatcherPrism_inf_spacetimeFlagComplex_eq {C : ContactSequence V}
    {σ : Finset V} {t t' t_l : ℝ}
    (hσ : σ ∈ C.spatialFlagComplex t ⊓ C.spatialFlagComplex t') :
    hatcherPrism σ t t' ⊓ C.spacetimeFlagComplex t_l =
      if t_l = t then PreAbstractSimplicialComplex.simplex (σ.image (fun v ↦ (v, t)))
      else if t_l = t' then PreAbstractSimplicialComplex.simplex (σ.image (fun v ↦ (v, t')))
      else ⊥ := by
  by_cases ht : t_l = t
  · subst ht
    rw [ite_eq_left rfl]
    exact hatcherPrism_inf_spacetimeFlagComplex_left hσ
  · rw [ite_eq_right ht]
    by_cases ht' : t_l = t'
    · subst ht'
      rw [ite_eq_left rfl]
      exact hatcherPrism_inf_spacetimeFlagComplex_right hσ
    · rw [ite_eq_right ht']
      exact hatcherPrism_inf_spacetimeFlagComplex_ne ht ht'

/-- The combinatorial Euler characteristic of `hatcherPrism σ t t' ⊓ C.spacetimeFlagComplex t_l` is
`1` when `t_l = t ∨ t_l = t'` and `0` otherwise. -/
theorem eulerChar_hatcherPrism_inf_spacetimeFlagComplex {C : ContactSequence V}
    {σ : Finset V} {t t' t_l : ℝ}
    (hσ : σ ∈ C.spatialFlagComplex t ⊓ C.spatialFlagComplex t') :
    (hatcherPrism σ t t' ⊓ C.spacetimeFlagComplex t_l).eulerChar =
      if t_l = t ∨ t_l = t' then 1 else 0 := by
  have hσne : σ.Nonempty :=
    ((C.spatialFlagComplex t).isRelLowerSet_faces
      (PreAbstractSimplicialComplex.mem_inf.mp hσ).1).1
  rw [hatcherPrism_inf_spacetimeFlagComplex_eq hσ]
  by_cases ht : t_l = t
  · simp [ht, PreAbstractSimplicialComplex.eulerChar_simplex (hσne.image _)]
  · by_cases ht' : t_l = t'
    · have htt' : t' ≠ t := fun h ↦ ht (ht'.trans h)
      simp [ht', htt', PreAbstractSimplicialComplex.eulerChar_simplex (hσne.image _)]
    · simp [ht, ht']

private lemma isCone_orderedProd_simplex_top {σ : Finset V} (hσ : σ.Nonempty) :
    PreAbstractSimplicialComplex.IsCone
      ((PreAbstractSimplicialComplex.simplex σ).orderedProd
        (⊤ : PreAbstractSimplicialComplex (Fin 2)))
      (σ.min' hσ, (0 : Fin 2)) where
  apex_mem := by
    rw [PreAbstractSimplicialComplex.mem_orderedProd_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.image_singleton]
      exact PreAbstractSimplicialComplex.mem_simplex.mpr
        ⟨Finset.singleton_nonempty _, Finset.singleton_subset_iff.mpr (Finset.min'_mem σ hσ)⟩
    · rw [Finset.image_singleton]
      exact Finset.singleton_nonempty _
    · rw [Finset.coe_singleton]
      exact Set.pairwise_singleton _ _
  insert_mem ρ hρ := by
    rw [PreAbstractSimplicialComplex.mem_orderedProd_iff] at hρ ⊢
    obtain ⟨hρ₁, _, hchain⟩ := hρ
    refine ⟨?_, Finset.image_nonempty.mpr (Finset.insert_nonempty _ _), ?_⟩
    · rw [Finset.image_insert]
      exact PreAbstractSimplicialComplex.mem_simplex.mpr
        ⟨Finset.insert_nonempty _ _, Finset.insert_subset (Finset.min'_mem σ hσ)
          (PreAbstractSimplicialComplex.mem_simplex.mp hρ₁).2⟩
    · rw [Finset.coe_insert]
      refine hchain.insert fun p hp _ ↦ Or.inl ⟨?_, Fin.zero_le p.2⟩
      exact Finset.min'_le σ p.1
        ((PreAbstractSimplicialComplex.mem_simplex.mp hρ₁).2 (Finset.mem_image_of_mem _ hp))

private lemma eulerChar_orderedProd_simplex_top {σ : Finset V} (hσ : σ.Nonempty) :
    ((PreAbstractSimplicialComplex.simplex σ).orderedProd
      (⊤ : PreAbstractSimplicialComplex (Fin 2))).eulerChar = 1 := by
  have htop : (⊤ : PreAbstractSimplicialComplex (Fin 2)).faces.Finite := by
    simpa only [PreAbstractSimplicialComplex.simplex_univ] using
      (PreAbstractSimplicialComplex.finite_faces_simplex (Finset.univ : Finset (Fin 2)))
  exact (isCone_orderedProd_simplex_top hσ).eulerChar_eq_one
    (PreAbstractSimplicialComplex.finite_faces_orderedProd
      (PreAbstractSimplicialComplex.finite_faces_simplex σ) htop)

private lemma orderedProd_sup_left (A B : PreAbstractSimplicialComplex V)
    (C : PreAbstractSimplicialComplex (Fin 2)) :
    (A ⊔ B).orderedProd C = A.orderedProd C ⊔ B.orderedProd C := by
  refine SetLike.ext fun ρ ↦ ?_
  simp only [PreAbstractSimplicialComplex.mem_orderedProd_iff, PreAbstractSimplicialComplex.mem_sup]
  tauto

private lemma orderedProd_inf_left (A B : PreAbstractSimplicialComplex V)
    (C : PreAbstractSimplicialComplex (Fin 2)) :
    (A ⊓ B).orderedProd C = A.orderedProd C ⊓ B.orderedProd C := by
  refine SetLike.ext fun ρ ↦ ?_
  simp only [PreAbstractSimplicialComplex.mem_orderedProd_iff, PreAbstractSimplicialComplex.mem_inf]
  tauto

/-- Taking the ordered product with the standard `1`-simplex on `Fin 2` preserves the
combinatorial Euler characteristic of any finite simplicial precomplex. -/
theorem eulerChar_orderedProd_top_eq {L : PreAbstractSimplicialComplex V}
    (hL : L.faces.Finite) :
    (L.orderedProd (⊤ : PreAbstractSimplicialComplex (Fin 2))).eulerChar = L.eulerChar := by
  suffices h : ∀ (n : ℕ) (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite),
      hK.toFinset.card = n →
        (K.orderedProd (⊤ : PreAbstractSimplicialComplex (Fin 2))).eulerChar = K.eulerChar from
    h hL.toFinset.card L hL rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hK hn
    classical
    have htop : (⊤ : PreAbstractSimplicialComplex (Fin 2)).faces.Finite := by
      simpa only [PreAbstractSimplicialComplex.simplex_univ] using
        (PreAbstractSimplicialComplex.finite_faces_simplex (Finset.univ : Finset (Fin 2)))
    by_cases hne : hK.toFinset.Nonempty
    · obtain ⟨σ, hσ_mem, hσ_max⟩ := hK.toFinset.exists_max_image Finset.card hne
      have hσK : σ ∈ K := hK.mem_toFinset.mp hσ_mem
      have hσne : σ.Nonempty := (K.isRelLowerSet_faces hσK).1
      let K' : PreAbstractSimplicialComplex V :=
        { faces := K.faces \ {σ}
          isRelLowerSet_faces := by
            rintro τ ⟨hτK, hτne⟩
            refine ⟨(K.isRelLowerSet_faces hτK).1, fun ρ hρτ hρne ↦ ?_⟩
            refine ⟨(K.isRelLowerSet_faces hτK).2 hρτ hρne, ?_⟩
            intro hρσ
            subst hρσ
            have hle : ρ.card ≤ τ.card := Finset.card_le_card hρτ
            have hge : τ.card ≤ ρ.card := hσ_max τ (hK.mem_toFinset.mpr hτK)
            exact hτne (Finset.eq_of_subset_of_card_le hρτ (by omega)).symm }
      have hK' : K'.faces.Finite := hK.subset fun _ h ↦ h.1
      have hK'_eq : hK'.toFinset = hK.toFinset.erase σ := by
        ext τ
        simp only [Set.Finite.mem_toFinset, Finset.mem_erase, ne_eq]
        change (τ ∈ K.faces ∧ τ ≠ σ) ↔ τ ≠ σ ∧ τ ∈ K.faces
        exact and_comm
      have hK'_card : hK'.toFinset.card < n := by
        rw [hK'_eq, Finset.card_erase_of_mem hσ_mem, hn]
        exact Nat.sub_lt (hn ▸ Finset.card_pos.mpr hne) Nat.zero_lt_one
      have hsup : K = K' ⊔ PreAbstractSimplicialComplex.simplex σ := by
        refine SetLike.ext fun τ ↦ ?_
        rw [PreAbstractSimplicialComplex.mem_sup, PreAbstractSimplicialComplex.mem_simplex]
        constructor
        · intro hτK
          by_cases hτσ : τ = σ
          · subst hτσ; exact Or.inr ⟨hσne, Finset.Subset.rfl⟩
          · exact Or.inl ⟨hτK, hτσ⟩
        · rintro (⟨hτK, _⟩ | ⟨hτne, hτσ⟩)
          · exact hτK
          · exact (K.isRelLowerSet_faces hσK).2 hτσ hτne
      have hinf : (K' ⊓ PreAbstractSimplicialComplex.simplex σ).faces.Finite :=
        hK'.subset Set.inter_subset_left
      have hinf_card : hinf.toFinset.card < n := by
        have hsub : hinf.toFinset ⊆ hK'.toFinset := fun τ hτ ↦
          hK'.mem_toFinset.mpr (Set.inter_subset_left (hinf.mem_toFinset.mp hτ))
        exact lt_of_le_of_lt (Finset.card_le_card hsub) hK'_card
      have ihK' := ih _ hK'_card K' hK' rfl
      have ihInf := ih _ hinf_card (K' ⊓ PreAbstractSimplicialComplex.simplex σ) hinf rfl
      have hprod_K' := PreAbstractSimplicialComplex.finite_faces_orderedProd hK' htop
      have hprod_S := PreAbstractSimplicialComplex.finite_faces_orderedProd
        (PreAbstractSimplicialComplex.finite_faces_simplex σ) htop
      rw [hsup, orderedProd_sup_left, eulerChar_sup_eq_add_sub_inf hprod_K' hprod_S,
        ← orderedProd_inf_left, ihK', ihInf, eulerChar_orderedProd_simplex_top hσne,
        ← PreAbstractSimplicialComplex.eulerChar_simplex hσne,
        ← eulerChar_sup_eq_add_sub_inf hK' (PreAbstractSimplicialComplex.finite_faces_simplex σ),
        ← hsup]
    · have hK_bot : K = ⊥ :=
        SetLike.ext fun τ ↦ ⟨fun hτ ↦ absurd ⟨τ, hK.mem_toFinset.mpr hτ⟩ hne, False.elim⟩
      have hprod_bot : K.orderedProd (⊤ : PreAbstractSimplicialComplex (Fin 2)) = ⊥ := by
        refine SetLike.ext fun ρ ↦ ⟨fun hρ ↦ ?_, False.elim⟩
        have hfst := PreAbstractSimplicialComplex.image_fst_mem_of_mem_orderedProd hρ
        rwa [hK_bot] at hfst
      rw [hprod_bot, hK_bot, PreAbstractSimplicialComplex.eulerChar_bot,
        PreAbstractSimplicialComplex.eulerChar_bot]

end PrismAndProductEuler

/-! ### Exact Gauss–Bonnet Euler characteristic identity for spatiotemporal prism complexes -/

namespace ContactSequence

section SpatiotemporalGaussBonnet

variable {V : Type*}

/-- The finite set of active time pairs `(t, t')` with slice gap at most `K`. -/
noncomputable def activeTimePairsFinset (C : ContactSequence V) (K : ℕ) : Finset (ℝ × ℝ) :=
  (C.finite_activeTimePairs K).toFinset

/-- Definitional equation for `ContactSequence.activeTimePairsFinset`. -/
lemma activeTimePairsFinset_def (C : ContactSequence V) (K : ℕ) :
    C.activeTimePairsFinset K = (C.finite_activeTimePairs K).toFinset := by
  rfl

/-- Membership characterization for `C.activeTimePairsFinset K`. -/
@[simp, grind =]
theorem mem_activeTimePairsFinset_iff {C : ContactSequence V} {K : ℕ} {p : ℝ × ℝ} :
    p ∈ C.activeTimePairsFinset K ↔ p ∈ C.activeTimePairs K :=
  (C.finite_activeTimePairs K).mem_toFinset

/-- Each snapshot spacetime flag complex has the same Euler characteristic as its spatial
flag complex. -/
theorem eulerChar_spacetimeFlagComplex_eq [DecidableEq V] (C : ContactSequence V) (t : ℝ) :
    (C.spacetimeFlagComplex t).eulerChar = (C.spatialFlagComplex t).eulerChar := by
  rw [spacetimeFlagComplex_def]
  exact eulerChar_map_of_injective (C.finite_faces_spatialFlagComplex t)
    fun _ _ h ↦ (Prod.ext_iff.mp h).1

variable [LinearOrder V]

omit [LinearOrder V] in
private lemma prismMap_inj {t t' : ℝ} (htt' : t ≠ t') :
    Function.Injective (fun p : V × Fin 2 ↦ (p.1, if p.2 = 0 then t else t')) := by
  rintro ⟨v₁, a₁⟩ ⟨v₂, a₂⟩ heq
  have hv : v₁ = v₂ := congrArg Prod.fst heq
  have ha : (if a₁ = 0 then t else t') = (if a₂ = 0 then t else t') := congrArg Prod.snd heq
  rcases Fin.exists_fin_two.mp ⟨a₁, rfl⟩ with ha1 | ha1 <;>
    rcases Fin.exists_fin_two.mp ⟨a₂, rfl⟩ with ha2 | ha2 <;> simp_all

/-- A prism stack `C.prismStack t t'` equals the vertex-mapped ordered cylinder over
`C.spatialFlagComplex t ⊓ C.spatialFlagComplex t'`. -/
theorem prismStack_eq_map_orderedProd (C : ContactSequence V) (t t' : ℝ) :
    C.prismStack t t' =
      ((C.spatialFlagComplex t ⊓ C.spatialFlagComplex t').orderedProd
        (⊤ : PreAbstractSimplicialComplex (Fin 2))).map
        (fun p : V × Fin 2 ↦ (p.1, if p.2 = 0 then t else t')) := by
  let S := C.spatialFlagComplex t ⊓ C.spatialFlagComplex t'
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_prismStack_iff, PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨σ, hσ, hτσ⟩
    rw [hatcherPrism_def, PreAbstractSimplicialComplex.mem_map_iff] at hτσ
    obtain ⟨ρ, hρ, rfl⟩ := hτσ
    rw [PreAbstractSimplicialComplex.mem_orderedProd_iff] at hρ
    obtain ⟨hρ₁, hρ₂, hchain⟩ := hρ
    obtain ⟨hρne, hρsub⟩ := PreAbstractSimplicialComplex.mem_simplex.mp hρ₁
    exact ⟨ρ, PreAbstractSimplicialComplex.mem_orderedProd_iff.mpr
      ⟨(S.isRelLowerSet_faces hσ).2 hρsub hρne, hρ₂, hchain⟩, rfl⟩
  · rintro ⟨ρ, hρ, rfl⟩
    rw [PreAbstractSimplicialComplex.mem_orderedProd_iff] at hρ
    obtain ⟨hρ₁, hρ₂, hchain⟩ := hρ
    refine ⟨ρ.image Prod.fst, hρ₁, ?_⟩
    rw [hatcherPrism_def, PreAbstractSimplicialComplex.mem_map_iff]
    refine ⟨ρ, PreAbstractSimplicialComplex.mem_orderedProd_iff.mpr
      ⟨PreAbstractSimplicialComplex.mem_simplex.mpr
        ⟨(S.isRelLowerSet_faces hρ₁).1, Finset.Subset.rfl⟩, hρ₂, hchain⟩, rfl⟩

/-- For `t < t'`, the Euler characteristic of the prism stack `C.prismStack t t'` equals that of
the persistent spatial intersection `C.spatialFlagComplex t ⊓ C.spatialFlagComplex t'`. -/
theorem eulerChar_prismStack_eq (C : ContactSequence V) {t t' : ℝ} (htt' : t < t') :
    (C.prismStack t t').eulerChar =
      (C.spatialFlagComplex t ⊓ C.spatialFlagComplex t').eulerChar := by
  have hS : (C.spatialFlagComplex t ⊓ C.spatialFlagComplex t').faces.Finite :=
    (C.finite_faces_spatialFlagComplex t).subset Set.inter_subset_left
  have htop : (⊤ : PreAbstractSimplicialComplex (Fin 2)).faces.Finite := by
    simpa only [PreAbstractSimplicialComplex.simplex_univ] using
      (PreAbstractSimplicialComplex.finite_faces_simplex (Finset.univ : Finset (Fin 2)))
  have hprod : ((C.spatialFlagComplex t ⊓ C.spatialFlagComplex t').orderedProd
      (⊤ : PreAbstractSimplicialComplex (Fin 2))).faces.Finite :=
    PreAbstractSimplicialComplex.finite_faces_orderedProd hS htop
  rw [C.prismStack_eq_map_orderedProd t t',
    eulerChar_map_of_injective hprod (prismMap_inj htt'.ne),
    eulerChar_orderedProd_top_eq hS]

private lemma spacetimeFlagComplex_inf_eq_bot (C : ContactSequence V) {t₁ t₂ : ℝ}
    (ht : t₁ ≠ t₂) : C.spacetimeFlagComplex t₁ ⊓ C.spacetimeFlagComplex t₂ = ⊥ := by
  refine SetLike.ext fun τ ↦ ⟨fun hτ ↦ ?_, False.elim⟩
  obtain ⟨hτ₁, hτ₂⟩ := PreAbstractSimplicialComplex.mem_inf.mp hτ
  have hfst := (mem_spacetimeFlagComplex_iff.mp hτ₁).1
  obtain ⟨p, hp⟩ := Finset.image_nonempty.mp ((C.spatialFlagComplex t₁).isRelLowerSet_faces hfst).1
  exact ht ((mem_spacetimeFlagComplex_iff.mp hτ₁).2 p hp |>.symm.trans
    ((mem_spacetimeFlagComplex_iff.mp hτ₂).2 p hp))

private lemma eulerChar_biSup_spacetimeFlagComplex (C : ContactSequence V) (T : Finset ℝ) :
    (⨆ t ∈ T, C.spacetimeFlagComplex t).eulerChar =
      ∑ t ∈ T, (C.spacetimeFlagComplex t).eulerChar := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert t₀ T ht₀ ih =>
    have hsup : (⨆ t ∈ insert t₀ T, C.spacetimeFlagComplex t) =
        C.spacetimeFlagComplex t₀ ⊔ (⨆ t ∈ T, C.spacetimeFlagComplex t) := by
      refine SetLike.ext fun τ ↦ ?_
      rw [PreAbstractSimplicialComplex.mem_sup, mem_biSup_finset_iff, mem_biSup_finset_iff]
      simp only [Finset.mem_insert]
      exact ⟨fun ⟨t, ht, hτ⟩ ↦ ht.elim (fun h ↦ Or.inl (h ▸ hτ)) (fun h ↦ Or.inr ⟨t, h, hτ⟩),
        fun h ↦ h.elim (fun hτ ↦ ⟨t₀, Or.inl rfl, hτ⟩)
          (fun ⟨t, ht, hτ⟩ ↦ ⟨t, Or.inr ht, hτ⟩)⟩
    have hinf : C.spacetimeFlagComplex t₀ ⊓ (⨆ t ∈ T, C.spacetimeFlagComplex t) = ⊥ := by
      refine SetLike.ext fun τ ↦ ⟨fun hτ ↦ ?_, False.elim⟩
      obtain ⟨hτ₀, hτT⟩ := PreAbstractSimplicialComplex.mem_inf.mp hτ
      obtain ⟨t, ht, hτt⟩ := mem_biSup_finset_iff.mp hτT
      have hne : t₀ ≠ t := fun h ↦ ht₀ (h ▸ ht)
      have hbot : τ ∈ C.spacetimeFlagComplex t₀ ⊓ C.spacetimeFlagComplex t :=
        PreAbstractSimplicialComplex.mem_inf.mpr ⟨hτ₀, hτt⟩
      rw [C.spacetimeFlagComplex_inf_eq_bot hne] at hbot
      exact hbot
    have hfinT : (⨆ t ∈ T, C.spacetimeFlagComplex t).faces.Finite :=
      finite_faces_biSup_finset fun t _ ↦ C.finite_faces_spacetimeFlagComplex t
    rw [hsup, eulerChar_sup_eq_add_sub_inf (C.finite_faces_spacetimeFlagComplex t₀) hfinT,
      hinf, PreAbstractSimplicialComplex.eulerChar_bot, sub_zero, ih,
      Finset.sum_insert ht₀]

private lemma prismStack_inf_spacetimeFlagComplex_of (C : ContactSequence V) {t t' s : ℝ}
    (hs : ∀ ⦃σ : Finset V⦄, σ ∈ C.spatialFlagComplex t ⊓ C.spatialFlagComplex t' →
      hatcherPrism σ t t' ⊓ C.spacetimeFlagComplex s =
        PreAbstractSimplicialComplex.simplex (σ.image (fun v ↦ (v, s)))) :
    C.prismStack t t' ⊓ C.spacetimeFlagComplex s =
      (C.spatialFlagComplex t ⊓ C.spatialFlagComplex t').map (fun v ↦ (v, s)) := by
  refine SetLike.ext fun τ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_inf, mem_prismStack_iff,
    PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨⟨σ, hσ, hτσ⟩, hτ_snap⟩
    have hinf : τ ∈ hatcherPrism σ t t' ⊓ C.spacetimeFlagComplex s :=
      PreAbstractSimplicialComplex.mem_inf.mpr ⟨hτσ, hτ_snap⟩
    rw [hs hσ, PreAbstractSimplicialComplex.mem_simplex] at hinf
    obtain ⟨hτne, hτsub⟩ := hinf
    have hsnd : ∀ p ∈ τ, p.2 = s := (mem_spacetimeFlagComplex_iff.mp hτ_snap).2
    have hfst : τ.image Prod.fst ⊆ σ := fun v hv ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp (hτsub hp)
      exact (congrArg Prod.fst hweq) ▸ hw
    refine ⟨τ.image Prod.fst,
      ((C.spatialFlagComplex t ⊓ C.spatialFlagComplex t').isRelLowerSet_faces hσ).2
        hfst (hτne.image _), ?_⟩
    ext p
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
      exact (hsnd q hq) ▸ hq
    · intro hp
      exact ⟨p.1, Finset.mem_image_of_mem _ hp, Prod.ext rfl (hsnd p hp).symm⟩
  · rintro ⟨σ, hσ, rfl⟩
    have hσne := ((C.spatialFlagComplex t).isRelLowerSet_faces
      (PreAbstractSimplicialComplex.mem_inf.mp hσ).1).1
    have hmem : σ.image (fun v ↦ (v, s)) ∈ hatcherPrism σ t t' ⊓ C.spacetimeFlagComplex s := by
      rw [hs hσ, PreAbstractSimplicialComplex.mem_simplex]
      exact ⟨hσne.image _, Finset.Subset.rfl⟩
    obtain ⟨h1, h2⟩ := PreAbstractSimplicialComplex.mem_inf.mp hmem
    exact ⟨⟨σ, hσ, h1⟩, h2⟩

private lemma prismStack_inf_spacetimeFlagComplex_left (C : ContactSequence V) (t t' : ℝ) :
    C.prismStack t t' ⊓ C.spacetimeFlagComplex t =
      (C.spatialFlagComplex t ⊓ C.spatialFlagComplex t').map (fun v ↦ (v, t)) :=
  C.prismStack_inf_spacetimeFlagComplex_of fun _ hσ ↦ hatcherPrism_inf_spacetimeFlagComplex_left hσ

private lemma prismStack_inf_spacetimeFlagComplex_right (C : ContactSequence V) (t t' : ℝ) :
    C.prismStack t t' ⊓ C.spacetimeFlagComplex t' =
      (C.spatialFlagComplex t ⊓ C.spatialFlagComplex t').map (fun v ↦ (v, t')) :=
  C.prismStack_inf_spacetimeFlagComplex_of fun _ hσ ↦
    hatcherPrism_inf_spacetimeFlagComplex_right hσ

private lemma prismStack_inf_spacetimeFlagComplex_ne (C : ContactSequence V) {t t' s : ℝ}
    (ht : s ≠ t) (ht' : s ≠ t') :
    C.prismStack t t' ⊓ C.spacetimeFlagComplex s = ⊥ := by
  refine SetLike.ext fun τ ↦ ⟨fun hτ ↦ ?_, False.elim⟩
  obtain ⟨hτ_prism, hτ_snap⟩ := PreAbstractSimplicialComplex.mem_inf.mp hτ
  obtain ⟨σ, _, hτσ⟩ := mem_prismStack_iff.mp hτ_prism
  have hbot : τ ∈ hatcherPrism σ t t' ⊓ C.spacetimeFlagComplex s :=
    PreAbstractSimplicialComplex.mem_inf.mpr ⟨hτσ, hτ_snap⟩
  rw [hatcherPrism_inf_spacetimeFlagComplex_ne ht ht'] at hbot
  exact hbot

private lemma prismStack_inf_biSup_spacetimeFlagComplex_eq (C : ContactSequence V)
    {t t' : ℝ} (ht : t ∈ C.activeTimesFinset) (ht' : t' ∈ C.activeTimesFinset) :
    C.prismStack t t' ⊓ (⨆ s ∈ C.activeTimesFinset, C.spacetimeFlagComplex s) =
      (C.prismStack t t' ⊓ C.spacetimeFlagComplex t) ⊔
        (C.prismStack t t' ⊓ C.spacetimeFlagComplex t') := by
  refine SetLike.ext fun τ ↦ ?_
  simp only [PreAbstractSimplicialComplex.mem_inf, PreAbstractSimplicialComplex.mem_sup,
    mem_biSup_finset_iff]
  constructor
  · rintro ⟨hτ_prism, s, _, hτ_snap⟩
    by_cases hst : s = t
    · subst hst; exact Or.inl ⟨hτ_prism, hτ_snap⟩
    · by_cases hst' : s = t'
      · subst hst'; exact Or.inr ⟨hτ_prism, hτ_snap⟩
      · have hbot : τ ∈ C.prismStack t t' ⊓ C.spacetimeFlagComplex s :=
          PreAbstractSimplicialComplex.mem_inf.mpr ⟨hτ_prism, hτ_snap⟩
        rw [C.prismStack_inf_spacetimeFlagComplex_ne hst hst'] at hbot
        exact False.elim hbot
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, t, ht, h2⟩
    · exact ⟨h1, t', ht', h2⟩

private lemma eulerChar_prismStack_inf_biSup_spacetimeFlagComplex (C : ContactSequence V)
    {t t' : ℝ} (htt' : t < t') (ht : t ∈ C.activeTimesFinset) (ht' : t' ∈ C.activeTimesFinset) :
    (C.prismStack t t' ⊓ (⨆ s ∈ C.activeTimesFinset, C.spacetimeFlagComplex s)).eulerChar =
      2 * (C.spatialFlagComplex t ⊓ C.spatialFlagComplex t').eulerChar := by
  let A := C.prismStack t t' ⊓ C.spacetimeFlagComplex t
  let B := C.prismStack t t' ⊓ C.spacetimeFlagComplex t'
  have hA : A.faces.Finite :=
    (C.finite_faces_prismStack t t').subset Set.inter_subset_left
  have hB : B.faces.Finite :=
    (C.finite_faces_prismStack t t').subset Set.inter_subset_left
  have hS : (C.spatialFlagComplex t ⊓ C.spatialFlagComplex t').faces.Finite :=
    (C.finite_faces_spatialFlagComplex t).subset Set.inter_subset_left
  have hAB : A ⊓ B = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro τ hτ
    obtain ⟨hτA, hτB⟩ := PreAbstractSimplicialComplex.mem_inf.mp hτ
    have hbot : τ ∈ C.spacetimeFlagComplex t ⊓ C.spacetimeFlagComplex t' :=
      PreAbstractSimplicialComplex.mem_inf.mpr
        ⟨(PreAbstractSimplicialComplex.mem_inf.mp hτA).2,
         (PreAbstractSimplicialComplex.mem_inf.mp hτB).2⟩
    rw [C.spacetimeFlagComplex_inf_eq_bot htt'.ne] at hbot
    exact hbot
  have heA : A.eulerChar = (C.spatialFlagComplex t ⊓ C.spatialFlagComplex t').eulerChar := by
    change (C.prismStack t t' ⊓ C.spacetimeFlagComplex t).eulerChar = _
    rw [C.prismStack_inf_spacetimeFlagComplex_left t t']
    exact eulerChar_map_of_injective hS fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have heB : B.eulerChar = (C.spatialFlagComplex t ⊓ C.spatialFlagComplex t').eulerChar := by
    change (C.prismStack t t' ⊓ C.spacetimeFlagComplex t').eulerChar = _
    rw [C.prismStack_inf_spacetimeFlagComplex_right t t']
    exact eulerChar_map_of_injective hS fun _ _ h ↦ (Prod.ext_iff.mp h).1
  rw [C.prismStack_inf_biSup_spacetimeFlagComplex_eq ht ht']
  change (A ⊔ B).eulerChar = _
  rw [eulerChar_sup_eq_add_sub_inf hA hB, hAB, PreAbstractSimplicialComplex.eulerChar_bot,
    sub_zero, heA, heB, two_mul]

private lemma prismStack_inf_prismStack_le_biSup (C : ContactSequence V) {K : ℕ}
    {p q : ℝ × ℝ} (hp : p ∈ C.activeTimePairs K) (hq : q ∈ C.activeTimePairs K) (hpq : p ≠ q) :
    C.prismStack p.1 p.2 ⊓ C.prismStack q.1 q.2 ≤
      ⨆ s ∈ C.activeTimesFinset, C.spacetimeFlagComplex s := by
  intro τ hτ
  obtain ⟨hτp, hτq⟩ := PreAbstractSimplicialComplex.mem_inf.mp hτ
  obtain ⟨σ₁, hσ₁, hτσ₁⟩ := mem_prismStack_iff.mp hτp
  obtain ⟨σ₂, _, hτσ₂⟩ := mem_prismStack_iff.mp hτq
  have hp_lt : p.1 < p.2 := C.lt_of_mem_activeTimePairs hp
  have hq_lt : q.1 < q.2 := C.lt_of_mem_activeTimePairs hq
  have hp_act := C.mem_activeTimes_of_mem_activeTimePairs hp
  have hfst : τ.image Prod.fst ⊆ σ₁ := fst_image_subset_of_mem_hatcherPrism hτσ₁
  have hτne : τ.Nonempty := (mem_hatcherPrism_iff.mp hτσ₁).1
  have hnot_both : ¬ ((∃ x ∈ τ, x.2 = p.1) ∧ (∃ y ∈ τ, y.2 = p.2)) := by
    rintro ⟨⟨x, hx, hxp⟩, ⟨y, hy, hyp⟩⟩
    have hxq : x.2 = q.1 ∨ x.2 = q.2 := snd_subset_pair_of_mem_hatcherPrism hτσ₂ hx
    have hyq : y.2 = q.1 ∨ y.2 = q.2 := snd_subset_pair_of_mem_hatcherPrism hτσ₂ hy
    rw [hxp] at hxq
    rw [hyp] at hyq
    rcases hxq with h11 | h12 <;> rcases hyq with h21 | h22
    · linarith
    · exact hpq (Prod.ext h11 h22)
    · linarith
    · linarith
  by_cases h1 : ∃ x ∈ τ, x.2 = p.1
  · have hall : ∀ y ∈ τ, y.2 = p.1 := fun y hy ↦ by
      rcases snd_subset_pair_of_mem_hatcherPrism hτσ₁ hy with hy1 | hy2
      · exact hy1
      · exact absurd ⟨h1, ⟨y, hy, hy2⟩⟩ hnot_both
    have hmem : τ ∈ C.spacetimeFlagComplex p.1 :=
      mem_spacetimeFlagComplex_iff.mpr
        ⟨((C.spatialFlagComplex p.1).isRelLowerSet_faces
          (PreAbstractSimplicialComplex.mem_inf.mp hσ₁).1).2 hfst (hτne.image _), hall⟩
    exact mem_biSup_finset_iff.mpr ⟨p.1, mem_activeTimesFinset_iff.mpr hp_act.1, hmem⟩
  · have hall : ∀ y ∈ τ, y.2 = p.2 := fun y hy ↦ by
      rcases snd_subset_pair_of_mem_hatcherPrism hτσ₁ hy with hy1 | hy2
      · exact absurd ⟨y, hy, hy1⟩ h1
      · exact hy2
    have hmem : τ ∈ C.spacetimeFlagComplex p.2 :=
      mem_spacetimeFlagComplex_iff.mpr
        ⟨((C.spatialFlagComplex p.2).isRelLowerSet_faces
          (PreAbstractSimplicialComplex.mem_inf.mp hσ₁).2).2 hfst (hτne.image _), hall⟩
    exact mem_biSup_finset_iff.mpr ⟨p.2, mem_activeTimesFinset_iff.mpr hp_act.2, hmem⟩

private lemma eulerChar_biSup_spacetime_sup_prismStacks (C : ContactSequence V) (K : ℕ)
    (Q : Finset (ℝ × ℝ)) (hQ : Q ⊆ C.activeTimePairsFinset K) :
    ((⨆ s ∈ C.activeTimesFinset, C.spacetimeFlagComplex s) ⊔
        (⨆ p ∈ Q, C.prismStack p.1 p.2)).eulerChar =
      (⨆ s ∈ C.activeTimesFinset, C.spacetimeFlagComplex s).eulerChar -
        ∑ p ∈ Q, (C.spatialFlagComplex p.1 ⊓ C.spatialFlagComplex p.2).eulerChar := by
  let S := ⨆ s ∈ C.activeTimesFinset, C.spacetimeFlagComplex s
  have hS : S.faces.Finite :=
    finite_faces_biSup_finset fun s _ ↦ C.finite_faces_spacetimeFlagComplex s
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q hp ih =>
    have hQsub : Q ⊆ C.activeTimePairsFinset K := Finset.Subset.trans (Finset.subset_insert p Q) hQ
    have hp_mem : p ∈ C.activeTimePairs K :=
      mem_activeTimePairsFinset_iff.mp (hQ (Finset.mem_insert_self p Q))
    have hp_lt : p.1 < p.2 := C.lt_of_mem_activeTimePairs hp_mem
    have hp_act := C.mem_activeTimes_of_mem_activeTimePairs hp_mem
    have hp1 : p.1 ∈ C.activeTimesFinset := mem_activeTimesFinset_iff.mpr hp_act.1
    have hp2 : p.2 ∈ C.activeTimesFinset := mem_activeTimesFinset_iff.mpr hp_act.2
    let U := S ⊔ (⨆ q ∈ Q, C.prismStack q.1 q.2)
    have hU : U.faces.Finite := hS.union (finite_faces_biSup_finset fun q _ ↦
      C.finite_faces_prismStack q.1 q.2)
    have hsup : S ⊔ (⨆ q ∈ insert p Q, C.prismStack q.1 q.2) = C.prismStack p.1 p.2 ⊔ U := by
      have hi : (⨆ q ∈ insert p Q, C.prismStack q.1 q.2) =
          C.prismStack p.1 p.2 ⊔ (⨆ q ∈ Q, C.prismStack q.1 q.2) := by
        refine SetLike.ext fun τ ↦ ?_
        rw [PreAbstractSimplicialComplex.mem_sup, mem_biSup_finset_iff, mem_biSup_finset_iff]
        simp only [Finset.mem_insert]
        exact ⟨fun ⟨q, hq, hτq⟩ ↦ hq.elim (fun h ↦ Or.inl (h ▸ hτq)) (fun h ↦ Or.inr ⟨q, h, hτq⟩),
          fun h ↦ h.elim (fun hτ ↦ ⟨p, Or.inl rfl, hτ⟩)
            (fun ⟨q, hq, hτq⟩ ↦ ⟨q, Or.inr hq, hτq⟩)⟩
      rw [hi, ← sup_assoc, sup_comm S (C.prismStack p.1 p.2), sup_assoc]
    have hinf_eq : C.prismStack p.1 p.2 ⊓ U = C.prismStack p.1 p.2 ⊓ S := by
      refine le_antisymm ?_ (inf_le_inf_left _ le_sup_left)
      intro τ hτ
      obtain ⟨hτp, hτU⟩ := PreAbstractSimplicialComplex.mem_inf.mp hτ
      rcases PreAbstractSimplicialComplex.mem_sup.mp hτU with hτS | hτQ
      · exact PreAbstractSimplicialComplex.mem_inf.mpr ⟨hτp, hτS⟩
      · obtain ⟨q, hqQ, hτq⟩ := mem_biSup_finset_iff.mp hτQ
        have hq_mem : q ∈ C.activeTimePairs K := mem_activeTimePairsFinset_iff.mp (hQsub hqQ)
        have hpq : p ≠ q := fun h ↦ hp (h ▸ hqQ)
        exact PreAbstractSimplicialComplex.mem_inf.mpr
          ⟨hτp, C.prismStack_inf_prismStack_le_biSup hp_mem hq_mem hpq
            (PreAbstractSimplicialComplex.mem_inf.mpr ⟨hτp, hτq⟩)⟩
    have hih := ih hQsub
    change U.eulerChar = S.eulerChar - ∑ q ∈ Q, _ at hih
    change (S ⊔ (⨆ q ∈ insert p Q, C.prismStack q.1 q.2)).eulerChar = _
    rw [hsup, eulerChar_sup_eq_add_sub_inf (C.finite_faces_prismStack p.1 p.2) hU,
      hinf_eq, C.eulerChar_prismStack_eq hp_lt,
      C.eulerChar_prismStack_inf_biSup_spacetimeFlagComplex hp_lt hp1 hp2, hih,
      Finset.sum_insert hp]
    ring

/-- Exact Gauss–Bonnet Euler characteristic decomposition of the spatiotemporal prism complex:
the inclusion–exclusion remainder `R(C)` vanishes identically, leaving the sum of snapshot Euler
characteristics minus the sum of persistent spatial-intersection Euler characteristics over all
pairs in `C.activeTimePairsFinset K`. -/
theorem eulerChar_spatiotemporalPrismComplex_eq (C : ContactSequence V) (K : ℕ) :
    (C.spatiotemporalPrismComplex K).eulerChar =
      (∑ t ∈ C.activeTimesFinset, (C.spacetimeFlagComplex t).eulerChar) -
        ∑ p ∈ C.activeTimePairsFinset K,
          (C.spatialFlagComplex p.1 ⊓ C.spatialFlagComplex p.2).eulerChar := by
  have heq : C.spatiotemporalPrismComplex K =
      (⨆ t ∈ C.activeTimesFinset, C.spacetimeFlagComplex t) ⊔
        (⨆ p ∈ C.activeTimePairsFinset K, C.prismStack p.1 p.2) := by
    refine SetLike.ext fun τ ↦ ?_
    rw [mem_spatiotemporalPrismComplex_iff, PreAbstractSimplicialComplex.mem_sup,
      mem_biSup_finset_iff, mem_biSup_finset_iff]
    simp only [mem_activeTimesFinset_iff, mem_activeTimePairsFinset_iff]
  rw [heq,
    C.eulerChar_biSup_spacetime_sup_prismStacks K (C.activeTimePairsFinset K) Finset.Subset.rfl,
    C.eulerChar_biSup_spacetimeFlagComplex C.activeTimesFinset]

/-- Spatial form of `eulerChar_spatiotemporalPrismComplex_eq`, replacing each spacetime snapshot
Euler characteristic with `(C.spatialFlagComplex t).eulerChar`. -/
theorem eulerChar_spatiotemporalPrismComplex_eq_spatial (C : ContactSequence V) (K : ℕ) :
    (C.spatiotemporalPrismComplex K).eulerChar =
      (∑ t ∈ C.activeTimesFinset, (C.spatialFlagComplex t).eulerChar) -
        ∑ p ∈ C.activeTimePairsFinset K,
          (C.spatialFlagComplex p.1 ⊓ C.spatialFlagComplex p.2).eulerChar := by
  rw [C.eulerChar_spatiotemporalPrismComplex_eq K]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ C.eulerChar_spacetimeFlagComplex_eq t

end SpatiotemporalGaussBonnet

end ContactSequence

/-! ### Concrete non-vacuity witness -/

section NonVacuityWitness

private def witnessContactSequence : ContactSequence (Fin 3) where
  contacts := {((0 : Fin 3), (1 : Fin 3), (0 : ℝ)), (1, 2, 0), (0, 2, 0), (0, 1, 1), (1, 2, 2)}
  finite_contacts :=
    ((Set.finite_singleton _).insert _).insert _ |>.insert _ |>.insert _
  loopless := by
    intro i j t hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ |
      ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> decide

private lemma witness_activeTimesFinset :
    witnessContactSequence.activeTimesFinset = {(0 : ℝ), 1, 2} := by
  ext t
  simp only [ContactSequence.mem_activeTimesFinset_iff, ContactSequence.mem_activeTimes_iff,
    witnessContactSequence, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, j, h⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, Or.inl rfl⟩
    · exact ⟨0, 1, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact ⟨1, 2, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩

private lemma witness_activeTimesList :
    witnessContactSequence.activeTimesList = [(0 : ℝ), 1, 2] := by
  rw [ContactSequence.activeTimesList_def, witness_activeTimesFinset]
  have heq : ({(0 : ℝ), 1, 2} : Finset ℝ) = ([(0 : ℝ), 1, 2] : List ℝ).toFinset := by
    ext x; simp
  rw [heq]; exact (List.toFinset_sort (· ≤ ·) (by simp)).mpr (by norm_num)

private lemma witness_activeTimePairsFinset :
    witnessContactSequence.activeTimePairsFinset 1 = {((0 : ℝ), 1), (1, 2)} := by
  ext p
  rw [ContactSequence.mem_activeTimePairsFinset_iff, ContactSequence.mem_activeTimePairs_iff,
    witness_activeTimesList]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, j, hi, hj, hpos, hle, rfl⟩
    have hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by omega
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, 1, by omega, by omega, by omega, by omega, rfl⟩
    · exact ⟨1, 2, by omega, by omega, by omega, by omega, rfl⟩

private lemma witness_adj_iff (t : ℝ) (u v : Fin 3) :
    (witnessContactSequence.instantaneousGraph t).Adj u v ↔
      (t = 0 ∧ u ≠ v) ∨ (t = 1 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
        (t = 2 ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))) := by
  rw [ContactSequence.instantaneousGraph_adj]
  simp only [witnessContactSequence, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  fin_cases u <;> fin_cases v <;> simp

private lemma witness_spatial_zero :
    witnessContactSequence.spatialFlagComplex 0 =
      PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin 3)) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [ContactSequence.mem_spatialFlagComplex_iff, PreAbstractSimplicialComplex.mem_simplex]
  refine ⟨fun ⟨hne, _, _⟩ ↦ ⟨hne, Finset.subset_univ σ⟩, fun ⟨hne, _⟩ ↦ ⟨hne, ?_, ?_⟩⟩
  · intro v _; rw [ContactSequence.mem_activeVerticesAt_iff]
    fin_cases v
    · exact ⟨1, (witness_adj_iff 0 0 1).mpr (Or.inl ⟨rfl, by decide⟩)⟩
    · exact ⟨0, (witness_adj_iff 0 1 0).mpr (Or.inl ⟨rfl, by decide⟩)⟩
    · exact ⟨0, (witness_adj_iff 0 2 0).mpr (Or.inl ⟨rfl, by decide⟩)⟩
  · exact fun u _ v _ huv ↦ (witness_adj_iff 0 u v).mpr (Or.inl ⟨rfl, huv⟩)

private lemma witness_spatial_pair {t : ℝ} {a b : Fin 3}
    (hadj : ∀ u v, (witnessContactSequence.instantaneousGraph t).Adj u v ↔
      (u = a ∧ v = b) ∨ (u = b ∧ v = a)) :
    witnessContactSequence.spatialFlagComplex t =
      PreAbstractSimplicialComplex.simplex ({a, b} : Finset (Fin 3)) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [ContactSequence.mem_spatialFlagComplex_iff, PreAbstractSimplicialComplex.mem_simplex]
  constructor
  · rintro ⟨hne, hact, _⟩
    refine ⟨hne, fun v hv ↦ ?_⟩
    obtain ⟨_, hw⟩ := ContactSequence.mem_activeVerticesAt_iff.mp (hact hv)
    rcases (hadj _ _).mp hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  · rintro ⟨hne, hsub⟩
    refine ⟨hne, fun v hv ↦ ?_, fun u hu v hv huv ↦ ?_⟩
    · rw [ContactSequence.mem_activeVerticesAt_iff]
      rcases (by simpa using hsub hv : v = a ∨ v = b) with hva | hvb
      · exact ⟨b, (hadj _ _).mpr (Or.inl ⟨hva, rfl⟩)⟩
      · exact ⟨a, (hadj _ _).mpr (Or.inr ⟨hvb, rfl⟩)⟩
    · rw [hadj]
      rcases (by simpa using hsub hu : u = a ∨ u = b) with hua | hub <;>
        rcases (by simpa using hsub hv : v = a ∨ v = b) with hva | hvb
      · exact absurd (hua.trans hva.symm) huv
      · exact Or.inl ⟨hua, hvb⟩
      · exact Or.inr ⟨hub, hva⟩
      · exact absurd (hub.trans hvb.symm) huv

private lemma witness_spatial_one :
    witnessContactSequence.spatialFlagComplex 1 =
      PreAbstractSimplicialComplex.simplex ({0, 1} : Finset (Fin 3)) :=
  witness_spatial_pair fun u v ↦ by rw [witness_adj_iff]; norm_num

private lemma witness_spatial_two :
    witnessContactSequence.spatialFlagComplex 2 =
      PreAbstractSimplicialComplex.simplex ({1, 2} : Finset (Fin 3)) :=
  witness_spatial_pair fun u v ↦ by rw [witness_adj_iff]; norm_num

private lemma simplex_inf_eq {α : Type*} [DecidableEq α] (A B : Finset α) :
    PreAbstractSimplicialComplex.simplex A ⊓ PreAbstractSimplicialComplex.simplex B =
      PreAbstractSimplicialComplex.simplex (A ∩ B) := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [PreAbstractSimplicialComplex.mem_inf, PreAbstractSimplicialComplex.mem_simplex,
    Finset.subset_inter_iff]
  tauto

private lemma witness_sum_snapshots :
    (∑ t ∈ witnessContactSequence.activeTimesFinset,
      (witnessContactSequence.spacetimeFlagComplex t).eulerChar) = 3 := by
  rw [witness_activeTimesFinset, Finset.sum_insert (by norm_num),
    Finset.sum_insert (by norm_num), Finset.sum_singleton,
    witnessContactSequence.eulerChar_spacetimeFlagComplex_eq 0,
    witnessContactSequence.eulerChar_spacetimeFlagComplex_eq 1,
    witnessContactSequence.eulerChar_spacetimeFlagComplex_eq 2,
    witness_spatial_zero, witness_spatial_one, witness_spatial_two,
    PreAbstractSimplicialComplex.eulerChar_simplex Finset.univ_nonempty,
    PreAbstractSimplicialComplex.eulerChar_simplex (Finset.insert_nonempty _ _),
    PreAbstractSimplicialComplex.eulerChar_simplex (Finset.insert_nonempty _ _)]
  norm_num

private lemma witness_sum_overlaps :
    (∑ p ∈ witnessContactSequence.activeTimePairsFinset 1,
      (witnessContactSequence.spatialFlagComplex p.1 ⊓
        witnessContactSequence.spatialFlagComplex p.2).eulerChar) = 2 := by
  have hpair : ((0 : ℝ), (1 : ℝ)) ∉ ({((1 : ℝ), (2 : ℝ))} : Finset (ℝ × ℝ)) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq]; norm_num
  rw [witness_activeTimePairsFinset, Finset.sum_insert hpair, Finset.sum_singleton,
    witness_spatial_zero, witness_spatial_one, witness_spatial_two, simplex_inf_eq, simplex_inf_eq,
    PreAbstractSimplicialComplex.eulerChar_simplex ⟨0, by decide⟩,
    PreAbstractSimplicialComplex.eulerChar_simplex ⟨1, by decide⟩]
  norm_num

/-- Non-vacuity witness for `ContactSequence.eulerChar_spatiotemporalPrismComplex_eq`: on a
concrete `3`-node, `3`-time-slice contact sequence with triangle `{0, 1, 2}` at `t = 0`, edge
`{0, 1}` at `t = 1`, edge `{1, 2}` at `t = 2`, and `K = 1`, the snapshot sum equals `3`, the
persistent-overlap sum equals `2`, and `χ(K_ST) = 1 + 1 + 1 - (1 + 1) = 1`. -/
theorem gaussBonnet_nonvacuity_witness :
    ∃ C : ContactSequence (Fin 3),
      C.activeTimesFinset = {(0 : ℝ), 1, 2} ∧
      C.activeTimePairsFinset 1 = {((0 : ℝ), 1), (1, 2)} ∧
      C.spatialFlagComplex 0 = PreAbstractSimplicialComplex.simplex Finset.univ ∧
      C.spatialFlagComplex 1 = PreAbstractSimplicialComplex.simplex {0, 1} ∧
      C.spatialFlagComplex 2 = PreAbstractSimplicialComplex.simplex {1, 2} ∧
      (∑ t ∈ C.activeTimesFinset, (C.spacetimeFlagComplex t).eulerChar) = 3 ∧
      (∑ p ∈ C.activeTimePairsFinset 1,
        (C.spatialFlagComplex p.1 ⊓ C.spatialFlagComplex p.2).eulerChar) = 2 ∧
      (C.spatiotemporalPrismComplex 1).eulerChar = 1 := by
  refine ⟨witnessContactSequence, witness_activeTimesFinset, witness_activeTimePairsFinset,
    witness_spatial_zero, witness_spatial_one, witness_spatial_two,
    witness_sum_snapshots, witness_sum_overlaps, ?_⟩
  rw [witnessContactSequence.eulerChar_spatiotemporalPrismComplex_eq 1,
    witness_sum_snapshots, witness_sum_overlaps]
  norm_num

end NonVacuityWitness

end Papers.arxiv_2605_15685

end
