module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Miller, "Two Generalizations of the G_0
   Dichotomy", arXiv:2610.25587, https://arxiv.org/abs/2610.25587. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25587.UniformAnalytic
public import PaperLib.SetTheory.Descriptive.QuasiBorel
public import TauCeti.SetTheory.Descriptive.Tree

import TauCeti.Topology.Instances.CantorSpace

/-!
# Uniform Separation and Section Independence

This module formalizes Section 2 (*Separation*) of B. Miller, *"Two Generalizations of the
$\mathbb{G}_0$ Dichotomy"* (`arXiv:2610.25587`):

1. **Pointwise separation (`Separates`)**:
   A set `B ⊆ X` separates `A₀` from `A₁` when `A₀ ⊆ B` and `Disjoint A₁ B`. We establish
   unfolding and complement-symmetry API (`Separates.symm_compl`), together with Lusin-type
   separation for disjoint subsets of `(ℕ → K) × X` with uniformly analytic sections
   (`exists_isQuasiBorel_separates`) over a discrete space `K` and a Hausdorff space `X`, proved
   via well-founded recursion on the tree of intersecting closure-approximations in
   `Descriptive.tree (K × ℕ × ℕ)`.
2. **Section independence (`IsSectionIndependent`)**:
   A subset `A ⊆ I × X` is `G`-independent for `G ⊆ I × (X × X)` when every vertical section
   `{x | (i, x) ∈ A}` is independent for `{p | (i, p) ∈ G}`. We establish unfolding and
   vertical-section disjointness characterizations (`isSectionIndependent_iff_disjoint`) and
   prove via a two-step symmetric reflection that every `G`-independent subset of `(ℕ → K) × X`
   with uniformly analytic sections is contained in a `G`-independent quasi-Borel set
   (`exists_isQuasiBorel_superset_isSectionIndependent`).

## Main declarations

- `Papers.arxiv_2610_25587.Separates`, `Papers.arxiv_2610_25587.separates_def`,
  `Papers.arxiv_2610_25587.separates_iff`, `Papers.arxiv_2610_25587.Separates.symm_compl`.
- `Papers.arxiv_2610_25587.exists_isQuasiBorel_separates`.
- `Papers.arxiv_2610_25587.IsSectionIndependent`,
  `Papers.arxiv_2610_25587.isSectionIndependent_def`,
  `Papers.arxiv_2610_25587.isSectionIndependent_iff`,
  `Papers.arxiv_2610_25587.isSectionIndependent_iff_disjoint`,
  `Papers.arxiv_2610_25587.isSectionIndependent_iff_forall_isIndependent`,
  `Papers.arxiv_2610_25587.IsSectionIndependent.mono`,
  `Papers.arxiv_2610_25587.exists_isQuasiBorel_superset_isSectionIndependent`.

## Source correspondence

- `uniformgzero.tex` (`arXiv:2610.25587`):
  - Section 2 (`Separation`): `Separates`, `separates_def`, `separates_iff`,
    `Separates.symm_compl`.
  - `\label{uniformseparation:pointwise}`: `exists_isQuasiBorel_separates`.
  - Section 2 (`G`-independence): `IsSectionIndependent`, `isSectionIndependent_def`,
    `isSectionIndependent_iff`, `isSectionIndependent_iff_disjoint`.
  - `\label{uniformseparation:graph}`: `exists_isQuasiBorel_superset_isSectionIndependent`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set TopologicalSpace Topology

namespace Papers.arxiv_2610_25587

/-! ### Separation of Sets -/

section Separation

/-- A subset `B ⊆ X` **separates** `A₀` from `A₁` if `A₀ ⊆ B` and `Disjoint A₁ B`. -/
def Separates {X : Type*} (B A₀ A₁ : Set X) : Prop :=
  A₀ ⊆ B ∧ Disjoint A₁ B

/-- Definitional unfolding of `Separates`. -/
lemma separates_def {X : Type*} (B A₀ A₁ : Set X) :
    Separates B A₀ A₁ = (A₀ ⊆ B ∧ Disjoint A₁ B) :=
  rfl

/-- Characterization of `Separates` in terms of inclusion and disjointness. -/
@[simp, grind =]
theorem separates_iff {X : Type*} {B A₀ A₁ : Set X} :
    Separates B A₀ A₁ ↔ A₀ ⊆ B ∧ Disjoint A₁ B :=
  Iff.rfl

/-- Complement symmetry of separation: `B` separates `A₀` from `A₁` if and only if `Bᶜ` separates
`A₁` from `A₀`. -/
theorem Separates.symm_compl {X : Type*} {B A₀ A₁ : Set X} :
    Separates B A₀ A₁ ↔ Separates Bᶜ A₁ A₀ := by
  simp only [separates_iff, Set.subset_compl_iff_disjoint_right,
    Set.disjoint_compl_right_iff_subset]
  exact and_comm

end Separation

/-! ### Pointwise Separation for Uniformly Analytic Sections -/

section PointwiseSeparation

private def fstWord {K : Type*} (w : List (K × ℕ × ℕ)) : List K :=
  w.map Prod.fst

private def sndWord {K : Type*} (w : List (K × ℕ × ℕ)) : List ℕ :=
  w.map fun x ↦ x.2.1

private def thdWord {K : Type*} (w : List (K × ℕ × ℕ)) : List ℕ :=
  w.map fun x ↦ x.2.2

private lemma fstWord_append_singleton {K : Type*} (w : List (K × ℕ × ℕ)) (x : K × ℕ × ℕ) :
    fstWord (w ++ [x]) = fstWord w ++ [x.1] := by
  simp [fstWord]

private lemma sndWord_append_singleton {K : Type*} (w : List (K × ℕ × ℕ)) (x : K × ℕ × ℕ) :
    sndWord (w ++ [x]) = sndWord w ++ [x.2.1] := by
  simp [sndWord]

private lemma thdWord_append_singleton {K : Type*} (w : List (K × ℕ × ℕ)) (x : K × ℕ × ℕ) :
    thdWord (w ++ [x]) = thdWord w ++ [x.2.2] := by
  simp [thdWord]

private lemma length_fstWord {K : Type*} (w : List (K × ℕ × ℕ)) :
    (fstWord w).length = w.length :=
  List.length_map _

private lemma length_sndWord {K : Type*} (w : List (K × ℕ × ℕ)) :
    (sndWord w).length = w.length :=
  List.length_map _

private lemma length_thdWord {K : Type*} (w : List (K × ℕ × ℕ)) :
    (thdWord w).length = w.length :=
  List.length_map _

private lemma mem_wordCylinder_append_singleton {α : Type*} {s : List α} {y : ℕ → α}
    (hy : y ∈ PiNat.wordCylinder s) :
    y ∈ PiNat.wordCylinder (s ++ [y s.length]) := by
  rw [PiNat.mem_wordCylinder_iff] at hy ⊢
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · rw [List.getElem_append_left hlt]
    exact hy i hlt
  · simp

private def analyticPiece {K X : Type*} (C : Set ((ℕ → K) × (ℕ → ℕ)))
    (φ : C → (ℕ → K) × X) (s : List K) (t : List ℕ) : Set ((ℕ → K) × X) :=
  φ '' {p : C | p.1.1 ∈ PiNat.wordCylinder s ∧ p.1.2 ∈ PiNat.wordCylinder t}

private lemma mem_analyticPiece_iff {K X : Type*} {C : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {s : List K} {t : List ℕ} {y : (ℕ → K) × X} :
    y ∈ analyticPiece C φ s t ↔
      ∃ p : C, (p.1.1 ∈ PiNat.wordCylinder s ∧ p.1.2 ∈ PiNat.wordCylinder t) ∧ φ p = y := by
  simp only [analyticPiece, Set.mem_image, Set.mem_ofPred_eq]

private lemma analyticPiece_nil {K X : Type*} {C : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} :
    analyticPiece C φ [] [] = Set.range φ := by
  ext y
  simp [mem_analyticPiece_iff]

private lemma analyticPiece_mono {K X : Type*} {C : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {s s' : List K} {t t' : List ℕ}
    (hs : s <+: s') (ht : t <+: t') :
    analyticPiece C φ s' t' ⊆ analyticPiece C φ s t := by
  rintro y ⟨p, ⟨hps, hpt⟩, rfl⟩
  exact ⟨p, ⟨hs.wordCylinder_subset hps, ht.wordCylinder_subset hpt⟩, rfl⟩

private def sepTree {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
    {C₀ C₁ : Set ((ℕ → K) × (ℕ → ℕ))}
    (φ₀ : C₀ → (ℕ → K) × X) (φ₁ : C₁ → (ℕ → K) × X) :
    Descriptive.tree (K × ℕ × ℕ) where
  val := {w : List (K × ℕ × ℕ) |
    (analyticPiece C₀ φ₀ (fstWord w) (sndWord w) ∩
      closure (analyticPiece C₁ φ₁ (fstWord w) (thdWord w))).Nonempty}
  property := by
    intro w a hw
    rw [Set.mem_ofPred_eq] at hw ⊢
    rw [fstWord_append_singleton, sndWord_append_singleton, thdWord_append_singleton] at hw
    refine hw.mono (Set.inter_subset_inter ?_ (closure_mono ?_))
    · exact analyticPiece_mono (List.prefix_append _ _) (List.prefix_append _ _)
    · exact analyticPiece_mono (List.prefix_append _ _) (List.prefix_append _ _)

private lemma tendsto_of_mem_cylinder {α : Type*} [TopologicalSpace α]
    {x : ℕ → ℕ → α} {z : ℕ → α} (hx : ∀ n, x n ∈ PiNat.cylinder z n) :
    Tendsto x atTop (𝓝 z) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_of_eventually_const (i₀ := i + 1)
    fun m hm ↦ PiNat.mem_cylinder_iff.mp (hx m) i (by omega)

private lemma exists_nat_cylinder_subset {K X : Type*} [TopologicalSpace K] [DiscreteTopology K]
    [TopologicalSpace X] {C : Set ((ℕ → K) × (ℕ → ℕ))} {φ : C → (ℕ → K) × X}
    (hφ_cont : Continuous φ) (q₀ : C) {U : Set X} (hUo : IsOpen U) (hq₀ : (φ q₀).2 ∈ U) :
    ∃ n : ℕ, ∀ q : C, q.1.1 ∈ PiNat.cylinder q₀.1.1 n →
      q.1.2 ∈ PiNat.cylinder q₀.1.2 n → (φ q).2 ∈ U := by
  obtain ⟨W, hWo, hWV⟩ := isOpen_induced_iff.mp (hUo.preimage (continuous_snd.comp hφ_cont))
  have hq₀W : q₀.1 ∈ W := hWV.symm.subset hq₀
  obtain ⟨W₁, W₂, hW₁o, hW₂o, hq₁W, hq₂W, hWsub⟩ := isOpen_prod_iff.mp hWo q₀.1.1 q₀.1.2 hq₀W
  obtain ⟨_, ⟨x₁, n₁, rfl⟩, hx₁_mem, hB₁sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ ↦ K)).exists_subset_of_mem_open hq₁W hW₁o
  obtain ⟨_, ⟨x₂, n₂, rfl⟩, hx₂_mem, hB₂sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ ↦ ℕ)).exists_subset_of_mem_open hq₂W hW₂o
  rw [← PiNat.mem_cylinder_iff_eq.mp hx₁_mem] at hB₁sub
  rw [← PiNat.mem_cylinder_iff_eq.mp hx₂_mem] at hB₂sub
  refine ⟨max n₁ n₂, fun q hq₁ hq₂ ↦ ?_⟩
  have hqW : q.1 ∈ W := hWsub ⟨hB₁sub (PiNat.cylinder_anti _ (le_max_left _ _) hq₁),
    hB₂sub (PiNat.cylinder_anti _ (le_max_right _ _) hq₂)⟩
  exact hWV.subset hqW

private lemma isWellFounded_sepTree {K X : Type*} [TopologicalSpace K] [DiscreteTopology K]
    [TopologicalSpace X] [T2Space X]
    {C₀ C₁ : Set ((ℕ → K) × (ℕ → ℕ))} (hC₀ : IsClosed C₀) (hC₁ : IsClosed C₁)
    {φ₀ : C₀ → (ℕ → K) × X} (hφ₀_cont : Continuous φ₀) (hφ₀_pp : IsParameterPreserving φ₀)
    {φ₁ : C₁ → (ℕ → K) × X} (hφ₁_cont : Continuous φ₁) (hφ₁_pp : IsParameterPreserving φ₁)
    (hdisj : Disjoint (Set.range φ₀) (Set.range φ₁)) :
    Descriptive.Tree.IsWellFounded (sepTree φ₀ φ₁) := by
  rw [Descriptive.Tree.isWellFounded_iff_forall_exists_notMem]
  intro f
  by_contra! hmem
  let w : ℕ → List (K × ℕ × ℕ) := fun n ↦ List.ofFn fun i : Fin n ↦ f i
  let σ : ℕ → K := fun i ↦ (f i).1
  let c₀ : ℕ → ℕ := fun i ↦ (f i).2.1
  let c₁ : ℕ → ℕ := fun i ↦ (f i).2.2
  have hfst : ∀ n : ℕ, PiNat.wordCylinder (fstWord (w n)) = PiNat.cylinder σ n := fun n ↦ by
    rw [fstWord, List.map_ofFn]
    change PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ σ i) = PiNat.cylinder σ n
    rw [← PiNat.reverse_res, PiNat.wordCylinder_reverse_res]
  have hsnd : ∀ n : ℕ, PiNat.wordCylinder (sndWord (w n)) = PiNat.cylinder c₀ n := fun n ↦ by
    rw [sndWord, List.map_ofFn]
    change PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ c₀ i) = PiNat.cylinder c₀ n
    rw [← PiNat.reverse_res, PiNat.wordCylinder_reverse_res]
  have hthd : ∀ n : ℕ, PiNat.wordCylinder (thdWord (w n)) = PiNat.cylinder c₁ n := fun n ↦ by
    rw [thdWord, List.map_ofFn]
    change PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ c₁ i) = PiNat.cylinder c₁ n
    rw [← PiNat.reverse_res, PiNat.wordCylinder_reverse_res]
  have hex₀ : ∀ n : ℕ, ∃ p : C₀,
      p.1.1 ∈ PiNat.cylinder σ n ∧ p.1.2 ∈ PiNat.cylinder c₀ n := by
    intro n
    obtain ⟨_, hp₀, _⟩ := hmem n
    obtain ⟨p, ⟨hp₁, hp₂⟩, _⟩ := mem_analyticPiece_iff.mp hp₀
    exact ⟨p, hfst n ▸ hp₁, hsnd n ▸ hp₂⟩
  have hex₁ : ∀ n : ℕ, ∃ p : C₁,
      p.1.1 ∈ PiNat.cylinder σ n ∧ p.1.2 ∈ PiNat.cylinder c₁ n := by
    intro n
    obtain ⟨_, _, hp₁⟩ := hmem n
    obtain ⟨_, hp₁'⟩ := closure_nonempty_iff.mp ⟨_, hp₁⟩
    obtain ⟨p, ⟨hp_s, hp_t⟩, _⟩ := mem_analyticPiece_iff.mp hp₁'
    exact ⟨p, hfst n ▸ hp_s, hthd n ▸ hp_t⟩
  choose p₀ hp₀_cyl hp₀_c0 using hex₀
  choose p₁ hp₁_cyl hp₁_c1 using hex₁
  have htend₀ : Tendsto (fun n ↦ (p₀ n).1) atTop (𝓝 (σ, c₀)) :=
    (tendsto_of_mem_cylinder hp₀_cyl).prodMk_nhds (tendsto_of_mem_cylinder hp₀_c0)
  have hC₀_mem : (σ, c₀) ∈ C₀ :=
    hC₀.mem_of_tendsto htend₀ (Eventually.of_forall fun n ↦ (p₀ n).2)
  have htend₁ : Tendsto (fun n ↦ (p₁ n).1) atTop (𝓝 (σ, c₁)) :=
    (tendsto_of_mem_cylinder hp₁_cyl).prodMk_nhds (tendsto_of_mem_cylinder hp₁_c1)
  have hC₁_mem : (σ, c₁) ∈ C₁ :=
    hC₁.mem_of_tendsto htend₁ (Eventually.of_forall fun n ↦ (p₁ n).2)
  let q₀ : C₀ := ⟨(σ, c₀), hC₀_mem⟩
  let q₁ : C₁ := ⟨(σ, c₁), hC₁_mem⟩
  have hne : (φ₀ q₀).2 ≠ (φ₁ q₁).2 := by
    intro heq
    have hpair : φ₀ q₀ = φ₁ q₁ :=
      Prod.ext ((isParameterPreserving_iff.mp hφ₀_pp q₀).trans
        (isParameterPreserving_iff.mp hφ₁_pp q₁).symm) heq
    exact Set.disjoint_left.mp hdisj (Set.mem_range_self q₀) (hpair ▸ Set.mem_range_self q₁)
  obtain ⟨U₀, U₁, hU₀, hU₁, hx₀, hx₁, hUdisj⟩ := t2_separation hne
  obtain ⟨n₀, hn₀⟩ := exists_nat_cylinder_subset hφ₀_cont q₀ hU₀ hx₀
  obtain ⟨n₁, hn₁⟩ := exists_nat_cylinder_subset hφ₁_cont q₁ hU₁ hx₁
  let n := max n₀ n₁
  have hsub₀ : analyticPiece C₀ φ₀ (fstWord (w n)) (sndWord (w n)) ⊆ Prod.snd ⁻¹' U₀ := by
    rintro y ⟨q, ⟨hq₁, hq₂⟩, rfl⟩
    rw [hfst n] at hq₁
    rw [hsnd n] at hq₂
    exact hn₀ q (PiNat.cylinder_anti _ (le_max_left _ _) hq₁)
      (PiNat.cylinder_anti _ (le_max_left _ _) hq₂)
  have hsub₁ :
      closure (analyticPiece C₁ φ₁ (fstWord (w n)) (thdWord (w n))) ⊆ Prod.snd ⁻¹' U₀ᶜ := by
    refine closure_minimal ?_ (hU₀.isClosed_compl.preimage continuous_snd)
    rintro y ⟨q, ⟨hq₁, hq₂⟩, rfl⟩ hyU₀
    rw [hfst n] at hq₁
    rw [hthd n] at hq₂
    exact Set.disjoint_left.mp hUdisj hyU₀
      (hn₁ q (PiNat.cylinder_anti _ (le_max_right _ _) hq₁)
        (PiNat.cylinder_anti _ (le_max_right _ _) hq₂))
  obtain ⟨z, hz₀, hz₁⟩ := hmem n
  exact hsub₁ hz₁ (hsub₀ hz₀)

private noncomputable def sepSetOnTree {K X : Type*} [TopologicalSpace K] [DiscreteTopology K]
    [TopologicalSpace X] [T2Space X]
    {C₀ C₁ : Set ((ℕ → K) × (ℕ → ℕ))} (hC₀ : IsClosed C₀) (hC₁ : IsClosed C₁)
    {φ₀ : C₀ → (ℕ → K) × X} (hφ₀_cont : Continuous φ₀) (hφ₀_pp : IsParameterPreserving φ₀)
    {φ₁ : C₁ → (ℕ → K) × X} (hφ₁_cont : Continuous φ₁) (hφ₁_pp : IsParameterPreserving φ₁)
    (hdisj : Disjoint (Set.range φ₀) (Set.range φ₁)) :
    sepTree φ₀ φ₁ → Set ((ℕ → K) × X) :=
  WellFounded.fix
    (Descriptive.Tree.isWellFounded_iff.mp
      (isWellFounded_sepTree hC₀ hC₁ hφ₀_cont hφ₀_pp hφ₁_cont hφ₁_pp hdisj))
    fun u rec ↦
      ⋃ α : K,
        (PiNat.wordCylinder (fstWord u.1 ++ [α]) ×ˢ (Set.univ : Set X)) ∩
          ⋃ m : ℕ, ⋂ n : ℕ,
            @dite (Set ((ℕ → K) × X)) (u.1 ++ [(α, m, n)] ∈ sepTree φ₀ φ₁)
              (Classical.propDecidable _)
              (fun h ↦ rec ⟨u.1 ++ [(α, m, n)], h⟩
                (Descriptive.Tree.childRel_iff.mpr ⟨(α, m, n), rfl⟩))
              (fun _ ↦ (closure (analyticPiece C₁ φ₁ (fstWord (u.1 ++ [(α, m, n)]))
                (thdWord (u.1 ++ [(α, m, n)]))))ᶜ)

private noncomputable def sepSet {K X : Type*} [TopologicalSpace K] [DiscreteTopology K]
    [TopologicalSpace X] [T2Space X]
    {C₀ C₁ : Set ((ℕ → K) × (ℕ → ℕ))} (hC₀ : IsClosed C₀) (hC₁ : IsClosed C₁)
    {φ₀ : C₀ → (ℕ → K) × X} (hφ₀_cont : Continuous φ₀) (hφ₀_pp : IsParameterPreserving φ₀)
    {φ₁ : C₁ → (ℕ → K) × X} (hφ₁_cont : Continuous φ₁) (hφ₁_pp : IsParameterPreserving φ₁)
    (hdisj : Disjoint (Set.range φ₀) (Set.range φ₁))
    (w : List (K × ℕ × ℕ)) : Set ((ℕ → K) × X) :=
  @dite (Set ((ℕ → K) × X)) (w ∈ sepTree φ₀ φ₁) (Classical.propDecidable _)
    (fun h ↦ sepSetOnTree hC₀ hC₁ hφ₀_cont hφ₀_pp hφ₁_cont hφ₁_pp hdisj ⟨w, h⟩)
    (fun _ ↦ (closure (analyticPiece C₁ φ₁ (fstWord w) (thdWord w)))ᶜ)

private lemma sepSet_eq_of_notMem {K X : Type*} [TopologicalSpace K] [DiscreteTopology K]
    [TopologicalSpace X] [T2Space X]
    {C₀ C₁ : Set ((ℕ → K) × (ℕ → ℕ))} (hC₀ : IsClosed C₀) (hC₁ : IsClosed C₁)
    {φ₀ : C₀ → (ℕ → K) × X} (hφ₀_cont : Continuous φ₀) (hφ₀_pp : IsParameterPreserving φ₀)
    {φ₁ : C₁ → (ℕ → K) × X} (hφ₁_cont : Continuous φ₁) (hφ₁_pp : IsParameterPreserving φ₁)
    (hdisj : Disjoint (Set.range φ₀) (Set.range φ₁))
    {w : List (K × ℕ × ℕ)} (hw : w ∉ sepTree φ₀ φ₁) :
    sepSet hC₀ hC₁ hφ₀_cont hφ₀_pp hφ₁_cont hφ₁_pp hdisj w =
      (closure (analyticPiece C₁ φ₁ (fstWord w) (thdWord w)))ᶜ :=
  dite_eq_right hw

private lemma sepSet_eq_of_mem {K X : Type*} [TopologicalSpace K] [DiscreteTopology K]
    [TopologicalSpace X] [T2Space X]
    {C₀ C₁ : Set ((ℕ → K) × (ℕ → ℕ))} (hC₀ : IsClosed C₀) (hC₁ : IsClosed C₁)
    {φ₀ : C₀ → (ℕ → K) × X} (hφ₀_cont : Continuous φ₀) (hφ₀_pp : IsParameterPreserving φ₀)
    {φ₁ : C₁ → (ℕ → K) × X} (hφ₁_cont : Continuous φ₁) (hφ₁_pp : IsParameterPreserving φ₁)
    (hdisj : Disjoint (Set.range φ₀) (Set.range φ₁))
    {w : List (K × ℕ × ℕ)} (hw : w ∈ sepTree φ₀ φ₁) :
    sepSet hC₀ hC₁ hφ₀_cont hφ₀_pp hφ₁_cont hφ₁_pp hdisj w =
      ⋃ α : K,
        (PiNat.wordCylinder (fstWord w ++ [α]) ×ˢ (Set.univ : Set X)) ∩
          ⋃ m : ℕ, ⋂ n : ℕ,
            sepSet hC₀ hC₁ hφ₀_cont hφ₀_pp hφ₁_cont hφ₁_pp hdisj (w ++ [(α, m, n)]) := by
  rw [sepSet, dite_eq_left hw, sepSetOnTree, WellFounded.fix_eq]
  refine Set.iUnion_congr fun α ↦
    congrArg _ (Set.iUnion_congr fun m ↦ Set.iInter_congr fun n ↦ ?_)
  by_cases h' : w ++ [(α, m, n)] ∈ sepTree φ₀ φ₁
  · rw [dite_eq_left h', sepSet, dite_eq_left h', sepSetOnTree]
  · rw [dite_eq_right h', sepSet, dite_eq_right h']

private lemma isQuasiBorel_and_separates_of_notMem {K X : Type*} [TopologicalSpace K]
    [TopologicalSpace X] {C₀ C₁ : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ₀ : C₀ → (ℕ → K) × X} {φ₁ : C₁ → (ℕ → K) × X}
    {w : List (K × ℕ × ℕ)} (hw : w ∉ sepTree φ₀ φ₁) :
    Descriptive.IsQuasiBorel (closure (analyticPiece C₁ φ₁ (fstWord w) (thdWord w)))ᶜ ∧
      Separates (closure (analyticPiece C₁ φ₁ (fstWord w) (thdWord w)))ᶜ
        (analyticPiece C₀ φ₀ (fstWord w) (sndWord w))
        (analyticPiece C₁ φ₁ (fstWord w) (thdWord w)) :=
  ⟨Descriptive.IsQuasiBorel.isOpen isClosed_closure.isOpen_compl,
    separates_iff.mpr ⟨fun y hy₀ hy₁ ↦ hw ⟨y, hy₀, hy₁⟩,
      Set.disjoint_compl_right_iff_subset.mpr subset_closure⟩⟩

private lemma isQuasiBorel_step {K X : Type*} [TopologicalSpace K] [DiscreteTopology K]
    [TopologicalSpace X] (s : List K) (B : K → ℕ → ℕ → Set ((ℕ → K) × X))
    (hB : ∀ α m n, Descriptive.IsQuasiBorel (B α m n)) :
    Descriptive.IsQuasiBorel
      (⋃ α : K, (PiNat.wordCylinder (s ++ [α]) ×ˢ (Set.univ : Set X)) ∩
        ⋃ m : ℕ, ⋂ n : ℕ, B α m n) := by
  let E : K → Set ((ℕ → K) × X) := fun α ↦
    (PiNat.wordCylinder (s ++ [α]) ×ˢ (Set.univ : Set X)) ∩ ⋃ m : ℕ, ⋂ n : ℕ, B α m n
  have hE_qb : ∀ α : K, Descriptive.IsQuasiBorel (E α) := by
    intro α
    refine (Descriptive.IsQuasiBorel.isOpen
      ((PiNat.isOpen_wordCylinder (s ++ [α])).prod isOpen_univ)).inter ?_
    exact Descriptive.IsQuasiBorel.iUnion_nat fun m ↦
      Descriptive.IsQuasiBorel.iInter_nat fun n ↦ hB α m n
  have hE_sep : Descriptive.IsOpenSeparated E := by
    refine ⟨fun α ↦ PiNat.wordCylinder (s ++ [α]) ×ˢ (Set.univ : Set X),
      fun α ↦ (PiNat.isOpen_wordCylinder (s ++ [α])).prod isOpen_univ, ?_,
      fun _ ↦ Set.inter_subset_left⟩
    intro α₁ α₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨σ, _⟩ ⟨hσ₁, _⟩ ⟨hσ₂, _⟩
    have h1 := PiNat.mem_wordCylinder_iff.mp hσ₁ s.length (by simp)
    have h2 := PiNat.mem_wordCylinder_iff.mp hσ₂ s.length (by simp)
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at h1 h2
    exact hne (h1.symm.trans h2)
  exact Descriptive.IsQuasiBorel.iUnion_openSeparated hE_sep hE_qb

private lemma separates_step {K X : Type*}
    {C₀ C₁ : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ₀ : C₀ → (ℕ → K) × X} (hφ₀_pp : IsParameterPreserving φ₀)
    {φ₁ : C₁ → (ℕ → K) × X} (hφ₁_pp : IsParameterPreserving φ₁)
    (w : List (K × ℕ × ℕ)) (B : K → ℕ → ℕ → Set ((ℕ → K) × X))
    (hB : ∀ α m n, Separates (B α m n)
      (analyticPiece C₀ φ₀ (fstWord (w ++ [(α, m, n)])) (sndWord (w ++ [(α, m, n)])))
      (analyticPiece C₁ φ₁ (fstWord (w ++ [(α, m, n)])) (thdWord (w ++ [(α, m, n)])))) :
    Separates
      (⋃ α : K, (PiNat.wordCylinder (fstWord w ++ [α]) ×ˢ (Set.univ : Set X)) ∩
        ⋃ m : ℕ, ⋂ n : ℕ, B α m n)
      (analyticPiece C₀ φ₀ (fstWord w) (sndWord w))
      (analyticPiece C₁ φ₁ (fstWord w) (thdWord w)) := by
  rw [separates_iff]
  constructor
  · rintro y ⟨p, ⟨hp₁, hp₂⟩, rfl⟩
    let α : K := p.1.1 w.length
    let m : ℕ := p.1.2 w.length
    have hp₁' : p.1.1 ∈ PiNat.wordCylinder (fstWord w ++ [α]) := by
      simpa [α, length_fstWord] using mem_wordCylinder_append_singleton hp₁
    have hp₂' : p.1.2 ∈ PiNat.wordCylinder (sndWord w ++ [m]) := by
      simpa [m, length_sndWord] using mem_wordCylinder_append_singleton hp₂
    refine Set.mem_iUnion.mpr
      ⟨α, ⟨⟨?_, trivial⟩, Set.mem_iUnion.mpr ⟨m, Set.mem_iInter.mpr ?_⟩⟩⟩
    · rwa [isParameterPreserving_iff.mp hφ₀_pp p]
    · intro n
      refine (separates_iff.mp (hB α m n)).1 ⟨p, ⟨?_, ?_⟩, rfl⟩
      · simpa [fstWord_append_singleton] using hp₁'
      · simpa [sndWord_append_singleton] using hp₂'
  · rw [Set.disjoint_left]
    rintro y ⟨p, ⟨_, hp₂⟩, rfl⟩ hy
    obtain ⟨α, ⟨hy_cyl, _⟩, hy_union⟩ := Set.mem_iUnion.mp hy
    obtain ⟨m, hy_inter⟩ := Set.mem_iUnion.mp hy_union
    let n : ℕ := p.1.2 w.length
    have hp₁' : p.1.1 ∈ PiNat.wordCylinder (fstWord (w ++ [(α, m, n)])) := by
      rw [fstWord_append_singleton, ← isParameterPreserving_iff.mp hφ₁_pp p]
      exact hy_cyl
    have hp₂' : p.1.2 ∈ PiNat.wordCylinder (thdWord (w ++ [(α, m, n)])) := by
      rw [thdWord_append_singleton]
      simpa [n, length_thdWord] using mem_wordCylinder_append_singleton hp₂
    have hyA₁ : φ₁ p ∈
        analyticPiece C₁ φ₁ (fstWord (w ++ [(α, m, n)])) (thdWord (w ++ [(α, m, n)])) :=
      ⟨p, ⟨hp₁', hp₂'⟩, rfl⟩
    have hyB : φ₁ p ∈ B α m n := Set.mem_iInter.mp hy_inter n
    exact Set.disjoint_left.mp (separates_iff.mp (hB α m n)).2 hyA₁ hyB

private lemma isQuasiBorel_and_separates_sepSet {K X : Type*} [TopologicalSpace K]
    [DiscreteTopology K] [TopologicalSpace X] [T2Space X]
    {C₀ C₁ : Set ((ℕ → K) × (ℕ → ℕ))} (hC₀ : IsClosed C₀) (hC₁ : IsClosed C₁)
    {φ₀ : C₀ → (ℕ → K) × X} (hφ₀_cont : Continuous φ₀) (hφ₀_pp : IsParameterPreserving φ₀)
    {φ₁ : C₁ → (ℕ → K) × X} (hφ₁_cont : Continuous φ₁) (hφ₁_pp : IsParameterPreserving φ₁)
    (hdisj : Disjoint (Set.range φ₀) (Set.range φ₁))
    (w : List (K × ℕ × ℕ)) :
    Descriptive.IsQuasiBorel (sepSet hC₀ hC₁ hφ₀_cont hφ₀_pp hφ₁_cont hφ₁_pp hdisj w) ∧
      Separates (sepSet hC₀ hC₁ hφ₀_cont hφ₀_pp hφ₁_cont hφ₁_pp hdisj w)
        (analyticPiece C₀ φ₀ (fstWord w) (sndWord w))
        (analyticPiece C₁ φ₁ (fstWord w) (thdWord w)) := by
  have hTree : ∀ u : sepTree φ₀ φ₁,
      Descriptive.IsQuasiBorel (sepSet hC₀ hC₁ hφ₀_cont hφ₀_pp hφ₁_cont hφ₁_pp hdisj u.1) ∧
        Separates (sepSet hC₀ hC₁ hφ₀_cont hφ₀_pp hφ₁_cont hφ₁_pp hdisj u.1)
          (analyticPiece C₀ φ₀ (fstWord u.1) (sndWord u.1))
          (analyticPiece C₁ φ₁ (fstWord u.1) (thdWord u.1)) := by
    intro u
    induction u using
        WellFounded.induction
          (Descriptive.Tree.isWellFounded_iff.mp
            (isWellFounded_sepTree hC₀ hC₁ hφ₀_cont hφ₀_pp hφ₁_cont hφ₁_pp hdisj)) with
    | h u ih =>
      rw [sepSet_eq_of_mem hC₀ hC₁ hφ₀_cont hφ₀_pp hφ₁_cont hφ₁_pp hdisj u.2]
      have hChild : ∀ α m n,
          Descriptive.IsQuasiBorel
            (sepSet hC₀ hC₁ hφ₀_cont hφ₀_pp hφ₁_cont hφ₁_pp hdisj (u.1 ++ [(α, m, n)])) ∧
          Separates
            (sepSet hC₀ hC₁ hφ₀_cont hφ₀_pp hφ₁_cont hφ₁_pp hdisj (u.1 ++ [(α, m, n)]))
            (analyticPiece C₀ φ₀ (fstWord (u.1 ++ [(α, m, n)]))
              (sndWord (u.1 ++ [(α, m, n)])))
            (analyticPiece C₁ φ₁ (fstWord (u.1 ++ [(α, m, n)]))
              (thdWord (u.1 ++ [(α, m, n)]))) := by
        intro α m n
        by_cases hmem : u.1 ++ [(α, m, n)] ∈ sepTree φ₀ φ₁
        · exact ih ⟨u.1 ++ [(α, m, n)], hmem⟩
            (Descriptive.Tree.childRel_iff.mpr ⟨(α, m, n), rfl⟩)
        · rw [sepSet_eq_of_notMem hC₀ hC₁ hφ₀_cont hφ₀_pp hφ₁_cont hφ₁_pp hdisj hmem]
          exact isQuasiBorel_and_separates_of_notMem hmem
      exact ⟨isQuasiBorel_step (fstWord u.1) _ (fun α m n ↦ (hChild α m n).1),
        separates_step hφ₀_pp hφ₁_pp u.1 _ (fun α m n ↦ (hChild α m n).2)⟩
  by_cases hw : w ∈ sepTree φ₀ φ₁
  · exact hTree ⟨w, hw⟩
  · rw [sepSet_eq_of_notMem hC₀ hC₁ hφ₀_cont hφ₀_pp hφ₁_cont hφ₁_pp hdisj hw]
    exact isQuasiBorel_and_separates_of_notMem hw

/-- **Uniform separation theorem**: over a discrete space `K` and a Hausdorff space `X`, any
two disjoint subsets `A₀, A₁ ⊆ (ℕ → K) × X` with uniformly analytic sections are separated by a
quasi-Borel set `B`. -/
theorem exists_isQuasiBorel_separates {K X : Type*} [TopologicalSpace K] [DiscreteTopology K]
    [TopologicalSpace X] [T2Space X] {A₀ A₁ : Set ((ℕ → K) × X)}
    (hA₀ : HasUniformlyAnalyticSections A₀) (hA₁ : HasUniformlyAnalyticSections A₁)
    (hdisj : Disjoint A₀ A₁) :
    ∃ B : Set ((ℕ → K) × X), Descriptive.IsQuasiBorel B ∧ Separates B A₀ A₁ := by
  obtain ⟨C₀, hC₀, φ₀, hφ₀_cont, hφ₀_pp, rfl⟩ := hasUniformlyAnalyticSections_iff.mp hA₀
  obtain ⟨C₁, hC₁, φ₁, hφ₁_cont, hφ₁_pp, rfl⟩ := hasUniformlyAnalyticSections_iff.mp hA₁
  obtain ⟨hB_qb, hB_sep⟩ :=
    isQuasiBorel_and_separates_sepSet hC₀ hC₁ hφ₀_cont hφ₀_pp hφ₁_cont hφ₁_pp hdisj []
  refine ⟨sepSet hC₀ hC₁ hφ₀_cont hφ₀_pp hφ₁_cont hφ₁_pp hdisj [], hB_qb, ?_⟩
  simpa [fstWord, sndWord, thdWord, analyticPiece_nil] using hB_sep

end PointwiseSeparation

/-! ### Section Independence and Graph Separation -/

section SectionIndependence

/-- A subset `A ⊆ I × X` is **`G`-independent** (`IsSectionIndependent G A`) for a fibered
relation `G ⊆ I × (X × X)` if `(i, (x, y)) ∉ G` whenever `(i, x) ∈ A` and `(i, y) ∈ A`. -/
def IsSectionIndependent {I X : Type*} (G : Set (I × (X × X))) (A : Set (I × X)) : Prop :=
  ∀ ⦃i : I⦄ ⦃x y : X⦄, (i, x) ∈ A → (i, y) ∈ A → (i, (x, y)) ∉ G

/-- Definitional unfolding of `IsSectionIndependent`. -/
lemma isSectionIndependent_def {I X : Type*} (G : Set (I × (X × X))) (A : Set (I × X)) :
    IsSectionIndependent G A =
      ∀ ⦃i : I⦄ ⦃x y : X⦄, (i, x) ∈ A → (i, y) ∈ A → (i, (x, y)) ∉ G :=
  rfl

/-- Elementwise characterization of `IsSectionIndependent`. -/
@[simp, grind =]
theorem isSectionIndependent_iff {I X : Type*} {G : Set (I × (X × X))} {A : Set (I × X)} :
    IsSectionIndependent G A ↔
      ∀ ⦃i : I⦄ ⦃x y : X⦄, (i, x) ∈ A → (i, y) ∈ A → (i, (x, y)) ∉ G :=
  Iff.rfl

/-- Vertical-section disjointness characterization of `IsSectionIndependent`. -/
theorem isSectionIndependent_iff_disjoint {I X : Type*}
    {G : Set (I × (X × X))} {A : Set (I × X)} :
    IsSectionIndependent G A ↔
      ∀ σ : I, Disjoint ({x | (σ, x) ∈ A} ×ˢ {x | (σ, x) ∈ A}) {p | (σ, p) ∈ G} := by
  simp only [isSectionIndependent_iff, Set.disjoint_left, Set.mem_prod, Set.mem_ofPred_eq,
    Prod.forall, and_imp]

/-- Vertical-section `SetRel.IsIndependent` characterization of `IsSectionIndependent`. -/
theorem isSectionIndependent_iff_forall_isIndependent {I X : Type*}
    {G : Set (I × (X × X))} {A : Set (I × X)} :
    IsSectionIndependent G A ↔
      ∀ σ : I, SetRel.IsIndependent {p : X × X | (σ, p) ∈ G} {x : X | (σ, x) ∈ A} := by
  rw [isSectionIndependent_iff]
  simp only [SetRel.isIndependent_iff, Set.mem_ofPred_eq]
  constructor
  · intro h σ x hx y hy
    exact h hx hy
  · intro h i x y hx hy
    exact h i hx hy

/-- Monotonicity of `IsSectionIndependent` under subsets of `A`. -/
theorem IsSectionIndependent.mono {I X : Type*} {G : Set (I × (X × X))}
    {A B : Set (I × X)} (hB : IsSectionIndependent G B) (hAB : A ⊆ B) :
    IsSectionIndependent G A :=
  fun _ _ _ hx hy ↦ hB (hAB hx) (hAB hy)

/-- **Uniform graph-independence enlargement**: over a discrete space `K` and a Hausdorff space
`X`, if `A ⊆ (ℕ → K) × X` and `G ⊆ (ℕ → K) × (X × X)` have uniformly analytic sections and `A`
is `G`-independent, then there exists a `G`-independent quasi-Borel set `B ⊇ A`. -/
theorem exists_isQuasiBorel_superset_isSectionIndependent
    {K X : Type*} [TopologicalSpace K] [DiscreteTopology K]
    [TopologicalSpace X] [T2Space X]
    {A : Set ((ℕ → K) × X)} {G : Set ((ℕ → K) × (X × X))}
    (hA : HasUniformlyAnalyticSections A) (hG : HasUniformlyAnalyticSections G)
    (hind : IsSectionIndependent G A) :
    ∃ B : Set ((ℕ → K) × X), Descriptive.IsQuasiBorel B ∧ A ⊆ B ∧ IsSectionIndependent G B := by
  let π₀ : (ℕ → K) × (X × X) → (ℕ → K) × X := fun p ↦ (p.1, p.2.1)
  let π₁ : (ℕ → K) × (X × X) → (ℕ → K) × X := fun p ↦ (p.1, p.2.2)
  have hπ₀_cont : Continuous π₀ := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hπ₁_cont : Continuous π₁ := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  let E₀ : Set ((ℕ → K) × X) := π₁ '' (G ∩ π₀ ⁻¹' A)
  have hE₀_ua : HasUniformlyAnalyticSections E₀ :=
    (hG.inter_preimage hA hπ₀_cont.continuousOn fun _ _ ↦ rfl).image_of_continuousOn
      hπ₁_cont.continuousOn fun _ _ ↦ rfl
  have hE₀_disj : Disjoint A E₀ := by
    rw [Set.disjoint_left]
    rintro ⟨σ, y⟩ hyA ⟨⟨σ', x, y'⟩, ⟨hGmem, hxA⟩, hpi⟩
    rcases Prod.mk.inj hpi with ⟨rfl, rfl⟩
    exact hind hxA hyA hGmem
  obtain ⟨B₀, hB₀_qb, hB₀_sep⟩ := exists_isQuasiBorel_separates hA hE₀_ua hE₀_disj
  obtain ⟨hAB₀, hE₀B₀⟩ := separates_iff.mp hB₀_sep
  let E₁ : Set ((ℕ → K) × X) := π₀ '' (G ∩ π₁ ⁻¹' B₀)
  have hE₁_ua : HasUniformlyAnalyticSections E₁ :=
    (hG.inter_isQuasiBorel (hB₀_qb.preimage hπ₁_cont)).image_of_continuousOn
      hπ₀_cont.continuousOn fun _ _ ↦ rfl
  have hE₁_disj : Disjoint A E₁ := by
    rw [Set.disjoint_left]
    rintro ⟨σ, x⟩ hxA ⟨⟨σ', x', y⟩, ⟨hGmem, hyB₀⟩, hpi⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpi.symm
    exact Set.disjoint_left.mp hE₀B₀ ⟨(σ, x, y), ⟨hGmem, hxA⟩, rfl⟩ hyB₀
  obtain ⟨B₁, hB₁_qb, hB₁_sep⟩ := exists_isQuasiBorel_separates hA hE₁_ua hE₁_disj
  obtain ⟨hAB₁, hE₁B₁⟩ := separates_iff.mp hB₁_sep
  refine ⟨B₀ ∩ B₁, hB₀_qb.inter hB₁_qb, Set.subset_inter hAB₀ hAB₁, ?_⟩
  intro σ x y hx hy hGmem
  exact Set.disjoint_left.mp hE₁B₁ ⟨(σ, x, y), ⟨hGmem, hy.1⟩, rfl⟩ hx.2

end SectionIndependence

end Papers.arxiv_2610_25587
