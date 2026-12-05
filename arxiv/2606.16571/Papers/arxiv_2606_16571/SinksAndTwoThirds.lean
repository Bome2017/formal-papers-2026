module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Tianyu Huang, Xiangzhou Liu,
   Chaoliang Tang, Zongqun Xu,
   "Quasi-kernels in Hereditary Classes and Applications to Break Digraphs",
   arXiv:2606.16571, https://arxiv.org/abs/2606.16571. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Break
public import Mathlib.Algebra.Order.Floor.Ring

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Weighted Half-Neighborhoods, Sinks Reduction, and the `2n / 3` Quasi-Kernel Bound

This module formalizes Sections 3 and 4 (together with Theorem 1.2 and Corollary 1.3 from Section 1)
of Jiangdong Ai, Tianyu Huang, Xiangzhou Liu, Chaoliang Tang, and Zongqun Xu, *"Quasi-kernels in
Hereditary Classes and Applications to Break Digraphs"* (`arXiv:2606.16571`), in Lean with standard
axioms.

In the paper's conventions, all digraphs are finite and loopless, a *quasi-kernel* of a digraph `D`
is an independent (`Digraph.IsStableSet`) vertex subset `K` reaching every vertex of `D` by a
directed path of length at most `2` (`D.IsStepKernel 2 K`), $N_D^+(K)$ is the open out-neighborhood
`D.openOutNeighborSet K`, and $N_D^+[K]$ is the closed out-image `D.closedOutImage K`.

1. **Class-level weighted half-neighborhoods, sinks reduction, and blow-ups**:
   we define the class-level weighted half-neighborhood property `HasClassWeightedHalfNeighborhood`
   and the set `nonSourceSinkSet D` of sinks of `D` that are not sources, prove that every finite
   digraph `D` in a hereditary class satisfying `HasClassWeightedHalfNeighborhood` admits a
   `2`-kernel `K` of cardinality at most `|V(D)| - ⌈|nonSourceSinkSet D| / 2⌉` (in real, `ℤ`
   ceiling, and `ℕ` ceiling forms), record the Nguyen–Scott–Seymour weighted theorem and hereditary
   class corollary for break digraphs, and establish preservation of `HasWeightedHalfNeighborhood`
   under independent-set blow-ups.
2. **The `2n / 3` quasi-kernel bound in hereditary classes and break digraphs**:
   combining an inclusion-minimal `2`-kernel `K`, a maximum bipartite matching between `K` and
   `D.openOutNeighborSet K`, and the sinks reduction on the induced subdigraph over unmatched
   quasi-kernel vertices and `2`-step vertices, we prove that every source-free finite digraph `D`
   on `n` vertices in a hereditary class satisfying `HasClassWeightedHalfNeighborhood` admits a
   `2`-kernel of size at most `2n / 3`, and deduce the `2n / 3` bound for all finite source-free
   break digraphs.
3. **Sharpness and non-vacuity witnesses**:
   exact attainment of `|V(D)| - ⌈|nonSourceSinkSet D| / 2⌉` on `Digraph.inStarBreakFinThree`,
   instantiation of the `2n / 3` theorem on the source-free non-acyclic non-tournament break
   digraph `Digraph.breakWitnessFinFour`, and sharpness of `D.IsSourceFree` in the `2n / 3` break
   digraph bound via the `4`-vertex inward star `inStarBreakFinFour`.

## Main declarations

- `Papers.arxiv_2606_16571.HasClassWeightedHalfNeighborhood`
- `Papers.arxiv_2606_16571.nonSourceSinkSet`,
  `Papers.arxiv_2606_16571.Iso.nonSourceSinkSet_image`
- `Papers.arxiv_2606_16571.exists_quasiKernel_ncard_le_sub_half_sinks`,
  `Papers.arxiv_2606_16571.exists_quasiKernel_ncard_le_card_sub_ceil_sinks`,
  `Papers.arxiv_2606_16571.exists_quasiKernel_ncard_add_natCeil_le`
- `Papers.arxiv_2606_16571.nguyen_scott_seymour_break`,
  `Papers.arxiv_2606_16571.hasClassWeightedHalfNeighborhood_isBreakDigraph`,
  `Papers.arxiv_2606_16571.exists_quasiKernel_break_sinks`
- `Papers.arxiv_2606_16571.hasWeightedHalfNeighborhood_of_blowup`,
  `Papers.arxiv_2606_16571.hasWeightedHalfNeighborhood_of_blowup_break`
- `Papers.arxiv_2606_16571.exists_quasiKernel_le_two_thirds`,
  `Papers.arxiv_2606_16571.exists_quasiKernel_le_two_thirds_fin`
- `Papers.arxiv_2606_16571.exists_quasiKernel_le_two_thirds_of_isBreakDigraph`,
  `Papers.arxiv_2606_16571.exists_quasiKernel_le_two_thirds_of_isBreakDigraph_fin`
- `Papers.arxiv_2606_16571.nonSourceSinkSet_inStarBreakFinThree`,
  `Papers.arxiv_2606_16571.exists_quasiKernel_le_two_thirds_breakWitnessFinFour`,
  `Papers.arxiv_2606_16571.inStarBreakFinFour`,
  `Papers.arxiv_2606_16571.not_forall_breakDigraph_ncard_le_two_thirds`

## Source correspondence

- `main-3.tex` (`arXiv:2606.16571`, Sections 1, 3, and 4,
  lines 100–118 and 264–700):
  - Definition 3.1 (lines 268–276): `HasClassWeightedHalfNeighborhood`,
    `hasClassWeightedHalfNeighborhood_def`, `hasClassWeightedHalfNeighborhood_iff`.
  - Proposition 3.2 (`\label{prop:sinks-general}`, lines 280–368): `nonSourceSinkSet`,
    `exists_quasiKernel_ncard_le_sub_half_sinks`,
    `exists_quasiKernel_ncard_le_card_sub_ceil_sinks`,
    `exists_quasiKernel_ncard_add_natCeil_le`.
  - Theorem 3.3 (`\label{thm:NSS}`, lines 373–380): `nguyen_scott_seymour_break`.
  - Corollary 3.5 (lines 393–395): `hasClassWeightedHalfNeighborhood_isBreakDigraph`,
    `exists_quasiKernel_break_sinks`.
  - Theorem 3.6 (`\label{thm:blowup}`, lines 399–475): `hasWeightedHalfNeighborhood_of_blowup`,
    `hasWeightedHalfNeighborhood_of_blowup_break`.
  - Theorem 4.1 (`\label{thm:general-2n3}`, lines 481–683) & Theorem 1.2 (lines 100–107):
    `exists_quasiKernel_le_two_thirds`, `exists_quasiKernel_le_two_thirds_fin`.
  - Corollary 4.2 (lines 685–698) & Corollary 1.3 (lines 114–117):
    `exists_quasiKernel_le_two_thirds_of_isBreakDigraph`,
    `exists_quasiKernel_le_two_thirds_of_isBreakDigraph_fin`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2606_16571

/-! ### 1. Class-Level Weighted Half-Neighborhoods, Sinks Reduction, and Blow-Ups -/

section SinksAndFramework

/-- A digraph class `𝒢` satisfies the **class-level weighted half-neighborhood property** if every
finite digraph `H` in `𝒢` satisfies `Digraph.HasWeightedHalfNeighborhood`. -/
@[expose] def HasClassWeightedHalfNeighborhood (𝒢 : Digraph.DigraphClass) : Prop :=
  ∀ ⦃V : Type⦄ [Finite V] (H : Digraph V), 𝒢 H → H.HasWeightedHalfNeighborhood

/-- Definitional unfolding of `HasClassWeightedHalfNeighborhood`. -/
lemma hasClassWeightedHalfNeighborhood_def (𝒢 : Digraph.DigraphClass) :
    HasClassWeightedHalfNeighborhood 𝒢 =
      ∀ ⦃V : Type⦄ [Finite V] (H : Digraph V), 𝒢 H → H.HasWeightedHalfNeighborhood := rfl

/-- Characterization of `HasClassWeightedHalfNeighborhood`. -/
@[grind =]
theorem hasClassWeightedHalfNeighborhood_iff {𝒢 : Digraph.DigraphClass} :
    HasClassWeightedHalfNeighborhood 𝒢 ↔
      ∀ ⦃V : Type⦄ [Finite V] (H : Digraph V), 𝒢 H → H.HasWeightedHalfNeighborhood := .rfl

/-- The set of vertices in `D` that are sinks (`D.IsSink v`) and not sources (`¬ D.IsSource v`). -/
@[expose] def nonSourceSinkSet {V : Type*} (D : Digraph V) : Set V :=
  {v : V | D.IsSink v ∧ ¬ D.IsSource v}

/-- Definitional unfolding of `nonSourceSinkSet`. -/
lemma nonSourceSinkSet_def {V : Type*} (D : Digraph V) :
    nonSourceSinkSet D = {v : V | D.IsSink v ∧ ¬ D.IsSource v} := rfl

/-- Membership characterization for `nonSourceSinkSet`. -/
@[simp, grind =]
theorem mem_nonSourceSinkSet_iff {V : Type*} {D : Digraph V} {v : V} :
    v ∈ nonSourceSinkSet D ↔ D.IsSink v ∧ ¬ D.IsSource v := .rfl

/-- In a source-free digraph, `nonSourceSinkSet D` coincides with the set of all sinks of `D`. -/
theorem nonSourceSinkSet_eq_of_isSourceFree {V : Type*} {D : Digraph V} (h : D.IsSourceFree) :
    nonSourceSinkSet D = {v : V | D.IsSink v} := by
  ext v
  simp [h v]

/-- Digraph isomorphisms transport `nonSourceSinkSet` under set image. -/
theorem Iso.nonSourceSinkSet_image {V W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    nonSourceSinkSet E = φ '' nonSourceSinkSet D := by
  ext w
  obtain ⟨v, rfl⟩ := φ.surjective w
  simp [φ.isSink_iff, φ.isSource_iff]

/-- Fiber-sum identity for the in-neighbor counting weight in the sinks reduction. -/
private lemma sinks_sum_card_fiber_filter {A Z : Type*} [Fintype A] [Fintype Z] [DecidableEq A]
    (g : Z → A) (P : A → Prop) [DecidablePred P] :
    (∑ a ∈ Finset.univ.filter P, (Finset.univ.filter (fun v : Z ↦ g v = a)).card) =
      (Finset.univ.filter (fun v : Z ↦ P (g v))).card := by
  classical
  simp only [Finset.card_eq_sum_ones]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp
  · intro a₁ _ a₂ _ hne
    exact Finset.disjoint_filter.mpr fun v _ hv₁ hv₂ ↦ hne (hv₁.symm.trans hv₂)

/-- Natural-number core of the sinks reduction: every finite digraph `D` in a hereditary class
satisfying `HasClassWeightedHalfNeighborhood` admits a `2`-kernel `K` with
`2 * K.ncard + (nonSourceSinkSet D).ncard ≤ 2 * Nat.card V`. -/
private lemma sinks_exists_quasiKernel_two_mul_ncard_add_le
    {𝒢 : Digraph.DigraphClass} (h𝒢 : Digraph.IsHereditaryDigraphClass 𝒢)
    (hWH : HasClassWeightedHalfNeighborhood 𝒢)
    {V : Type} [Finite V] (D : Digraph V) (hD : 𝒢 D) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧
      2 * K.ncard + (nonSourceSinkSet D).ncard ≤ 2 * Nat.card V := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  set Z : Set V := nonSourceSinkSet D
  set A : Set V := Zᶜ
  set H : Digraph A := D.induce A
  let _ : Fintype Z := Fintype.ofFinite Z
  let _ : Fintype A := Fintype.ofFinite A
  have hH_mem : 𝒢 H := h𝒢.induce D A hD
  have hex_in : ∀ v : Z, ∃ a : A, D.Adj a.1 v.1 := fun v ↦ by
    have hnsrc : ¬ D.IsSource v.1 := v.2.2
    rw [Digraph.isSource_iff] at hnsrc
    push Not at hnsrc
    obtain ⟨u, huv⟩ := hnsrc
    have huA : u ∈ A := fun huZ ↦ huZ.1 v.1 huv
    exact ⟨⟨u, huA⟩, huv⟩
  choose g hg using hex_in
  let f : A → ℕ := fun a ↦ (Finset.univ.filter (fun v : Z ↦ g v = a)).card
  obtain ⟨K_A, hK_A, hw⟩ := hWH H hH_mem f
  have hZ_card : Fintype.card Z = Z.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have htot_eq : (∑ᶠ a : A, f a) = Z.ncard := by
    rw [finsum_eq_sum_of_fintype]
    have htr := sinks_sum_card_fiber_filter g (fun _ : A ↦ True)
    simp only [Finset.filter_true_of_mem, Finset.mem_univ, implies_true] at htr
    rw [htr, Finset.card_univ, hZ_card]
  let C_sub : Set A := H.closedOutImage K_A
  have hsub_eq : (∑ᶠ a ∈ C_sub, f a) =
      (Finset.univ.filter (fun v : Z ↦ g v ∈ C_sub)).card := by
    have hfin := Set.toFinite C_sub
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    have hto : hfin.toFinset = Finset.univ.filter (· ∈ C_sub) := by
      ext x
      simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hto]
    exact sinks_sum_card_fiber_filter g (· ∈ C_sub)
  let C_A : Set V := Subtype.val '' C_sub
  let Z_bad : Set V := {v ∈ Z | ∀ u ∈ C_A, ¬ D.Adj u v}
  have hZ_bad_le : Z_bad.ncard ≤ (Finset.univ.filter (fun v : Z ↦ g v ∉ C_sub)).card := by
    let F : Finset V := (Finset.univ.filter (fun v : Z ↦ g v ∉ C_sub)).image Subtype.val
    have hsub : Z_bad ⊆ (F : Set V) := fun w hw ↦ by
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨w, hw.1⟩, ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hg_mem ↦
        hw.2 (g ⟨w, hw.1⟩).1 ⟨g ⟨w, hw.1⟩, hg_mem, rfl⟩ (hg ⟨w, hw.1⟩)⟩
    calc
      Z_bad.ncard ≤ (F : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = F.card := Set.ncard_coe_finset F
      _ ≤ (Finset.univ.filter (fun v : Z ↦ g v ∉ C_sub)).card := Finset.card_image_le
  have hpart_Z :
      (Finset.univ.filter (fun v : Z ↦ g v ∈ C_sub)).card +
        (Finset.univ.filter (fun v : Z ↦ g v ∉ C_sub)).card = Z.ncard := by
    have hdisj : Disjoint (Finset.univ.filter (fun v : Z ↦ g v ∈ C_sub))
        (Finset.univ.filter (fun v : Z ↦ g v ∉ C_sub)) :=
      Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁
    have hun : Finset.univ.filter (fun v : Z ↦ g v ∈ C_sub) ∪
        Finset.univ.filter (fun v : Z ↦ g v ∉ C_sub) = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ em _⟩
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, hZ_card]
  have hZ_bad_two_real : 2 * (Z_bad.ncard : ℝ) ≤ (Z.ncard : ℝ) := by
    rw [htot_eq, hsub_eq] at hw
    have h1 : (Z_bad.ncard : ℝ) ≤
        ((Finset.univ.filter (fun v : Z ↦ g v ∉ C_sub)).card : ℝ) := by exact_mod_cast hZ_bad_le
    have h2 : ((Finset.univ.filter (fun v : Z ↦ g v ∈ C_sub)).card : ℝ) +
        ((Finset.univ.filter (fun v : Z ↦ g v ∉ C_sub)).card : ℝ) = (Z.ncard : ℝ) := by
      exact_mod_cast hpart_Z
    linarith
  have hZ_bad_two : 2 * Z_bad.ncard ≤ Z.ncard := by exact_mod_cast hZ_bad_two_real
  let K : Set V := (Subtype.val '' K_A) ∪ Z_bad
  obtain ⟨hKA_st, hKA_cov⟩ := hK_A.image_val_of_induce
  have hK_st : D.IsStableSet K := by
    rintro x (hxA | hxB) y (hyA | hyB) hxy
    · exact hKA_st hxA hyA hxy
    · obtain ⟨a, ha, rfl⟩ := hxA
      exact hyB.2 a.1 ⟨a, H.subset_closedOutImage K_A ha, rfl⟩ hxy
    · exact hxB.1.1 y hxy
    · exact hxB.1.1 y hxy
  have hK_cov : D.StepCovers 2 K Set.univ := by
    rw [Digraph.stepCovers_two_iff]
    intro w _
    by_cases hwZ : w ∈ Z
    · by_cases hwB : w ∈ Z_bad
      · exact .inl (.inr hwB)
      · have hex_u : ∃ u ∈ C_A, D.Adj u w := by
          by_contra hno
          push Not at hno
          exact hwB ⟨hwZ, hno⟩
        obtain ⟨_, ⟨a, haC, rfl⟩, haw⟩ := hex_u
        rcases haC with haK | ⟨b, hbK, hba⟩
        · exact .inr (.inl ⟨a.1, .inl ⟨a, haK, rfl⟩, haw⟩)
        · exact .inr (.inr ⟨b.1, .inl ⟨b, hbK, rfl⟩, a.1, Digraph.induce_adj.mp hba, haw⟩)
    · exact (Digraph.stepCovers_two_iff.mp (hKA_cov.mono_left Set.subset_union_left)) w hwZ
  have hKA_sub_A : Subtype.val '' K_A ⊆ A := by
    rintro _ ⟨a, _, rfl⟩
    exact a.2
  have hK_le : K.ncard ≤ A.ncard + Z_bad.ncard :=
    (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_le_ncard hKA_sub_A (Set.toFinite A)) _)
  have hAZ_eq : A.ncard + Z.ncard = Nat.card V := by
    have hun : A ∪ Z = Set.univ := Set.compl_union_self Z
    have hdisj : Disjoint A Z := disjoint_compl_left
    rw [← Set.ncard_union_eq hdisj, hun, Set.ncard_univ]
  exact ⟨K, ⟨hK_st, hK_cov⟩, by omega⟩

/-- **Sinks reduction for weighted half-neighborhood hereditary classes** (real-valued form): if
`𝒢` is a hereditary digraph class satisfying `HasClassWeightedHalfNeighborhood`, then every finite
digraph `D ∈ 𝒢` admits a `2`-kernel `K` with
`(K.ncard : ℝ) ≤ (Nat.card V : ℝ) - ((nonSourceSinkSet D).ncard : ℝ) / 2`. -/
theorem exists_quasiKernel_ncard_le_sub_half_sinks
    {𝒢 : Digraph.DigraphClass} (h𝒢 : Digraph.IsHereditaryDigraphClass 𝒢)
    (hWH : HasClassWeightedHalfNeighborhood 𝒢)
    {V : Type} [Finite V] (D : Digraph V) (hD : 𝒢 D) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧
      (K.ncard : ℝ) ≤ (Nat.card V : ℝ) - ((nonSourceSinkSet D).ncard : ℝ) / 2 := by
  obtain ⟨K, hK, hle⟩ := sinks_exists_quasiKernel_two_mul_ncard_add_le h𝒢 hWH D hD
  have hreal : 2 * (K.ncard : ℝ) + ((nonSourceSinkSet D).ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) := by
    exact_mod_cast hle
  exact ⟨K, hK, by linarith⟩

/-- **Sinks reduction for weighted half-neighborhood hereditary classes** (integer ceiling form):
if `𝒢` is a hereditary digraph class satisfying `HasClassWeightedHalfNeighborhood`, then every
finite digraph `D ∈ 𝒢` admits a `2`-kernel `K` satisfying
`(K.ncard : ℤ) ≤ (Nat.card V : ℤ) - ⌈((nonSourceSinkSet D).ncard : ℝ) / 2⌉`. -/
theorem exists_quasiKernel_ncard_le_card_sub_ceil_sinks
    {𝒢 : Digraph.DigraphClass} (h𝒢 : Digraph.IsHereditaryDigraphClass 𝒢)
    (hWH : HasClassWeightedHalfNeighborhood 𝒢)
    {V : Type} [Finite V] (D : Digraph V) (hD : 𝒢 D) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧
      (K.ncard : ℤ) ≤ (Nat.card V : ℤ) - ⌈((nonSourceSinkSet D).ncard : ℝ) / 2⌉ := by
  obtain ⟨K, hK, hle⟩ := exists_quasiKernel_ncard_le_sub_half_sinks h𝒢 hWH D hD
  refine ⟨K, hK, ?_⟩
  have hceil : ⌈((nonSourceSinkSet D).ncard : ℝ) / 2⌉ ≤ (Nat.card V : ℤ) - (K.ncard : ℤ) := by
    rw [Int.ceil_le]
    push_cast
    linarith
  omega

/-- **Sinks reduction for weighted half-neighborhood hereditary classes** (`ℕ` ceiling form): if
`𝒢` is a hereditary digraph class satisfying `HasClassWeightedHalfNeighborhood`, then every finite
digraph `D ∈ 𝒢` admits a `2`-kernel `K` satisfying
`K.ncard + ⌈((nonSourceSinkSet D).ncard : ℝ) / 2⌉₊ ≤ Nat.card V`. -/
theorem exists_quasiKernel_ncard_add_natCeil_le
    {𝒢 : Digraph.DigraphClass} (h𝒢 : Digraph.IsHereditaryDigraphClass 𝒢)
    (hWH : HasClassWeightedHalfNeighborhood 𝒢)
    {V : Type} [Finite V] (D : Digraph V) (hD : 𝒢 D) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧
      K.ncard + ⌈((nonSourceSinkSet D).ncard : ℝ) / 2⌉₊ ≤ Nat.card V := by
  obtain ⟨K, hK, hle⟩ := sinks_exists_quasiKernel_two_mul_ncard_add_le h𝒢 hWH D hD
  refine ⟨K, hK, ?_⟩
  have hK_le_V : K.ncard ≤ Nat.card V := by omega
  have hceil : ⌈((nonSourceSinkSet D).ncard : ℝ) / 2⌉₊ ≤ Nat.card V - K.ncard := by
    rw [Nat.ceil_le, Nat.cast_sub hK_le_V]
    have hreal : 2 * (K.ncard : ℝ) + ((nonSourceSinkSet D).ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) := by
      exact_mod_cast hle
    linarith
  omega

/-- **Nguyen–Scott–Seymour theorem for break digraphs**: for every finite break digraph `G` and
nonnegative integer weight function `f : V → ℕ`, there exists a `2`-kernel `K` of `G` whose closed
out-image captures at least half the total weight of `V`. -/
theorem nguyen_scott_seymour_break {V : Type*} [Finite V] {G : Digraph V}
    (hG : G.IsBreakDigraph) (f : V → ℕ) :
    ∃ K : Set V, G.IsStepKernel 2 K ∧
      ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤ ((∑ᶠ v ∈ G.closedOutImage K, f v : ℕ) : ℝ) :=
  hG.hasWeightedHalfNeighborhood f

/-- The hereditary class of break digraphs satisfies `HasClassWeightedHalfNeighborhood`. -/
theorem hasClassWeightedHalfNeighborhood_isBreakDigraph :
    HasClassWeightedHalfNeighborhood (fun ⦃_⦄ D ↦ D.IsBreakDigraph) :=
  fun _ _ _ hD ↦ hD.hasWeightedHalfNeighborhood

/-- Finite equivalence `V ≃ Fin (Nat.card V)` used for universe-polymorphic transport to `Type`. -/
private noncomputable def sinks_equivFinNatCard (V : Type*) [Finite V] : V ≃ Fin (Nat.card V) :=
  let _ : Fintype V := Fintype.ofFinite V
  Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm

/-- Every finite break digraph `D` admits a `2`-kernel `K` of cardinality at most
`(Nat.card V : ℤ) - ⌈((nonSourceSinkSet D).ncard : ℝ) / 2⌉`. -/
theorem exists_quasiKernel_break_sinks {V : Type*} [Finite V] (D : Digraph V)
    (hD : D.IsBreakDigraph) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧
      (K.ncard : ℤ) ≤ (Nat.card V : ℤ) - ⌈((nonSourceSinkSet D).ncard : ℝ) / 2⌉ := by
  let e := sinks_equivFinNatCard V
  let φ := D.isoMapEquiv e
  obtain ⟨K', hK', hc⟩ := exists_quasiKernel_ncard_le_card_sub_ceil_sinks
    Digraph.isHereditaryDigraphClass_isBreakDigraph
    hasClassWeightedHalfNeighborhood_isBreakDigraph
    (D.mapEquiv e) (φ.isBreakDigraph_iff.mp hD)
  refine ⟨φ.symm '' K', (Digraph.Iso.isStepKernel_image_iff φ.symm).mpr hK', ?_⟩
  rw [Set.ncard_image_of_injective _ φ.symm.injective]
  have hz : (nonSourceSinkSet (D.mapEquiv e)).ncard = (nonSourceSinkSet D).ncard := by
    rw [Iso.nonSourceSinkSet_image φ, Set.ncard_image_of_injective _ φ.injective]
  rwa [Nat.card_fin, hz] at hc

/-- **Blow-up preservation of weighted half-neighborhoods**: if a finite digraph `H` satisfies
`Digraph.HasWeightedHalfNeighborhood`, then every finite nonempty independent-set blow-up `G` of `H`
also satisfies `Digraph.HasWeightedHalfNeighborhood`. -/
theorem hasWeightedHalfNeighborhood_of_blowup {V W : Type*} [Finite V] [Finite W]
    {H : Digraph V} {G : Digraph W} (hH : H.HasWeightedHalfNeighborhood)
    (hGH : G.IsBlowupOf H) : G.HasWeightedHalfNeighborhood :=
  hH.of_isBlowupOf hGH

/-- Every finite nonempty independent-set blow-up `G` of a finite break digraph `H` satisfies
`Digraph.HasWeightedHalfNeighborhood`. -/
theorem hasWeightedHalfNeighborhood_of_blowup_break {V W : Type*} [Finite V] [Finite W]
    {H : Digraph V} {G : Digraph W} (hH : H.IsBreakDigraph) (hGH : G.IsBlowupOf H) :
    G.HasWeightedHalfNeighborhood :=
  hH.hasWeightedHalfNeighborhood_of_isBlowupOf hGH

end SinksAndFramework

/-! ### 2. The `2n / 3` Bound in Hereditary Classes and Break Digraphs -/

section TwoThirdsBound

/-- Predicate asserting that `μ : Finset (V × V)` is a directed matching from `K` to `N` in `D`. -/
private def twothirds_isMatching {V : Type*} (D : Digraph V) (K N : Set V)
    (μ : Finset (V × V)) : Prop :=
  (∀ p ∈ μ, p.1 ∈ K ∧ p.2 ∈ N ∧ D.Adj p.1 p.2) ∧
  (∀ p ∈ μ, ∀ q ∈ μ, p.1 = q.1 → p = q) ∧
  (∀ p ∈ μ, ∀ q ∈ μ, p.2 = q.2 → p = q)

/-- Existence of a directed matching from `K` to `D.openOutNeighborSet K` whose left endpoints
`K₁ ⊆ K` satisfy `K₁.ncard ≤ (D.openOutNeighborSet K).ncard` and `1`-dominate all of
`D.openOutNeighborSet K`. -/
private lemma twothirds_exists_matching_left {V : Type*} [Finite V] (D : Digraph V) (K : Set V) :
    ∃ K₁ : Set V, K₁ ⊆ K ∧ K₁.ncard ≤ (D.openOutNeighborSet K).ncard ∧
      ∀ u ∈ D.openOutNeighborSet K, ∃ k ∈ K₁, D.Adj k u := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  set N : Set V := D.openOutNeighborSet K
  let ℳ : Finset (Finset (V × V)) :=
    Finset.univ.filter (twothirds_isMatching D K N)
  have hempty : (∅ : Finset (V × V)) ∈ ℳ := by
    simp [ℳ, twothirds_isMatching]
  obtain ⟨μ, hμ_mem, hμ_max⟩ := Finset.exists_max_image ℳ Finset.card ⟨∅, hempty⟩
  have hμ : twothirds_isMatching D K N μ := (Finset.mem_filter.mp hμ_mem).2
  let K₁_fin : Finset V := μ.image Prod.fst
  let N₁_fin : Finset V := μ.image Prod.snd
  let K₁ : Set V := (K₁_fin : Set V)
  let N₁ : Set V := (N₁_fin : Set V)
  have hK₁_sub : K₁ ⊆ K := by
    rintro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact (hμ.1 p hp).1
  have hN₁_sub : N₁ ⊆ N := by
    rintro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact (hμ.1 p hp).2.1
  have hK₁_card : K₁.ncard = μ.card := by
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_of_injOn fun p hp q hq heq ↦ hμ.2.1 p hp q hq heq
  have hN₁_card : N₁.ncard = μ.card := by
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_of_injOn fun p hp q hq heq ↦ hμ.2.2 p hp q hq heq
  have hK₁_le_N : K₁.ncard ≤ N.ncard := by
    rw [hK₁_card, ← hN₁_card]
    exact Set.ncard_le_ncard hN₁_sub (Set.toFinite N)
  refine ⟨K₁, hK₁_sub, hK₁_le_N, fun u huN ↦ ?_⟩
  by_cases huN₁ : u ∈ N₁
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp huN₁
    exact ⟨p.1, Finset.mem_image_of_mem Prod.fst hp, (hμ.1 p hp).2.2⟩
  · have ⟨_, k, hkK, hku⟩ := huN
    by_cases hkK₁ : k ∈ K₁
    · exact ⟨k, hkK₁, hku⟩
    · exfalso
      have hp_notMem : (k, u) ∉ μ := fun hmem ↦ hkK₁ (Finset.mem_image_of_mem Prod.fst hmem)
      have hins_match : twothirds_isMatching D K N (insert (k, u) μ) := by
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact ⟨hkK, huN, hku⟩
          · exact hμ.1 p hp'
        · intro p hp q hq heq
          rcases Finset.mem_insert.mp hp with rfl | hp' <;>
            rcases Finset.mem_insert.mp hq with rfl | hq'
          · rfl
          · change k = q.1 at heq
            exact (hkK₁ (heq ▸ Finset.mem_image_of_mem Prod.fst hq')).elim
          · change p.1 = k at heq
            exact (hkK₁ (heq.symm ▸ Finset.mem_image_of_mem Prod.fst hp')).elim
          · exact hμ.2.1 p hp' q hq' heq
        · intro p hp q hq heq
          rcases Finset.mem_insert.mp hp with rfl | hp' <;>
            rcases Finset.mem_insert.mp hq with rfl | hq'
          · rfl
          · change u = q.2 at heq
            exact (huN₁ (heq ▸ Finset.mem_image_of_mem Prod.snd hq')).elim
          · change p.2 = u at heq
            exact (huN₁ (heq.symm ▸ Finset.mem_image_of_mem Prod.snd hp')).elim
          · exact hμ.2.2 p hp' q hq' heq
      have hins_mem : insert (k, u) μ ∈ ℳ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins_match⟩
      have hcard_le := hμ_max (insert (k, u) μ) hins_mem
      rw [Finset.card_insert_of_notMem hp_notMem] at hcard_le
      omega

/-- Pruning lemma for inclusion-minimal `2`-kernels: if `K₁ ⊆ K` `1`-dominates
`D.openOutNeighborSet K` and `K` is inclusion-minimal among `2`-kernels of `D`, then no arc goes
from `D.openOutNeighborSet K` to `K \ K₁`. -/
private lemma twothirds_not_adj_of_minimal_stepKernel {V : Type*} {D : Digraph V} {K K₁ : Set V}
    (hK : D.IsStepKernel 2 K) (hK_min : ∀ K' : Set V, K' ⊂ K → ¬ D.IsStepKernel 2 K')
    (hK₁_sub : K₁ ⊆ K) (hdom : ∀ u ∈ D.openOutNeighborSet K, ∃ k ∈ K₁, D.Adj k u)
    {u v : V} (hu : u ∈ D.openOutNeighborSet K) (hv : v ∈ K \ K₁) : ¬ D.Adj u v := by
  intro huv
  obtain ⟨w, hwK₁, hwu⟩ := hdom u hu
  have hK₁_sub_diff : K₁ ⊆ K \ {v} := fun x hx ↦
    ⟨hK₁_sub hx, fun hxv ↦ hv.2 (hxv ▸ hx)⟩
  have hKv_ker : D.IsStepKernel 2 (K \ {v}) := by
    refine ⟨hK.isStableSet.subset Set.sdiff_subset, Digraph.stepCovers_two_iff.mpr fun z _ ↦ ?_⟩
    rcases (Digraph.stepCovers_two_iff.mp hK.stepCovers) z (Set.mem_univ z) with
      hzK | ⟨x, hxK, hxz⟩ | ⟨x, hxK, y, hxy, hyz⟩
    · by_cases hzv : z = v
      · subst hzv
        exact .inr (.inr ⟨w, hK₁_sub_diff hwK₁, u, hwu, huv⟩)
      · exact .inl ⟨hzK, hzv⟩
    · by_cases hxv : x = v
      · subst hxv
        have hzN : z ∈ D.openOutNeighborSet K :=
          ⟨fun hzK ↦ hK.isStableSet hv.1 hzK hxz, x, hv.1, hxz⟩
        obtain ⟨k, hkK₁, hkz⟩ := hdom z hzN
        exact .inr (.inl ⟨k, hK₁_sub_diff hkK₁, hkz⟩)
      · exact .inr (.inl ⟨x, ⟨hxK, hxv⟩, hxz⟩)
    · by_cases hxv : x = v
      · subst hxv
        have hyN : y ∈ D.openOutNeighborSet K :=
          ⟨fun hyK ↦ hK.isStableSet hv.1 hyK hxy, x, hv.1, hxy⟩
        obtain ⟨k, hkK₁, hky⟩ := hdom y hyN
        exact .inr (.inr ⟨k, hK₁_sub_diff hkK₁, y, hky, hyz⟩)
      · exact .inr (.inr ⟨x, ⟨hxK, hxv⟩, y, hxy, hyz⟩)
  have hssub : K \ {v} ⊂ K := ⟨Set.sdiff_subset, fun hsub ↦ (hsub hv.1).2 rfl⟩
  exact hK_min (K \ {v}) hssub hKv_ker

/-- **The `2n / 3` quasi-kernel theorem for hereditary classes**: if `𝒢` is a hereditary digraph
class satisfying `HasClassWeightedHalfNeighborhood`, then every source-free finite digraph `D ∈ 𝒢`
admits a `2`-kernel `K` satisfying `(K.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3`. -/
theorem exists_quasiKernel_le_two_thirds
    {𝒢 : Digraph.DigraphClass} (h𝒢 : Digraph.IsHereditaryDigraphClass 𝒢)
    (hWH : HasClassWeightedHalfNeighborhood 𝒢)
    {V : Type} [Finite V] {D : Digraph V} (hD : 𝒢 D) (hsrc : D.IsSourceFree) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3 := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨K₀, hK₀⟩ := (hWH D hD).exists_isStepKernel_two
  let 𝒮 : Finset (Finset V) :=
    Finset.univ.filter (fun S : Finset V ↦ D.IsStepKernel 2 (S : Set V))
  have hK₀_mem : K₀.toFinset ∈ 𝒮 := by
    simp only [𝒮, Finset.mem_filter, Finset.mem_univ, Set.coe_toFinset, true_and]
    exact hK₀
  obtain ⟨KF, hKF_mem, hKF_min⟩ := Finset.exists_min_image 𝒮 Finset.card ⟨K₀.toFinset, hK₀_mem⟩
  let K : Set V := (KF : Set V)
  have hK : D.IsStepKernel 2 K := (Finset.mem_filter.mp hKF_mem).2
  have hK_min : ∀ K' : Set V, K' ⊂ K → ¬ D.IsStepKernel 2 K' := fun K' hss hK' ↦ by
    have hK'_mem : K'.toFinset ∈ 𝒮 := by
      simp only [𝒮, Finset.mem_filter, Finset.mem_univ, Set.coe_toFinset, true_and]
      exact hK'
    have hle := hKF_min K'.toFinset hK'_mem
    have hss_fin : K'.toFinset ⊂ KF := by
      rw [← Finset.coe_ssubset, Set.coe_toFinset]
      exact hss
    exact Nat.not_lt.mpr hle (Finset.card_lt_card hss_fin)
  set N : Set V := D.openOutNeighborSet K
  set M : Set V := (K ∪ N)ᶜ
  obtain ⟨K₁, hK₁_sub, hK₁_le_N, hclaim1⟩ := twothirds_exists_matching_left D K
  set K₂ : Set V := K \ K₁
  have hclaim2 : ∀ u ∈ N, ∀ v ∈ K₂, ¬ D.Adj u v := fun u hu v hv ↦
    twothirds_not_adj_of_minimal_stepKernel hK hK_min hK₁_sub hclaim1 hu hv
  have hK_part : K₁.ncard + K₂.ncard = K.ncard := by
    have hdisj : Disjoint K₁ K₂ := disjoint_sdiff_self_right
    rw [← Set.ncard_union_eq hdisj, Set.union_sdiff_self, Set.union_eq_self_of_subset_left hK₁_sub]
  have hV_part : K.ncard + N.ncard + M.ncard = Nat.card V := by
    have hKN : (K ∪ N).ncard = K.ncard + N.ncard :=
      Set.ncard_union_eq (D.disjoint_openOutNeighborSet K)
    have hKNM : ((K ∪ N) ∪ M).ncard = (K ∪ N).ncard + M.ncard :=
      Set.ncard_union_eq disjoint_compl_right
    have huniv : (K ∪ N) ∪ M = Set.univ := Set.union_compl_self (K ∪ N)
    rw [← hKN, ← hKNM, huniv, Set.ncard_univ]
  set U : Set V := K₂ ∪ M
  set H : Digraph U := D.induce U
  have hKM_disj : Disjoint K M := Disjoint.mono_left Set.subset_union_left disjoint_compl_right
  have hK₂M_disj : Disjoint K₂ M := Disjoint.mono_left Set.sdiff_subset hKM_disj
  have hU_card : Nat.card U = K₂.ncard + M.ncard := by
    rw [Nat.card_coe_set_eq, Set.ncard_union_eq hK₂M_disj]
  let K₂_sub : Set U := {x : U | x.1 ∈ K₂}
  have hK₂_sub_img : Subtype.val '' K₂_sub = K₂ := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hw
      exact ⟨⟨w, .inl hw⟩, hw, rfl⟩
  have hK₂_sub_sinks : K₂_sub ⊆ nonSourceSinkSet H := by
    intro x hx
    change x.1 ∈ K₂ at hx
    refine ⟨fun y hxy ↦ ?_, fun hsrc_x ↦ ?_⟩
    · have hxy' : D.Adj x.1 y.1 := Digraph.induce_adj.mp hxy
      have hy_notK : y.1 ∉ K := fun hyK ↦ hK.isStableSet hx.1 hyK hxy'
      have hyN : y.1 ∈ N := ⟨hy_notK, x.1, hx.1, hxy'⟩
      rcases y.2 with hyK₂ | hyM
      · exact hy_notK hyK₂.1
      · exact hyM (.inr hyN)
    · obtain ⟨u, hux⟩ := Digraph.isSourceFree_iff.mp hsrc x.1
      have hu_notK : u ∉ K := fun huK ↦ hK.isStableSet huK hx.1 hux
      have hu_notN : u ∉ N := fun huN ↦ hclaim2 u huN x.1 hx hux
      have huM : u ∈ M := fun huKN ↦ huKN.elim hu_notK hu_notN
      exact hsrc_x ⟨u, .inr huM⟩ (Digraph.induce_adj.mpr hux)
  have hK₂_le_sinks : K₂.ncard ≤ (nonSourceSinkSet H).ncard := by
    rw [← hK₂_sub_img, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard hK₂_sub_sinks (Set.toFinite _)
  obtain ⟨K'_sub, hK'_sub, hK'_le⟩ :=
    exists_quasiKernel_ncard_le_sub_half_sinks h𝒢 hWH H (h𝒢.induce D U hD)
  let K' : Set V := Subtype.val '' K'_sub
  have hK'_ncard : K'.ncard = K'_sub.ncard :=
    Set.ncard_image_of_injective K'_sub Subtype.val_injective
  have hK'_sub_U : K' ⊆ U := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  obtain ⟨hK'_st, hK'_cov⟩ := hK'_sub.image_val_of_induce
  let K_star : Set V := K' ∪ (K₁ \ D.outImage K')
  have hK_star_st : D.IsStableSet K_star := by
    rintro a (ha' | ⟨ha₁, _⟩) b (hb' | ⟨hb₁, hb_nout⟩) hab
    · exact hK'_st ha' hb' hab
    · exact hb_nout ⟨a, ha', hab⟩
    · rcases hK'_sub_U hb' with hbK₂ | hbM
      · exact hK.isStableSet (hK₁_sub ha₁) hbK₂.1 hab
      · by_cases hbK : b ∈ K
        · exact hbM (.inl hbK)
        · exact hbM (.inr ⟨hbK, a, hK₁_sub ha₁, hab⟩)
    · exact hK.isStableSet (hK₁_sub ha₁) (hK₁_sub hb₁) hab
  have hK₁_cov1 : D.StepCovers 1 K_star K₁ :=
    Digraph.stepCovers_one_iff.mpr fun x hx₁ ↦ by
      by_cases hx_out : x ∈ D.outImage K'
      · obtain ⟨y, hy, hyx⟩ := hx_out
        exact .inr ⟨y, .inl hy, hyx⟩
      · exact .inl (.inr ⟨hx₁, hx_out⟩)
  have hN_cov1 : D.StepCovers 1 K₁ N :=
    Digraph.stepCovers_one_iff.mpr fun u huN ↦
      let ⟨k, hk₁, hku⟩ := hclaim1 u huN
      .inr ⟨k, hk₁, hku⟩
  have hN_cov2 : D.StepCovers 2 K_star N := hK₁_cov1.trans hN_cov1
  have hU_cov2 : D.StepCovers 2 K_star U := hK'_cov.mono_left Set.subset_union_left
  have hK_star_cov : D.StepCovers 2 K_star Set.univ := fun w _ ↦ by
    by_cases hwK₁ : w ∈ K₁
    · exact (hK₁_cov1.mono_deg (by decide : 1 ≤ 2)) hwK₁
    · by_cases hwK : w ∈ K
      · exact hU_cov2 (.inl ⟨hwK, hwK₁⟩)
      · by_cases hwN : w ∈ N
        · exact hN_cov2 hwN
        · exact hU_cov2 (.inr fun hwKN ↦ hwKN.elim hwK hwN)
  have hK_star_ncard : K_star.ncard ≤ K'.ncard + K₁.ncard :=
    (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_left (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite K₁)) _)
  by_cases hK_bound : (K.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3
  · exact ⟨K, hK, hK_bound⟩
  · refine ⟨K_star, ⟨hK_star_st, hK_star_cov⟩, ?_⟩
    have hr_nonneg : (0 : ℝ) ≤ (K₁.ncard : ℝ) := Nat.cast_nonneg _
    have hr_le_p : (K₁.ncard : ℝ) ≤ (N.ncard : ℝ) := by exact_mod_cast hK₁_le_N
    have hK_eq_r : (K.ncard : ℝ) = (K₁.ncard : ℝ) + (K₂.ncard : ℝ) := by
      exact_mod_cast hK_part.symm
    have hV_eq_r : (Nat.card V : ℝ) =
        (K₁.ncard : ℝ) + (K₂.ncard : ℝ) + (N.ncard : ℝ) + (M.ncard : ℝ) := by
      have hV' : K₁.ncard + K₂.ncard + N.ncard + M.ncard = Nat.card V := by omega
      exact_mod_cast hV'.symm
    have hsinks_r : (K₂.ncard : ℝ) ≤ ((nonSourceSinkSet H).ncard : ℝ) := by
      exact_mod_cast hK₂_le_sinks
    have hU_eq_r : (Nat.card U : ℝ) = (K₂.ncard : ℝ) + (M.ncard : ℝ) := by
      exact_mod_cast hU_card
    have hK'_bound_r : (K'.ncard : ℝ) ≤ (M.ncard : ℝ) + (K₂.ncard : ℝ) / 2 := by
      rw [hK'_ncard]
      linarith
    have hK_star_r : (K_star.ncard : ℝ) ≤ (K'.ncard : ℝ) + (K₁.ncard : ℝ) := by
      exact_mod_cast hK_star_ncard
    linarith

/-- Specialization of `exists_quasiKernel_le_two_thirds` to `Fin n`. -/
theorem exists_quasiKernel_le_two_thirds_fin
    {𝒢 : Digraph.DigraphClass} (h𝒢 : Digraph.IsHereditaryDigraphClass 𝒢)
    (hWH : HasClassWeightedHalfNeighborhood 𝒢)
    {n : ℕ} {D : Digraph (Fin n)} (hD : 𝒢 D) (hsrc : D.IsSourceFree) :
    ∃ K : Set (Fin n), D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ 2 * (n : ℝ) / 3 := by
  simpa only [Nat.card_fin] using exists_quasiKernel_le_two_thirds h𝒢 hWH hD hsrc

/-- **The `2n / 3` quasi-kernel bound for source-free break digraphs** (universe-polymorphic
form): every finite source-free break digraph `D` admits a `2`-kernel `K` satisfying
`(K.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3`. -/
theorem exists_quasiKernel_le_two_thirds_of_isBreakDigraph
    {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsBreakDigraph) (hsrc : D.IsSourceFree) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3 := by
  let e := sinks_equivFinNatCard V
  let φ := D.isoMapEquiv e
  obtain ⟨K', hK', hc⟩ := exists_quasiKernel_le_two_thirds
    Digraph.isHereditaryDigraphClass_isBreakDigraph
    hasClassWeightedHalfNeighborhood_isBreakDigraph
    (φ.isBreakDigraph_iff.mp hD) (φ.isSourceFree_iff.mp hsrc)
  refine ⟨φ.symm '' K', (Digraph.Iso.isStepKernel_image_iff φ.symm).mpr hK', ?_⟩
  rw [Set.ncard_image_of_injective _ φ.symm.injective]
  simpa only [Nat.card_fin] using hc

/-- Specialization of `exists_quasiKernel_le_two_thirds_of_isBreakDigraph` to `Fin n`. -/
theorem exists_quasiKernel_le_two_thirds_of_isBreakDigraph_fin
    {n : ℕ} {D : Digraph (Fin n)} (hD : D.IsBreakDigraph) (hsrc : D.IsSourceFree) :
    ∃ K : Set (Fin n), D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ 2 * (n : ℝ) / 3 := by
  simpa only [Nat.card_fin] using exists_quasiKernel_le_two_thirds_of_isBreakDigraph hD hsrc

end TwoThirdsBound

/-! ### 3. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- On the `3`-vertex inward star `Digraph.inStarBreakFinThree` (`0 → 2`, `1 → 2`),
`nonSourceSinkSet` is `{2}` of cardinality `1`, and every `2`-kernel has cardinality at least
`2 = 3 - ⌈(1 : ℝ) / 2⌉`, witnessing sharpness of the ceiling sinks bound. -/
theorem nonSourceSinkSet_inStarBreakFinThree :
    nonSourceSinkSet Digraph.inStarBreakFinThree = ({2} : Set (Fin 3)) ∧
      (nonSourceSinkSet Digraph.inStarBreakFinThree).ncard = 1 ∧
      Digraph.inStarBreakFinThree.IsStepKernel 2 ({0, 1} : Set (Fin 3)) ∧
      ∀ K : Set (Fin 3), Digraph.inStarBreakFinThree.IsStepKernel 2 K →
        (3 : ℤ) - ⌈((nonSourceSinkSet Digraph.inStarBreakFinThree).ncard : ℝ) / 2⌉ ≤
          (K.ncard : ℤ) := by
  have hZ : nonSourceSinkSet Digraph.inStarBreakFinThree = ({2} : Set (Fin 3)) := by
    ext v
    simp only [mem_nonSourceSinkSet_iff, Digraph.isSink_iff, Digraph.isSource_iff,
      Set.mem_singleton_iff]
    fin_cases v <;> dsimp
    · exact ⟨fun h ↦ (h.1 2 (by simp)).elim, fun h ↦ ((by decide : (0 : Fin 3) ≠ 2) h).elim⟩
    · exact ⟨fun h ↦ (h.1 2 (by simp)).elim, fun h ↦ ((by decide : (1 : Fin 3) ≠ 2) h).elim⟩
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨fun w hw ↦ by simp at hw, fun hsrc ↦ hsrc 0 (by simp)⟩⟩
  have hZ_card : (nonSourceSinkSet Digraph.inStarBreakFinThree).ncard = 1 := by
    rw [hZ, Set.ncard_singleton]
  have h01 : Digraph.inStarBreakFinThree.IsStepKernel 2 ({0, 1} : Set (Fin 3)) := by
    have hcl : Digraph.inStarBreakFinThree.closedOutImage ({0, 1} : Set (Fin 3)) = Set.univ := by
      ext v
      fin_cases v <;> simp
    have hker1 : Digraph.inStarBreakFinThree.IsStepKernel 1 ({0, 1} : Set (Fin 3)) := by
      rw [Digraph.isStepKernel_one_iff]
      refine ⟨fun u hu v hv huv ↦ ?_, hcl⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp at huv
    exact hker1.mono_deg (by decide)
  refine ⟨hZ, hZ_card, h01, fun K hK ↦ ?_⟩
  have hlt := Digraph.half_lt_ncard_of_isStepKernel_two_inStarBreakFinThree hK
  have hK2 : 2 ≤ K.ncard := by
    by_contra hle1
    have h1 : (K.ncard : ℝ) ≤ 1 := by
      have : K.ncard ≤ 1 := by omega
      exact_mod_cast this
    linarith
  have hceil : ⌈((1 : ℕ) : ℝ) / 2⌉ = (1 : ℤ) := by
    rw [Int.ceil_eq_iff]
    norm_num
  rw [hZ_card, hceil]
  omega

/-- Non-vacuity witness for `exists_quasiKernel_le_two_thirds_of_isBreakDigraph_fin` on the
`4`-vertex source-free break digraph `Digraph.breakWitnessFinFour` (which is neither acyclic nor a
tournament). -/
theorem exists_quasiKernel_le_two_thirds_breakWitnessFinFour :
    Digraph.breakWitnessFinFour.IsBreakDigraph ∧
      Digraph.breakWitnessFinFour.IsSourceFree ∧
      ¬ Digraph.breakWitnessFinFour.IsAcyclic ∧
      ¬ Digraph.breakWitnessFinFour.IsTournament ∧
      ∃ K : Set (Fin 4), Digraph.breakWitnessFinFour.IsStepKernel 2 K ∧
        (K.ncard : ℝ) ≤ 2 * (4 : ℝ) / 3 :=
  ⟨Digraph.isBreakDigraph_breakWitnessFinFour,
    Digraph.isSourceFree_breakWitnessFinFour,
    Digraph.not_isAcyclic_breakWitnessFinFour,
    Digraph.not_isTournament_breakWitnessFinFour,
    exists_quasiKernel_le_two_thirds_of_isBreakDigraph_fin
      Digraph.isBreakDigraph_breakWitnessFinFour
      Digraph.isSourceFree_breakWitnessFinFour⟩

/-- The `4`-vertex inward star on `Fin 4` with arcs `0 → 3`, `1 → 3`, and `2 → 3`, serving as a
connected break digraph witness whose every `2`-kernel has cardinality at least `3 > 2 * 4 / 3`. -/
@[expose] def inStarBreakFinFour : Digraph (Fin 4) where
  Adj u v := u ≠ 3 ∧ v = 3

/-- Definitional unfolding of `inStarBreakFinFour`. -/
lemma inStarBreakFinFour_def : inStarBreakFinFour = ⟨fun (u v : Fin 4) ↦ u ≠ 3 ∧ v = 3⟩ := rfl

/-- Adjacency characterization for `inStarBreakFinFour`. -/
@[simp, grind =]
theorem inStarBreakFinFour_adj (u v : Fin 4) :
    inStarBreakFinFour.Adj u v ↔ u ≠ 3 ∧ v = 3 := .rfl

/-- `inStarBreakFinFour` is an acyclic digraph (hence a break digraph). -/
theorem isBreakDigraph_inStarBreakFinFour : inStarBreakFinFour.IsBreakDigraph := by
  have hacyc : inStarBreakFinFour.IsAcyclic := by
    intro v hvv
    cases hvv with
    | single hadj => exact hadj.1 hadj.2
    | @tail w _ hvw hwu =>
      cases hvw with
      | single h1 => exact hwu.1 h1.2
      | @tail _ _ _ h1 => exact hwu.1 h1.2
  exact hacyc.isBreakDigraph

/-- **Sharpness of `D.IsSourceFree` in the `2n / 3` break digraph bound**: omitting the
source-freeness hypothesis refutes the `2n / 3` quasi-kernel bound on finite break digraphs. -/
theorem not_forall_breakDigraph_ncard_le_two_thirds :
    ¬ ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsBreakDigraph →
      ∃ K : Set (Fin n), D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ 2 * (n : ℝ) / 3 := by
  intro hall
  obtain ⟨K, hK, hle⟩ := hall 4 inStarBreakFinFour isBreakDigraph_inStarBreakFinFour
  have hsrc : ∀ u : Fin 4, u ≠ 3 → inStarBreakFinFour.IsSource u := fun u hu w hwu ↦ hu hwu.2
  have hsub : ({0, 1, 2} : Set (Fin 4)) ⊆ K := by
    rintro u (rfl | rfl | rfl)
    exacts [hK.mem_of_isSource (hsrc 0 (by decide)),
      hK.mem_of_isSource (hsrc 1 (by decide)),
      hK.mem_of_isSource (hsrc 2 (by decide))]
  have h3 : 3 ≤ K.ncard := by
    have hcard3 : (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)).ncard = 3 := by
      rw [Set.ncard_coe_finset]
      decide
    simpa [← hcard3] using Set.ncard_le_ncard hsub (Set.toFinite K)
  have h3r : (3 : ℝ) ≤ (K.ncard : ℝ) := by exact_mod_cast h3
  linarith

end Witnesses

end Papers.arxiv_2606_16571
