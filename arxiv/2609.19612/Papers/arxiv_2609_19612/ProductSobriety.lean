module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu, Wei Ji, "Every countable
   meet-continuous lattice is Scott sober", arXiv:2609.19612, https://arxiv.org/abs/2609.19612v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.MeetContinuous
public import PaperLib.Topology.Order.LowerScottSpectrum
public import Mathlib.Data.Nat.Pairing
public import Papers.arxiv_2609_19612.DirectedTests

/-!
# Binary Scott Products and Sobriety for Countable Meet-Continuous Lattices

This module formalizes Section 4 (and Theorem 1.1) of Xiaoquan Xu and Wei Ji,
*"Every countable meet-continuous lattice is Scott sober"* (`arXiv:2609.19612v1`), establishing
completeness of directed test families for Scott openness (including the dcpo `Order.directedSup`
characterization), the Scott open rectangle criterion for binary products
(`prop:countable-test-product`), preservation of nonempty directed suprema by binary join
(`eq:joinsup`), and the binary Scott-product identity and Scott sobriety of every countable
meet-continuous complete lattice (`thm:main`) and countable frame.

## Main declarations

- `Papers.arxiv_2609_19612.IsCompleteForScottOpenness`,
  `Papers.arxiv_2609_19612.isCompleteForScottOpenness_def`,
  `Papers.arxiv_2609_19612.isCompleteForScottOpenness_iff`,
  `Papers.arxiv_2609_19612.isCompleteForScottOpenness_iff_directedSup`,
  `Papers.arxiv_2609_19612.isCompleteForScottOpenness_scottTestFamily`: completeness of a family
  of directed subsets for detecting Scott openness, its `Order.directedSup` equivalence on dcpos,
  and its instantiation by `scottTestFamily K`.
- `Papers.arxiv_2609_19612.exists_upperBound_in_directedOn_finset`,
  `Papers.arxiv_2609_19612.scott_prod_le_prod_scott`,
  `Papers.arxiv_2609_19612.scott_prod_eq_of_countable_complete_family`: binary Scott-product
  equality for posets/dcpos with countable complete test families (`prop:countable-test-product`).
- `Papers.arxiv_2609_19612.sSup_image_sup_prod_eq`: binary join on `K × K` preserves arbitrary
  (including nonempty directed) suprema (`eq:joinsup`).
- `Papers.arxiv_2609_19612.scott_prod_eq_of_countable_meetContinuous`,
  `Papers.arxiv_2609_19612.quasiSober_withScott_of_countable_meetContinuous`,
  `Papers.arxiv_2609_19612.sober_withScott_of_countable_meetContinuous`,
  `Papers.arxiv_2609_19612.scott_prod_eq_of_countable_frame`,
  `Papers.arxiv_2609_19612.quasiSober_withScott_of_countable_frame`: binary product identity and
  Scott sobriety for countable meet-continuous complete lattices and countable frames (`thm:main`).

## Source correspondence

- `Every_countable_meet_continuous_lattice_is_Scott_sober.tex`:
  - Section 4 definition (lines 299--304): `IsCompleteForScottOpenness`,
    `isCompleteForScottOpenness_def`, `isCompleteForScottOpenness_iff`,
    `isCompleteForScottOpenness_iff_directedSup`, `isCompleteForScottOpenness_scottTestFamily`
  - `\label{prop:countable-test-product}`, `\label{eq:rectangle}`
    (lines 308--333): `scott_prod_le_prod_scott`, `scott_prod_eq_of_countable_complete_family`
  - `\label{thm:main}`, Section 1 frame corollary (lines 89--99, 335--348):
    `sSup_image_sup_prod_eq`, `scott_prod_eq_of_countable_meetContinuous`,
    `quasiSober_withScott_of_countable_meetContinuous`,
    `sober_withScott_of_countable_meetContinuous`,
    `scott_prod_eq_of_countable_frame`, `quasiSober_withScott_of_countable_frame`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19612

open Set Order TopologicalSpace Topology
open CompleteLattice (IsMeetContinuous)

/-! ### Complete Families for Scott Openness and Binary Products (`prop:countable-test-product`) -/

/-- A family `𝒟` of directed subsets of a poset `P` is *complete for Scott openness* if every
`D ∈ 𝒟` is nonempty and upward-directed, and an upper set `U ⊆ P` is Scott open if and only if
`r ∈ U` implies `(D ∩ U).Nonempty` whenever `D ∈ 𝒟` and `IsLUB D r`. -/
def IsCompleteForScottOpenness (P : Type*) [PartialOrder P]
    (𝒟 : Set (Set P)) : Prop :=
  (∀ D ∈ 𝒟, D.Nonempty ∧ DirectedOn (· ≤ ·) D) ∧
    ∀ U : Set P, IsUpperSet U →
      (IsOpen[scott P univ] U ↔ ∀ D ∈ 𝒟, ∀ r : P, IsLUB D r → r ∈ U → (D ∩ U).Nonempty)

/-- Characterization of `IsCompleteForScottOpenness`. -/
@[simp, grind =]
theorem isCompleteForScottOpenness_iff (P : Type*) [PartialOrder P] (𝒟 : Set (Set P)) :
    IsCompleteForScottOpenness P 𝒟 ↔
      (∀ D ∈ 𝒟, D.Nonempty ∧ DirectedOn (· ≤ ·) D) ∧
        ∀ U : Set P, IsUpperSet U →
          (IsOpen[scott P univ] U ↔ ∀ D ∈ 𝒟, ∀ r : P, IsLUB D r → r ∈ U → (D ∩ U).Nonempty) :=
  Iff.rfl

/-- Unfolding equation for `IsCompleteForScottOpenness`. -/
theorem isCompleteForScottOpenness_def (P : Type*) [PartialOrder P] (𝒟 : Set (Set P)) :
    IsCompleteForScottOpenness P 𝒟 =
      ((∀ D ∈ 𝒟, D.Nonempty ∧ DirectedOn (· ≤ ·) D) ∧
        ∀ U : Set P, IsUpperSet U →
          (IsOpen[scott P univ] U ↔ ∀ D ∈ 𝒟, ∀ r : P, IsLUB D r → r ∈ U → (D ∩ U).Nonempty)) :=
  propext (isCompleteForScottOpenness_iff P 𝒟)

/-- On a directed-complete partial order (dcpo) `P`, `IsCompleteForScottOpenness P 𝒟` is
equivalent to the directed-supremum formulation using `Order.directedSup`. -/
theorem isCompleteForScottOpenness_iff_directedSup (P : Type*) [PartialOrder P]
    [IsDirectedComplete P] (𝒟 : Set (Set P)) :
    IsCompleteForScottOpenness P 𝒟 ↔
      ∃ hdir : ∀ D ∈ 𝒟, D.Nonempty ∧ DirectedOn (· ≤ ·) D,
        ∀ U : Set P, IsUpperSet U →
          (IsOpen[scott P univ] U ↔
            ∀ (D : Set P) (hD : D ∈ 𝒟),
              directedSup D (hdir D hD).1 (hdir D hD).2 ∈ U → (D ∩ U).Nonempty) := by
  rw [isCompleteForScottOpenness_iff]
  constructor
  · rintro ⟨hdir, hcrit⟩
    refine ⟨hdir, fun U hU ↦ (hcrit U hU).trans ⟨fun h D hD hsup ↦ ?_, fun h D hD r hr hrU ↦ ?_⟩⟩
    · exact h D hD _ (isLUB_directedSup (hdir D hD).1 (hdir D hD).2) hsup
    · have heq : r = directedSup D (hdir D hD).1 (hdir D hD).2 :=
        hr.unique (isLUB_directedSup (hdir D hD).1 (hdir D hD).2)
      exact h D hD (heq ▸ hrU)
  · rintro ⟨hdir, hcrit⟩
    refine ⟨hdir, fun U hU ↦ (hcrit U hU).trans ⟨fun h D hD r hr hrU ↦ ?_, fun h D hD hsup ↦ ?_⟩⟩
    · have heq : r = directedSup D (hdir D hD).1 (hdir D hD).2 :=
        hr.unique (isLUB_directedSup (hdir D hD).1 (hdir D hD).2)
      exact h D hD (heq ▸ hrU)
    · exact h D hD _ (isLUB_directedSup (hdir D hD).1 (hdir D hD).2) hsup

/-- In a countable meet-continuous complete lattice `K`, the countable family `scottTestFamily K`
is complete for Scott openness. -/
theorem isCompleteForScottOpenness_scottTestFamily (K : Type*) [CompleteLattice K]
    [IsMeetContinuous K] [Countable K] :
    IsCompleteForScottOpenness K (scottTestFamily K) := by
  refine ⟨?_, fun U hU ↦ ?_⟩
  · intro D hD
    rw [mem_scottTestFamily_iff] at hD
    rcases hD with ⟨p, hp, rfl⟩
    exact ⟨scottTestSet_nonempty hp, scottTestSet_directedOn hp⟩
  · rw [isOpen_scott_iff_forall_scottTestPairs hU]
    constructor
    · intro htest D hD r hr hrU
      rw [mem_scottTestFamily_iff] at hD
      rcases hD with ⟨p, hp, rfl⟩
      have hsup : sSup (scottTestSet p.1 p.2) = r := hr.sSup_eq
      rw [← hsup, sSup_scottTestSet hp] at hrU
      exact htest p hp hrU
    · intro hfam p hp hsupU
      have hr : IsLUB (scottTestSet p.1 p.2) (p.1 ⊔ p.2) := by
        rw [← sSup_scottTestSet hp]
        exact isLUB_sSup _
      exact hfam (scottTestSet p.1 p.2) (mem_scottTestFamily_iff.mpr ⟨p, hp, rfl⟩)
        (p.1 ⊔ p.2) hr hsupU

/-- Every finite family of elements in a nonempty upward-directed set `D` admits a common upper
bound inside `D`. -/
theorem exists_upperBound_in_directedOn_finset {α β : Type*} [Preorder β]
    {D : Set β} (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D)
    (G : Finset α) (φ : α → β) (hφ : ∀ g ∈ G, φ g ∈ D) :
    ∃ d ∈ D, ∀ g ∈ G, φ g ≤ d := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    obtain ⟨d₀, hd₀⟩ := hDne
    exact ⟨d₀, hd₀, fun _ hg ↦ nomatch hg⟩
  | @insert a s _ ih =>
    obtain ⟨d₁, hd₁D, hd₁⟩ := ih fun g hg ↦ hφ g (Finset.mem_insert_of_mem hg)
    obtain ⟨d, hdD, hφad, hd₁d⟩ :=
      hDdir (φ a) (hφ a (Finset.mem_insert_self a s)) d₁ hd₁D
    refine ⟨d, hdD, fun g hg ↦ ?_⟩
    rcases Finset.mem_insert.mp hg with rfl | hgs
    · exact hφad
    · exact le_trans (hd₁ g hgs) hd₁d

/-- For any two preorders `P` and `Q`, the Scott topology on `P × Q` is finer than the product
of the Scott topologies (`σ(P) × σ(Q) ⊆ σ(P × Q)`), because both coordinate projections are
Scott continuous. -/
theorem scott_prod_le_prod_scott (P Q : Type*) [Preorder P] [Preorder Q] :
    scott (P × Q) univ ≤ @instTopologicalSpaceProd P Q (scott P univ) (scott Q univ) := by
  let tProd : TopologicalSpace (P × Q) := scott (P × Q) univ
  let tP : TopologicalSpace P := scott P univ
  let tQ : TopologicalSpace Q := scott Q univ
  have : IsScott (P × Q) univ := ⟨rfl⟩
  have : IsScott P univ := ⟨rfl⟩
  have : IsScott Q univ := ⟨rfl⟩
  intro W hW
  rw [@isOpen_prod_iff P Q tP tQ] at hW
  rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)]
  refine ⟨?_, ?_⟩
  · intro p q hpq hpW
    obtain ⟨U, V, hU, hV, hp1U, hp2V, hUV⟩ := hW p.1 p.2 hpW
    have hU_up : IsUpperSet U :=
      (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp hU).1
    have hV_up : IsUpperSet V :=
      (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp hV).1
    exact hUV (Set.mk_mem_prod (hU_up hpq.1 hp1U) (hV_up hpq.2 hp2V))
  · intro D _ hDne hDdir p hpLUB hpW
    obtain ⟨U, V, hU, hV, hp1U, hp2V, hUV⟩ := hW p.1 p.2 hpW
    have hU_prop := IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp hU
    have hV_prop := IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp hV
    have hD1_lub : IsLUB (Prod.fst '' D) p.1 := by
      refine ⟨?_, fun b hb ↦ ?_⟩
      · rintro _ ⟨d, hdD, rfl⟩
        exact (hpLUB.1 hdD).1
      · have hub : (b, p.2) ∈ upperBounds D :=
          fun d hdD ↦ ⟨hb ⟨d, hdD, rfl⟩, (hpLUB.1 hdD).2⟩
        exact (hpLUB.2 hub).1
    have hD2_lub : IsLUB (Prod.snd '' D) p.2 := by
      refine ⟨?_, fun b hb ↦ ?_⟩
      · rintro _ ⟨d, hdD, rfl⟩
        exact (hpLUB.1 hdD).2
      · have hub : (p.1, b) ∈ upperBounds D :=
          fun d hdD ↦ ⟨(hpLUB.1 hdD).1, hb ⟨d, hdD, rfl⟩⟩
        exact (hpLUB.2 hub).2
    obtain ⟨_, ⟨d₁, hd₁D, rfl⟩, hd₁U⟩ :=
      hU_prop.2 trivial (hDne.image _) (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h.1))
        hD1_lub hp1U
    obtain ⟨_, ⟨d₂, hd₂D, rfl⟩, hd₂V⟩ :=
      hV_prop.2 trivial (hDne.image _) (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h.2))
        hD2_lub hp2V
    obtain ⟨d, hdD, hd₁d, hd₂d⟩ := hDdir d₁ hd₁D d₂ hd₂D
    exact ⟨d, hdD, hUV (Set.mk_mem_prod (hU_prop.1 hd₁d.1 hd₁U) (hV_prop.1 hd₂d.2 hd₂V))⟩

private theorem isOpen_scott_section_left {P Q : Type*} [Preorder P] [Preorder Q]
    {W : Set (P × Q)} (hW : IsOpen[scott (P × Q) univ] W) (g : Q) :
    IsOpen[scott P univ] {a : P | (a, g) ∈ W} := by
  let _ : TopologicalSpace (P × Q) := scott (P × Q) univ
  let _ : TopologicalSpace P := scott P univ
  have : IsScott (P × Q) univ := ⟨rfl⟩
  have : IsScott P univ := ⟨rfl⟩
  have hW_prop := IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp hW
  rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)]
  refine ⟨fun a b hab haW ↦ hW_prop.1 (Prod.mk_le_mk.mpr ⟨hab, le_rfl⟩) haW, ?_⟩
  intro D _ hDne hDdir r hrLUB hrW
  let Dg : Set (P × Q) := (fun a : P ↦ (a, g)) '' D
  have hDg_ne : Dg.Nonempty := hDne.image _
  have hDg_dir : DirectedOn (· ≤ ·) Dg :=
    directedOn_image.mpr (hDdir.mono fun _ _ h ↦ ⟨h, le_rfl⟩)
  have hDg_lub : IsLUB Dg (r, g) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, haD, rfl⟩
      exact ⟨hrLUB.1 haD, le_rfl⟩
    · intro p hp
      have h1 : r ≤ p.1 := hrLUB.2 fun a haD ↦ (hp ⟨a, haD, rfl⟩).1
      obtain ⟨a₀, ha₀D⟩ := hDne
      exact ⟨h1, (hp ⟨a₀, ha₀D, rfl⟩).2⟩
  obtain ⟨_, ⟨a, haD, rfl⟩, haW⟩ := hW_prop.2 trivial hDg_ne hDg_dir hDg_lub hrW
  exact ⟨a, haD, haW⟩

private theorem isOpen_scott_section_right {P Q : Type*} [Preorder P] [Preorder Q]
    {W : Set (P × Q)} (hW : IsOpen[scott (P × Q) univ] W) (f : P) :
    IsOpen[scott Q univ] {b : Q | (f, b) ∈ W} := by
  let _ : TopologicalSpace (P × Q) := scott (P × Q) univ
  let _ : TopologicalSpace Q := scott Q univ
  have : IsScott (P × Q) univ := ⟨rfl⟩
  have : IsScott Q univ := ⟨rfl⟩
  have hW_prop := IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp hW
  rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)]
  refine ⟨fun a b hab hbW ↦ hW_prop.1 (Prod.mk_le_mk.mpr ⟨le_rfl, hab⟩) hbW, ?_⟩
  intro E _ hEne hEdir r hrLUB hrW
  let fE : Set (P × Q) := (fun b : Q ↦ (f, b)) '' E
  have hfE_ne : fE.Nonempty := hEne.image _
  have hfE_dir : DirectedOn (· ≤ ·) fE :=
    directedOn_image.mpr (hEdir.mono fun _ _ h ↦ ⟨le_rfl, h⟩)
  have hfE_lub : IsLUB fE (f, r) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨b, hbE, rfl⟩
      exact ⟨le_rfl, hrLUB.1 hbE⟩
    · intro p hp
      obtain ⟨b₀, hb₀E⟩ := hEne
      have h2 : r ≤ p.2 := hrLUB.2 fun b hbE ↦ (hp ⟨b, hbE, rfl⟩).2
      exact ⟨(hp ⟨b₀, hb₀E, rfl⟩).1, h2⟩
  obtain ⟨_, ⟨b, hbE, rfl⟩, hbW⟩ := hW_prop.2 trivial hfE_ne hfE_dir hfE_lub hrW
  exact ⟨b, hbE, hbW⟩

private theorem scott_rect_step_left {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    {𝒟 : Set (Set P)} (h𝒟 : IsCompleteForScottOpenness P 𝒟)
    {W : Set (P × Q)} (hW : IsOpen[scott (P × Q) univ] W)
    (D : Set P) (F : Finset P) (G : Finset Q)
    (hinv : ∀ a ∈ F, ∀ b ∈ G, (a, b) ∈ W) :
    ∃ F' : Finset P, F ⊆ F' ∧ (∀ a ∈ F', ∀ b ∈ G, (a, b) ∈ W) ∧
      ((D ∈ 𝒟 ∧ ∃ f ∈ F, ∃ r : P, IsLUB D r ∧ f ≤ r) → ∃ d ∈ D, d ∈ F') := by
  classical
  let _ : TopologicalSpace (P × Q) := scott (P × Q) univ
  let _ : TopologicalSpace P := scott P univ
  have : IsScott (P × Q) univ := ⟨rfl⟩
  have : IsScott P univ := ⟨rfl⟩
  have hW_upper : IsUpperSet W :=
    (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp hW).1
  by_cases htrig : D ∈ 𝒟 ∧ ∃ f ∈ F, ∃ r : P, IsLUB D r ∧ f ≤ r
  · obtain ⟨hD𝒟, f, hfF, r, hrLUB, hfr⟩ := htrig
    obtain ⟨hDne, hDdir⟩ := h𝒟.1 D hD𝒟
    have hex_g : ∀ g : Q, ∃ d : P, g ∈ G → d ∈ D ∧ (d, g) ∈ W := by
      intro g
      by_cases hgG : g ∈ G
      · have hrgW : (r, g) ∈ W :=
          hW_upper (Prod.mk_le_mk.mpr ⟨hfr, le_rfl⟩) (hinv f hfF g hgG)
        have hsec := isOpen_scott_section_left hW g
        have hsec_inacc :=
          (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp hsec).2
        obtain ⟨d, hdD, hdgW⟩ := hsec_inacc trivial hDne hDdir hrLUB hrgW
        exact ⟨d, fun _ ↦ ⟨hdD, hdgW⟩⟩
      · obtain ⟨d₀, hd₀D⟩ := hDne
        exact ⟨d₀, fun h ↦ absurd h hgG⟩
    choose φ hφ using hex_g
    obtain ⟨d, hdD, hφd⟩ :=
      exists_upperBound_in_directedOn_finset hDne hDdir G φ fun g hg ↦ (hφ g hg).1
    refine ⟨insert d F, Finset.subset_insert d F, ?_, fun _ ↦ ⟨d, hdD, Finset.mem_insert_self d F⟩⟩
    intro a haF' b hbG
    rcases Finset.mem_insert.mp haF' with rfl | haF
    · exact hW_upper (Prod.mk_le_mk.mpr ⟨hφd b hbG, le_rfl⟩) (hφ b hbG).2
    · exact hinv a haF b hbG
  · exact ⟨F, Finset.Subset.rfl, hinv, fun h ↦ absurd h htrig⟩

private theorem scott_rect_step_right {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    {ℰ : Set (Set Q)} (hℰ : IsCompleteForScottOpenness Q ℰ)
    {W : Set (P × Q)} (hW : IsOpen[scott (P × Q) univ] W)
    (E : Set Q) (F : Finset P) (G : Finset Q)
    (hinv : ∀ a ∈ F, ∀ b ∈ G, (a, b) ∈ W) :
    ∃ G' : Finset Q, G ⊆ G' ∧ (∀ a ∈ F, ∀ b ∈ G', (a, b) ∈ W) ∧
      ((E ∈ ℰ ∧ ∃ g ∈ G, ∃ r : Q, IsLUB E r ∧ g ≤ r) → ∃ e ∈ E, e ∈ G') := by
  classical
  let _ : TopologicalSpace (P × Q) := scott (P × Q) univ
  let _ : TopologicalSpace Q := scott Q univ
  have : IsScott (P × Q) univ := ⟨rfl⟩
  have : IsScott Q univ := ⟨rfl⟩
  have hW_upper : IsUpperSet W :=
    (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp hW).1
  by_cases htrig : E ∈ ℰ ∧ ∃ g ∈ G, ∃ r : Q, IsLUB E r ∧ g ≤ r
  · obtain ⟨hEℰ, g, hgG, r, hrLUB, hgr⟩ := htrig
    obtain ⟨hEne, hEdir⟩ := hℰ.1 E hEℰ
    have hex_f : ∀ f : P, ∃ e : Q, f ∈ F → e ∈ E ∧ (f, e) ∈ W := by
      intro f
      by_cases hfF : f ∈ F
      · have hfrW : (f, r) ∈ W :=
          hW_upper (Prod.mk_le_mk.mpr ⟨le_rfl, hgr⟩) (hinv f hfF g hgG)
        have hsec := isOpen_scott_section_right hW f
        have hsec_inacc :=
          (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp hsec).2
        obtain ⟨e, heE, hfeW⟩ := hsec_inacc trivial hEne hEdir hrLUB hfrW
        exact ⟨e, fun _ ↦ ⟨heE, hfeW⟩⟩
      · obtain ⟨e₀, he₀E⟩ := hEne
        exact ⟨e₀, fun h ↦ absurd h hfF⟩
    choose ψ hψ using hex_f
    obtain ⟨e, heE, hψe⟩ :=
      exists_upperBound_in_directedOn_finset hEne hEdir F ψ fun f hf ↦ (hψ f hf).1
    refine ⟨insert e G, Finset.subset_insert e G, ?_, fun _ ↦ ⟨e, heE, Finset.mem_insert_self e G⟩⟩
    intro a haF b hbG'
    rcases Finset.mem_insert.mp hbG' with rfl | hbG
    · exact hW_upper (Prod.mk_le_mk.mpr ⟨le_rfl, hψe a haF⟩) (hψ a haF).2
    · exact hinv a haF b hbG
  · exact ⟨G, Finset.Subset.rfl, hinv, fun h ↦ absurd h htrig⟩

private theorem exists_nat_surj_superset {α : Type*} (S : Set α) (hcount : S.Countable)
    (x₀ : α) : ∃ e : ℕ → α, S ⊆ Set.range e := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ x₀, Set.empty_subset _⟩
  · have : Nonempty S := hne.to_subtype
    have : Countable S := hcount.to_subtype
    obtain ⟨f, hf⟩ := exists_surjective_nat S
    refine ⟨fun n ↦ (f n).1, fun s hs ↦ ?_⟩
    obtain ⟨n, hn⟩ := hf ⟨s, hs⟩
    exact ⟨n, congrArg Subtype.val hn⟩

/-- **Scott Open Rectangle Theorem (`prop:countable-test-product`)**: if `P` and `Q` are posets
admitting countable families of directed subsets complete for Scott openness, then the Scott
topology on `P × Q` equals the product of the factor Scott topologies. -/
theorem scott_prod_eq_of_countable_complete_family {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    {𝒟 : Set (Set P)} {ℰ : Set (Set Q)}
    (h𝒟count : 𝒟.Countable) (hℰcount : ℰ.Countable)
    (h𝒟 : IsCompleteForScottOpenness P 𝒟) (hℰ : IsCompleteForScottOpenness Q ℰ) :
    scott (P × Q) univ = @instTopologicalSpaceProd P Q (scott P univ) (scott Q univ) := by
  refine le_antisymm (scott_prod_le_prod_scott P Q) ?_
  let tProd : TopologicalSpace (P × Q) := scott (P × Q) univ
  let tP : TopologicalSpace P := scott P univ
  let tQ : TopologicalSpace Q := scott Q univ
  have : IsScott (P × Q) univ := ⟨rfl⟩
  have : IsScott P univ := ⟨rfl⟩
  have : IsScott Q univ := ⟨rfl⟩
  intro W hW
  have hW_upper : IsUpperSet W :=
    (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp (hW : tProd.IsOpen W)).1
  rw [@isOpen_prod_iff P Q tP tQ]
  rintro x₀ y₀ hxyW
  obtain ⟨eP, heP⟩ := exists_nat_surj_superset 𝒟 h𝒟count {x₀}
  obtain ⟨eQ, heQ⟩ := exists_nat_surj_superset ℰ hℰcount {y₀}
  let Inv : Finset P × Finset Q → Prop :=
    fun st ↦ ∀ a ∈ st.1, ∀ b ∈ st.2, (a, b) ∈ W
  have hstep : ∀ (n : ℕ) (st : Finset P × Finset Q), Inv st →
      ∃ st' : Finset P × Finset Q,
        st.1 ⊆ st'.1 ∧ st.2 ⊆ st'.2 ∧ Inv st' ∧
        ((eP (Nat.unpair n).1 ∈ 𝒟 ∧ ∃ f ∈ st.1, ∃ r : P, IsLUB (eP (Nat.unpair n).1) r ∧ f ≤ r) →
          ∃ d ∈ eP (Nat.unpair n).1, d ∈ st'.1) ∧
        ((eQ (Nat.unpair n).1 ∈ ℰ ∧ ∃ g ∈ st.2, ∃ r : Q, IsLUB (eQ (Nat.unpair n).1) r ∧ g ≤ r) →
          ∃ e ∈ eQ (Nat.unpair n).1, e ∈ st'.2) := by
    intro n st hinv
    obtain ⟨F', hFF', hinvF', htrigF⟩ :=
      scott_rect_step_left h𝒟 hW (eP (Nat.unpair n).1) st.1 st.2 hinv
    obtain ⟨G', hGG', hinvG', htrigG⟩ :=
      scott_rect_step_right hℰ hW (eQ (Nat.unpair n).1) F' st.2 hinvF'
    exact ⟨(F', G'), hFF', hGG', hinvG', htrigF, htrigG⟩
  let st0 : Finset P × Finset Q := ({x₀}, {y₀})
  have hst0 : Inv st0 := by
    intro a ha b hb
    rw [Finset.mem_singleton] at ha hb
    rw [ha, hb]
    exact hxyW
  let seq : ∀ n : ℕ, Σ' st : Finset P × Finset Q, Inv st :=
    Nat.rec ⟨st0, hst0⟩ fun n ih ↦
      let h := hstep n ih.1 ih.2
      ⟨Classical.choose h, (Classical.choose_spec h).2.2.1⟩
  let F : ℕ → Finset P := fun n ↦ (seq n).1.1
  let G : ℕ → Finset Q := fun n ↦ (seq n).1.2
  have hF_mono : Monotone F := monotone_nat_of_le_succ fun n ↦
    (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).1
  have hG_mono : Monotone G := monotone_nat_of_le_succ fun n ↦
    (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2.1
  let U : Set P := {x : P | ∃ n : ℕ, ∃ a ∈ F n, a ≤ x}
  let V : Set Q := {y : Q | ∃ n : ℕ, ∃ b ∈ G n, b ≤ y}
  have hU_upper : IsUpperSet U := by
    rintro x₁ x₂ hle ⟨n, a, ha, hax⟩
    exact ⟨n, a, ha, le_trans hax hle⟩
  have hV_upper : IsUpperSet V := by
    rintro y₁ y₂ hle ⟨n, b, hb, hby⟩
    exact ⟨n, b, hb, le_trans hby hle⟩
  have hx₀U : x₀ ∈ U := ⟨0, x₀, Finset.mem_singleton_self x₀, le_rfl⟩
  have hy₀V : y₀ ∈ V := ⟨0, y₀, Finset.mem_singleton_self y₀, le_rfl⟩
  have hU_open : tP.IsOpen U := by
    refine (h𝒟.2 U hU_upper).mpr fun D hD𝒟 r hrLUB hrU ↦ ?_
    rcases hrU with ⟨M, f, hfM, hfr⟩
    obtain ⟨k, rfl⟩ := heP hD𝒟
    let n : ℕ := Nat.pair k M
    have hMn : M ≤ n := Nat.right_le_pair k M
    have hfn : f ∈ F n := hF_mono hMn hfM
    have htrig_spec :=
      (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2.2.2.1
    have htrig_arg : eP (Nat.unpair n).1 ∈ 𝒟 ∧
        ∃ f' ∈ F n, ∃ r' : P, IsLUB (eP (Nat.unpair n).1) r' ∧ f' ≤ r' := by
      rw [Nat.unpair_pair]
      exact ⟨hD𝒟, f, hfn, r, hrLUB, hfr⟩
    obtain ⟨d, hdD, hdFn1⟩ := htrig_spec htrig_arg
    rw [Nat.unpair_pair] at hdD
    exact ⟨d, hdD, ⟨n + 1, d, hdFn1, le_rfl⟩⟩
  have hV_open : tQ.IsOpen V := by
    refine (hℰ.2 V hV_upper).mpr fun E hEℰ r hrLUB hrV ↦ ?_
    rcases hrV with ⟨M, g, hgM, hgr⟩
    obtain ⟨k, rfl⟩ := heQ hEℰ
    let n : ℕ := Nat.pair k M
    have hMn : M ≤ n := Nat.right_le_pair k M
    have hgn : g ∈ G n := hG_mono hMn hgM
    have htrig_spec :=
      (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2.2.2.2
    have htrig_arg : eQ (Nat.unpair n).1 ∈ ℰ ∧
        ∃ g' ∈ G n, ∃ r' : Q, IsLUB (eQ (Nat.unpair n).1) r' ∧ g' ≤ r' := by
      rw [Nat.unpair_pair]
      exact ⟨hEℰ, g, hgn, r, hrLUB, hgr⟩
    obtain ⟨e, heE, heGn1⟩ := htrig_spec htrig_arg
    rw [Nat.unpair_pair] at heE
    exact ⟨e, heE, ⟨n + 1, e, heGn1, le_rfl⟩⟩
  refine ⟨U, V, hU_open, hV_open, hx₀U, hy₀V, ?_⟩
  rintro ⟨x, y⟩ ⟨⟨m, a, haFm, hax⟩, ⟨n, b, hbGn, hby⟩⟩
  let N : ℕ := max m n
  have habW : (a, b) ∈ W :=
    (seq N).2 a (hF_mono (le_max_left m n) haFm) b (hG_mono (le_max_right m n) hbGn)
  exact hW_upper (Prod.mk_le_mk.mpr ⟨hax, hby⟩) habW

/-! ### Main Theorem: Binary Products and Sobriety (`eq:joinsup`, `thm:main`) -/

/-- **Supremum of Binary Joins (`eq:joinsup`)**: for any subset `D ⊆ K × K` of a complete lattice
`K` (in particular any nonempty directed subset),
`sSup ((fun p ↦ p.1 ⊔ p.2) '' D) = sSup (Prod.fst '' D) ⊔ sSup (Prod.snd '' D)`. -/
theorem sSup_image_sup_prod_eq {K : Type*} [CompleteLattice K] (D : Set (K × K)) :
    sSup ((fun p : K × K ↦ p.1 ⊔ p.2) '' D) =
      sSup (Prod.fst '' D) ⊔ sSup (Prod.snd '' D) := by
  refine le_antisymm (sSup_le ?_) (sup_le (sSup_le ?_) (sSup_le ?_))
  · rintro _ ⟨p, hpD, rfl⟩
    exact sup_le_sup (le_sSup ⟨p, hpD, rfl⟩) (le_sSup ⟨p, hpD, rfl⟩)
  · rintro _ ⟨p, hpD, rfl⟩
    exact le_trans le_sup_left (le_sSup ⟨p, hpD, rfl⟩)
  · rintro _ ⟨p, hpD, rfl⟩
    exact le_trans le_sup_right (le_sSup ⟨p, hpD, rfl⟩)

/-- **Main Theorem (`thm:main`, product equality)**: for any two countable meet-continuous
complete lattices `K` and `L`, the Scott topology on `K × L` equals the product of the factor
Scott topologies. -/
theorem scott_prod_eq_of_countable_meetContinuous (K L : Type*) [CompleteLattice K]
    [CompleteLattice L] [IsMeetContinuous K] [IsMeetContinuous L] [Countable K] [Countable L] :
    scott (K × L) univ = @instTopologicalSpaceProd K L (scott K univ) (scott L univ) :=
  scott_prod_eq_of_countable_complete_family
    (countable_scottTestFamily K) (countable_scottTestFamily L)
    (isCompleteForScottOpenness_scottTestFamily K) (isCompleteForScottOpenness_scottTestFamily L)

/-- **Main Theorem (`thm:main`, Scott sobriety)**: the Scott space `Topology.WithScott K` of every
countable meet-continuous complete lattice `K` is quasi-sober (and $T_0$, hence sober). -/
theorem quasiSober_withScott_of_countable_meetContinuous (K : Type*) [CompleteLattice K]
    [IsMeetContinuous K] [Countable K] :
    QuasiSober (WithScott K) :=
  PaperLib.Topology.IsScott.quasiSober_of_scott_prod_eq
    (scott_prod_eq_of_countable_meetContinuous K K)

/-- **Main Theorem (`thm:main`, full sobriety with unique generic points)**: for every countable
meet-continuous complete lattice `K`, `Topology.WithScott K` is $T_0$ and quasi-sober, and every
nonempty irreducible closed subset of `Topology.WithScott K` is the closure of a unique point. -/
theorem sober_withScott_of_countable_meetContinuous (K : Type*) [CompleteLattice K]
    [IsMeetContinuous K] [Countable K] :
    T0Space (WithScott K) ∧ QuasiSober (WithScott K) ∧
      ∀ ⦃A : Set (WithScott K)⦄, IsIrreducible A → IsClosed A →
        ∃! q : WithScott K, A = closure {q} := by
  have hQS := quasiSober_withScott_of_countable_meetContinuous K
  exact ⟨inferInstance, hQS,
    (PaperLib.Topology.WithScott.quasiSober_iff_existsUnique_closure_singleton K).mp hQS⟩

/-- Corollary for countable frames (Section 1): for any two countable frames `K` and `L`, the
Scott topology on `K × L` equals the product of the factor Scott topologies. -/
theorem scott_prod_eq_of_countable_frame (K L : Type*) [Order.Frame K] [Order.Frame L]
    [Countable K] [Countable L] :
    scott (K × L) univ = @instTopologicalSpaceProd K L (scott K univ) (scott L univ) :=
  scott_prod_eq_of_countable_meetContinuous K L

/-- Corollary for countable frames (Section 1): every countable frame has a sober Scott space. -/
theorem quasiSober_withScott_of_countable_frame (K : Type*) [Order.Frame K] [Countable K] :
    QuasiSober (WithScott K) :=
  quasiSober_withScott_of_countable_meetContinuous K

end Papers.arxiv_2609_19612
