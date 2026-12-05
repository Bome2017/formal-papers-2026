module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "Generalized Zeckendorf
   expansions of the 2nd order", arXiv:2609.06795, https://arxiv.org/abs/2609.06795. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06795.CountingAsymptotics
public import Papers.arxiv_2609_06795.PrefixClassification
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# Asymptotic Expansion Density, Main General Theorem, and Ratio Functions

This module formalizes Section 5 opening (`equivClassesLe`, `VStarSet`, the equivalence-class
excess identity, and the sharp `+ 1` repair of `eq:R(X)`), the general main theorem (`thm:main-1`)
giving `#R_G(X) = p X + O(E(X))` together with positivity `0 < p`, the equivalence `p = r` iff
unique expansion, and all four sufficient initial-value criteria, Section 7 (`NprmSet`, `ratioFun`,
well-definedness of the limiting ratio, unique-expansion closed form, and `NprmBox`), and explicit
counterexamples documenting the repairable boundary discrepancies in `lem:ell-bounds`, `eq:R(X)`,
and `cor:Sp`.
-/

public section

namespace Papers.arxiv_2609_06795

/-! ### Part 1: Equivalence classes, `V^\star`, and decomposition of `#R_G(X)` -/

private theorem inHClass_rec_pos_init {g h : ℕ} {G : ℕ → ℕ} (hG : InHClass g h G) :
    IsRecurrenceSeq g h G ∧ 0 < G 0 ∧ 0 < G 1 :=
  ⟨(inHClass_def.mp hG).2.1, (inHClass_def.mp hG).1 0, (inHClass_def.mp hG).1 1⟩

private theorem evalSeq_pos_of_ne_zero {G : ℕ → ℕ} (hpos : ∀ k, 0 < G k)
    {ε : ℕ →₀ ℕ} (hne : ε ≠ 0) : 0 < evalSeq G ε := by
  have hord : 0 < ord ε := ord_pos_iff.mpr hne
  rw [evalSeq_eq_sum_range (le_refl (ord ε))]
  exact lt_of_lt_of_le
    (Nat.mul_pos (Nat.pos_of_ne_zero (ne_zero_ord_sub_one hne)) (hpos (ord ε - 1)))
    (Finset.single_le_sum (f := fun k ↦ ε k * G k) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega)))

/-- The bounded family `E^\star_G(X) = {⟦ε⟧ : ε ∈ E g h, ε · G ≤ X}` of equivalence classes
evaluating to at most `X`. -/
def equivClassesLe (g h : ℕ) (G : ℕ → ℕ) (X : ℕ) : Set (Set (ℕ →₀ ℕ)) :=
  {C | ∃ ε ∈ SSet g h G X, C = equivClass g h G ε}

/-- Membership characterization for `equivClassesLe`. -/
@[simp]
theorem mem_equivClassesLe_iff {g h : ℕ} {G : ℕ → ℕ} {X : ℕ} {C : Set (ℕ →₀ ℕ)} :
    C ∈ equivClassesLe g h G X ↔ ∃ ε ∈ SSet g h G X, C = equivClass g h G ε :=
  Iff.rfl

/-- `equivClassesLe g h G X` is finite for every `G ∈ HClass g h`. -/
theorem equivClassesLe_finite {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hG : InHClass g h G) (X : ℕ) : (equivClassesLe g h G X).Finite := by
  obtain ⟨hrec, hG0, hG1⟩ := inHClass_rec_pos_init hG
  exact ((sSet_finite hg hh hrec hG0 hG1 X).image (equivClass g h G)).subset
    fun _ ⟨ε, hε, hC⟩ ↦ ⟨ε, hε, hC.symm⟩

/-- `Finset` view of `equivClassesLe g h G X` for finite summation. -/
noncomputable def equivClassesLeFinset (g h : ℕ) (G : ℕ → ℕ) (X : ℕ) :
    Finset (Set (ℕ →₀ ℕ)) := by
  classical
  exact if h : (equivClassesLe g h G X).Finite then h.toFinset else ∅

/-- Membership characterization for `equivClassesLeFinset`. -/
theorem mem_equivClassesLeFinset_iff {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hG : InHClass g h G) {X : ℕ} {C : Set (ℕ →₀ ℕ)} :
    C ∈ equivClassesLeFinset g h G X ↔ C ∈ equivClassesLe g h G X := by
  classical
  have hfin := equivClassesLe_finite hg hh hG X
  simp [equivClassesLeFinset, hfin]

/-- The set `V^\star` of all admissible tuples decomposable as `prependList v w` with
`v ∈ vPrefixFinset g h G` and `w ∈ Ep g h`. -/
def VStarSet (g h : ℕ) (G : ℕ → ℕ) : Set (ℕ →₀ ℕ) :=
  {ε ∈ E g h | ∃ v ∈ vPrefixFinset g h G, ∃ w ∈ Ep g h, ε = prependList v w}

/-- Membership characterization for `VStarSet`. -/
@[simp]
theorem mem_vStarSet_iff {g h : ℕ} {G : ℕ → ℕ} {ε : ℕ →₀ ℕ} :
    ε ∈ VStarSet g h G ↔
      ε ∈ E g h ∧ ∃ v ∈ vPrefixFinset g h G, ∃ w ∈ Ep g h, ε = prependList v w :=
  Iff.rfl

/-- A tuple belongs to `VStarSet g h G` iff it lies in `E g h` and has a strictly `Colex`-larger
expansion with the same `G`-evaluation. -/
theorem mem_vStarSet_iff_hasCollision {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hG : InHClass g h G) {ε : ℕ →₀ ℕ} :
    ε ∈ VStarSet g h G ↔ ε ∈ E g h ∧ HasCollision g h G ε :=
  ⟨fun ⟨hε, hex⟩ ↦ ⟨hε, (hasCollision_iff_exists_vPrefixFinset hg hh hG hε).mpr hex⟩,
    fun ⟨hε, hcol⟩ ↦ ⟨hε, (hasCollision_iff_exists_vPrefixFinset hg hh hG hε).mp hcol⟩⟩

/-- Every equivalence class `equivClass g h G ε` (`ε ∈ E g h`) has a unique `Colex`-greatest
element `δ`, which lies outside `VStarSet g h G` and satisfies
`VStarSet g h G ∩ equivClass g h G ε = equivClass g h G ε \ {δ}`. -/
theorem exists_greatest_equivClass {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hG : InHClass g h G) {ε : ℕ →₀ ℕ} (hε : ε ∈ E g h) :
    ∃ δ ∈ equivClass g h G ε,
      (∀ τ ∈ equivClass g h G ε, toColex τ ≤ toColex δ) ∧
      δ ∉ VStarSet g h G ∧
      VStarSet g h G ∩ equivClass g h G ε = equivClass g h G ε \ {δ} := by
  classical
  have hfin := equivClass_finite hg hh hG hε
  let F := (hfin.toFinset).image toColex
  have hFne : F.Nonempty := by
    refine ⟨toColex ε, Finset.mem_image.mpr ⟨ε, hfin.mem_toFinset.mpr ?_, rfl⟩⟩
    exact mem_equivClass_iff.mpr ⟨hε, rfl⟩
  obtain ⟨δ, hδ_mem, hδ_eq⟩ := Finset.mem_image.mp (Finset.max'_mem F hFne)
  have hδ : δ ∈ equivClass g h G ε := hfin.mem_toFinset.mp hδ_mem
  have hmax : ∀ τ ∈ equivClass g h G ε, toColex τ ≤ toColex δ := fun τ hτ ↦ by
    rw [hδ_eq]
    exact Finset.le_max' F (toColex τ) (Finset.mem_image.mpr ⟨τ, hfin.mem_toFinset.mpr hτ, rfl⟩)
  have hnotV : δ ∉ VStarSet g h G := by
    intro hV
    obtain ⟨η, hηE, hlt, heq⟩ :=
      (hasCollision_def g h G δ).mp ((mem_vStarSet_iff_hasCollision hg hh hG).mp hV).2
    have hη_cl : η ∈ equivClass g h G ε :=
      mem_equivClass_iff.mpr ⟨hηE, heq.symm.trans (mem_equivClass_iff.mp hδ).2⟩
    exact not_lt_of_ge (hmax η hη_cl) hlt
  refine ⟨δ, hδ, hmax, hnotV, Set.ext fun τ ↦ ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hV, hτ⟩ ↦ ⟨hτ, fun hτδ ↦ hnotV (hτδ ▸ hV)⟩, fun ⟨hτ, hne⟩ ↦ ⟨?_, hτ⟩⟩
  rw [mem_vStarSet_iff_hasCollision hg hh hG]
  refine ⟨(mem_equivClass_iff.mp hτ).1, (hasCollision_def g h G τ).mpr ?_⟩
  refine ⟨δ, (mem_equivClass_iff.mp hδ).1, ?_,
    (mem_equivClass_iff.mp hτ).2.trans (mem_equivClass_iff.mp hδ).2.symm⟩
  exact lt_of_le_of_ne (hmax τ hτ) fun heq ↦ hne (toColex.injective heq)

/-- Cardinality of `V^\star ∩ ⟦ε⟧` equals `#⟦ε⟧ - 1` for every `ε ∈ E g h`. -/
theorem ncard_vStarSet_inter_equivClass {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hG : InHClass g h G) {ε : ℕ →₀ ℕ} (hε : ε ∈ E g h) :
    (VStarSet g h G ∩ equivClass g h G ε).ncard = (equivClass g h G ε).ncard - 1 := by
  obtain ⟨δ, hδ, _, _, hinter⟩ := exists_greatest_equivClass hg hh hG hε
  have hadd := Set.ncard_sdiff_singleton_add_one hδ (equivClass_finite hg hh hG hε)
  rw [hinter]; omega

private theorem ncard_biUnion_finset {α β : Type*} (I : Finset α) (f : α → Set β)
    (hfin : ∀ i ∈ I, (f i).Finite)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f i) (f j)) :
    (⋃ i ∈ I, f i).Finite ∧ (⋃ i ∈ I, f i).ncard = ∑ i ∈ I, (f i).ncard := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ih' := ih (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hne ↦
        hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne)
    have hfa := hfin a (Finset.mem_insert_self a s)
    have hdisj_a : Disjoint (f a) (⋃ i ∈ s, f i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact ⟨hfa.union ih'.1, by rw [Set.ncard_union_eq hdisj_a hfa ih'.1, ih'.2]⟩

/-- Total excess over equivalence classes in `equivClassesLeFinset g h G X` equals the number of
colliding expansions `#(VStarSet g h G ∩ SSet g h G X)`. -/
theorem sum_equivClassesLe_sub_one_eq_ncard_vStarSet {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {G : ℕ → ℕ} (hG : InHClass g h G) (X : ℕ) :
    ∑ C ∈ equivClassesLeFinset g h G X, (C.ncard - 1) =
      (VStarSet g h G ∩ SSet g h G X).ncard := by
  classical
  let I := equivClassesLeFinset g h G X
  have hmem_I : ∀ {C}, C ∈ I ↔ ∃ ε ∈ SSet g h G X, C = equivClass g h G ε := fun {C} ↦
    mem_equivClassesLeFinset_iff hg hh hG
  have hbu := ncard_biUnion_finset I (fun C ↦ VStarSet g h G ∩ C)
    (fun C hC ↦ by
      obtain ⟨ε, hεS, rfl⟩ := hmem_I.mp hC
      exact (equivClass_finite hg hh hG (mem_sSet_iff.mp hεS).1).subset Set.inter_subset_right)
    (fun C₁ hC₁ C₂ hC₂ hne ↦ by
      obtain ⟨ε₁, _, rfl⟩ := hmem_I.mp hC₁
      obtain ⟨ε₂, _, rfl⟩ := hmem_I.mp hC₂
      refine Set.disjoint_left.mpr fun τ ⟨_, hτ₁⟩ ⟨_, hτ₂⟩ ↦ hne ?_
      ext η; simp only [mem_equivClass_iff]
      have heq : evalSeq G ε₁ = evalSeq G ε₂ :=
        (mem_equivClass_iff.mp hτ₁).2.symm.trans (mem_equivClass_iff.mp hτ₂).2
      rw [heq])
  have hunion : (⋃ C ∈ I, VStarSet g h G ∩ C) = VStarSet g h G ∩ SSet g h G X := by
    ext τ; simp only [Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun ⟨C, hC, hV, hτC⟩ ↦ ⟨hV, ?_⟩, fun ⟨hV, hτS⟩ ↦ ?_⟩
    · obtain ⟨ε, hεS, rfl⟩ := hmem_I.mp hC
      exact mem_sSet_iff.mpr ⟨(mem_equivClass_iff.mp hτC).1,
        (mem_equivClass_iff.mp hτC).2.trans_le (mem_sSet_iff.mp hεS).2⟩
    · exact ⟨equivClass g h G τ, hmem_I.mpr ⟨τ, hτS, rfl⟩, hV,
        mem_equivClass_iff.mpr ⟨(mem_sSet_iff.mp hτS).1, rfl⟩⟩
  rw [← hunion, hbu.2]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  obtain ⟨ε, hεS, rfl⟩ := hmem_I.mp hC
  exact (ncard_vStarSet_inter_equivClass hg hh hG (mem_sSet_iff.mp hεS).1).symm

/-- `evalSeq G` maps `(SSet g h G X \ VStarSet g h G) \ {0}` bijectively onto
`RSet g h G ∩ Set.Iic X`. -/
theorem bijOn_sSet_diff_vStarSet_rSet {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hG : InHClass g h G) (X : ℕ) :
    Set.BijOn (evalSeq G) ((SSet g h G X \ VStarSet g h G) \ {0}) (RSet g h G ∩ Set.Iic X) := by
  have hpos := (inHClass_def.mp hG).1
  refine ⟨fun ε ⟨⟨hεS, _⟩, hne⟩ ↦ ?_, fun ε₁ ⟨⟨hε₁S, hnot₁⟩, _⟩ ε₂ ⟨⟨hε₂S, hnot₂⟩, _⟩ heq ↦ ?_,
    fun n ⟨hnR, hnX⟩ ↦ ?_⟩
  · exact ⟨mem_rSet_iff.mpr ⟨evalSeq_pos_of_ne_zero hpos hne, ε, (mem_sSet_iff.mp hεS).1, rfl⟩,
      (mem_sSet_iff.mp hεS).2⟩
  · have h₁E := (mem_sSet_iff.mp hε₁S).1
    have h₂E := (mem_sSet_iff.mp hε₂S).1
    rcases lt_trichotomy (toColex ε₁) (toColex ε₂) with hlt | hcolex | hgt
    · exact absurd ((mem_vStarSet_iff_hasCollision hg hh hG).mpr
        ⟨h₁E, (hasCollision_def g h G ε₁).mpr ⟨ε₂, h₂E, hlt, heq⟩⟩) hnot₁
    · exact toColex.injective hcolex
    · exact absurd ((mem_vStarSet_iff_hasCollision hg hh hG).mpr
        ⟨h₂E, (hasCollision_def g h G ε₂).mpr ⟨ε₁, h₁E, hgt, heq.symm⟩⟩) hnot₂
  · rcases mem_rSet_iff.mp hnR with ⟨hn_pos, ε, hεE, rfl⟩
    obtain ⟨δ, hδ_cl, _, hnotV, _⟩ := exists_greatest_equivClass hg hh hG hεE
    obtain ⟨hδE, hδ_ev⟩ := mem_equivClass_iff.mp hδ_cl
    refine ⟨δ, ⟨⟨mem_sSet_iff.mpr ⟨hδE, hδ_ev.trans_le hnX⟩, hnotV⟩, ?_⟩, hδ_ev⟩
    rintro rfl; simp at hδ_ev; omega

/-- Sharp identity for `#R_G(X)` (repairing the missing `+ 1` for the zero tuple `0 ∈ SSet` in
`eq:R(X)`): `rCard g h G X + 1 + (VStarSet g h G ∩ SSet g h G X).ncard = sCard g h G X`, and
equivalently `rCard g h G X + 1 = sCard g h G X - ∑_{C ∈ E^\star_G(X)} (#C - 1)`. -/
theorem rCard_add_one_eq_sCard_sub_vStar {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hG : InHClass g h G) (X : ℕ) :
    rCard g h G X + 1 + (VStarSet g h G ∩ SSet g h G X).ncard = sCard g h G X ∧
      rCard g h G X + 1 =
        sCard g h G X - ∑ C ∈ equivClassesLeFinset g h G X, (C.ncard - 1) := by
  obtain ⟨hrec, hG0, hG1⟩ := inHClass_rec_pos_init hG
  have hpos := (inHClass_def.mp hG).1
  have hs_fin := sSet_finite hg hh hrec hG0 hG1 X
  have hdiff_fin : (SSet g h G X \ VStarSet g h G).Finite := hs_fin.subset Set.sdiff_subset
  have h0_mem : (0 : ℕ →₀ ℕ) ∈ SSet g h G X \ VStarSet g h G := by
    refine ⟨mem_sSet_iff.mpr ⟨zero_mem_e hg hh, by simp⟩, fun hV ↦ ?_⟩
    obtain ⟨η, _, hlt, heq⟩ :=
      (hasCollision_def g h G 0).mp ((mem_vStarSet_iff_hasCollision hg hh hG).mp hV).2
    have hη_ne : η ≠ 0 := fun h0 ↦ lt_irrefl _ (h0 ▸ hlt)
    have hpos_η := evalSeq_pos_of_ne_zero hpos hη_ne
    simp at heq; omega
  have hbij := (bijOn_sSet_diff_vStarSet_rSet hg hh hG X).ncard_eq
  rw [← rCard_def] at hbij
  have hsdiff0 := Set.ncard_sdiff_singleton_add_one h0_mem hdiff_fin
  have hpart : (SSet g h G X \ VStarSet g h G) ∪ (VStarSet g h G ∩ SSet g h G X) =
      SSet g h G X := by
    ext τ; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hdisj : Disjoint (SSet g h G X \ VStarSet g h G) (VStarSet g h G ∩ SSet g h G X) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
  have hunion_card := Set.ncard_union_eq hdisj hdiff_fin (hs_fin.subset Set.inter_subset_right)
  rw [hpart, ← sCard_def] at hunion_card
  have hmain : rCard g h G X + 1 + (VStarSet g h G ∩ SSet g h G X).ncard = sCard g h G X := by
    omega
  refine ⟨hmain, ?_⟩
  rw [sum_equivClassesLe_sub_one_eq_ncard_vStarSet hg hh hG X]
  omega

/-- Disjoint decomposition `#(VStarSet g h G ∩ SSet g h G X) = ∑_{v ∈ vPrefixFinset g h G}
svCard g h G v X`. -/
theorem ncard_vStarSet_inter_sSet_eq_sum_svCard {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {G : ℕ → ℕ} (hG : InHClass g h G) (X : ℕ) :
    (VStarSet g h G ∩ SSet g h G X).ncard =
      ∑ v ∈ vPrefixFinset g h G, svCard g h G v X := by
  classical
  obtain ⟨hrec, hG0, hG1⟩ := inHClass_rec_pos_init hG
  have hbu := ncard_biUnion_finset (vPrefixFinset g h G) (fun v ↦ SVSet g h G v X)
    (fun v _ ↦ svSet_finite hg hh hrec hG0 hG1 v X)
    (fun v₁ hv₁ v₂ hv₂ hne ↦ Set.disjoint_left.mpr fun ε h₁ h₂ ↦ by
      rcases (mem_svSet_iff.mp h₁).2.2 with ⟨w₁, hw₁, rfl⟩
      rcases (mem_svSet_iff.mp h₂).2.2 with ⟨w₂, hw₂, heq⟩
      exact hne (vPrefixFinset_prepend_inj hg hh hv₁ hv₂ hw₁ hw₂ heq).1)
  have hunion : (⋃ v ∈ vPrefixFinset g h G, SVSet g h G v X) =
      VStarSet g h G ∩ SSet g h G X := by
    ext ε
    simp only [Set.mem_iUnion, mem_svSet_iff, Set.mem_inter_iff, mem_vStarSet_iff, mem_sSet_iff]
    exact ⟨fun ⟨v, hv, hE, hX, w, hw, heq⟩ ↦ ⟨⟨hE, v, hv, w, hw, heq⟩, hE, hX⟩,
      fun ⟨⟨hE, v, hv, w, hw, heq⟩, _, hX⟩ ↦ ⟨v, hv, hE, hX, w, hw, heq⟩⟩
  rw [← hunion, hbu.2]
  exact Finset.sum_congr rfl fun v _ ↦ (svCard_def g h G v X).symm

/-! ### Part 2: Main Theorem on Expansion Density (`vCountByLen`, `pConst`, criteria) -/

/-- Number `c_{k+1}` of minimal colliding prefixes in `vPrefixFinset g h G` of length `k + 1`
(`k : Fin 5` indexes lengths `1, 2, 3, 4, 5`). -/
noncomputable def vCountByLen (g h : ℕ) (G : ℕ → ℕ) (k : Fin 5) : ℕ :=
  ((vPrefixFinset g h G).filter fun v ↦ v.length = k.val + 1).card

/-- Unfolding equation for `vCountByLen`. -/
theorem vCountByLen_def (g h : ℕ) (G : ℕ → ℕ) (k : Fin 5) :
    vCountByLen g h G k = ((vPrefixFinset g h G).filter fun v ↦ v.length = k.val + 1).card := by
  rfl

/-- Sum of `ω^{v.length}` over `v ∈ vPrefixFinset g h G` equals
`∑_{k : Fin 5} c_{k+1} ω^{k+1}`. -/
theorem sum_vPrefixFinset_omega_pow {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (G : ℕ → ℕ) :
    ∑ v ∈ vPrefixFinset g h G, omegaConst g h ^ v.length =
      ∑ k : Fin 5, (vCountByLen g h G k : ℝ) * omegaConst g h ^ (k.val + 1) := by
  classical
  let fib (k : Fin 5) := (vPrefixFinset g h G).filter fun v ↦ v.length = k.val + 1
  have hpart : vPrefixFinset g h G = Finset.univ.biUnion fib := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, fib]
    refine ⟨fun hv ↦ ?_, fun ⟨_, hv, _⟩ ↦ hv⟩
    obtain ⟨_, h1, h5⟩ := vPrefixFinset_props hg hh hv
    exact ⟨⟨v.length - 1, by omega⟩, hv, by dsimp; omega⟩
  have hdisj : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint fib :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun v hvi hvj ↦ hij (Fin.ext (by
      have hi := (Finset.mem_filter.mp hvi).2
      have hj := (Finset.mem_filter.mp hvj).2
      omega))
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∀ v ∈ fib k, omegaConst g h ^ v.length = omegaConst g h ^ (k.val + 1) :=
    fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← vCountByLen_def]

/-- Expression of `pConst g h G (vCountByLen g h G)` as
`r - ∑_{v ∈ vPrefixFinset g h G} v r ω^{v.length}`. -/
theorem pConst_vCountByLen_eq_sub_sum {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (G : ℕ → ℕ) :
    pConst g h G (vCountByLen g h G) =
      rConst g h G -
        ∑ v ∈ vPrefixFinset g h G,
          vConst g h * rConst g h G * omegaConst g h ^ v.length := by
  have h1ω : 1 + omegaConst g h ≠ 0 := by linarith [omegaConst_pos (g := g) hh]
  rw [pConst_def, ← sum_vPrefixFinset_omega_pow hg hh G, vConst_def, ← Finset.mul_sum]
  field_simp

/-- General asymptotic expansion-density formula: for every `G ∈ HClass g h`,
`#R_G(X) = pConst g h G (vCountByLen g h G) * X + O(errTerm g h X)`. -/
theorem rCard_sub_pConst_isBigO_errTerm {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hG : InHClass g h G) :
    (fun X : ℕ ↦
      (rCard g h G X : ℝ) - pConst g h G (vCountByLen g h G) * (X : ℝ)) =O[Filter.atTop]
        errTerm g h := by
  obtain ⟨hrec, hG0, hG1⟩ := inHClass_rec_pos_init hG
  have hrew : (fun X : ℕ ↦ (rCard g h G X : ℝ) - pConst g h G (vCountByLen g h G) * (X : ℝ)) =
      (fun X : ℕ ↦
        (((sCard g h G X : ℝ) - rConst g h G * (X : ℝ)) - 1) -
          ∑ v ∈ vPrefixFinset g h G,
            ((svCard g h G v X : ℝ) -
              vConst g h * rConst g h G * omegaConst g h ^ v.length * (X : ℝ))) := by
    ext X
    have hR := (rCard_add_one_eq_sCard_sub_vStar hg hh hG X).1
    rw [ncard_vStarSet_inter_sSet_eq_sum_svCard hg hh hG X] at hR
    have hR_cast : (rCard g h G X : ℝ) + 1 +
        ∑ v ∈ vPrefixFinset g h G, (svCard g h G v X : ℝ) = (sCard g h G X : ℝ) := by
      exact_mod_cast hR
    rw [pConst_vCountByLen_eq_sub_sum hg hh G, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
    linarith
  have hsum_bigO :
      (fun X : ℕ ↦
        ∑ v ∈ vPrefixFinset g h G,
          ((svCard g h G v X : ℝ) -
            vConst g h * rConst g h G * omegaConst g h ^ v.length * (X : ℝ))) =O[Filter.atTop]
        errTerm g h := by
    have hfn := Asymptotics.IsBigO.sum (s := vPrefixFinset g h G) fun v hv ↦ by
      obtain ⟨hvE, hv1, _⟩ := vPrefixFinset_props hg hh hv
      exact svCard_isBigO_errTerm hg hh hrec hG0 hG1 hvE hv1
    have hfun : (fun X : ℕ ↦
        ∑ v ∈ vPrefixFinset g h G,
          ((svCard g h G v X : ℝ) -
            vConst g h * rConst g h G * omegaConst g h ^ v.length * (X : ℝ))) =
        ∑ v ∈ vPrefixFinset g h G, fun X : ℕ ↦
          (svCard g h G v X : ℝ) -
            vConst g h * rConst g h G * omegaConst g h ^ v.length * (X : ℝ) :=
      funext fun X ↦ by simp [Finset.sum_apply]
    rwa [hfun]
  rw [hrew]
  exact ((sCard_isBigO_errTerm hg hh hrec hG0 hG1).sub (one_isBigO_errTerm g h)).sub hsum_bigO

/-- Convergence `#R_G(X) / X → pConst g h G (vCountByLen g h G)` as `X → ∞`. -/
theorem tendsto_rCard_div_atTop {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hG : InHClass g h G) :
    Filter.Tendsto (fun X : ℕ ↦ (rCard g h G X : ℝ) / (X : ℝ)) Filter.atTop
      (nhds (pConst g h G (vCountByLen g h G))) := by
  let p := pConst g h G (vCountByLen g h G)
  have hlo : (fun X : ℕ ↦ (rCard g h G X : ℝ) - p * (X : ℝ)) =o[Filter.atTop]
      (fun X : ℕ ↦ (X : ℝ)) :=
    (rCard_sub_pConst_isBigO_errTerm hg hh hG).trans_isLittleO (errTerm_isLittleO_id hg hh)
  have hdiv := hlo.tendsto_div_nhds_zero
  have hadd : Filter.Tendsto
      (fun X : ℕ ↦ p + ((rCard g h G X : ℝ) - p * (X : ℝ)) / (X : ℝ))
      Filter.atTop (nhds (p + 0)) := tendsto_const_nhds.add hdiv
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with X hX
  have hXne : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

/-- Strict positivity `0 < pConst g h G (vCountByLen g h G)` and upper bound `p ≤ r` for every
`G ∈ HClass g h`. -/
theorem pConst_vCountByLen_pos_and_le_rConst {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hG : InHClass g h G) :
    0 < pConst g h G (vCountByLen g h G) ∧
      pConst g h G (vCountByLen g h G) ≤ rConst g h G := by
  obtain ⟨hrec, hG0, hG1⟩ := inHClass_rec_pos_init hG
  have hpos := (inHClass_def.mp hG).1
  have hr_pos := rConst_pos (g := g) hh hG0 hG1
  have hv_pos := vConst_pos (g := g) hh
  have hω_pos := omegaConst_pos (g := g) hh
  have hle_r : pConst g h G (vCountByLen g h G) ≤ rConst g h G := by
    rw [pConst_vCountByLen_eq_sub_sum hg hh G]
    have hsum_nn : 0 ≤ ∑ v ∈ vPrefixFinset g h G,
        vConst g h * rConst g h G * omegaConst g h ^ v.length :=
      Finset.sum_nonneg fun v _ ↦ by positivity
    linarith
  have hsp_le : ∀ X : ℕ, spShiftCard g h G 1 X - 1 ≤ rCard g h G X := fun X ↦ by
    have hfin := spShiftSet_finite hg hh hrec hG0 hG1 1 X
    have h0_mem : (0 : ℕ →₀ ℕ) ∈ SpShiftSet g h G 1 X :=
      mem_spShiftSet_iff.mpr ⟨mem_spSet_iff.mpr ⟨zero_mem_e hg hh, by simp, zero_mem_ep hg hh⟩,
        0, zero_mem_ep hg hh, by ext k; cases k <;> simp⟩
    have hinj : Set.InjOn (evalSeq G) (SpShiftSet g h G 1 X \ {0}) :=
      (evalSeq_injOn_eo hg hh hpos hrec).mono fun ε ⟨hε, _⟩ ↦ by
        rcases (mem_spShiftSet_iff.mp hε).2 with ⟨w, hw, rfl⟩
        exact prependList_zero_mem_eo hg hh (mem_e_iff.mpr (.inl hw))
    have hsub : evalSeq G '' (SpShiftSet g h G 1 X \ {0}) ⊆ RSet g h G ∩ Set.Iic X := by
      rintro _ ⟨ε, ⟨hε, hne⟩, rfl⟩
      rcases mem_spSet_iff.mp (mem_spShiftSet_iff.mp hε).1 with ⟨hεE, hεX, _⟩
      exact ⟨mem_rSet_iff.mpr ⟨evalSeq_pos_of_ne_zero hpos hne, ε, hεE, rfl⟩, hεX⟩
    have hcard_le := Set.ncard_le_ncard hsub (rSet_inter_Iic_finite hg hh hrec hG0 hG1 X)
    rw [hinj.ncard_image, ← rCard_def] at hcard_le
    have hs0 := Set.ncard_sdiff_singleton_add_one h0_mem hfin
    rw [← spShiftCard_def] at hs0; omega
  let c := vConst g h * rConst g h G * omegaConst g h ^ 1
  have hlo_sp : (fun X : ℕ ↦ ((spShiftCard g h G 1 X : ℝ) - 1) - c * (X : ℝ)) =o[Filter.atTop]
      (fun X : ℕ ↦ (X : ℝ)) := by
    have hbo : (fun X : ℕ ↦ ((spShiftCard g h G 1 X : ℝ) - 1) - c * (X : ℝ)) =O[Filter.atTop]
        errTerm g h := by
      have heq : (fun X : ℕ ↦ ((spShiftCard g h G 1 X : ℝ) - 1) - c * (X : ℝ)) =
          (fun X : ℕ ↦ ((spShiftCard g h G 1 X : ℝ) - c * (X : ℝ)) - 1) := by ext X; ring
      rw [heq]
      exact (spShiftCard_isBigO_errTerm hg hh hrec hG0 hG1 1).sub (one_isBigO_errTerm g h)
    exact hbo.trans_isLittleO (errTerm_isLittleO_id hg hh)
  have ht_sp : Filter.Tendsto (fun X : ℕ ↦ ((spShiftCard g h G 1 X : ℝ) - 1) / (X : ℝ))
      Filter.atTop (nhds c) := by
    have hadd := tendsto_const_nhds (x := c).add hlo_sp.tendsto_div_nhds_zero
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    have hXne : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp; ring
  have hle_lim : c ≤ pConst g h G (vCountByLen g h G) :=
    le_of_tendsto_of_tendsto ht_sp (tendsto_rCard_div_atTop hg hh hG) (by
      filter_upwards [Filter.eventually_ge_atTop 1] with X _
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg X)
      have h1 := hsp_le X
      by_cases h0 : spShiftCard g h G 1 X = 0
      · simp [h0]; linarith [Nat.cast_nonneg (α := ℝ) (rCard g h G X)]
      · have hcast : ((spShiftCard g h G 1 X - 1 : ℕ) : ℝ) ≤ (rCard g h G X : ℝ) := by
          exact_mod_cast h1
        rwa [Nat.cast_sub (Nat.pos_of_ne_zero h0), Nat.cast_one] at hcast)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  exact ⟨lt_of_lt_of_le hc_pos hle_lim, hle_r⟩

/-- Equivalence between `HasUniqueExpansion g h G`, vanishing of all prefix counts `c_k`, and
equality `pConst g h G (vCountByLen g h G) = rConst g h G`. -/
theorem uniqueExpansion_iff_vCountByLen_eq_zero {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {G : ℕ → ℕ} (hG : InHClass g h G) :
    (HasUniqueExpansion g h G ↔ ∀ k : Fin 5, vCountByLen g h G k = 0) ∧
      (HasUniqueExpansion g h G ↔ pConst g h G (vCountByLen g h G) = rConst g h G) := by
  obtain ⟨_, hG0, hG1⟩ := inHClass_rec_pos_init hG
  have hr_pos := rConst_pos (g := g) hh hG0 hG1
  have hω_pos := omegaConst_pos (g := g) hh
  have h1 : HasUniqueExpansion g h G ↔ ∀ k : Fin 5, vCountByLen g h G k = 0 := by
    rw [← vPrefixFinset_eq_empty_iff hg hh hG, Finset.eq_empty_iff_forall_notMem]
    refine ⟨fun hemp k ↦ ?_, fun hall v hv ↦ ?_⟩
    · rw [vCountByLen_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      exact fun v hv ↦ hemp v (Finset.mem_filter.mp hv).1
    · obtain ⟨_, hlen1, hlen5⟩ := vPrefixFinset_props hg hh hv
      let k : Fin 5 := ⟨v.length - 1, by omega⟩
      have h0 := hall k
      rw [vCountByLen_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h0
      exact h0 v (Finset.mem_filter.mpr ⟨hv, by dsimp [k]; omega⟩)
  refine ⟨h1, ?_⟩
  rw [h1, pConst_def]
  have h1ω : 1 + omegaConst g h ≠ 0 := by linarith
  constructor
  · intro hall
    simp only [hall, CharP.cast_eq_zero, zero_mul, Finset.sum_const_zero, sub_zero]
    field_simp
  · intro heq k
    have hsum0 : ∑ j : Fin 5, (vCountByLen g h G j : ℝ) * omegaConst g h ^ (j.val + 1) = 0 := by
      have hmul : (rConst g h G / (1 + omegaConst g h)) * (1 + omegaConst g h) = rConst g h G :=
        div_mul_cancel₀ _ h1ω
      have hpos_f : 0 < rConst g h G / (1 + omegaConst g h) := div_pos hr_pos (by linarith)
      nlinarith
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin 5)),
        0 ≤ (vCountByLen g h G j : ℝ) * omegaConst g h ^ (j.val + 1) :=
      fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hω_pos.le _)
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 k (Finset.mem_univ k)
    have hpow_ne : omegaConst g h ^ (k.val + 1) ≠ 0 := pow_ne_zero _ hω_pos.ne'
    exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp hk0).resolve_right hpow_ne)

/-- Main general expansion-density theorem (`thm:main-1`): for every `G ∈ HClass g h`, the five
prefix counts `c = vCountByLen g h G` give `#R_G(X) = pConst g h G c * X + O(errTerm g h X)`,
vanish when `G` has the unique expansion property, and `G` has the unique expansion property under
any of the four sufficient initial-value conditions `(1)`–`(4)`. -/
theorem main_theorem_1 {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hG : InHClass g h G) :
    ((fun X : ℕ ↦
      (rCard g h G X : ℝ) - pConst g h G (vCountByLen g h G) * (X : ℝ)) =O[Filter.atTop]
        errTerm g h) ∧
    (HasUniqueExpansion g h G →
      (∀ k : Fin 5, vCountByLen g h G k = 0) ∧
      ((fun X : ℕ ↦ (rCard g h G X : ℝ) - rConst g h G * (X : ℝ)) =O[Filter.atTop]
        errTerm g h)) ∧
    ((g * G 0 < G 1 ∨ max g (h - 1) < G 1) → HasUniqueExpansion g h G) ∧
    (g ≤ h - 1 → g + h < G 0 → HasUniqueExpansion g h G) ∧
    (h ≤ g → ((g : ℝ) * (ellZero g h G + 1) + (h : ℝ) < (G 0 : ℝ) ∨
        ((g : ℝ) ^ 2 + (g : ℝ) * (h : ℝ) + (h : ℝ) ^ 2) / (h : ℝ) ≤ (G 0 : ℝ)) →
      HasUniqueExpansion g h G) := by
  obtain ⟨hrec, hG0, hG1⟩ := inHClass_rec_pos_init hG
  have hpos := (inHClass_def.mp hG).1
  have hcrit := hasUniqueExpansion_of_initial_criteria hg hh hG
  refine ⟨rCard_sub_pConst_isBigO_errTerm hg hh hG, fun huniq ↦
      ⟨(uniqueExpansion_iff_vCountByLen_eq_zero hg hh hG).1.mp huniq,
        rCard_isBigO_errTerm_of_uniqueExpansion hg hh hrec hG0 hG1 huniq⟩,
    ?_, hcrit.2.1, ?_⟩
  · rintro (hinit | hmax)
    · exact hasUniqueExpansion_of_initial_lt hg hh hpos hrec hinit
    · exact hcrit.1 hmax
  · rintro hle (h1 | h2)
    · exact hcrit.2.2.1 hle h1
    · exact hasUniqueExpansion_of_le_quad_div hg hh hG hle h2

/-! ### Part 3: Section 7 — Ratio Functions (`NprmSet`, `ratioFun`, `NprmBox`) -/

/-- Set `Nprm = {(x, y) ∈ ℕ × ℕ : 0 < x ∧ 0 < y ∧ gcd(x, y) = 1}` of coprime positive pairs. -/
def NprmSet : Set (ℕ × ℕ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2}

/-- Membership characterization for `NprmSet`. -/
@[simp]
theorem mem_nprmSet_iff {p : ℕ × ℕ} :
    p ∈ NprmSet ↔ 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 :=
  Iff.rfl

/-- Characterization of `InHClass g h (recSeq g h x y)` (`0 < g`): `(x, y) ∈ NprmSet` with
`x ≠ y`. -/
theorem inHClass_recSeq_iff {g h x y : ℕ} (hg : 0 < g) :
    InHClass g h (recSeq g h x y) ↔ (x, y) ∈ NprmSet ∧ x ≠ y := by
  rw [inHClass_def, mem_nprmSet_iff]
  dsimp only
  rw [recSeq_zero, recSeq_one]
  constructor
  · rintro ⟨hpos, _, hne, hcop⟩
    have h0 := hpos 0; rw [recSeq_zero] at h0
    have h1 := hpos 1; rw [recSeq_one] at h1
    exact ⟨⟨h0, h1, hcop⟩, hne⟩
  · rintro ⟨⟨hx, hy, hcop⟩, hne⟩
    refine ⟨fun k ↦ ?_, isRecurrenceSeq_recSeq g h x y, hne, hcop⟩
    induction k using Nat.twoStepInduction with
    | zero => rw [recSeq_zero]; exact hx
    | one => rw [recSeq_one]; exact hy
    | more n _ ih1 => rw [recSeq_add_two]; exact Nat.add_pos_left (Nat.mul_pos hg ih1) _

/-- Limiting density ratio function `𝔭(x, y) = lim_{X → ∞} #R_G(X) / X` for `G = recSeq g h x y`. -/
noncomputable def ratioFun (g h x y : ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (fun X : ℕ ↦ (rCard g h (recSeq g h x y) X : ℝ) / (X : ℝ))

/-- Unfolding equation for `ratioFun`. -/
theorem ratioFun_def (g h x y : ℕ) :
    ratioFun g h x y =
      Filter.limUnder Filter.atTop (fun X : ℕ ↦ (rCard g h (recSeq g h x y) X : ℝ) / (X : ℝ)) := by
  rfl

/-- Well-definedness and value of `ratioFun g h x y` for every `(x, y) ∈ NprmSet` with `x ≠ y`:
`#R_G(X) / X → ratioFun g h x y = pConst g h (recSeq g h x y) (vCountByLen ...)`. -/
theorem ratioFun_eq_pConst {g h x y : ℕ} (hg : 0 < g) (hh : 0 < h)
    (hp : (x, y) ∈ NprmSet) (hne : x ≠ y) :
    ratioFun g h x y =
      pConst g h (recSeq g h x y) (vCountByLen g h (recSeq g h x y)) ∧
    Filter.Tendsto (fun X : ℕ ↦ (rCard g h (recSeq g h x y) X : ℝ) / (X : ℝ)) Filter.atTop
      (nhds (ratioFun g h x y)) := by
  have hG : InHClass g h (recSeq g h x y) := (inHClass_recSeq_iff hg).mpr ⟨hp, hne⟩
  have ht := tendsto_rCard_div_atTop hg hh hG
  have heq : ratioFun g h x y =
      pConst g h (recSeq g h x y) (vCountByLen g h (recSeq g h x y)) := by
    rw [ratioFun_def]
    exact ht.limUnder_eq
  exact ⟨heq, heq.symm ▸ ht⟩

/-- Threshold `x_0(g, h)` from Section 7: `g + h` if `g ≤ h - 1`, and `(g^2 + g h + h^2) / h`
if `h ≤ g`. -/
noncomputable def ratioThresholdX (g h : ℕ) : ℝ :=
  if h ≤ g then ((g : ℝ) ^ 2 + (g : ℝ) * (h : ℝ) + (h : ℝ) ^ 2) / (h : ℝ)
  else (g + h : ℝ)

/-- Unfolding equation for `ratioThresholdX`. -/
theorem ratioThresholdX_def (g h : ℕ) :
    ratioThresholdX g h =
      if h ≤ g then ((g : ℝ) ^ 2 + (g : ℝ) * (h : ℝ) + (h : ℝ) ^ 2) / (h : ℝ)
      else (g + h : ℝ) := by
  rfl

/-- Outside the finite box `[1, x_0] × [1, y_0]`, every `(x, y) ∈ NprmSet` automatically satisfies
`x ≠ y`, `recSeq g h x y` has the unique expansion property, and
`ratioFun g h x y = ((g + 1) + h ω) / (y + h x ω)`. -/
theorem ratioFun_outside_box {g h x y : ℕ} (hg : 0 < g) (hh : 0 < h)
    (hp : (x, y) ∈ NprmSet)
    (hout : max g (h - 1) < y ∨ ratioThresholdX g h < (x : ℝ)) :
    x ≠ y ∧ HasUniqueExpansion g h (recSeq g h x y) ∧
      ratioFun g h x y =
        ((g + 1 : ℝ) + (h : ℝ) * omegaConst g h) /
          ((y : ℝ) + (h : ℝ) * (x : ℝ) * omegaConst g h) := by
  obtain ⟨_, _, hcop⟩ := mem_nprmSet_iff.mp hp
  have hgt1 : 1 < x ∨ 1 < y := by
    rcases hout with hy_gt | hx_gt
    · exact .inr (lt_of_le_of_lt (le_trans hg (le_max_left _ _)) hy_gt)
    · refine .inl ?_
      rw [ratioThresholdX_def] at hx_gt
      split_ifs at hx_gt with hle
      · have hh_r : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        have hg_r : (h : ℝ) ≤ (g : ℝ) := by exact_mod_cast hle
        have h3 : (1 : ℝ) < ((g : ℝ) ^ 2 + (g : ℝ) * (h : ℝ) + (h : ℝ) ^ 2) / (h : ℝ) := by
          rw [lt_div_iff₀ (by positivity)]
          nlinarith
        exact_mod_cast lt_trans h3 hx_gt
      · have h2 : (1 : ℝ) < ((g + h : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < g + h)
        rw [Nat.cast_add] at h2
        exact_mod_cast lt_trans h2 hx_gt
  have hne : x ≠ y := by
    rintro rfl
    have hx1 : x = 1 := Nat.Coprime.eq_one_of_dvd hcop (dvd_refl x)
    rcases hgt1 with h | h <;> omega
  have hG : InHClass g h (recSeq g h x y) := (inHClass_recSeq_iff hg).mpr ⟨hp, hne⟩
  have huniq : HasUniqueExpansion g h (recSeq g h x y) := by
    have hcrit := main_theorem_1 hg hh hG
    rcases hout with hy_gt | hx_gt
    · exact hcrit.2.2.1 (.inr (by simpa using hy_gt))
    · rw [ratioThresholdX_def] at hx_gt
      split_ifs at hx_gt with hle
      · exact hcrit.2.2.2.2 hle (.inr (by simpa using hx_gt.le))
      · rw [← Nat.cast_add] at hx_gt
        have hnat : g + h < x := Nat.cast_lt.mp hx_gt
        exact hcrit.2.2.2.1 (by omega) (by simpa using hnat)
  have hp_eq := (ratioFun_eq_pConst hg hh hp hne).1
  have hpr := (uniqueExpansion_iff_vCountByLen_eq_zero hg hh hG).2.mp huniq
  refine ⟨hne, huniq, ?_⟩
  rw [hp_eq, hpr, rConst_eq_omega hh, recSeq_zero, recSeq_one]

/-- Finite coprime box `Nprm(x_0, y_0) = {(x, y) ∈ NprmSet : x ≤ x_0 ∧ y ≤ y_0}`. -/
def NprmBox (x₀ y₀ : ℝ) : Set (ℕ × ℕ) :=
  {p ∈ NprmSet | (p.1 : ℝ) ≤ x₀ ∧ (p.2 : ℝ) ≤ y₀}

/-- `NprmBox x₀ y₀` is finite for any real bounds `x₀, y₀`. -/
theorem nprmBox_finite (x₀ y₀ : ℝ) : (NprmBox x₀ y₀).Finite := by
  let B := Finset.range (Nat.floor (max x₀ 0) + 1) ×ˢ Finset.range (Nat.floor (max y₀ 0) + 1)
  refine B.finite_toSet.subset fun p ⟨_, hx, hy⟩ ↦ ?_
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range, B]
  exact ⟨Nat.lt_succ_of_le (Nat.le_floor (hx.trans (le_max_left _ _))),
    Nat.lt_succ_of_le (Nat.le_floor (hy.trans (le_max_left _ _)))⟩

/-- Specialized coprime box `A(g) = Nprm(g^2 + g + 1, g)` for the `g`-golden ratio recurrence. -/
def goldenRatioBox (g : ℕ) : Set (ℕ × ℕ) :=
  NprmBox ((g : ℝ) ^ 2 + (g : ℝ) + 1) (g : ℝ)

/-! ### Part 4: Boundary Counterexamples for Source Statement Discrepancies -/

/-- Jointly-inhabited boundary counterexample for the literal strict inequality `ℓ₀ < g / h` in
`lem:ell-bounds` Part (1): at `(g, h) = (1, 1)` with `G = recSeq 1 1 2 1`,
`ε = ofList [1, 0, 1] < ofList [0, 1, 0, 1] = δ` in `E 1 1` both evaluate to `5`, while
`ellZero 1 1 G = 1 = g / h`. -/
theorem ell_bounds_equal_gh_counterexample :
    let G := recSeq 1 1 2 1
    let ε := ofList [1, 0, 1]
    let δ := ofList [0, 1, 0, 1]
    (1 : ℕ) ≤ 1 ∧ InHClass 1 1 G ∧ ε ∈ E 1 1 ∧ δ ∈ E 1 1 ∧
      toColex ε < toColex δ ∧ evalSeq G ε = evalSeq G δ ∧
      ellZero 1 1 G = (1 : ℝ) / (1 : ℝ) ∧ ¬ (ellZero 1 1 G < (1 : ℝ) / (1 : ℝ)) := by
  dsimp only
  have h1 : 0 < (1 : ℕ) := Nat.zero_lt_one
  have hG : InHClass 1 1 (recSeq 1 1 2 1) :=
    (inHClass_recSeq_iff h1).mpr ⟨⟨by omega, by omega, by decide⟩, by omega⟩
  have h01 : IsEpList 1 1 [0, 1] := isEpList_cons_pair h1 .nil
  have h0101 : IsEpList 1 1 [0, 1, 0, 1] := isEpList_cons_pair h1 h01
  have hδ : ofList [0, 1, 0, 1] ∈ E 1 1 :=
    mem_e_iff.mpr (.inl ((ofList_mem_ep_iff h1 h1 _).mpr h0101))
  have hε_eq : ofList [1, 0, 1] = prependList [1] (ofList [0, 1]) := by
    ext k; rcases k with _ | _ | _ | k <;> simp
  have hε : ofList [1, 0, 1] ∈ E 1 1 := by
    rw [hε_eq]
    exact mem_e_iff.mpr (.inr (prependList_mem_em ((ofList_mem_ep_iff h1 h1 _).mpr h01)))
  have hord_ε : ord (ofList [1, 0, 1]) ≤ 3 := ord_ofList_le [1, 0, 1]
  have hord_δ : ord (ofList [0, 1, 0, 1]) = 4 := by
    refine le_antisymm (ord_ofList_le [0, 1, 0, 1]) (Nat.succ_le_of_lt (lt_ord_of_ne_zero ?_))
    simp
  have hlt : toColex (ofList [1, 0, 1]) < toColex (ofList [0, 1, 0, 1]) :=
    toColex_lt_of_ord_lt (by omega)
  have heval : evalSeq (recSeq 1 1 2 1) (ofList [1, 0, 1]) =
      evalSeq (recSeq 1 1 2 1) (ofList [0, 1, 0, 1]) := by
    rw [evalSeq_eq_sum_range (ord_ofList_le [1, 0, 1]),
      evalSeq_eq_sum_range (ord_ofList_le [0, 1, 0, 1])]
    simp only [List.length_cons, List.length_nil]
    simp [Finset.sum_range_succ]
  have hell : ellZero 1 1 (recSeq 1 1 2 1) = (1 : ℝ) / (1 : ℝ) := by
    rw [ellZero_def, recSeq_zero, recSeq_one]; norm_num
  exact ⟨le_rfl, hG, hε, hδ, hlt, heval, hell, by rw [hell]; exact lt_irrefl _⟩

/-- Counterexample to the literal unshifted display `eq:R(X)` (`#R(X) = #S(X) - ∑ (#⟦ε⟧ - 1)`):
for every `0 < g`, `0 < h`, `X : ℕ`, and `G = HSeq g h`, `rCard g h G X = X`, `sCard g h G X =
X + 1`, and the equivalence-class excess sum vanishes, so the literal RHS exceeds `#R_G(X)` by `1`.
-/
theorem eq_rCard_literal_counterexample {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (X : ℕ) :
    InHClass g h (HSeq g h) ∧
      rCard g h (HSeq g h) X = X ∧
      sCard g h (HSeq g h) X = X + 1 ∧
      ∑ C ∈ equivClassesLeFinset g h (HSeq g h) X, (C.ncard - 1) = 0 ∧
      rCard g h (HSeq g h) X ≠
        sCard g h (HSeq g h) X -
          ∑ C ∈ equivClassesLeFinset g h (HSeq g h) X, (C.ncard - 1) := by
  have hH : InHClass g h (HSeq g h) := inHClass_HSeq hg
  have huniq : HasUniqueExpansion g h (HSeq g h) :=
    hasUniqueExpansion_def.mpr (isFundamentalSeq_def.mp (isFundamentalSeq_HSeq hg hh)).injOn
  have hs_eq_t : SSet g h (HSeq g h) X = TSet g h X := by ext ε; simp
  have hs : sCard g h (HSeq g h) X = X + 1 := by
    rw [sCard_def, hs_eq_t, ← tCard_def, tCard_eq_add_one hg hh X]
  have hr : rCard g h (HSeq g h) X = X := by
    rw [(rCard_eq_sCard_sub_one hg hh (inHClass_def.mp hH).2.1 (by simp) (by simp) huniq X).1, hs]
    omega
  have hsum : ∑ C ∈ equivClassesLeFinset g h (HSeq g h) X, (C.ncard - 1) = 0 := by
    rw [sum_equivClassesLe_sub_one_eq_ncard_vStarSet hg hh hH X,
      ncard_vStarSet_inter_sSet_eq_sum_svCard hg hh hH X,
      (vPrefixFinset_eq_empty_iff hg hh hH).mpr huniq, Finset.sum_empty]
  exact ⟨hH, hr, hs, hsum, by omega⟩

/-- Counterexample to the literal exponent typo `∑_{k=1}^n β₀^n` in `cor:Sp`: for `(g, h) = (2, 1)`
and `G = HSeq 2 1`, taking `X_n = HSeq 2 1 n - 1 ∈ [HSeq 2 1 (n - 1), HSeq 2 1 n)` shows that
`∑_{k=1}^n β₀^n = n β₀^n → 0` while `|#S_p(X_n) - v r X_n| → v > 0`. -/
theorem cor_sp_literal_sum_counterexample :
    InHClass 2 1 (HSeq 2 1) ∧
      (∀ n : ℕ, 1 ≤ n → HSeq 2 1 (n - 1) ≤ HSeq 2 1 n - 1 ∧ HSeq 2 1 n - 1 < HSeq 2 1 n) ∧
      ¬ ∃ C > 0, ∀ n X : ℕ, 1 ≤ n → HSeq 2 1 (n - 1) ≤ X → X < HSeq 2 1 n →
        |(spCard 2 1 (HSeq 2 1) X : ℝ) - vConst 2 1 * rConst 2 1 (HSeq 2 1) * (X : ℝ)| ≤
          C * ∑ _k ∈ Finset.Icc 1 n, betaAbs 2 1 ^ n := by
  have hg : 0 < (2 : ℕ) := Nat.zero_lt_two
  have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  have hH : InHClass 2 1 (HSeq 2 1) := inHClass_HSeq hg
  have hint : ∀ n : ℕ, 1 ≤ n → HSeq 2 1 (n - 1) ≤ HSeq 2 1 n - 1 ∧ HSeq 2 1 n - 1 < HSeq 2 1 n := by
    intro n hn
    have hlt := strictMono_HSeq hg hh (by omega : n - 1 < n)
    omega
  refine ⟨hH, hint, fun ⟨C, hCpos, hC⟩ ↦ ?_⟩
  have hβ_pos : 0 < betaAbs 2 1 := betaAbs_pos hh
  have hβ_half : betaAbs 2 1 < 1 / 2 := by
    rw [betaAbs_eq_neg_charRootBeta hh, charRootBeta_one 2]
    have hsqrt : Real.sqrt 8 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    push_cast; norm_num; linarith
  have h2β_lt : 2 * betaAbs 2 1 < 1 := by linarith
  obtain ⟨Cu, hCu_pos, hCu⟩ := USeq_sub_vConst_mul_HSeq hg hh
  have hv_pos : 0 < vConst 2 1 := vConst_pos hh
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one
    (show 0 < (vConst 2 1 / 2) / (C + Cu) by positivity) h2β_lt
  let N := max N0 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hpow_le : (2 * betaAbs 2 1) ^ N ≤ (2 * betaAbs 2 1) ^ N0 :=
    pow_le_pow_of_le_one (by positivity) h2β_lt.le (le_max_left _ _)
  have hbd := hC N (HSeq 2 1 N - 1) hN1 (hint N hN1).1 (hint N hN1).2
  have hsp_tp : SpSet 2 1 (HSeq 2 1) (HSeq 2 1 N - 1) = TpSet 2 1 (HSeq 2 1 N - 1) := by
    ext ε; simp
  have hsp_eq : spCard 2 1 (HSeq 2 1) (HSeq 2 1 N - 1) = USeq 2 1 N := by
    rw [USeq_def, tpCard_def, spCard_def, hsp_tp]
  have hr1 : rConst 2 1 (HSeq 2 1) = 1 := by
    rw [← a0Const_div_a1Const_eq_rConst hh, a1Const_HSeq, div_self (a0Const_pos hh).ne']
  have hsum_eq : ∑ _k ∈ Finset.Icc 1 N, betaAbs 2 1 ^ N = (N : ℝ) * betaAbs 2 1 ^ N := by
    simp
  rw [hsp_eq, hr1, mul_one, hsum_eq,
    Nat.cast_sub ((inHClass_def.mp hH).1 N), Nat.cast_one] at hbd
  have hN_le_pow : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
  have hNβ : (N : ℝ) * betaAbs 2 1 ^ N ≤ (2 * betaAbs 2 1) ^ N := by
    calc (N : ℝ) * betaAbs 2 1 ^ N ≤ (2 : ℝ) ^ N * betaAbs 2 1 ^ N :=
          mul_le_mul_of_nonneg_right hN_le_pow (pow_nonneg hβ_pos.le N)
      _ = (2 * betaAbs 2 1) ^ N := (mul_pow 2 (betaAbs 2 1) N).symm
  have hCuN : |(USeq 2 1 N : ℝ) - vConst 2 1 * (HSeq 2 1 N : ℝ)| ≤ Cu * (2 * betaAbs 2 1) ^ N := by
    refine (hCu N).trans ?_
    rw [pow_succ']
    have h1 : betaAbs 2 1 ≤ 1 := by linarith
    have h2 : betaAbs 2 1 ^ N ≤ (2 * betaAbs 2 1) ^ N :=
      pow_le_pow_left₀ hβ_pos.le (by linarith) N
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (pow_nonneg hβ_pos.le N) zero_le_one) hCu_pos.le
  have htri := abs_sub ((USeq 2 1 N : ℝ) - vConst 2 1 * ((HSeq 2 1 N : ℝ) - 1))
    ((USeq 2 1 N : ℝ) - vConst 2 1 * (HSeq 2 1 N : ℝ))
  rw [show ((USeq 2 1 N : ℝ) - vConst 2 1 * ((HSeq 2 1 N : ℝ) - 1)) -
      ((USeq 2 1 N : ℝ) - vConst 2 1 * (HSeq 2 1 N : ℝ)) = vConst 2 1 by ring,
    abs_of_pos hv_pos] at htri
  have hcomb : (C + Cu) * (2 * betaAbs 2 1) ^ N < vConst 2 1 / 2 :=
    (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_lt
      ((mul_lt_mul_of_pos_left hN0 (by positivity)).trans_eq (by field_simp))
  nlinarith [mul_le_mul_of_nonneg_left hNβ hCpos.le]

end Papers.arxiv_2609_06795
