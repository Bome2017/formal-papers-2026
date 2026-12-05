module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhao Chen, Jie Zou, "The Borel
   Distinguishing Number of Schreier Graphs", arXiv:2609.15003,
   https://arxiv.org/abs/2609.15003. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15003.AmenableLowerBound
public import PaperLib.SetTheory.Descriptive.BorelChromatic
public import Mathlib.GroupTheory.FreeGroup.Basic

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Upper Bounds for General Finitely Generated Group Shifts

General Borel distinguishing upper bounds for free-part Schreier graphs of finitely generated group
shifts over arbitrary standard Borel alphabets, together with specializations to free groups over
finite alphabets and amenable group shifts over the countably infinite alphabet
$\omega = \mathbb{N}$ inside `Papers.«arxiv-2609.15003»` for `arXiv:2609.15003v1`.

## Main declarations

* `Papers.«arxiv-2609.15003».schreierGraph_powerGraph_two_hasBoundedDegree`,
  `Papers.«arxiv-2609.15003».powerGraph_two_hasBoundedDegree`,
  `Papers.«arxiv-2609.15003».powerGraph_two_hasBoundedDegree_of_card_eq`,
  `Papers.«arxiv-2609.15003».powerGraph_two_borelChromaticNumber_le`: sharp maximum-degree bound
  $\Delta(\mathcal{G}^2) \le |S|^2$ and Borel chromatic bound $\chi_B(\mathcal{G}^2) \le |S|^2 + 1$
  for the $2$-power Schreier graph of a finite symmetric generating set $S$.
* `Papers.«arxiv-2609.15003».general_upper_bound_lift`,
  `Papers.«arxiv-2609.15003».general_upper_bound`,
  `Papers.«arxiv-2609.15003».general_upper_bound_of_card_eq`: general upper bound
  $D_B(\mathcal{G}) \le |Y| \cdot (|S|^2 + 1)^{|S| + 1}$ for `Γ ↷ ShiftSpace Γ Y` over any standard
  Borel alphabet `Y`.
* `Papers.«arxiv-2609.15003».injective_freeGroupSignedGen`,
  `Papers.«arxiv-2609.15003».freeGroupStdGenFinset`,
  `Papers.«arxiv-2609.15003».isSymmetricGeneratingSet_freeGroupStdGenFinset`,
  `Papers.«arxiv-2609.15003».countable_freeGroup_fin`,
  `Papers.«arxiv-2609.15003».freeGroup_distinguishing_le`,
  `Papers.«arxiv-2609.15003».freeGroup_finite_distinguishing`,
  `Papers.«arxiv-2609.15003».freeGroup_freePart_nonempty`: standard symmetric generating `Finset`
  of cardinality $2 m$ on `FreeGroup (Fin m)`, explicit bound
  $D_B(\mathcal{G}) \le n (4 m^2 + 1)^{2 m + 1}$, finiteness $D_B(\mathcal{G}) < \aleph_0$, and
  nonemptiness of the conull free part for `1 ≤ m` and `2 ≤ n`.
* `Papers.«arxiv-2609.15003».omega_shift_distinguishing_le_aleph0`,
  `Papers.«arxiv-2609.15003».shiftSpaceFinToNat`,
  `Papers.«arxiv-2609.15003».finite_shift_distinguishing_le_omega_shift`,
  `Papers.«arxiv-2609.15003».natCast_le_omega_shift_distinguishing_of_le`,
  `Papers.«arxiv-2609.15003».aleph0_le_omega_shift_distinguishing_of_finite_lower_bound`,
  `Papers.«arxiv-2609.15003».amenable_omega_shift_distinguishing`: upper bound
  $D_B(\mathcal{G}) \le \aleph_0$, equivariant Borel inclusion $m^\Gamma \hookrightarrow
  \omega^\Gamma$, lower-bound transfer, and exact value $D_B(\mathcal{G}) = \aleph_0$ for infinite
  finitely generated amenable groups acting on `ShiftSpace Γ ℕ`.

## Source correspondence

* Section 1, Theorem 1.4 (`main.tex:109–111`) and Section 6, Theorem 6.1 (`\label{generalbound}`,
  `main.tex:433–463`, applying Theorem 2.1 `\label{KST}`, `main.tex:132–135`, to the $2$-power
  Schreier graph) of `arXiv:2609.15003v1`: `schreierGraph_powerGraph_two_hasBoundedDegree`,
  `powerGraph_two_hasBoundedDegree`, `powerGraph_two_hasBoundedDegree_of_card_eq`,
  `powerGraph_two_borelChromaticNumber_le`, `general_upper_bound_lift`, `general_upper_bound`,
  `general_upper_bound_of_card_eq`.
* Section 6, Corollary 6.2 (`main.tex:467–469`) of `arXiv:2609.15003v1`:
  `injective_freeGroupSignedGen`, `freeGroupStdGenFinset`, `mem_freeGroupStdGenFinset`,
  `card_freeGroupStdGenFinset`, `isSymmetricGeneratingSet_freeGroupStdGenFinset`,
  `countable_freeGroup_fin`, `freeGroup_distinguishing_le`, `freeGroup_finite_distinguishing`,
  `freeGroup_freePart_nonempty`.
* Section 6, Corollary 6.3 (`main.tex:473–481`) of `arXiv:2609.15003v1`:
  `omega_shift_distinguishing_le_aleph0`, `shiftSpaceFinToNat`, `measurable_shiftSpaceFinToNat`,
  `injective_shiftSpaceFinToNat`, `shiftSpaceFinToNat_smul`, `shiftSpaceFinToNat_mem_freePart`,
  `finite_shift_distinguishing_le_omega_shift`, `natCast_le_omega_shift_distinguishing_of_le`,
  `aleph0_le_omega_shift_distinguishing_of_finite_lower_bound`,
  `amenable_omega_shift_distinguishing`.
-/

@[expose] public section

open Cardinal Finset Function MeasureTheory Set
open scoped MulAction Pointwise

namespace Papers.arxiv_2609_15003

section PowerGraphTwoDegree

private lemma edist_le_one_iff {V : Type*} (G : SimpleGraph V) (u v : V) :
    G.edist u v ≤ (1 : ℕ) ↔ u = v ∨ G.Adj u v := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, G.edist_le_add_one_iff u v 0]
  simp only [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]
  exact or_congr_right ⟨fun ⟨z, hadj, hzv⟩ ↦ hzv ▸ hadj, fun hadj ↦ ⟨v, hadj, rfl⟩⟩

/-- For any group action `Γ ↷ X` and finite symmetric subset `S : Finset Γ` (`(S : Set Γ)⁻¹ = S`),
the `2`-power graph of `MulAction.schreierGraph Γ (S : Set Γ) X` has maximum degree at most
`S.card ^ 2`: neighbors at distance `1` come from `S` (at most `d`), while neighbors at distance
`2` have the form `(s₁ * s₂) • x` with `s₂ ∈ S` and `s₁ ∈ S \ {s₂⁻¹}` (at most `d * (d - 1)`). -/
theorem schreierGraph_powerGraph_two_hasBoundedDegree {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {S : Finset Γ} (hSymm : (S : Set Γ)⁻¹ = (S : Set Γ)) :
    ((MulAction.schreierGraph Γ (S : Set Γ) X).powerGraph 2).HasBoundedDegree (S.card ^ 2) := by
  classical
  let G := MulAction.schreierGraph Γ (S : Set Γ) X
  rw [SimpleGraph.hasBoundedDegree_iff]
  intro x
  let T : Finset Γ := S ∪ S.biUnion fun s₂ ↦ (S.erase s₂⁻¹).image (· * s₂)
  have hsub : (G.powerGraph 2).neighborSet x ⊆ ((T.image (· • x) : Finset X) : Set X) := by
    intro y hy
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.powerGraph_adj] at hy
    obtain ⟨hne, hed⟩ := hy
    rw [show (2 : ℕ) = 1 + 1 from rfl, G.edist_le_add_one_iff x y 1] at hed
    rcases hed with h1 | ⟨z, hxz, hzy⟩
    · have hadj : G.Adj x y := ((edist_le_one_iff G x y).mp h1).resolve_left hne
      obtain ⟨_, s, hs, rfl⟩ := (MulAction.schreierGraph_adj_of_symm hSymm).mp hadj
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨s, Finset.mem_union_left _ (Finset.mem_coe.mp hs), rfl⟩)
    · rcases (edist_le_one_iff G z y).mp hzy with rfl | hzy'
      · obtain ⟨_, s, hs, rfl⟩ := (MulAction.schreierGraph_adj_of_symm hSymm).mp hxz
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨s, Finset.mem_union_left _ (Finset.mem_coe.mp hs), rfl⟩)
      · obtain ⟨_, s₂, hs₂, rfl⟩ := (MulAction.schreierGraph_adj_of_symm hSymm).mp hxz
        obtain ⟨_, s₁, hs₁, rfl⟩ := (MulAction.schreierGraph_adj_of_symm hSymm).mp hzy'
        rw [← mul_smul] at hne ⊢
        have hs₁_ne : s₁ ≠ s₂⁻¹ := by
          rintro rfl
          rw [inv_mul_cancel, one_smul] at hne
          exact hne rfl
        have hmemT : s₁ * s₂ ∈ T := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨s₂, Finset.mem_coe.mp hs₂,
            Finset.mem_image.mpr ⟨s₁, Finset.mem_erase.mpr ⟨hs₁_ne, Finset.mem_coe.mp hs₁⟩, rfl⟩⟩)
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s₁ * s₂, hmemT, rfl⟩)
  have hT_card : T.card ≤ S.card ^ 2 := by
    calc T.card
        ≤ S.card + (S.biUnion fun s₂ ↦ (S.erase s₂⁻¹).image (· * s₂)).card :=
          Finset.card_union_le _ _
      _ ≤ S.card + ∑ s₂ ∈ S, ((S.erase s₂⁻¹).image (· * s₂)).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ S.card + ∑ _s₂ ∈ S, (S.card - 1) := by
          refine Nat.add_le_add_left (Finset.sum_le_sum fun s₂ hs₂ ↦ ?_) _
          have hs₂_inv : s₂⁻¹ ∈ S :=
            Finset.mem_coe.mp (hSymm ▸ Set.inv_mem_inv.mpr (Finset.mem_coe.mpr hs₂))
          exact Finset.card_image_le.trans_eq (Finset.card_erase_of_mem hs₂_inv)
      _ = S.card + S.card * (S.card - 1) := by simp
      _ = S.card ^ 2 := by
          cases S.card with
          | zero => simp
          | succ d => simp; ring
  calc ((G.powerGraph 2).neighborSet x).encard
      ≤ (((T.image (· • x) : Finset X) : Set X)).encard := Set.encard_le_encard hsub
    _ = ((T.image (· • x)).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (T.card : ℕ∞) := by exact_mod_cast Finset.card_image_le
    _ ≤ ((S.card ^ 2 : ℕ) : ℕ∞) := by exact_mod_cast hT_card

/-- For any group action `Γ ↷ Z` and finite symmetric generating set `S : Finset Γ`, the `2`-power
graph of `MulAction.freePartSchreierGraph Γ (S : Set Γ) Z` has maximum degree at most
`S.card ^ 2`. -/
theorem powerGraph_two_hasBoundedDegree {Γ Z : Type*} [Group Γ] [MulAction Γ Z] {S : Finset Γ}
    (hS : Group.IsSymmetricGeneratingSet (S : Set Γ)) :
    ((MulAction.freePartSchreierGraph Γ (S : Set Γ) Z).powerGraph 2).HasBoundedDegree
      (S.card ^ 2) := by
  rw [← schreierGraph_freePart_eq]
  exact schreierGraph_powerGraph_two_hasBoundedDegree hS.inv_eq

/-- Explicit degree-parameter form of `powerGraph_two_hasBoundedDegree` when `S.card = d`. -/
theorem powerGraph_two_hasBoundedDegree_of_card_eq {Γ Z : Type*} [Group Γ] [MulAction Γ Z]
    {S : Finset Γ} (hS : Group.IsSymmetricGeneratingSet (S : Set Γ)) {d : ℕ}
    (hd : S.card = d) :
    ((MulAction.freePartSchreierGraph Γ (S : Set Γ) Z).powerGraph 2).HasBoundedDegree (d ^ 2) :=
  hd ▸ powerGraph_two_hasBoundedDegree hS

private lemma countable_freeGroup (α : Type*) [Countable α] : Countable (FreeGroup α) :=
  Surjective.countable (f := FreeGroup.mk) fun x ↦ Quot.inductionOn x fun L ↦ ⟨L, rfl⟩

private lemma countable_of_isSymmetricGeneratingSet {Γ : Type*} [Group Γ] {S : Finset Γ}
    (hS : Group.IsSymmetricGeneratingSet (S : Set Γ)) : Countable Γ := by
  let A : Set Γ := (S : Set Γ)
  have : Countable A := S.finite_toSet.to_countable
  have : Countable (FreeGroup A) := countable_freeGroup A
  have hsurj : Surjective (FreeGroup.lift (Subtype.val : A → Γ)) := by
    rw [FreeGroup.lift_surjective_iff_closure_range_eq_top, Subtype.range_coe]
    exact hS.closure_eq_top
  exact hsurj.countable

/-- For any finite symmetric generating set `S : Finset Γ` and standard Borel `Γ`-space `Z` with
measurable `Γ`-action, the `2`-power graph of `MulAction.freePartSchreierGraph Γ (S : Set Γ) Z`
has Borel chromatic number at most `S.card ^ 2 + 1`. -/
theorem powerGraph_two_borelChromaticNumber_le {Γ Z : Type*} [Group Γ] [MulAction Γ Z]
    [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableConstSMul Γ Z] {S : Finset Γ}
    (hS : Group.IsSymmetricGeneratingSet (S : Set Γ)) :
    ((MulAction.freePartSchreierGraph Γ (S : Set Γ) Z).powerGraph 2).borelChromaticNumber ≤
      ((S.card ^ 2 + 1 : ℕ) : Cardinal.{0}) := by
  have : Countable Γ := countable_of_isSymmetricGeneratingSet hS
  have : StandardBorelSpace (MulAction.freePart Γ Z) := MulAction.freePart_standardBorelSpace
  have hB : ((MulAction.freePartSchreierGraph Γ (S : Set Γ) Z).powerGraph 2).IsBorelGraph :=
    ((MulAction.freePartSchreierGraph_isLocallyFiniteBorelGraph S).powerGraph 2).isBorelGraph
  simpa using
    hB.borelChromaticNumber_le_succ_of_hasBoundedDegree (powerGraph_two_hasBoundedDegree hS)

end PowerGraphTwoDegree

section GeneralUpperBound

private lemma isSymmetricGeneratingSet_erase_one {Γ : Type*} [Group Γ] [DecidableEq Γ]
    {S : Finset Γ} (hS : Group.IsSymmetricGeneratingSet (S : Set Γ)) :
    Group.IsSymmetricGeneratingSet ((S.erase 1 : Finset Γ) : Set Γ) := by
  rw [Finset.coe_erase]
  refine ⟨?_, le_antisymm le_top ?_⟩
  · ext g
    simp only [Set.mem_inv, Set.mem_sdiff, Set.mem_singleton_iff, inv_eq_one]
    exact and_congr_left' (by rw [← Set.mem_inv, hS.inv_eq])
  · rw [← hS.closure_eq_top, Subgroup.closure_le]
    intro s hs
    by_cases hs1 : s = 1
    · subst hs1; exact Subgroup.one_mem _
    · exact Subgroup.subset_closure ⟨hs, hs1⟩

private lemma freePartSchreierGraph_erase_one_eq {Γ Z : Type*} [Group Γ] [DecidableEq Γ]
    [MulAction Γ Z] (S : Finset Γ) :
    MulAction.freePartSchreierGraph Γ ((S.erase 1 : Finset Γ) : Set Γ) Z =
      MulAction.freePartSchreierGraph Γ (S : Set Γ) Z := by
  ext x y
  simp only [MulAction.freePartSchreierGraph_adj, Finset.coe_erase, Set.mem_sdiff,
    Set.mem_singleton_iff]
  refine and_congr_right fun hne ↦ exists_congr fun s ↦ ⟨fun ⟨⟨hs, _⟩, h⟩ ↦ ⟨hs, h⟩, ?_⟩
  rintro ⟨hs, h⟩
  refine ⟨⟨hs, ?_⟩, h⟩
  rintro rfl
  rcases h with h | h <;> rw [one_smul] at h
  · exact hne (Subtype.ext h)
  · exact hne (Subtype.ext h.symm)

/-- For any group `Γ` with finite symmetric generating set `S : Finset Γ` and any standard Borel
space `Y : Type u`, the free-part Schreier graph of `Γ ↷ ShiftSpace Γ Y` satisfies
`Cardinal.lift.{u} D_B(𝒢) ≤ #Y * ((S.card ^ 2 + 1) ^ (S.card + 1))`. -/
theorem general_upper_bound_lift.{u} {Γ : Type*} {Y : Type u} [Group Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] {S : Finset Γ} (hS : Group.IsSymmetricGeneratingSet (S : Set Γ)) :
    Cardinal.lift.{u}
        (MulAction.freePartSchreierGraph Γ (S : Set Γ) (ShiftSpace Γ Y)).borelDistinguishingNumber ≤
      #Y * (((S.card ^ 2 + 1) ^ (S.card + 1) : ℕ) : Cardinal.{u}) := by
  classical
  have : Countable Γ := countable_of_isSymmetricGeneratingSet hS
  let S' : Finset Γ := S.erase 1
  have hS' : Group.IsSymmetricGeneratingSet (S' : Set Γ) := isSymmetricGeneratingSet_erase_one hS
  have h1_notMem : (1 : Γ) ∉ (S' : Set Γ) := by simp [S']
  let X := MulAction.freePart Γ (ShiftSpace Γ Y)
  have : StandardBorelSpace X := MulAction.freePart_standardBorelSpace
  let G := MulAction.freePartSchreierGraph Γ (S' : Set Γ) (ShiftSpace Γ Y)
  obtain ⟨k, hk⟩ := SimpleGraph.borelChromaticNumber_le_natCast_iff.mp
    (powerGraph_two_borelChromaticNumber_le (Z := ShiftSpace Γ Y) hS')
  let eS : Fin S'.card ≃ S' := (Finset.equivFin S').symm
  let c : X → Y × (Option (Fin S'.card) → Fin (S'.card ^ 2 + 1)) :=
    fun x ↦ (x.1 1, fun o ↦ match o with
      | none => k x
      | some i => k ((eS i).1 • x))
  have hc_meas : Measurable c := by
    refine ((ShiftSpace.measurable_eval (1 : Γ)).comp measurable_subtype_coe).prodMk ?_
    refine measurable_pi_iff.mpr fun o ↦ ?_
    cases o with
    | none => exact hk.measurable
    | some i => exact hk.measurable.comp (measurable_const_smul (eS i).1)
  have hc_dist : ∀ φ : G ≃g G, c ∘ φ = c → φ = 1 := by
    intro φ hφ
    have h1 : ∀ x : X, (φ x).1 1 = x.1 1 :=
      fun x ↦ congrArg Prod.fst (congrFun hφ x)
    have h2 : ∀ x : X, k (φ x) = k x :=
      fun x ↦ congrFun (congrArg Prod.snd (congrFun hφ x)) none
    have h3 : ∀ (x : X) (i : Fin S'.card), k ((eS i).1 • φ x) = k ((eS i).1 • x) :=
      fun x i ↦ congrFun (congrArg Prod.snd (congrFun hφ x)) (some i)
    have hφ_gen : ∀ s ∈ (S' : Set Γ), ∀ x : X, φ (s • x) = s • φ x := by
      intro s hs x
      have hs_ne1 : s ≠ 1 := fun h ↦ h1_notMem (h ▸ hs)
      have hsx_ne : x ≠ s • x := fun h ↦ x.2 s hs_ne1 (congrArg Subtype.val h.symm)
      have hadj_s : G.Adj x (s • x) :=
        (MulAction.freePartSchreierGraph_adj_of_symm hS'.inv_eq).mpr ⟨hsx_ne, s, hs, rfl⟩
      have hadj_φ : G.Adj (φ x) (φ (s • x)) := φ.map_rel_iff.mpr hadj_s
      obtain ⟨_, t, ht, ht_eq⟩ :=
        (MulAction.freePartSchreierGraph_adj_of_symm hS'.inv_eq).mp hadj_φ
      have hφ_eq : φ (s • x) = t • φ x := Subtype.ext ht_eq.symm
      let j : Fin S'.card := eS.symm ⟨t, Finset.mem_coe.mp ht⟩
      have hej : (eS j).1 = t := congrArg Subtype.val (eS.apply_symm_apply _)
      have hk_eq : k (t • x) = k (s • x) := by
        calc k (t • x)
            = k ((eS j).1 • x) := by rw [hej]
          _ = k ((eS j).1 • φ x) := (h3 x j).symm
          _ = k (t • φ x) := by rw [hej]
          _ = k (φ (s • x)) := by rw [hφ_eq]
          _ = k (s • x) := h2 (s • x)
      suffices t = s by rw [hφ_eq, this]
      by_contra hts
      have htx_ne_sx : t • x ≠ s • x := by
        intro heq
        apply x.2 (s⁻¹ * t) (fun h1 ↦ hts (inv_mul_eq_one.mp h1).symm)
        rw [mul_smul, show t • x.1 = s • x.1 from congrArg Subtype.val heq, inv_smul_smul]
      have ht_ne1 : t ≠ 1 := fun h ↦ h1_notMem (h ▸ ht)
      have htx_ne : x ≠ t • x := fun h ↦ x.2 t ht_ne1 (congrArg Subtype.val h.symm)
      have hadj_t : G.Adj (t • x) x :=
        ((MulAction.freePartSchreierGraph_adj_of_symm hS'.inv_eq).mpr ⟨htx_ne, t, ht, rfl⟩).symm
      have hed2 : G.edist (t • x) (s • x) ≤ 2 := by
        calc G.edist (t • x) (s • x)
            ≤ G.edist (t • x) x + G.edist x (s • x) := G.edist_triangle
          _ ≤ (1 : ℕ) + (1 : ℕ) := add_le_add ((edist_le_one_iff G _ _).mpr (Or.inr hadj_t))
              ((edist_le_one_iff G _ _).mpr (Or.inr hadj_s))
          _ = 2 := by norm_num
      exact hk.ne_of_adj (SimpleGraph.powerGraph_adj.mpr ⟨htx_ne_sx, hed2⟩) hk_eq
    have hφ_equiv : ∀ (g : Γ) (x : X), φ (g • x) = g • φ x := by
      intro g
      have hg : g ∈ Subgroup.closure (S' : Set Γ) := hS'.closure_eq_top ▸ Subgroup.mem_top g
      induction hg using Subgroup.closure_induction with
      | mem s hs => exact hφ_gen s hs
      | one => intro x; simp
      | mul g₁ g₂ _ _ ih₁ ih₂ => intro x; rw [mul_smul, ih₁ (g₂ • x), ih₂ x, mul_smul]
      | inv g₁ _ ih =>
        intro x
        have h := ih (g₁⁻¹ • x)
        rw [smul_inv_smul] at h
        rw [h, inv_smul_smul]
    refine RelIso.ext fun x ↦ Subtype.ext (ShiftSpace.ext fun g ↦ ?_)
    calc (φ x).1 g
        = (g • (φ x).1) 1 := by rw [ShiftSpace.smul_apply, one_mul]
      _ = (g • φ x).1 1 := rfl
      _ = (φ (g • x)).1 1 := by rw [hφ_equiv g x]
      _ = (g • x).1 1 := h1 (g • x)
      _ = (g • x.1) 1 := rfl
      _ = x.1 g := by rw [ShiftSpace.smul_apply, one_mul]
  have hc : (MulAction.freePartSchreierGraph Γ (S : Set Γ)
      (ShiftSpace Γ Y)).IsBorelDistinguishingColoring c := by
    rw [← freePartSchreierGraph_erase_one_eq S]
    exact ⟨hc_meas, hc_dist⟩
  have hcard : S'.card ≤ S.card := Finset.card_erase_le
  have hpow : (S'.card ^ 2 + 1) ^ (S'.card + 1) ≤ (S.card ^ 2 + 1) ^ (S.card + 1) :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.pow_le_pow_left hcard 2) 1) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_right hcard 1))
  calc Cardinal.lift.{u}
        (MulAction.freePartSchreierGraph Γ (S : Set Γ) (ShiftSpace Γ Y)).borelDistinguishingNumber
      ≤ #(Y × (Option (Fin S'.card) → Fin (S'.card ^ 2 + 1))) :=
        hc.borelDistinguishingNumber_le
    _ = #Y * (((S'.card ^ 2 + 1) ^ (S'.card + 1) : ℕ) : Cardinal.{u}) := by
        rw [Cardinal.mk_prod, Cardinal.lift_uzero,
          Cardinal.mk_fintype (Option (Fin S'.card) → Fin (S'.card ^ 2 + 1)),
          Cardinal.lift_natCast]
        simp [Fintype.card_pi, Fintype.card_option]
    _ ≤ #Y * (((S.card ^ 2 + 1) ^ (S.card + 1) : ℕ) : Cardinal.{u}) :=
        mul_le_mul' le_rfl (Nat.cast_le.mpr hpow)

/-- For any group `Γ` with finite symmetric generating set `S : Finset Γ` and any standard Borel
space `Y : Type`, the Borel distinguishing number of the free-part Schreier graph of
`Γ ↷ ShiftSpace Γ Y` is at most `#Y * ((S.card ^ 2 + 1) ^ (S.card + 1))`. -/
theorem general_upper_bound {Γ : Type*} {Y : Type} [Group Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] {S : Finset Γ} (hS : Group.IsSymmetricGeneratingSet (S : Set Γ)) :
    (MulAction.freePartSchreierGraph Γ (S : Set Γ) (ShiftSpace Γ Y)).borelDistinguishingNumber ≤
      #Y * (((S.card ^ 2 + 1) ^ (S.card + 1) : ℕ) : Cardinal.{0}) := by
  simpa using general_upper_bound_lift (Y := Y) hS

/-- Explicit degree-parameter form of `general_upper_bound` when `S.card = d`: the Borel
distinguishing number is at most `#Y * ((d ^ 2 + 1) ^ (d + 1))`. -/
theorem general_upper_bound_of_card_eq {Γ : Type*} {Y : Type} [Group Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] {S : Finset Γ} (hS : Group.IsSymmetricGeneratingSet (S : Set Γ))
    {d : ℕ} (hd : S.card = d) :
    (MulAction.freePartSchreierGraph Γ (S : Set Γ) (ShiftSpace Γ Y)).borelDistinguishingNumber ≤
      #Y * (((d ^ 2 + 1) ^ (d + 1) : ℕ) : Cardinal.{0}) :=
  hd ▸ general_upper_bound hS

end GeneralUpperBound

section FreeGroupCorollary

/-- Signed free-group generators `(i, b) ↦ (FreeGroup.of i)^{± 1}` are pairwise distinct. -/
theorem injective_freeGroupSignedGen (m : ℕ) :
    Injective (fun p : Fin m × Bool ↦
      if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹) := by
  rintro ⟨i, b₁⟩ ⟨j, b₂⟩ hpq
  dsimp only at hpq
  let ψ : Fin m → FreeGroup (Fin m) → ℤ := fun k w ↦
    Multiplicative.toAdd
      (FreeGroup.lift (fun l ↦ if l = k then Multiplicative.ofAdd (1 : ℤ) else 1) w)
  have hval : ψ i (if b₁ then FreeGroup.of i else (FreeGroup.of i)⁻¹) =
      ψ i (if b₂ then FreeGroup.of j else (FreeGroup.of j)⁻¹) := congrArg (ψ i) hpq
  by_cases hij : j = i
  · subst hij
    cases b₁ <;> cases b₂ <;> simp [ψ] at hval ⊢
  · exfalso
    cases b₁ <;> cases b₂ <;> simp [ψ, hij] at hval

/-- Standard symmetric generating `Finset` $\{x_i^{\pm 1} \mid i \in \mathrm{Fin}\,m\}$ of size
`2 * m` for the rank-`m` free group `FreeGroup (Fin m)`. -/
def freeGroupStdGenFinset (m : ℕ) : Finset (FreeGroup (Fin m)) :=
  (Finset.univ : Finset (Fin m × Bool)).map
    ⟨fun p ↦ if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹,
      injective_freeGroupSignedGen m⟩

/-- Membership in `freeGroupStdGenFinset m`: an element belongs iff it is `FreeGroup.of i` or
`(FreeGroup.of i)⁻¹` for some `i : Fin m`. -/
@[simp] theorem mem_freeGroupStdGenFinset {m : ℕ} {g : FreeGroup (Fin m)} :
    g ∈ freeGroupStdGenFinset m ↔
      ∃ i : Fin m, g = FreeGroup.of i ∨ g = (FreeGroup.of i)⁻¹ := by
  simp only [freeGroupStdGenFinset, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
    true_and, Prod.exists, Bool.exists_bool, Bool.false_eq_true, ↓reduceIte]
  exact exists_congr fun _ ↦ ⟨fun h ↦ h.elim (Or.inr ∘ Eq.symm) (Or.inl ∘ Eq.symm),
    fun h ↦ h.elim (Or.inr ∘ Eq.symm) (Or.inl ∘ Eq.symm)⟩

/-- Cardinality of `freeGroupStdGenFinset m` is `2 * m`. -/
@[simp] theorem card_freeGroupStdGenFinset (m : ℕ) :
    (freeGroupStdGenFinset m).card = 2 * m := by
  simp [freeGroupStdGenFinset, Nat.mul_comm]

/-- `freeGroupStdGenFinset m` is a symmetric generating set of `FreeGroup (Fin m)`. -/
theorem isSymmetricGeneratingSet_freeGroupStdGenFinset (m : ℕ) :
    Group.IsSymmetricGeneratingSet (freeGroupStdGenFinset m : Set (FreeGroup (Fin m))) := by
  refine ⟨?_, top_unique ?_⟩
  · ext g
    simp only [Set.mem_inv, Finset.mem_coe, mem_freeGroupStdGenFinset]
    refine exists_congr fun i ↦ ⟨?_, ?_⟩
    · rintro (h | h)
      · exact Or.inr (inv_eq_iff_eq_inv.mp h)
      · exact Or.inl (inv_inv g ▸ congrArg Inv.inv h)
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl (inv_inv _)
  · rw [← FreeGroup.closure_range_of (Fin m)]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨i, rfl⟩
    exact Finset.mem_coe.mpr (mem_freeGroupStdGenFinset.mpr ⟨i, Or.inl rfl⟩)

/-- Every `FreeGroup (Fin m)` is countable. -/
theorem countable_freeGroup_fin (m : ℕ) : Countable (FreeGroup (Fin m)) :=
  countable_freeGroup (Fin m)

/-- Explicit finite upper bound $D_B(\mathcal{G}) \le n (4 m^2 + 1)^{2 m + 1}$ for the free-part
Schreier graph of `FreeGroup (Fin m) ↷ ShiftSpace (FreeGroup (Fin m)) (Fin n)` with respect to
`freeGroupStdGenFinset m`. -/
theorem freeGroup_distinguishing_le (m n : ℕ) :
    (MulAction.freePartSchreierGraph (FreeGroup (Fin m))
        (freeGroupStdGenFinset m : Set (FreeGroup (Fin m)))
        (ShiftSpace (FreeGroup (Fin m)) (Fin n))).borelDistinguishingNumber ≤
      ((n * (4 * m ^ 2 + 1) ^ (2 * m + 1) : ℕ) : Cardinal.{0}) := by
  have h := general_upper_bound_of_card_eq (Y := Fin n)
    (isSymmetricGeneratingSet_freeGroupStdGenFinset m) (card_freeGroupStdGenFinset m)
  have hmul : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
  simpa [Cardinal.mk_fintype, hmul] using h

/-- For `FreeGroup (Fin m)` acting by right shift on `ShiftSpace (FreeGroup (Fin m)) (Fin n)`, the
Borel distinguishing number of the free-part Schreier graph with respect to
`freeGroupStdGenFinset m` is finite (`< ℵ₀`). -/
theorem freeGroup_finite_distinguishing (m n : ℕ) :
    (MulAction.freePartSchreierGraph (FreeGroup (Fin m))
        (freeGroupStdGenFinset m : Set (FreeGroup (Fin m)))
        (ShiftSpace (FreeGroup (Fin m)) (Fin n))).borelDistinguishingNumber < ℵ₀ :=
  (freeGroup_distinguishing_le m n).trans_lt Cardinal.natCast_lt_aleph0

/-- When `1 ≤ m` and `2 ≤ n`, `FreeGroup (Fin m)` is countably infinite and the free part of
`ShiftSpace (FreeGroup (Fin m)) (Fin n)` has uniform Bernoulli measure `1`, hence is nonempty. -/
theorem freeGroup_freePart_nonempty {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    (MulAction.freePart (FreeGroup (Fin m))
      (ShiftSpace (FreeGroup (Fin m)) (Fin n))).Nonempty := by
  have : Countable (FreeGroup (Fin m)) := countable_freeGroup_fin m
  have : Infinite (FreeGroup (Fin m)) := by
    let π : FreeGroup (Fin m) →* Multiplicative ℤ :=
      FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
    have hsurj : Surjective π := fun z ↦
      ⟨FreeGroup.of ⟨0, hm⟩ ^ Multiplicative.toAdd z, by
        simp [π, ← ofAdd_zsmul]⟩
    exact Infinite.of_surjective π hsurj
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hmeas1 : ShiftSpace.uniformMeasure (FreeGroup (Fin m)) (Fin n)
      (MulAction.freePart (FreeGroup (Fin m)) (ShiftSpace (FreeGroup (Fin m)) (Fin n))) = 1 :=
    ShiftSpace.freePart_uniformMeasure_eq_one
  exact MeasureTheory.nonempty_of_measure_ne_zero (by rw [hmeas1]; exact one_ne_zero)

end FreeGroupCorollary

section OmegaShiftCorollary

/-- For any group `Γ` with finite symmetric generating set `S : Finset Γ`, the free-part Schreier
graph of the countably infinite shift `Γ ↷ ShiftSpace Γ ℕ` has Borel distinguishing number at most
`ℵ₀`. -/
theorem omega_shift_distinguishing_le_aleph0 {Γ : Type*} [Group Γ] {S : Finset Γ}
    (hS : Group.IsSymmetricGeneratingSet (S : Set Γ)) :
    (MulAction.freePartSchreierGraph Γ (S : Set Γ) (ShiftSpace Γ ℕ)).borelDistinguishingNumber ≤
      ℵ₀ := by
  let N : ℕ := (S.card ^ 2 + 1) ^ (S.card + 1)
  have hN : (N : Cardinal.{0}) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  calc (MulAction.freePartSchreierGraph Γ (S : Set Γ) (ShiftSpace Γ ℕ)).borelDistinguishingNumber
      ≤ #ℕ * (N : Cardinal.{0}) := general_upper_bound (Y := ℕ) hS
    _ = ℵ₀ * (N : Cardinal.{0}) := by rw [Cardinal.mk_nat]
    _ = ℵ₀ := Cardinal.mul_eq_left le_rfl Cardinal.natCast_lt_aleph0.le hN

/-- Coordinatewise inclusion `ShiftSpace Γ (Fin m) → ShiftSpace Γ ℕ` induced by
`Fin.val : Fin m → ℕ`. -/
def shiftSpaceFinToNat (Γ : Type*) (m : ℕ) (x : ShiftSpace Γ (Fin m)) : ShiftSpace Γ ℕ :=
  ShiftSpace.ofFn fun g ↦ (x g : ℕ)

@[simp] lemma shiftSpaceFinToNat_apply {Γ : Type*} {m : ℕ} (x : ShiftSpace Γ (Fin m)) (g : Γ) :
    shiftSpaceFinToNat Γ m x g = (x g : ℕ) :=
  rfl

/-- `shiftSpaceFinToNat Γ m` is Borel measurable. -/
theorem measurable_shiftSpaceFinToNat (Γ : Type*) (m : ℕ) :
    Measurable (shiftSpaceFinToNat Γ m) :=
  ShiftSpace.measurable_ofFn_comp fun g ↦
    (measurable_of_countable (Fin.val : Fin m → ℕ)).comp (ShiftSpace.measurable_eval g)

/-- `shiftSpaceFinToNat Γ m` is injective. -/
theorem injective_shiftSpaceFinToNat (Γ : Type*) (m : ℕ) :
    Injective (shiftSpaceFinToNat Γ m) :=
  fun _ _ h ↦ ShiftSpace.ext fun g ↦ Fin.ext (congrArg (fun y : ShiftSpace Γ ℕ ↦ y g) h)

/-- `shiftSpaceFinToNat Γ m` is `Γ`-equivariant with respect to the right shift actions. -/
@[simp] theorem shiftSpaceFinToNat_smul {Γ : Type*} [Group Γ] (m : ℕ) (g : Γ)
    (x : ShiftSpace Γ (Fin m)) :
    shiftSpaceFinToNat Γ m (g • x) = g • shiftSpaceFinToNat Γ m x := by
  ext h; rfl

/-- `shiftSpaceFinToNat Γ m` maps `MulAction.freePart Γ (ShiftSpace Γ (Fin m))` into
`MulAction.freePart Γ (ShiftSpace Γ ℕ)`. -/
theorem shiftSpaceFinToNat_mem_freePart {Γ : Type*} [Group Γ] {m : ℕ}
    {x : ShiftSpace Γ (Fin m)} (hx : x ∈ MulAction.freePart Γ (ShiftSpace Γ (Fin m))) :
    shiftSpaceFinToNat Γ m x ∈ MulAction.freePart Γ (ShiftSpace Γ ℕ) :=
  fun g hg hfix ↦
    hx g hg (injective_shiftSpaceFinToNat Γ m ((shiftSpaceFinToNat_smul m g x).trans hfix))

/-- Monotonicity of the Borel distinguishing number from `ShiftSpace Γ (Fin m)` to
`ShiftSpace Γ ℕ` for any symmetric generating set `S : Set Γ`. -/
theorem finite_shift_distinguishing_le_omega_shift {Γ : Type*} [Group Γ] {S : Set Γ}
    (hS : Group.IsSymmetricGeneratingSet S) (m : ℕ) :
    (MulAction.freePartSchreierGraph Γ S (ShiftSpace Γ (Fin m))).borelDistinguishingNumber ≤
      (MulAction.freePartSchreierGraph Γ S (ShiftSpace Γ ℕ)).borelDistinguishingNumber :=
  embedding_comparison_freePart hS (measurable_shiftSpaceFinToNat Γ m)
    (injective_shiftSpaceFinToNat Γ m) (shiftSpaceFinToNat_smul m)

/-- Any finite lower bound `m ≤ D_B(𝒢_m)` on `ShiftSpace Γ (Fin m)` transfers along
`shiftSpaceFinToNat` to `m ≤ D_B(𝒢_ℕ)` on `ShiftSpace Γ ℕ`. -/
theorem natCast_le_omega_shift_distinguishing_of_le {Γ : Type*} [Group Γ] {S : Set Γ}
    (hS : Group.IsSymmetricGeneratingSet S) {m : ℕ}
    (hm : (m : Cardinal.{0}) ≤
      (MulAction.freePartSchreierGraph Γ S (ShiftSpace Γ (Fin m))).borelDistinguishingNumber) :
    (m : Cardinal.{0}) ≤
      (MulAction.freePartSchreierGraph Γ S (ShiftSpace Γ ℕ)).borelDistinguishingNumber :=
  hm.trans (finite_shift_distinguishing_le_omega_shift hS m)

/-- For any symmetric generating set `S : Set Γ`, if every finite shift `ShiftSpace Γ (Fin m)`
(`2 ≤ m`) has Borel distinguishing number at least `m`, then the countably infinite shift
`ShiftSpace Γ ℕ` has Borel distinguishing number at least `ℵ₀`. -/
theorem aleph0_le_omega_shift_distinguishing_of_finite_lower_bound {Γ : Type*} [Group Γ]
    {S : Set Γ} (hS : Group.IsSymmetricGeneratingSet S)
    (hlow : ∀ m : ℕ, 2 ≤ m →
      (m : Cardinal.{0}) ≤
        (MulAction.freePartSchreierGraph Γ S (ShiftSpace Γ (Fin m))).borelDistinguishingNumber) :
    ℵ₀ ≤ (MulAction.freePartSchreierGraph Γ S (ShiftSpace Γ ℕ)).borelDistinguishingNumber := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp hlt
  have hle : ((max 2 (k + 1) : ℕ) : Cardinal.{0}) ≤ (k : Cardinal.{0}) :=
    hk ▸ natCast_le_omega_shift_distinguishing_of_le hS (hlow _ (le_max_left _ _))
  have hnat : max 2 (k + 1) ≤ k := Nat.cast_le.mp hle
  omega

/-- For any infinite group `Γ` admitting Følner sets with finite symmetric generating set
`S : Finset Γ`, the Borel distinguishing number of the free-part Schreier graph of the countably
infinite shift `Γ ↷ ShiftSpace Γ ℕ` equals `ℵ₀`. -/
theorem amenable_omega_shift_distinguishing {Γ : Type*} [Group Γ] [Infinite Γ]
    (hΓ : TauCeti.HasFoelnerSets Γ) {S : Finset Γ}
    (hS : Group.IsSymmetricGeneratingSet (S : Set Γ)) :
    (MulAction.freePartSchreierGraph Γ (S : Set Γ) (ShiftSpace Γ ℕ)).borelDistinguishingNumber =
      ℵ₀ := by
  have : Countable Γ := countable_of_isSymmetricGeneratingSet hS
  exact le_antisymm (omega_shift_distinguishing_le_aleph0 hS)
    (aleph0_le_omega_shift_distinguishing_of_finite_lower_bound hS
      (fun _ hm ↦ amenable_lower_bound_one hΓ (S : Set Γ) hm))

end OmegaShiftCorollary

end Papers.arxiv_2609_15003
