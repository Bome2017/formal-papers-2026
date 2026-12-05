module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geertrui Van de Voorde, Ferdinando Zullo,
   "Weak arcs and applications to the DNA-based storage access problem", arXiv:2608.19550 (v1),
   https://arxiv.org/abs/2608.19550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19550.PlanarOptimalityBase

import Mathlib.FieldTheory.Finite.Basic

/-!
# Side-Extension Dominance for Planar Balanced Quasi-Arcs in $\mathrm{PG}(2, q)$

Strict comparison of worst-case recovery expectations between balanced three-point triangle-side
extensions and generic off-side weak-arc extensions of planar balanced quasi-arcs in
$\mathrm{PG}(2, q)$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_19550.worstCaseRecoveryExpectation_side_extension_lt_offSide_extension`,
  `Papers.arxiv_2608_19550.exists_three_point_side_extension_witness_zmod_seven`: strict
  dominance $M(\mathcal{S}^+) < M(\mathcal{S}^\circ)$ of a balanced three-point triangle-side
  extension over any generic off-side weak-arc extension, together with an explicit joint witness
  in $\mathrm{PG}(2, \mathbb{F}_7)$ at $a = 1$.

## Source correspondence

Citing `arxivversion19Aug.tex` (`arXiv:2608.19550v1`), Section 3.2, Proposition  (lines 1011–1079).
-/

public section

namespace Papers.arxiv_2608_19550

/-! ### 1. Three-Point Side Extension vs. Generic Off-Side Extension -/

section ThreePointSideExtension

private lemma fundamentalPoint_ne {F : Type*} [Field F] {i j : Fin 3} (hij : i ≠ j) :
    fundamentalPoint 2 F i ≠ fundamentalPoint 2 F j := by
  rw [ne_eq, fundamentalPoint_inj]; exact hij

private lemma isProjectiveLine_joinLine {F : Type*} [Field F] {x y : PG 2 F} (hxy : x ≠ y) :
    IsProjectiveLine (Projectivization.joinLine x y) :=
  isProjectiveLine_iff.mpr (Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hxy)

private lemma joinLine_eq_of_isProjectiveLine {F : Type*} [Field F]
    {L : Projectivization.Subspace F (Fin 3 → F)} (hL : IsProjectiveLine L)
    {x y : PG 2 F} (hxy : x ≠ y) (hx : x ∈ L) (hy : y ∈ L) :
    Projectivization.joinLine x y = L :=
  Projectivization.Subspace.submodule.injective (Submodule.eq_of_le_of_finrank_eq
    (Projectivization.Subspace.submodule.monotone (Projectivization.joinLine_le_iff.mpr ⟨hx, hy⟩))
    ((Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hxy).trans
      (isProjectiveLine_iff.mp hL).symm))

private lemma offSideExtension_ncard {F : Type*} [Field F] [Finite F] {a : ℕ}
    {S : Set (PG 2 F)} (hS : IsBalancedQuasiArc (fundamentalPoint 2 F) a S)
    {X₁ X₂ X₃ : PG 2 F}
    (hX₁ : X₁ ∉ simplexEdges (fundamentalPoint 2 F))
    (hX₂ : X₂ ∉ simplexEdges (fundamentalPoint 2 F))
    (hX₃ : X₃ ∉ simplexEdges (fundamentalPoint 2 F))
    (hX₁₂ : X₁ ≠ X₂) (hX₁₃ : X₁ ≠ X₃) (hX₂₃ : X₂ ≠ X₃) :
    Set.ncard (S ∪ {X₁, X₂, X₃}) = 3 * a + 6 := by
  have _ : Finite (Fin 3 → F) := Module.finite_of_finite F
  rcases isBalancedQuasiArc_iff.mp hS with ⟨_, hP, hSsub, hbal⟩
  have hS_card : Set.ncard S = 3 + 3 * a := by
    rw [ncard_triangle_sides_of_edgeInterior_counts hP hSsub
      (hbal 1 2 (by decide)).2 (hbal 0 2 (by decide)).2 (hbal 0 1 (by decide)).2]; omega
  have hdisj : Disjoint S ({X₁, X₂, X₃} : Set (PG 2 F)) := by
    rw [Set.disjoint_left]; rintro Q hQS (rfl | rfl | rfl) <;> exact absurd (hSsub hQS) ‹_›
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hS_card,
    Set.ncard_insert_of_notMem (by simp [hX₁₂, hX₁₃]),
    Set.ncard_insert_of_notMem (by simp [hX₂₃]), Set.ncard_singleton]; omega

/-- Number of off-side points $X \in \mathcal{X}$ collinear with $P_i$ and some interior point of
$S$ on the opposite side $P_j P_k$. -/
private noncomputable def offSideHitCount {F : Type*} [Field F]
    (S Xset : Set (PG 2 F)) (i j k : Fin 3) : ℕ :=
  Set.ncard {X ∈ Xset | ∃ Q ∈ S ∩ edgeInterior (fundamentalPoint 2 F) j k,
    X ∈ Projectivization.joinLine (fundamentalPoint 2 F i) Q}

private lemma offSideHitCount_le_ncard {F : Type*} [Field F] [Finite F]
    (S Xset : Set (PG 2 F)) (i j k : Fin 3) :
    offSideHitCount S Xset i j k ≤ Set.ncard Xset :=
  Set.ncard_le_ncard (fun _ h ↦ h.1) (Set.toFinite _)

private lemma offSideHitCount_swap_edges {F : Type*} [Field F]
    (S Xset : Set (PG 2 F)) (i j k : Fin 3) :
    offSideHitCount S Xset i j k = offSideHitCount S Xset i k j := by
  simp only [offSideHitCount, edgeInterior_comm]

private lemma mem_joinLine_mapEquiv_iff {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) {p q x : Projectivization F V} :
    Projectivization.mapEquiv e x ∈
        Projectivization.joinLine (Projectivization.mapEquiv e p)
          (Projectivization.mapEquiv e q) ↔
      x ∈ Projectivization.joinLine p q := by
  rw [← map_joinLine_equiv]
  change Projectivization.map e.toLinearMap e.injective x ∈
    (Projectivization.Subspace.map e.toLinearMap e.injective (Projectivization.joinLine p q) :
      Set (Projectivization F W)) ↔ _
  rw [Projectivization.Subspace.coe_map]
  exact (Projectivization.map_injective e.toLinearMap e.injective).mem_set_image

private lemma mem_edgeInterior_perm_iff {F : Type*} [Field F] (σ : Equiv.Perm (Fin 3))
    {i j : Fin 3} {Q : PG 2 F} :
    Projectivization.mapEquiv (permLinearEquiv F σ) Q ∈
        edgeInterior (fundamentalPoint 2 F) (σ i) (σ j) ↔
      Q ∈ edgeInterior (fundamentalPoint 2 F) i j := by
  rw [← image_permLinearEquiv_edgeInterior]
  exact (Projectivization.mapEquiv (permLinearEquiv F σ)).injective.mem_set_image

private lemma offSideHitCount_perm {F : Type*} [Field F]
    (σ : Equiv.Perm (Fin 3)) (S Xset : Set (PG 2 F)) (i j k : Fin 3) :
    offSideHitCount (Projectivization.mapEquiv (permLinearEquiv F σ) '' S)
        (Projectivization.mapEquiv (permLinearEquiv F σ) '' Xset) (σ i) (σ j) (σ k) =
      offSideHitCount S Xset i j k := by
  let e := permLinearEquiv F σ
  let f := Projectivization.mapEquiv e
  rw [offSideHitCount, offSideHitCount]
  conv_rhs => rw [← Set.ncard_image_of_injective _ f.injective]
  congr 1; ext Y; constructor
  · rintro ⟨⟨X, hX, rfl⟩, Q', ⟨⟨Q, hQS, rfl⟩, hQ'E⟩, hXQ⟩
    refine ⟨X, ⟨hX, Q, ⟨hQS, (mem_edgeInterior_perm_iff σ).mp hQ'E⟩, ?_⟩, rfl⟩
    rw [← mapEquiv_permLinearEquiv_fundamentalPoint σ i] at hXQ
    exact (mem_joinLine_mapEquiv_iff e).mp hXQ
  · rintro ⟨X, ⟨hX, Q, ⟨hQS, hQE⟩, hXQ⟩, rfl⟩
    refine ⟨⟨X, hX, rfl⟩, f Q, ⟨⟨Q, hQS, rfl⟩, (mem_edgeInterior_perm_iff σ).mpr hQE⟩, ?_⟩
    rw [← mapEquiv_permLinearEquiv_fundamentalPoint σ i]
    exact (mem_joinLine_mapEquiv_iff e).mpr hXQ

private lemma fundamentalPoint_notMem_joinLine_opp {F : Type*} [Field F]
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    fundamentalPoint 2 F i ∉
      Projectivization.joinLine (fundamentalPoint 2 F j) (fundamentalPoint 2 F k) := by
  intro hiL
  have hsub : Set.range (fundamentalPoint 2 F) ⊆
      (Projectivization.joinLine (fundamentalPoint 2 F j) (fundamentalPoint 2 F k) :
        Set (PG 2 F)) := by
    rintro _ ⟨m, rfl⟩
    have hm : m = i ∨ m = j ∨ m = k := by
      fin_cases m <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> omega
    rcases hm with rfl | rfl | rfl
    · exact hiL
    · exact Projectivization.mem_joinLine_left _ _
    · exact Projectivization.mem_joinLine_right _ _
  have hle : (⊤ : Projectivization.Subspace F (Fin 3 → F)) ≤
      Projectivization.joinLine (fundamentalPoint 2 F j) (fundamentalPoint 2 F k) :=
    span_range_fundamentalPoint 2 F ▸ Projectivization.Subspace.span_le_subspace_iff.mpr hsub
  have htop := top_unique hle
  have hdim :=
    Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr (fundamentalPoint_ne (F := F) hjk)
  rw [htop, Projectivization.Subspace.submodule.map_top, finrank_top,
    Module.finrank_fin_fun] at hdim
  omega

private lemma unique_opp_edgeInterior_of_collinear {F : Type*} [Field F]
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {X Q Q' : PG 2 F} (hXi : fundamentalPoint 2 F i ≠ X)
    (hQ : Q ∈ edgeInterior (fundamentalPoint 2 F) j k)
    (hQ' : Q' ∈ edgeInterior (fundamentalPoint 2 F) j k)
    (hXQ : X ∈ Projectivization.joinLine (fundamentalPoint 2 F i) Q)
    (hXQ' : X ∈ Projectivization.joinLine (fundamentalPoint 2 F i) Q') : Q = Q' := by
  let P := fundamentalPoint 2 F
  have hni : P i ∉ Projectivization.joinLine (P j) (P k) :=
    fundamentalPoint_notMem_joinLine_opp hij hik hjk
  have hQi : P i ≠ Q := fun h ↦ hni (by rw [h]; exact (mem_edgeInterior_iff.mp hQ).1)
  have hQ'i : P i ≠ Q' := fun h ↦ hni (by rw [h]; exact (mem_edgeInterior_iff.mp hQ').1)
  by_contra hne
  have hjoin_eq : Projectivization.joinLine (P i) Q = Projectivization.joinLine (P i) Q' :=
    (joinLine_eq_of_isProjectiveLine (isProjectiveLine_joinLine hQi) hXi
      (Projectivization.mem_joinLine_left _ _) hXQ).symm.trans
    (joinLine_eq_of_isProjectiveLine (isProjectiveLine_joinLine hQ'i) hXi
      (Projectivization.mem_joinLine_left _ _) hXQ')
  have hQQ' := joinLine_eq_of_isProjectiveLine (isProjectiveLine_joinLine hQi) hne
    (Projectivization.mem_joinLine_right _ _)
    (hjoin_eq ▸ Projectivization.mem_joinLine_right (P i) Q')
  have hQQ'_jk := joinLine_eq_of_isProjectiveLine
    (isProjectiveLine_joinLine (fundamentalPoint_ne hjk)) hne
    (mem_edgeInterior_iff.mp hQ).1 (mem_edgeInterior_iff.mp hQ').1
  exact hni (hQQ'_jk ▸ hQQ' ▸ Projectivization.mem_joinLine_left (P i) Q)

private lemma betaCount_two_offSide_extension {F : Type*} [Field F] [Fintype F] {a : ℕ}
    {S : Set (PG 2 F)} (hS : IsBalancedQuasiArc (fundamentalPoint 2 F) a S)
    {X₁ X₂ X₃ : PG 2 F}
    (hX₁ : X₁ ∉ simplexEdges (fundamentalPoint 2 F))
    (hX₂ : X₂ ∉ simplexEdges (fundamentalPoint 2 F))
    (hX₃ : X₃ ∉ simplexEdges (fundamentalPoint 2 F))
    (hX₁₂ : X₁ ≠ X₂) (hX₁₃ : X₁ ≠ X₃) (hX₂₃ : X₂ ≠ X₃)
    (hgen₁₂ : ∀ i : Fin 3, fundamentalPoint 2 F i ∉ Projectivization.joinLine X₁ X₂)
    (hgen₁₃ : ∀ i : Fin 3, fundamentalPoint 2 F i ∉ Projectivization.joinLine X₁ X₃)
    (hgen₂₃ : ∀ i : Fin 3, fundamentalPoint 2 F i ∉ Projectivization.joinLine X₂ X₃) :
    betaCount (fundamentalPoint 2 F 0) (setMultiset (S ∪ {X₁, X₂, X₃})) 2 =
      (3 * a + 5).choose 2 - 2 * (a + 1).choose 2 -
        offSideHitCount S {X₁, X₂, X₃} 0 1 2 := by
  classical
  rcases isBalancedQuasiArc_iff.mp hS with ⟨_, hP, hS_sub, hbal⟩
  let P := fundamentalPoint 2 F
  let Xset : Set (PG 2 F) := {X₁, X₂, X₃}
  let S_circ := S ∪ Xset
  let ScFin : Finset (PG 2 F) := (Set.toFinite S_circ).toFinset
  have hSc_card : ScFin.card = 3 * a + 6 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact offSideExtension_ncard hS hX₁ hX₂ hX₃ hX₁₂ hX₁₃ hX₂₃
  rw [setMultiset_def, betaCount_coe_finset]
  let S' : Finset (PG 2 F) := ScFin.erase (P 0)
  have hS'_card : S'.card = 3 * a + 5 := by
    rw [Finset.card_erase_of_mem ((Set.Finite.mem_toFinset _).mpr (Or.inl (hP 0))), hSc_card]; omega
  have hfilt_sub : (ScFin.powersetCard 2).filter
      (fun A : Finset (PG 2 F) ↦ P 0 ∉ Projectivization.Subspace.span (A : Set (PG 2 F))) =
      (S'.powersetCard 2).filter
      (fun A : Finset (PG 2 F) ↦ P 0 ∉ Projectivization.Subspace.span (A : Set (PG 2 F))) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_powersetCard, S', Finset.subset_erase]
    exact ⟨fun ⟨⟨hAS, hc⟩, hn⟩ ↦ ⟨⟨⟨hAS, fun h0 ↦ hn
        (Projectivization.Subspace.subset_span _ h0)⟩, hc⟩, hn⟩,
      fun ⟨⟨⟨hAS, _⟩, hc⟩, hn⟩ ↦ ⟨⟨hAS, hc⟩, hn⟩⟩
  rw [hfilt_sub]
  have hX_off : ∀ {X : PG 2 F}, X ∈ Xset → X ∉ simplexEdges P := by
    intro X hX; rcases hX with rfl | rfl | rfl <;> assumption
  let U01 : Finset (PG 2 F) := S'.filter (fun Q ↦ Q ∈ Projectivization.joinLine (P 0) (P 1))
  let U02 : Finset (PG 2 F) := S'.filter (fun Q ↦ Q ∈ Projectivization.joinLine (P 0) (P 2))
  have hU_card : ∀ (k : Fin 3) (hk0 : k ≠ 0),
      (S'.filter (fun Q ↦ Q ∈ Projectivization.joinLine (P 0) (P k))).card = a + 1 := by
    intro k hk0
    have hcoe : ((S'.filter (fun Q ↦ Q ∈ Projectivization.joinLine (P 0) (P k)) :
        Finset (PG 2 F)) : Set (PG 2 F)) = (S ∩ edgeInterior P 0 k) ∪ {P k} := by
      ext Q; simp only [S', ScFin, S_circ, Finset.mem_coe, Finset.mem_filter, Finset.mem_erase,
        Set.Finite.mem_toFinset, Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff,
        mem_edgeInterior_iff]
      refine ⟨fun ⟨⟨hne0, hQ⟩, hQL⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases hQ with hQS | hQX
        · by_cases hQk : Q = P k
          · exact Or.inr hQk
          · exact Or.inl ⟨hQS, hQL, hne0, hQk⟩
        · exact False.elim (hX_off hQX (mem_simplexEdges_iff.mpr ⟨0, k, hk0.symm, hQL⟩))
      · rcases h with ⟨hQS, hQL, hne0, _⟩ | rfl
        · exact ⟨⟨hne0, Or.inl hQS⟩, hQL⟩
        · exact ⟨⟨fundamentalPoint_ne hk0, Or.inl (hP k)⟩, Projectivization.mem_joinLine_right _ _⟩
    rw [← Set.ncard_coe_finset, hcoe, Set.ncard_union_eq (Set.disjoint_singleton_right.mpr
      (by rintro ⟨_, hk⟩; exact (mem_edgeInterior_iff.mp hk).2.2 rfl))
      (Set.toFinite _) (Set.toFinite _), (hbal 0 k hk0.symm).2, Set.ncard_singleton]
  have hU_disj : Disjoint U01 U02 := by
    rw [Finset.disjoint_left]; intro Q h1 h2
    have hne0 := (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).1
    have hL1 := joinLine_eq_of_isProjectiveLine
      (isProjectiveLine_joinLine (fundamentalPoint_ne (by decide))) hne0.symm
      (Projectivization.mem_joinLine_left _ _) (Finset.mem_filter.mp h1).2
    have hL2 := joinLine_eq_of_isProjectiveLine
      (isProjectiveLine_joinLine (fundamentalPoint_ne (by decide))) hne0.symm
      (Projectivization.mem_joinLine_left _ _) (Finset.mem_filter.mp h2).2
    exact fundamentalPoint_notMem_joinLine_opp (i := 1) (j := 0) (k := 2) (by decide) (by decide)
      (by decide) ((hL1.symm.trans hL2) ▸ Projectivization.mem_joinLine_right (P 0) (P 1))
  let bad : Finset (Finset (PG 2 F)) := (S'.powersetCard 2).filter
    (fun A : Finset (PG 2 F) ↦ P 0 ∈ Projectivization.Subspace.span (A : Set (PG 2 F)))
  let cross : Finset (Finset (PG 2 F)) := bad \ (U01.powersetCard 2 ∪ U02.powersetCard 2)
  have hUk_sub : ∀ {k : Fin 3} (hk0 : k ≠ 0) {A : Finset (PG 2 F)},
      A ∈ (S'.filter (fun Q ↦ Q ∈ Projectivization.joinLine (P 0) (P k))).powersetCard 2 →
      A ∈ bad := by
    intro k hk0 A hAk
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hAk).2
    have hsub := (Finset.mem_powersetCard.mp hAk).1
    have hxk := Finset.mem_filter.mp (hsub (Finset.mem_insert_self x {y}))
    have hyk := Finset.mem_filter.mp
      (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨hsub.trans (Finset.filter_subset _ _), Finset.card_pair hxy⟩, ?_⟩
    rw [Finset.coe_insert, Finset.coe_singleton, ← Projectivization.joinLine_def,
      joinLine_eq_of_isProjectiveLine (isProjectiveLine_joinLine (fundamentalPoint_ne hk0.symm))
        hxy hxk.2 hyk.2]
    exact Projectivization.mem_joinLine_left _ _
  have hsub_union : U01.powersetCard 2 ∪ U02.powersetCard 2 ⊆ bad :=
    Finset.union_subset (fun _ h ↦ hUk_sub (by decide) h) (fun _ h ↦ hUk_sub (by decide) h)
  have hpow_disj : Disjoint (U01.powersetCard 2) (U02.powersetCard 2) := by
    rw [Finset.disjoint_left]; intro A h1 h2
    obtain ⟨x, _, _, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp h1).2
    exact Finset.disjoint_left.mp hU_disj
      ((Finset.mem_powersetCard.mp h1).1 (Finset.mem_insert_self x _))
      ((Finset.mem_powersetCard.mp h2).1 (Finset.mem_insert_self x _))
  have hX_not_0k : ∀ {X : PG 2 F}, X ∈ Xset →
      X ∉ Projectivization.joinLine (P 0) (P 1) ∧ X ∉ Projectivization.joinLine (P 0) (P 2) :=
    fun hX ↦ ⟨fun h ↦ hX_off hX (mem_simplexEdges_iff.mpr ⟨0, 1, by decide, h⟩),
      fun h ↦ hX_off hX (mem_simplexEdges_iff.mpr ⟨0, 2, by decide, h⟩)⟩
  have hX_not_join_X : ∀ {X Y : PG 2 F}, X ∈ Xset → Y ∈ Xset → X ≠ Y →
      P 0 ∉ Projectivization.joinLine X Y := by
    intro X Y hX hY hXY; rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hXY | exact hgen₁₂ 0 | exact hgen₁₃ 0 | exact hgen₂₃ 0
      | (rw [Projectivization.joinLine_comm]; exact hgen₁₂ 0)
      | (rw [Projectivization.joinLine_comm]; exact hgen₁₃ 0)
      | (rw [Projectivization.joinLine_comm]; exact hgen₂₃ 0)
  have hX_ne_P0 : ∀ {X : PG 2 F}, X ∈ Xset → P 0 ≠ X := fun hX h ↦ hX_off hX
    (h ▸ mem_simplexEdges_iff.mpr ⟨0, 1, by decide, Projectivization.mem_joinLine_left _ _⟩)
  let hitSet : Finset (PG 2 F) := (Set.toFinite
    {X ∈ Xset | ∃ Q ∈ S ∩ edgeInterior P 1 2, X ∈ Projectivization.joinLine (P 0) Q}).toFinset
  have hQ_of_X : ∀ {X : PG 2 F}, X ∈ hitSet →
      ∃! Q : PG 2 F, Q ∈ S ∩ edgeInterior P 1 2 ∧ X ∈ Projectivization.joinLine (P 0) Q := by
    intro X hX; rw [Set.Finite.mem_toFinset] at hX; obtain ⟨Q, hQ, hXQ⟩ := hX.2
    exact ⟨Q, ⟨hQ, hXQ⟩, fun Q' ⟨hQ', hXQ'⟩ ↦
      (unique_opp_edgeInterior_of_collinear (by decide) (by decide) (by decide)
        (hX_ne_P0 hX.1) hQ.2 hQ'.2 hXQ hXQ').symm⟩
  have hcross_eq : cross = hitSet.image (fun X ↦
      if h : X ∈ hitSet then ({X, (hQ_of_X h).choose} : Finset (PG 2 F)) else ∅) := by
    ext A; simp only [cross, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, bad,
      Finset.mem_filter, Finset.mem_powersetCard, S', Finset.subset_erase]
    constructor
    · rintro ⟨⟨⟨⟨hASc, hn0⟩, hc⟩, hp0⟩, hnotU⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
      have hx_in : x ∈ S_circ :=
        (Set.Finite.mem_toFinset _).mp (hASc (Finset.mem_insert_self x {y}))
      have hy_in : y ∈ S_circ := (Set.Finite.mem_toFinset _).mp
        (hASc (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
      have hx_ne0 : x ≠ P 0 := fun h ↦ hn0 (h ▸ Finset.mem_insert_self x {y})
      have hy_ne0 : y ≠ P 0 :=
        fun h ↦ hn0 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      rw [Finset.coe_insert, Finset.coe_singleton, ← Projectivization.joinLine_def] at hp0
      have hnot_both_S : ¬ (x ∈ S ∧ y ∈ S) := by
        rintro ⟨hxS, hyS⟩
        have hmk : ∀ {k : Fin 3}, x ∈ Projectivization.joinLine (P 0) (P k) →
            y ∈ Projectivization.joinLine (P 0) (P k) → ({x, y} : Finset (PG 2 F)) ⊆
              S'.filter (fun Q ↦ Q ∈ Projectivization.joinLine (P 0) (P k)) := fun hxL hyL z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hzy
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨hx_ne0, (Set.Finite.mem_toFinset _).mpr (Or.inl hxS)⟩, hxL⟩
          · rw [Finset.mem_singleton.mp hzy]; exact Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨hy_ne0, (Set.Finite.mem_toFinset _).mpr (Or.inl hyS)⟩, hyL⟩
        rcases (fundamentalPoint_zero_mem_joinLine_simplexEdges_iff (hS_sub hxS) (hS_sub hyS)
          hx_ne0 hy_ne0 hxy).mp hp0 with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩
        · exact hnotU (Or.inl ⟨hmk hx1 hy1, Finset.card_pair hxy⟩)
        · exact hnotU (Or.inr ⟨hmk hx2 hy2, Finset.card_pair hxy⟩)
      have h_SX : ∀ {u v : PG 2 F}, u ∈ Xset → v ∈ S → v ≠ P 0 →
          P 0 ∈ Projectivization.joinLine u v →
          ∃ hhit : u ∈ hitSet, ({u, v} : Finset (PG 2 F)) =
            ({u, (hQ_of_X hhit).choose} : Finset (PG 2 F)) := by
        intro u v huX hvS hv0 hp0_uv
        have huv : u ≠ v := fun h ↦ hX_off huX (h ▸ hS_sub hvS)
        have hu_j : u ∈ Projectivization.joinLine (P 0) v :=
          (mem_joinLine_iff_of_ne hv0.symm huv.symm).mp
            (by rw [Projectivization.joinLine_comm]; exact hp0_uv)
        have hv12 : v ∈ S ∩ edgeInterior P 1 2 := by
          refine ⟨hvS, ?_⟩
          rcases mem_simplexEdges_pg_two_iff.mp (hS_sub hvS) with ⟨i, rfl⟩ | hv01 | hv12 | hv02
          · fin_cases i
            · exact False.elim (hv0 rfl)
            · exact False.elim ((hX_not_0k huX).1 hu_j)
            · exact False.elim ((hX_not_0k huX).2 hu_j)
          · exact False.elim ((hX_not_0k huX).1 (Projectivization.joinLine_le_iff.mpr
              ⟨Projectivization.mem_joinLine_left _ _, (mem_edgeInterior_iff.mp hv01).1⟩ hu_j))
          · exact hv12
          · exact False.elim ((hX_not_0k huX).2 (Projectivization.joinLine_le_iff.mpr
              ⟨Projectivization.mem_joinLine_left _ _, (mem_edgeInterior_iff.mp hv02).1⟩ hu_j))
        have hhit : u ∈ hitSet := (Set.Finite.mem_toFinset _).mpr ⟨huX, v, hv12, hu_j⟩
        exact ⟨hhit, by rw [← (hQ_of_X hhit).choose_spec.2 v ⟨hv12, hu_j⟩]⟩
      rcases hx_in with hxS | hxX <;> rcases hy_in with hyS | hyX
      · exact False.elim (hnot_both_S ⟨hxS, hyS⟩)
      · obtain ⟨hhit, heq⟩ := h_SX hyX hxS hx_ne0 (Projectivization.joinLine_comm x y ▸ hp0)
        exact ⟨y, hhit, by rw [dite_eq_left hhit, ← heq, Finset.pair_comm]⟩
      · obtain ⟨hhit, heq⟩ := h_SX hxX hyS hy_ne0 hp0
        exact ⟨x, hhit, by rw [dite_eq_left hhit, heq]⟩
      · exact False.elim (hX_not_join_X hxX hyX hxy hp0)
    · rintro ⟨X, hhit, rfl⟩; rw [dite_eq_left hhit]
      let Q := (hQ_of_X hhit).choose; have hQ_spec := (hQ_of_X hhit).choose_spec.1
      have hX_mem : X ∈ Xset := ((Set.Finite.mem_toFinset _).mp hhit).1
      have hXQ_ne : X ≠ Q := fun h ↦ hX_off hX_mem (h ▸ hS_sub hQ_spec.1.1)
      have hQ_ne0 : Q ≠ P 0 := fun h ↦ notMem_joinLine_one_two_fundamentalPoint_zero
        (show P 0 ∈ Projectivization.joinLine (P 1) (P 2) from
          h ▸ (mem_edgeInterior_iff.mp hQ_spec.1.2).1)
      refine ⟨⟨⟨⟨fun z hz ↦ ?_, fun h0 ↦ ?_⟩, Finset.card_pair hXQ_ne⟩, ?_⟩, ?_⟩
      · rcases Finset.mem_insert.mp hz with rfl | hzy
        · exact (Set.Finite.mem_toFinset _).mpr (Or.inr hX_mem)
        · rw [Finset.mem_singleton.mp hzy]
          exact (Set.Finite.mem_toFinset _).mpr (Or.inl hQ_spec.1.1)
      · rcases Finset.mem_insert.mp h0 with h0 | h0
        · exact (hX_ne_P0 hX_mem) h0
        · rw [Finset.mem_singleton] at h0; exact hQ_ne0 h0.symm
      · rw [Finset.coe_insert, Finset.coe_singleton, ← Projectivization.joinLine_def,
          Projectivization.joinLine_comm]
        exact (mem_joinLine_iff_of_ne hQ_ne0.symm hXQ_ne.symm).mpr hQ_spec.2
      · rintro (⟨hU1, _⟩ | ⟨hU2, _⟩)
        · exact (hX_not_0k hX_mem).1 (Finset.mem_filter.mp (hU1 (Finset.mem_insert_self X _))).2
        · exact (hX_not_0k hX_mem).2 (Finset.mem_filter.mp (hU2 (Finset.mem_insert_self X _))).2
  have hcross_card : cross.card = offSideHitCount S Xset 0 1 2 := by
    have hhit_eq : hitSet.card = offSideHitCount S Xset 0 1 2 := by
      rw [offSideHitCount, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    rw [← hhit_eq, hcross_eq]
    refine Finset.card_image_of_injOn fun Y₁ h₁ Y₂ h₂ heq ↦ ?_
    have h₁' : Y₁ ∈ hitSet := Finset.mem_coe.mp h₁
    have h₂' : Y₂ ∈ hitSet := Finset.mem_coe.mp h₂
    rw [dite_eq_left h₁', dite_eq_left h₂'] at heq
    have hmem : Y₁ ∈ ({Y₂, (hQ_of_X h₂').choose} : Finset (PG 2 F)) :=
      heq ▸ Finset.mem_insert_self Y₁ _
    rcases Finset.mem_insert.mp hmem with rfl | hQ
    · rfl
    · exact False.elim (hX_off ((Set.Finite.mem_toFinset _).mp h₁').1
        ((Finset.mem_singleton.mp hQ) ▸ hS_sub (hQ_of_X h₂').choose_spec.1.1.1))
  have hbad_card : bad.card = 2 * (a + 1).choose 2 + offSideHitCount S Xset 0 1 2 := by
    rw [show bad = (U01.powersetCard 2 ∪ U02.powersetCard 2) ∪ cross from
        (Finset.union_sdiff_of_subset hsub_union).symm,
      Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.card_union_of_disjoint hpow_disj, Finset.card_powersetCard,
      Finset.card_powersetCard, hU_card 1 (by decide), hU_card 2 (by decide), two_mul, hcross_card]
  have hcompl := congr_arg Finset.card (Finset.filter_union_filter_not_eq
    (s := S'.powersetCard 2)
    (p := fun A : Finset (PG 2 F) ↦ P 0 ∈ Projectivization.Subspace.span (A : Set (PG 2 F))))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
    Finset.card_powersetCard, hS'_card] at hcompl
  change bad.card + ((S'.powersetCard 2).filter
    (fun A : Finset (PG 2 F) ↦ P 0 ∉ Projectivization.Subspace.span (A : Set (PG 2 F)))).card =
    (3 * a + 5).choose 2 at hcompl
  rw [hbad_card] at hcompl; rw [Nat.eq_sub_of_add_eq' hcompl, Nat.sub_add_eq]

private lemma line_meet_opp_edge {F : Type*} [Field F]
    {j k : Fin 3} (hj0 : j ≠ 0) (hk0 : k ≠ 0) (hjk : j ≠ k)
    {L : Projectivization.Subspace F (Fin 3 → F)} (hline : IsProjectiveLine L)
    (hn0 : fundamentalPoint 2 F 0 ∉ L) (hjL : fundamentalPoint 2 F j ∈ L)
    (hnk : fundamentalPoint 2 F k ∉ L) :
    ∃ γ : PG 2 F, γ ∈ edgeInterior (fundamentalPoint 2 F) 0 k ∧ γ ∈ L ∧
      ((L : Set (PG 2 F)) ∩ simplexEdges (fundamentalPoint 2 F)) ⊆
        {fundamentalPoint 2 F j, γ} := by
  let P := fundamentalPoint 2 F
  let L0k := Projectivization.joinLine (P 0) (P k)
  have hinf_pos : 0 < Module.finrank F (L.submodule ⊓ L0k.submodule : Submodule F (Fin 3 → F)) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq L.submodule L0k.submodule
    have hsup_le :
        Module.finrank F (L.submodule ⊔ L0k.submodule : Submodule F (Fin 3 → F)) ≤ 3 := by
      simpa [Module.finrank_fin_fun] using
        Submodule.finrank_le (L.submodule ⊔ L0k.submodule : Submodule F (Fin 3 → F))
    have h0k_dim : Module.finrank F L0k.submodule = 2 :=
      Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr
        (fundamentalPoint_ne (F := F) hk0.symm)
    rw [isProjectiveLine_iff.mp hline, h0k_dim] at hsum; omega
  have _ : Nontrivial (L.submodule ⊓ L0k.submodule : Submodule F (Fin 3 → F)) :=
    Module.nontrivial_of_finrank_pos hinf_pos
  obtain ⟨⟨v, hv_mem⟩, hv_ne⟩ :=
    exists_ne (0 : (L.submodule ⊓ L0k.submodule : Submodule F (Fin 3 → F)))
  have hv0 : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  let γ : PG 2 F := Projectivization.mk F v hv0
  have hγL : γ ∈ L := (Projectivization.Subspace.mem_submodule_iff L hv0).mp hv_mem.1
  have hγ0k : γ ∈ L0k := (Projectivization.Subspace.mem_submodule_iff L0k hv0).mp hv_mem.2
  refine ⟨γ, mem_edgeInterior_iff.mpr ⟨hγ0k, fun h ↦ hn0 (h ▸ hγL), fun h ↦ hnk (h ▸ hγL)⟩,
    hγL, ?_⟩
  have htri : ∀ x : Fin 3, x = 0 ∨ x = j ∨ x = k := fun x ↦ by
    fin_cases x <;> fin_cases j <;> fin_cases k <;> omega
  rintro Q ⟨hQL, hQE⟩
  rcases mem_simplexEdges_iff.mp hQE with ⟨a, b, hab, hQab⟩
  have hcases : Q ∈ Projectivization.joinLine (P 0) (P j) ∨
      Q ∈ Projectivization.joinLine (P j) (P k) ∨ Q ∈ Projectivization.joinLine (P 0) (P k) := by
    rcases htri a with rfl | rfl | rfl <;> rcases htri b with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hab | exact Or.inl hQab | exact Or.inr (Or.inl hQab)
      | exact Or.inr (Or.inr hQab)
      | (rw [Projectivization.joinLine_comm] at hQab; exact Or.inl hQab)
      | (rw [Projectivization.joinLine_comm] at hQab; exact Or.inr (Or.inl hQab))
      | (rw [Projectivization.joinLine_comm] at hQab; exact Or.inr (Or.inr hQab))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hcases with h0j | hjk' | h0k
  · by_cases hQj : Q = P j
    · exact Or.inl hQj
    · exact False.elim (hn0 (((joinLine_eq_of_isProjectiveLine hline hQj hQL hjL).symm.trans
        (joinLine_eq_of_isProjectiveLine (isProjectiveLine_joinLine (fundamentalPoint_ne hj0.symm))
          hQj h0j (Projectivization.mem_joinLine_right _ _))) ▸
        Projectivization.mem_joinLine_left (P 0) (P j)))
  · by_cases hQj : Q = P j
    · exact Or.inl hQj
    · exact False.elim (hnk (((joinLine_eq_of_isProjectiveLine hline hQj hQL hjL).symm.trans
        (joinLine_eq_of_isProjectiveLine (isProjectiveLine_joinLine (fundamentalPoint_ne hjk))
          hQj hjk' (Projectivization.mem_joinLine_left _ _))) ▸
        Projectivization.mem_joinLine_right (P j) (P k)))
  · by_cases hQγ : Q = γ
    · exact Or.inr hQγ
    · exact False.elim (hn0 (((joinLine_eq_of_isProjectiveLine hline hQγ hQL hγL).symm.trans
        (joinLine_eq_of_isProjectiveLine (isProjectiveLine_joinLine (fundamentalPoint_ne hk0.symm))
          hQγ h0k hγ0k)) ▸ Projectivization.mem_joinLine_left (P 0) (P k)))

private lemma card_filter_span_mem_one_notMem {F : Type*} [Field F] [Finite F]
    {S₀ Xset₀ : Set (PG 2 F)} (hP₀ : ∀ i, fundamentalPoint 2 F i ∈ S₀)
    (hS₀_sub : S₀ ⊆ simplexEdges (fundamentalPoint 2 F))
    (hX₀_off : ∀ X ∈ Xset₀, X ∉ simplexEdges (fundamentalPoint 2 F))
    {j k : Fin 3} (hj0 : j ≠ 0) (hk0 : k ≠ 0) (hjk : j ≠ k)
    (hX₀_join : ∀ X ∈ Xset₀, ∀ Y ∈ Xset₀, X ≠ Y →
      fundamentalPoint 2 F j ∉ Projectivization.joinLine X Y)
    (s : ℕ) (hs : 3 ≤ s) :
    (by
      classical
      exact ((((Set.toFinite (S₀ ∪ Xset₀)).toFinset).powersetCard s).filter
        (fun A : Finset (PG 2 F) ↦
          fundamentalPoint 2 F 0 ∉ Projectivization.Subspace.span (A : Set (PG 2 F)) ∧
          fundamentalPoint 2 F j ∈ Projectivization.Subspace.span (A : Set (PG 2 F)) ∧
          fundamentalPoint 2 F k ∉ Projectivization.Subspace.span (A : Set (PG 2 F)))).card) =
      if s = 3 then offSideHitCount S₀ Xset₀ j 0 k else 0 := by
  classical
  let P := fundamentalPoint 2 F
  let ScFin₀ : Finset (PG 2 F) := (Set.toFinite (S₀ ∪ Xset₀)).toFinset
  let part := (ScFin₀.powersetCard s).filter (fun A : Finset (PG 2 F) ↦
    P 0 ∉ Projectivization.Subspace.span (A : Set (PG 2 F)) ∧
    P j ∈ Projectivization.Subspace.span (A : Set (PG 2 F)) ∧
    P k ∉ Projectivization.Subspace.span (A : Set (PG 2 F)))
  let hitJ : Finset (PG 2 F) := (Set.toFinite
    {X ∈ Xset₀ | ∃ Q ∈ S₀ ∩ edgeInterior P 0 k, X ∈ Projectivization.joinLine (P j) Q}).toFinset
  have hhitJ_card : hitJ.card = offSideHitCount S₀ Xset₀ j 0 k := by
    rw [offSideHitCount, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hPj_notMem_0k : P j ∉ Projectivization.joinLine (P 0) (P k) :=
    fundamentalPoint_notMem_joinLine_opp hj0 hjk hk0.symm
  have hQ_ne_Pj : ∀ {Q : PG 2 F}, Q ∈ edgeInterior P 0 k → P j ≠ Q := fun hQ h ↦
    hPj_notMem_0k (h ▸ (mem_edgeInterior_iff.mp hQ).1)
  have hX_ne_Pj : ∀ {X : PG 2 F}, X ∈ Xset₀ → P j ≠ X := fun {X} hX h ↦ hX₀_off X hX
    (h ▸ mem_simplexEdges_iff.mpr ⟨0, j, hj0.symm, Projectivization.mem_joinLine_right _ _⟩)
  have hcard_X₀ : ∀ {L : Projectivization.Subspace F (Fin 3 → F)},
      IsProjectiveLine L → P j ∈ L → Set.ncard ((L : Set (PG 2 F)) ∩ Xset₀) ≤ 1 := by
    intro L hline hjL; by_contra hgt1
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; omega :
      1 < (Set.toFinite ((L : Set (PG 2 F)) ∩ Xset₀)).toFinset.card)
    rw [Set.Finite.mem_toFinset] at hu hv
    exact hX₀_join u hu.2 v hv.2 huv
      ((joinLine_eq_of_isProjectiveLine hline huv hu.1 hv.1).symm ▸ hjL)
  have hQ_of_XJ : ∀ {X : PG 2 F}, X ∈ hitJ →
      ∃! Q : PG 2 F, Q ∈ S₀ ∩ edgeInterior P 0 k ∧ X ∈ Projectivization.joinLine (P j) Q := by
    intro X hX; rw [Set.Finite.mem_toFinset] at hX; obtain ⟨Q, hQ, hXQ⟩ := hX.2
    exact ⟨Q, ⟨hQ, hXQ⟩, fun Q' ⟨hQ', hXQ'⟩ ↦
      (unique_opp_edgeInterior_of_collinear hj0 hjk hk0.symm
        (hX_ne_Pj hX.1) hQ.2 hQ'.2 hXQ hXQ').symm⟩
  change part.card = _
  have hpart_spec : ∀ A ∈ part, s = 3 ∧
      ∃ X ∈ hitJ, A = if h : X ∈ hitJ then ({P j, (hQ_of_XJ h).choose, X} : Finset (PG 2 F))
        else ∅ := by
    intro A hA
    obtain ⟨hApow, hn0, hjA, hnk⟩ := Finset.mem_filter.mp hA
    obtain ⟨hASc, hc⟩ := Finset.mem_powersetCard.mp hApow
    let L := Projectivization.Subspace.span (A : Set (PG 2 F))
    have hline : IsProjectiveLine L := isProjectiveLine_span_of_two_le_card_notMem (by omega) hn0
    obtain ⟨γ, hγ_int, hγL, hL_simp_sub⟩ := line_meet_opp_edge hj0 hk0 hjk hline hn0 hjA hnk
    have hsimp_le : Set.ncard ((L : Set (PG 2 F)) ∩ simplexEdges P) ≤ 2 :=
      (Set.ncard_le_ncard hL_simp_sub (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
    have hX_le : Set.ncard ((L : Set (PG 2 F)) ∩ Xset₀) ≤ 1 := hcard_X₀ hline hjA
    have hA_sub : (A : Set (PG 2 F)) ⊆ (L : Set (PG 2 F)) ∩ (S₀ ∪ Xset₀) := fun Q hQ ↦
      ⟨Projectivization.Subspace.subset_span _ hQ,
       (Set.Finite.mem_toFinset _).mp (hASc (Finset.mem_coe.mp hQ))⟩
    have hinter_split : ((L : Set (PG 2 F)) ∩ (S₀ ∪ Xset₀)) =
        ((L : Set (PG 2 F)) ∩ S₀) ∪ ((L : Set (PG 2 F)) ∩ Xset₀) := Set.inter_union_distrib_left ..
    have hS_le : Set.ncard ((L : Set (PG 2 F)) ∩ S₀) ≤ 2 :=
      (Set.ncard_le_ncard (Set.inter_subset_inter_right _ hS₀_sub) (Set.toFinite _)).trans hsimp_le
    have hs_le : s ≤ Set.ncard ((L : Set (PG 2 F)) ∩ (S₀ ∪ Xset₀)) := by
      rw [← hc, ← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hA_sub (Set.toFinite _)
    have hle_3 : Set.ncard ((L : Set (PG 2 F)) ∩ (S₀ ∪ Xset₀)) ≤ 3 := by
      rw [hinter_split]; exact (Set.ncard_union_le _ _).trans (Nat.add_le_add hS_le hX_le)
    have hs3 : s = 3 := by omega
    have h3_eq : Set.ncard ((L : Set (PG 2 F)) ∩ (S₀ ∪ Xset₀)) = 3 := by omega
    have hA_eq : (A : Set (PG 2 F)) = (L : Set (PG 2 F)) ∩ (S₀ ∪ Xset₀) :=
      Set.eq_of_subset_of_ncard_le hA_sub (by rw [Set.ncard_coe_finset, hc, h3_eq, hs3])
        (Set.toFinite _)
    have hu := Set.ncard_union_le ((L : Set (PG 2 F)) ∩ S₀) ((L : Set (PG 2 F)) ∩ Xset₀)
    rw [← hinter_split, h3_eq] at hu
    obtain ⟨X, hXL, hX_mem⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
      Set.ncard ((L : Set (PG 2 F)) ∩ Xset₀) ≠ 0)
    have hLS_eq_E : (L : Set (PG 2 F)) ∩ S₀ = (L : Set (PG 2 F)) ∩ simplexEdges P :=
      Set.eq_of_subset_of_ncard_le (Set.inter_subset_inter_right _ hS₀_sub)
        (by omega) (Set.toFinite _)
    have hγ_simp : γ ∈ simplexEdges P := mem_simplexEdges_iff.mpr
      ⟨0, k, hk0.symm, (mem_edgeInterior_iff.mp hγ_int).1⟩
    have hγ_S : γ ∈ S₀ := by
      have : γ ∈ (L : Set (PG 2 F)) ∩ simplexEdges P := ⟨hγL, hγ_simp⟩
      rw [← hLS_eq_E] at this; exact this.2
    have hPj_ne_γ : P j ≠ γ := @hQ_ne_Pj γ hγ_int
    have hX_in_join : X ∈ Projectivization.joinLine (P j) γ :=
      (joinLine_eq_of_isProjectiveLine hline hPj_ne_γ hjA hγL).symm ▸ hXL
    have hX_hit : X ∈ hitJ :=
      (Set.Finite.mem_toFinset _).mpr ⟨hX_mem, γ, ⟨hγ_S, hγ_int⟩, hX_in_join⟩
    have hQ_eq : (hQ_of_XJ hX_hit).choose = γ :=
      ((hQ_of_XJ hX_hit).choose_spec.2 γ ⟨⟨hγ_S, hγ_int⟩, hX_in_join⟩).symm
    have hA_coe : (A : Set (PG 2 F)) = {P j, γ, X} := by
      rw [hA_eq]; refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
      · intro Z hZ; rcases hZ with rfl | rfl | rfl
        · exact ⟨hjA, Or.inl (hP₀ j)⟩
        · exact ⟨hγL, Or.inl hγ_S⟩
        · exact ⟨hXL, Or.inr hX_mem⟩
      · rw [h3_eq]
        have hPj_ne_X : P j ≠ X := hX_ne_Pj hX_mem
        have hγ_ne_X : γ ≠ X := fun h ↦ hX₀_off X hX_mem (h ▸ hγ_simp)
        rw [Set.ncard_insert_of_notMem (by simp [hPj_ne_γ, hPj_ne_X]),
          Set.ncard_insert_of_notMem (by simp [hγ_ne_X]), Set.ncard_singleton]
    refine ⟨hs3, X, hX_hit, ?_⟩
    rw [dite_eq_left hX_hit, hQ_eq]; exact Finset.coe_injective (by simpa using hA_coe)
  split_ifs with hs3
  · subst hs3; rw [← hhitJ_card]
    have hpart_eq : part = hitJ.image (fun X ↦
        if h : X ∈ hitJ then ({P j, (hQ_of_XJ h).choose, X} : Finset (PG 2 F)) else ∅) := by
      ext A; simp only [Finset.mem_image]
      constructor
      · intro hA; obtain ⟨_, X, hX, rfl⟩ := hpart_spec A hA; exact ⟨X, hX, rfl⟩
      · rintro ⟨X, hX, rfl⟩; rw [dite_eq_left hX]
        let Q := (hQ_of_XJ hX).choose; have hQ_spec := (hQ_of_XJ hX).choose_spec.1
        have hX_mem : X ∈ Xset₀ := ((Set.Finite.mem_toFinset _).mp hX).1
        have hPj_ne_Q : P j ≠ Q := @hQ_ne_Pj Q hQ_spec.1.2
        have hPj_ne_X : P j ≠ X := hX_ne_Pj hX_mem
        have hQ_ne_X : Q ≠ X := fun h ↦ hX₀_off X hX_mem (h ▸ hS₀_sub hQ_spec.1.1)
        have hcard3 : ({P j, Q, X} : Finset (PG 2 F)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hPj_ne_Q, hPj_ne_X]), Finset.card_pair hQ_ne_X]
        have hspan_eq : Projectivization.Subspace.span (({P j, Q, X} : Finset (PG 2 F)) :
            Set (PG 2 F)) = Projectivization.joinLine (P j) Q := by
          refine le_antisymm (Projectivization.Subspace.span_le_subspace_iff.mpr fun Z hZ ↦ ?_)
            (Projectivization.joinLine_le_iff.mpr
              ⟨Projectivization.Subspace.subset_span _ (Finset.mem_insert_self _ _),
               Projectivization.Subspace.subset_span _
                 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩)
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hZ
          rcases hZ with rfl | rfl | rfl
          · exact Projectivization.mem_joinLine_left _ _
          · exact Projectivization.mem_joinLine_right _ _
          · exact hQ_spec.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun Z hZ ↦ ?_, hcard3⟩,
          ?_, ?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
          rcases hZ with rfl | rfl | rfl
          · exact (Set.Finite.mem_toFinset _).mpr (Or.inl (hP₀ j))
          · exact (Set.Finite.mem_toFinset _).mpr (Or.inl hQ_spec.1.1)
          · exact (Set.Finite.mem_toFinset _).mpr (Or.inr hX_mem)
        · rw [hspan_eq]; intro h0
          have h0k := (mem_edgeInterior_iff.mp hQ_spec.1.2).1
          have hQ_ne0 : P 0 ≠ Q := (mem_edgeInterior_iff.mp hQ_spec.1.2).2.1.symm
          have hLeq := (joinLine_eq_of_isProjectiveLine (isProjectiveLine_joinLine hPj_ne_Q) hQ_ne0
            h0 (Projectivization.mem_joinLine_right _ _)).symm.trans
            (joinLine_eq_of_isProjectiveLine
              (isProjectiveLine_joinLine (fundamentalPoint_ne hk0.symm)) hQ_ne0
              (Projectivization.mem_joinLine_left _ _) h0k)
          exact hPj_notMem_0k (hLeq ▸ Projectivization.mem_joinLine_left (P j) Q)
        · rw [hspan_eq]; exact Projectivization.mem_joinLine_left _ _
        · rw [hspan_eq]; intro hk_mem
          have h0k := (mem_edgeInterior_iff.mp hQ_spec.1.2).1
          have hQ_nek : Q ≠ P k := (mem_edgeInterior_iff.mp hQ_spec.1.2).2.2
          have hLeq := (joinLine_eq_of_isProjectiveLine (isProjectiveLine_joinLine hPj_ne_Q) hQ_nek
            (Projectivization.mem_joinLine_right _ _) hk_mem).symm.trans
            (joinLine_eq_of_isProjectiveLine
              (isProjectiveLine_joinLine (fundamentalPoint_ne hk0.symm)) hQ_nek
              h0k (Projectivization.mem_joinLine_right _ _))
          exact hPj_notMem_0k (hLeq ▸ Projectivization.mem_joinLine_left (P j) Q)
    rw [hpart_eq]
    refine Finset.card_image_of_injOn fun Y₁ h₁ Y₂ h₂ heq ↦ ?_
    have h₁' : Y₁ ∈ hitJ := Finset.mem_coe.mp h₁
    have h₂' : Y₂ ∈ hitJ := Finset.mem_coe.mp h₂
    rw [dite_eq_left h₁', dite_eq_left h₂'] at heq
    have hmem : Y₁ ∈ ({P j, (hQ_of_XJ h₂').choose, Y₂} : Finset (PG 2 F)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self Y₁))
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · exact False.elim (hX_ne_Pj ((Set.Finite.mem_toFinset _).mp h₁').1 rfl)
    · rcases Finset.mem_insert.mp hmem' with hQ | hY
      · exact False.elim (hX₀_off _ ((Set.Finite.mem_toFinset _).mp h₁').1
          (hQ ▸ hS₀_sub (hQ_of_XJ h₂').choose_spec.1.1.1))
      · exact Finset.mem_singleton.mp hY
  · exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun A hA ↦
      absurd (hpart_spec A hA).1 hs3)

private lemma betaCount_ge_three_offSide_extension {F : Type*} [Field F] [Fintype F] {a : ℕ}
    {S : Set (PG 2 F)} (hS : IsBalancedQuasiArc (fundamentalPoint 2 F) a S)
    {X₁ X₂ X₃ : PG 2 F}
    (hX₁ : X₁ ∉ simplexEdges (fundamentalPoint 2 F))
    (hX₂ : X₂ ∉ simplexEdges (fundamentalPoint 2 F))
    (hX₃ : X₃ ∉ simplexEdges (fundamentalPoint 2 F))
    (hX₁₂ : X₁ ≠ X₂) (hX₁₃ : X₁ ≠ X₃) (hX₂₃ : X₂ ≠ X₃)
    (hS_circ : IsWeakArc (fundamentalPoint 2 F) (S ∪ {X₁, X₂, X₃}))
    (hgen₁₂ : ∀ i : Fin 3, fundamentalPoint 2 F i ∉ Projectivization.joinLine X₁ X₂)
    (hgen₁₃ : ∀ i : Fin 3, fundamentalPoint 2 F i ∉ Projectivization.joinLine X₁ X₃)
    (hgen₂₃ : ∀ i : Fin 3, fundamentalPoint 2 F i ∉ Projectivization.joinLine X₂ X₃)
    {s : ℕ} (hs : 3 ≤ s) :
    betaCount (fundamentalPoint 2 F 0) (setMultiset (S ∪ {X₁, X₂, X₃})) s =
      (a + 2).choose s +
        (if s = 3 then
          offSideHitCount S {X₁, X₂, X₃} 1 0 2 + offSideHitCount S {X₁, X₂, X₃} 2 0 1
        else 0) := by
  classical
  rcases isBalancedQuasiArc_iff.mp hS with ⟨_, hP, hS_sub, hbal⟩
  let P := fundamentalPoint 2 F
  let Xset : Set (PG 2 F) := {X₁, X₂, X₃}
  let S_circ := S ∪ Xset
  let ScFin : Finset (PG 2 F) := (Set.toFinite S_circ).toFinset
  rw [setMultiset_def, betaCount_coe_finset]
  let L12 := Projectivization.joinLine (P 1) (P 2)
  let Side12 : Finset (PG 2 F) := ((Set.toFinite S).toFinset).filter (· ∈ L12)
  have hSide12_card : Side12.card = a + 2 := by
    rw [← Set.ncard_coe_finset]
    have hcoe : (Side12 : Set (PG 2 F)) = S ∩ (L12 : Set (PG 2 F)) := by ext Q; simp [Side12, L12]
    rw [hcoe]; exact side_inter_joinLine_one_two_card hP (hbal 1 2 (by decide)).2
  let good : Finset (Finset (PG 2 F)) := (ScFin.powersetCard s).filter
    (fun A : Finset (PG 2 F) ↦ P 0 ∉ Projectivization.Subspace.span (A : Set (PG 2 F)))
  let partSide : Finset (Finset (PG 2 F)) := Side12.powersetCard s
  let part1 : Finset (Finset (PG 2 F)) := good.filter (fun A : Finset (PG 2 F) ↦
    P 1 ∈ Projectivization.Subspace.span (A : Set (PG 2 F)) ∧
    P 2 ∉ Projectivization.Subspace.span (A : Set (PG 2 F)))
  let part2 : Finset (Finset (PG 2 F)) := good.filter (fun A : Finset (PG 2 F) ↦
    P 1 ∉ Projectivization.Subspace.span (A : Set (PG 2 F)) ∧
    P 2 ∈ Projectivization.Subspace.span (A : Set (PG 2 F)))
  have hSide_sub_good : partSide ⊆ good := by
    intro A hA; obtain ⟨hASide, hc⟩ := Finset.mem_powersetCard.mp hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun Q hQ ↦
      (Set.Finite.mem_toFinset _).mpr
        (Or.inl ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp (hASide hQ)).1)), hc⟩, ?_⟩
    have hle : Projectivization.Subspace.span (A : Set (PG 2 F)) ≤ L12 :=
      Projectivization.Subspace.span_le_subspace_iff.mpr fun Q hQ ↦
        (Finset.mem_filter.mp (hASide (Finset.mem_coe.mp hQ))).2
    exact fun h0 ↦ notMem_joinLine_one_two_fundamentalPoint_zero (hle h0)
  have hspan_partSide :
      ∀ A ∈ partSide, Projectivization.Subspace.span (A : Set (PG 2 F)) = L12 := by
    intro A hA; obtain ⟨hASide, _⟩ := Finset.mem_powersetCard.mp hA
    have hle : Projectivization.Subspace.span (A : Set (PG 2 F)) ≤ L12 :=
      Projectivization.Subspace.span_le_subspace_iff.mpr fun Q hQ ↦
        (Finset.mem_filter.mp (hASide (Finset.mem_coe.mp hQ))).2
    have hline := isProjectiveLine_span_of_two_le_card_notMem (by omega)
      (Finset.mem_filter.mp (hSide_sub_good hA)).2
    have hL12_dim : Module.finrank F L12.submodule = 2 :=
      Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr (fundamentalPoint_ne (by decide))
    exact Projectivization.Subspace.submodule.injective (Submodule.eq_of_le_of_finrank_eq
      (Projectivization.Subspace.submodule.monotone hle)
      ((isProjectiveLine_iff.mp hline).trans hL12_dim.symm))
  have hX_off : ∀ X ∈ Xset, X ∉ simplexEdges P := by
    intro X hX; rcases hX with rfl | rfl | rfl <;> assumption
  have hX_not_join : ∀ X ∈ Xset, ∀ Y ∈ Xset, X ≠ Y → ∀ i : Fin 3,
      P i ∉ Projectivization.joinLine X Y := by
    intro X hX Y hY hXY i
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hXY | exact hgen₁₂ i | exact hgen₁₃ i | exact hgen₂₃ i
      | (rw [Projectivization.joinLine_comm]; exact hgen₁₂ i)
      | (rw [Projectivization.joinLine_comm]; exact hgen₁₃ i)
      | (rw [Projectivization.joinLine_comm]; exact hgen₂₃ i)
  have hgood_eq : good = partSide ∪ (part1 ∪ part2) := by
    ext A; simp only [Finset.mem_union]
    refine ⟨fun hA ↦ ?_, fun hA ↦ hA.elim (fun h ↦ hSide_sub_good h)
      (fun h ↦ h.elim (fun h1 ↦ (Finset.mem_filter.mp h1).1)
        (fun h2 ↦ (Finset.mem_filter.mp h2).1))⟩
    obtain ⟨hApow, hn0⟩ := Finset.mem_filter.mp hA
    obtain ⟨hASc, hc⟩ := Finset.mem_powersetCard.mp hApow
    let L := Projectivization.Subspace.span (A : Set (PG 2 F))
    have hline : IsProjectiveLine L := isProjectiveLine_span_of_two_le_card_notMem (by omega) hn0
    have hA_sub : (A : Set (PG 2 F)) ⊆ (L : Set (PG 2 F)) ∩ S_circ := fun Q hQ ↦
      ⟨Projectivization.Subspace.subset_span _ hQ,
       (Set.Finite.mem_toFinset _).mp (hASc (Finset.mem_coe.mp hQ))⟩
    have hs_le : s ≤ Set.ncard ((L : Set (PG 2 F)) ∩ S_circ) := by
      rw [← hc, ← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hA_sub (Set.toFinite _)
    by_cases h1 : P 1 ∈ L
    · by_cases h2 : P 2 ∈ L
      · left
        have hL_eq : L12 = L :=
          joinLine_eq_of_isProjectiveLine hline (fundamentalPoint_ne (by decide)) h1 h2
        refine Finset.mem_powersetCard.mpr ⟨fun Q hQ ↦ ?_, hc⟩
        have hQL12 : Q ∈ L12 := hL_eq ▸ Projectivization.Subspace.subset_span _ hQ
        rcases (Set.Finite.mem_toFinset _).mp (hASc hQ) with hQS | hQX
        · exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hQS, hQL12⟩
        · exact False.elim (hX_off Q hQX (mem_simplexEdges_iff.mpr ⟨1, 2, by decide, hQL12⟩))
      · right; left; exact Finset.mem_filter.mpr ⟨hA, h1, h2⟩
    · by_cases h2 : P 2 ∈ L
      · right; right; exact Finset.mem_filter.mpr ⟨hA, h1, h2⟩
      · exfalso
        have hgen : IsGeneralLine P L := isGeneralLine_iff.mpr ⟨hline, fun i ↦ by
          fin_cases i <;> assumption⟩
        have hle2 : Set.ncard ((L : Set (PG 2 F)) ∩ S_circ) ≤ 2 :=
          ((isWeakCap_iff.mp ((isWeakCap_iff_isWeakArc_pg_two _).mpr hS_circ)) L hgen).2
        omega
  have hdisj_S1 : Disjoint partSide part1 := Finset.disjoint_left.mpr fun A hSide h1 ↦
    (Finset.mem_filter.mp h1).2.2 (hspan_partSide A hSide ▸ Projectivization.mem_joinLine_right _ _)
  have hdisj_S2 : Disjoint partSide part2 := Finset.disjoint_left.mpr fun A hSide h2 ↦
    (Finset.mem_filter.mp h2).2.1 (hspan_partSide A hSide ▸ Projectivization.mem_joinLine_left _ _)
  have hdisj_12 : Disjoint part1 part2 := Finset.disjoint_left.mpr fun A h1 h2 ↦
    (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hpart_card : ∀ (j k : Fin 3) (hj0 : j ≠ 0) (hk0 : k ≠ 0) (hjk : j ≠ k)
      (partJ : Finset (Finset (PG 2 F))),
      (partJ = (ScFin.powersetCard s).filter (fun A : Finset (PG 2 F) ↦
        P 0 ∉ Projectivization.Subspace.span (A : Set (PG 2 F)) ∧
        P j ∈ Projectivization.Subspace.span (A : Set (PG 2 F)) ∧
        P k ∉ Projectivization.Subspace.span (A : Set (PG 2 F)))) →
      partJ.card = if s = 3 then offSideHitCount S Xset j 0 k else 0 := by
    intro j k hj0 hk0 hjk partJ hpJ
    have hEq := card_filter_span_mem_one_notMem hP hS_sub hX_off hj0 hk0 hjk
      (fun X hX Y hY hXY ↦ hX_not_join X hX Y hY hXY j) s hs
    rw [hpJ]; convert hEq using 1
  change good.card = _
  rw [hgood_eq,
    Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_S1, hdisj_S2⟩),
    Finset.card_union_of_disjoint hdisj_12,
    show partSide.card = (a + 2).choose s by rw [Finset.card_powersetCard, hSide12_card],
    hpart_card 1 2 (by decide) (by decide) (by decide) part1
      (by ext A; simp [part1, good, and_assoc]),
    hpart_card 2 1 (by decide) (by decide) (by decide) part2
      (by ext A; simp only [part2, good, Finset.mem_filter]; tauto)]
  dsimp only [Xset]; split_ifs <;> omega

private lemma multisetRecoveryExpectation_fundamentalPoint_zero_offSide
    {F : Type*} [Field F] [Fintype F] {a : ℕ}
    {S : Set (PG 2 F)} (hS : IsBalancedQuasiArc (fundamentalPoint 2 F) a S)
    {X₁ X₂ X₃ : PG 2 F}
    (hX₁ : X₁ ∉ simplexEdges (fundamentalPoint 2 F))
    (hX₂ : X₂ ∉ simplexEdges (fundamentalPoint 2 F))
    (hX₃ : X₃ ∉ simplexEdges (fundamentalPoint 2 F))
    (hX₁₂ : X₁ ≠ X₂) (hX₁₃ : X₁ ≠ X₃) (hX₂₃ : X₂ ≠ X₃)
    (hS_circ : IsWeakArc (fundamentalPoint 2 F) (S ∪ {X₁, X₂, X₃}))
    (hgen₁₂ : ∀ i : Fin 3, fundamentalPoint 2 F i ∉ Projectivization.joinLine X₁ X₂)
    (hgen₁₃ : ∀ i : Fin 3, fundamentalPoint 2 F i ∉ Projectivization.joinLine X₁ X₃)
    (hgen₂₃ : ∀ i : Fin 3, fundamentalPoint 2 F i ∉ Projectivization.joinLine X₂ X₃) :
    let Xset : Set (PG 2 F) := {X₁, X₂, X₃}
    let h₀ := offSideHitCount S Xset 0 1 2
    let h₁ := offSideHitCount S Xset 1 0 2
    let h₂ := offSideHitCount S Xset 2 0 1
    multisetRecoveryExpectation (fundamentalPoint 2 F 0) (setMultiset (S ∪ Xset)) =
      3 + sidePhi (3 * a + 6) a - (h₀ : ℝ) / ((3 * a + 5).choose 2 : ℝ) +
        ((h₁ + h₂ : ℕ) : ℝ) / ((3 * a + 5).choose 3 : ℝ) := by
  intro Xset h₀ h₁ h₂
  have hP := (isBalancedQuasiArc_iff.mp hS).2.1
  have hcard : (setMultiset (S ∪ Xset)).card = 3 * a + 6 := by
    rw [card_setMultiset]; exact offSideExtension_ncard hS hX₁ hX₂ hX₃ hX₁₂ hX₁₃ hX₂₃
  rw [multisetRecoveryExpectation_eq_one_add_sum_beta
    (mem_span_setMultiset_of_fundamentalPoint_mem (fun i ↦ Or.inl (hP i)) _), hcard,
    show 3 * a + 6 - 1 = 3 * a + 5 by omega, sum_Icc_split_one_two_three (by omega : 2 ≤ 3 * a + 5)]
  have hb1 : betaCount (fundamentalPoint 2 F 0) (setMultiset (S ∪ Xset)) 1 = 3 * a + 5 := by
    rw [betaCount_setMultiset_one (Or.inl (hP 0)),
      offSideExtension_ncard hS hX₁ hX₂ hX₃ hX₁₂ hX₁₃ hX₂₃]; omega
  have ht1 : (betaCount (fundamentalPoint 2 F 0) (setMultiset (S ∪ Xset)) 1 : ℝ) /
      ((3 * a + 5).choose 1 : ℝ) = 1 := by
    rw [hb1, Nat.choose_one_right, div_self (Nat.cast_ne_zero.mpr (by omega))]
  have hb2 :=
    betaCount_two_offSide_extension hS hX₁ hX₂ hX₃ hX₁₂ hX₁₃ hX₂₃ hgen₁₂ hgen₁₃ hgen₂₃
  have hle_ch2 : 2 * (a + 1).choose 2 + h₀ ≤ (3 * a + 5).choose 2 := by
    have hX3 : Set.ncard Xset ≤ 3 := (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
      ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])) 1)
    have hh0 : h₀ ≤ 3 := (offSideHitCount_le_ncard S Xset 0 1 2).trans hX3
    have h2c : 2 * (a + 1).choose 2 = a * (a + 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (a + 1)).two_dvd]
      simp [Nat.mul_comm]
    have h3c : 2 * (3 * a + 5).choose 2 = (3 * a + 5) * (3 * a + 4) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (3 * a + 5)).two_dvd]
      simp
    nlinarith
  have ht2 : (betaCount (fundamentalPoint 2 F 0) (setMultiset (S ∪ Xset)) 2 : ℝ) /
      ((3 * a + 5).choose 2 : ℝ) =
      1 - (2 * ((a + 1).choose 2 : ℝ) + (h₀ : ℝ)) / ((3 * a + 5).choose 2 : ℝ) := by
    rw [hb2, ← Nat.sub_add_eq, Nat.cast_sub hle_ch2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      sub_div, div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : 2 ≤ 3 * a + 5)).ne')]
  have hsum3 : (∑ s ∈ Finset.Icc 3 (3 * a + 5),
      (betaCount (fundamentalPoint 2 F 0) (setMultiset (S ∪ Xset)) s : ℝ) /
        ((3 * a + 5).choose s : ℝ)) =
      binomialRatioSum (3 * a + 6) (a + 2) +
        ((h₁ + h₂ : ℕ) : ℝ) / ((3 * a + 5).choose 3 : ℝ) := by
    have hsplit : Finset.Icc 3 (3 * a + 5) = insert 3 (Finset.Icc 4 (3 * a + 5)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hbi : binomialRatioSum (3 * a + 6) (a + 2) =
        (((a + 2).choose 3 : ℝ) / ((3 * a + 5).choose 3 : ℝ)) +
          ∑ s ∈ Finset.Icc 4 (3 * a + 5),
            (((a + 2).choose s : ℝ) / ((3 * a + 5).choose s : ℝ)) := by
      rw [binomialRatioSum_def, show 3 * a + 6 - 1 = 3 * a + 5 by omega, hsplit,
        Finset.sum_insert (by simp)]
    rw [hsplit, Finset.sum_insert (by simp), hbi,
      betaCount_ge_three_offSide_extension hS hX₁ hX₂ hX₃ hX₁₂ hX₁₃ hX₂₃ hS_circ
        hgen₁₂ hgen₁₃ hgen₂₃ le_rfl, ite_eq_left rfl, Nat.cast_add, add_div]
    have htail : (∑ s ∈ Finset.Icc 4 (3 * a + 5),
        (betaCount (fundamentalPoint 2 F 0) (setMultiset (S ∪ Xset)) s : ℝ) /
          ((3 * a + 5).choose s : ℝ)) =
        ∑ s ∈ Finset.Icc 4 (3 * a + 5), (((a + 2).choose s : ℝ) / ((3 * a + 5).choose s : ℝ)) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs4 := (Finset.mem_Icc.mp hs).1
      rw [betaCount_ge_three_offSide_extension hS hX₁ hX₂ hX₃ hX₁₂ hX₁₃ hX₂₃ hS_circ
        hgen₁₂ hgen₁₃ hgen₂₃ (by omega), ite_eq_right (by omega), add_zero]
    rw [htail]; ring
  rw [ht1, ht2, hsum3, sidePhi_def, show 3 * a + 6 - 1 = 3 * a + 5 by omega]; ring

private lemma three_mul_sidePhi_diff_sub_hit_pos (a H : ℕ) (hH : H ≤ 9) :
    0 < 3 * (sidePhi (3 * a + 6) a - sidePhi (3 * a + 6) (a + 1)) -
      (H : ℝ) / ((3 * a + 5).choose 2 : ℝ) +
      2 * (H : ℝ) / ((3 * a + 5).choose 3 : ℝ) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hH9 : (H : ℝ) ≤ 9 := by exact_mod_cast hH
  have hphi_a : sidePhi (3 * a + 6) a =
      -3 * (a : ℝ) * ((a : ℝ) + 1) / (2 * (3 * (a : ℝ) + 5) * (3 * (a : ℝ) + 4)) := by
    have h := sidePhi_eq_ratFunc (a := a + 1) (t := a) (by omega)
    rw [show 3 * (a + 1) + 3 = 3 * a + 6 by omega] at h; rw [h]; push_cast
    have hd : ((3 * ((a : ℝ) + 1) + 2) * (3 * ((a : ℝ) + 1) + 1) *
        (3 * ((a : ℝ) + 1) + 1 - (a : ℝ))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) (by linarith)
    rw [div_eq_div_iff hd (by positivity)]; ring
  have hphi_a1 : sidePhi (3 * a + 6) (a + 1) =
      -3 * ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 2) /
        ((3 * (a : ℝ) + 5) * (3 * (a : ℝ) + 4) * (2 * (a : ℝ) + 3)) := by
    have h := sidePhi_eq_ratFunc (a := a + 1) (t := a + 1) (by omega)
    rw [show 3 * (a + 1) + 3 = 3 * a + 6 by omega] at h; rw [h]; push_cast
    have hd : ((3 * ((a : ℝ) + 1) + 2) * (3 * ((a : ℝ) + 1) + 1) *
        (3 * ((a : ℝ) + 1) + 1 - ((a : ℝ) + 1))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) (by linarith)
    rw [div_eq_div_iff hd (by positivity)]; ring
  have hc35_2 : (((3 * a + 5).choose 2 : ℕ) : ℝ) = (3 * (a : ℝ) + 5) * (3 * (a : ℝ) + 4) / 2 := by
    have h2 : 2 * (3 * a + 5).choose 2 = (3 * a + 5) * (3 * a + 4) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (3 * a + 5)).two_dvd]
      simp
    have h2r : (2 : ℝ) * ((3 * a + 5).choose 2 : ℝ) =
        (3 * (a : ℝ) + 5) * (3 * (a : ℝ) + 4) := by exact_mod_cast h2
    linarith
  have hc35_3 : (((3 * a + 5).choose 3 : ℕ) : ℝ) =
      (3 * (a : ℝ) + 5) * (3 * (a : ℝ) + 4) * ((a : ℝ) + 1) / 2 := by
    have h3 : 6 * (3 * a + 5).choose 3 = (3 * a + 5) * (3 * a + 4) * (3 * a + 3) := by
      have h1 := Nat.choose_succ_right_eq (3 * a + 5) 2
      have h2 : 2 * (3 * a + 5).choose 2 = (3 * a + 5) * (3 * a + 4) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (3 * a + 5)).two_dvd]
        simp
      have hsub : 3 * a + 5 - 2 = 3 * a + 3 := by omega
      rw [hsub] at h1; nlinarith
    have h3r : (6 : ℝ) * ((3 * a + 5).choose 3 : ℝ) =
        (3 * (a : ℝ) + 5) * (3 * (a : ℝ) + 4) * (3 * (a : ℝ) + 3) := by exact_mod_cast h3
    linarith
  rw [hphi_a, hphi_a1, hc35_2, hc35_3]
  have hid : 3 * (-3 * (a : ℝ) * ((a : ℝ) + 1) / (2 * (3 * (a : ℝ) + 5) * (3 * (a : ℝ) + 4)) -
      -3 * ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 2) /
        ((3 * (a : ℝ) + 5) * (3 * (a : ℝ) + 4) * (2 * (a : ℝ) + 3))) -
      (H : ℝ) / ((3 * (a : ℝ) + 5) * (3 * (a : ℝ) + 4) / 2) +
      2 * (H : ℝ) / ((3 * (a : ℝ) + 5) * (3 * (a : ℝ) + 4) * ((a : ℝ) + 1) / 2) =
      (9 * ((a : ℝ) + 1) ^ 2 * (3 * (a : ℝ) + 4) -
        4 * (H : ℝ) * (2 * (a : ℝ) + 3) * ((a : ℝ) - 1)) /
        (2 * ((a : ℝ) + 1) * (2 * (a : ℝ) + 3) * (3 * (a : ℝ) + 4) * (3 * (a : ℝ) + 5)) := by
    field_simp [show (3 * (a : ℝ) + 5) ≠ 0 by linarith, show (3 * (a : ℝ) + 4) ≠ 0 by linarith,
      show (2 * (a : ℝ) + 3) ≠ 0 by linarith, show ((a : ℝ) + 1) ≠ 0 by linarith]; ring
  rw [hid]
  refine div_pos ?_ (by positivity)
  have ha2 : (0 : ℝ) ≤ (a : ℝ) ^ 2 := sq_nonneg _
  have ha3 : (0 : ℝ) ≤ (a : ℝ) ^ 3 := pow_nonneg ha 3
  have hbound : 4 * (H : ℝ) * (2 * (a : ℝ) + 3) * ((a : ℝ) - 1) ≤
      36 * (2 * (a : ℝ) + 3) * ((a : ℝ) - 1) + 36 * (2 * (a : ℝ) + 3) := by nlinarith
  nlinarith

private lemma sideExtension_ncard_eq {F : Type*} [Field F] [Finite F] {a : ℕ}
    {S : Set (PG 2 F)} (hS : IsBalancedQuasiArc (fundamentalPoint 2 F) a S)
    {Y₁ Y₂ Y₃ : PG 2 F}
    (hY₁_mem : Y₁ ∈ Projectivization.joinLine (fundamentalPoint 2 F 1) (fundamentalPoint 2 F 2))
    (hY₂_mem : Y₂ ∈ Projectivization.joinLine (fundamentalPoint 2 F 0) (fundamentalPoint 2 F 2))
    (hY₃_mem : Y₃ ∈ Projectivization.joinLine (fundamentalPoint 2 F 0) (fundamentalPoint 2 F 1))
    (hY₁_not : Y₁ ∉ S) (hY₂_not : Y₂ ∉ S) (hY₃_not : Y₃ ∉ S) :
    Set.ncard (S ∪ {Y₁, Y₂, Y₃}) = 3 * a + 6 := by
  have _ : Finite (Fin 3 → F) := Module.finite_of_finite F
  rcases isBalancedQuasiArc_iff.mp hS with ⟨_, hP, hsub, hbal⟩
  have hS_card : Set.ncard S = 3 + 3 * a := by
    rw [ncard_triangle_sides_of_edgeInterior_counts hP hsub
      (hbal 1 2 (by decide)).2 (hbal 0 2 (by decide)).2 (hbal 0 1 (by decide)).2]; omega
  have hP_ind := independent_fundamentalPoint 2 F
  have hne_edge : ∀ {i j k l : Fin 3} (hij : i ≠ j) (hkl : k ≠ l) (hne : ({i, j} : Set _) ≠ {k, l})
      {u v : PG 2 F}, u ∈ edgeInterior (fundamentalPoint 2 F) i j →
      v ∈ edgeInterior (fundamentalPoint 2 F) k l → u ≠ v :=
    fun {_ _ _ _} hij hkl hne {_ _} hu hv h ↦
      Set.disjoint_left.mp (disjoint_edgeInterior_of_ne hP_ind hij hkl hne) hu (h ▸ hv)
  have hY₁_i : Y₁ ∈ edgeInterior (fundamentalPoint 2 F) 1 2 :=
    mem_edgeInterior_iff.mpr ⟨hY₁_mem, fun h ↦ hY₁_not (h ▸ hP 1), fun h ↦ hY₁_not (h ▸ hP 2)⟩
  have hY₂_i : Y₂ ∈ edgeInterior (fundamentalPoint 2 F) 0 2 :=
    mem_edgeInterior_iff.mpr ⟨hY₂_mem, fun h ↦ hY₂_not (h ▸ hP 0), fun h ↦ hY₂_not (h ▸ hP 2)⟩
  have hY₃_i : Y₃ ∈ edgeInterior (fundamentalPoint 2 F) 0 1 :=
    mem_edgeInterior_iff.mpr ⟨hY₃_mem, fun h ↦ hY₃_not (h ▸ hP 0), fun h ↦ hY₃_not (h ▸ hP 1)⟩
  have h12 := hne_edge (by decide) (by decide)
    (fun he ↦ absurd ((Set.ext_iff.mp he 1).mp (by simp)) (by simp)) hY₁_i hY₂_i
  have h13 := hne_edge (by decide) (by decide)
    (fun he ↦ absurd ((Set.ext_iff.mp he 2).mp (by simp)) (by simp)) hY₁_i hY₃_i
  have h23 := hne_edge (by decide) (by decide)
    (fun he ↦ absurd ((Set.ext_iff.mp he 2).mp (by simp)) (by simp)) hY₂_i hY₃_i
  have hdisj : Disjoint S ({Y₁, Y₂, Y₃} : Set (PG 2 F)) := by
    rw [Set.disjoint_left]; rintro Q hQS (rfl | rfl | rfl) <;> contradiction
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hS_card,
    Set.ncard_insert_of_notMem (by simp [h12, h13]),
    Set.ncard_insert_of_notMem (by simp [h23]), Set.ncard_singleton]; omega

/-- **Proposition **: Adding one point to each side of a
planar balanced quasi-arc $\mathcal{S}$ of parameter $a$ to obtain a balanced quasi-arc
$\mathcal{S}^+$ of parameter $a + 1$ strictly outperforms adding three generic off-side points
$X_1, X_2, X_3$ forming a weak arc $\mathcal{S}^\circ = \mathcal{S} \cup \{X_1, X_2, X_3\}$:
$M(\mathcal{S}^+) < M(\mathcal{S}^\circ)$. -/
theorem worstCaseRecoveryExpectation_side_extension_lt_offSide_extension
    {F : Type*} [Field F] [Fintype F] {a : ℕ}
    {S : Set (PG 2 F)} (hS : IsBalancedQuasiArc (fundamentalPoint 2 F) a S)
    {Y₁ Y₂ Y₃ : PG 2 F}
    (hY₁_mem : Y₁ ∈ Projectivization.joinLine (fundamentalPoint 2 F 1) (fundamentalPoint 2 F 2))
    (hY₂_mem : Y₂ ∈ Projectivization.joinLine (fundamentalPoint 2 F 0) (fundamentalPoint 2 F 2))
    (hY₃_mem : Y₃ ∈ Projectivization.joinLine (fundamentalPoint 2 F 0) (fundamentalPoint 2 F 1))
    (hY₁_not : Y₁ ∉ S) (hY₂_not : Y₂ ∉ S) (hY₃_not : Y₃ ∉ S)
    (hS_plus : IsBalancedQuasiArc (fundamentalPoint 2 F) (a + 1) (S ∪ {Y₁, Y₂, Y₃}))
    {X₁ X₂ X₃ : PG 2 F}
    (hX₁ : X₁ ∉ simplexEdges (fundamentalPoint 2 F))
    (hX₂ : X₂ ∉ simplexEdges (fundamentalPoint 2 F))
    (hX₃ : X₃ ∉ simplexEdges (fundamentalPoint 2 F))
    (hX₁₂ : X₁ ≠ X₂) (hX₁₃ : X₁ ≠ X₃) (hX₂₃ : X₂ ≠ X₃)
    (hS_circ : IsWeakArc (fundamentalPoint 2 F) (S ∪ {X₁, X₂, X₃}))
    (hgen₁₂ : ∀ i : Fin 3, fundamentalPoint 2 F i ∉ Projectivization.joinLine X₁ X₂)
    (hgen₁₃ : ∀ i : Fin 3, fundamentalPoint 2 F i ∉ Projectivization.joinLine X₁ X₃)
    (hgen₂₃ : ∀ i : Fin 3, fundamentalPoint 2 F i ∉ Projectivization.joinLine X₂ X₃) :
    worstCaseRecoveryExpectation (fundamentalPoint 2 F) (setMultiset (S ∪ {Y₁, Y₂, Y₃})) <
      worstCaseRecoveryExpectation (fundamentalPoint 2 F) (setMultiset (S ∪ {X₁, X₂, X₃})) := by
  have hn_plus : Set.ncard (S ∪ {Y₁, Y₂, Y₃}) = 3 * a + 6 :=
    sideExtension_ncard_eq hS hY₁_mem hY₂_mem hY₃_mem hY₁_not hY₂_not hY₃_not
  have hM_plus :
      worstCaseRecoveryExpectation (fundamentalPoint 2 F) (setMultiset (S ∪ {Y₁, Y₂, Y₃})) =
        3 + sidePhi (Set.ncard (S ∪ {Y₁, Y₂, Y₃})) (a + 1) := by
    rcases isBalancedQuasiArc_iff.mp hS_plus with ⟨_, hP', hsub', hbal'⟩
    have hc := ncard_triangle_sides_of_edgeInterior_counts hP' hsub'
      (hbal' 1 2 (by decide)).2 (hbal' 0 2 (by decide)).2 (hbal' 0 1 (by decide)).2
    rw [worstCaseRecoveryExpectation_of_isBalancedQuasiArc hS_plus, hc,
      show 3 + (a + 1) + (a + 1) + (a + 1) = 3 * (a + 1) + 3 by omega]
  rw [hn_plus] at hM_plus
  let Xset : Set (PG 2 F) := {X₁, X₂, X₃}
  let h₀ := offSideHitCount S Xset 0 1 2
  let h₁ := offSideHitCount S Xset 1 0 2
  let h₂ := offSideHitCount S Xset 2 0 1
  have hexp0 : multisetRecoveryExpectation (fundamentalPoint 2 F 0) (setMultiset (S ∪ Xset)) =
      3 + sidePhi (3 * a + 6) a - (h₀ : ℝ) / ((3 * a + 5).choose 2 : ℝ) +
        ((h₁ + h₂ : ℕ) : ℝ) / ((3 * a + 5).choose 3 : ℝ) :=
    multisetRecoveryExpectation_fundamentalPoint_zero_offSide hS hX₁ hX₂ hX₃ hX₁₂ hX₁₃
      hX₂₃ hS_circ hgen₁₂ hgen₁₃ hgen₂₃
  have hexp_perm : ∀ i : Fin 3,
      let σ : Equiv.Perm (Fin 3) := Equiv.swap i 0
      let f := Projectivization.mapEquiv (permLinearEquiv F σ)
      multisetRecoveryExpectation (fundamentalPoint 2 F i) (setMultiset (S ∪ Xset)) =
        3 + sidePhi (3 * a + 6) a -
          (offSideHitCount (f '' S) (f '' Xset) 0 1 2 : ℝ) / ((3 * a + 5).choose 2 : ℝ) +
          ((offSideHitCount (f '' S) (f '' Xset) 1 0 2 +
            offSideHitCount (f '' S) (f '' Xset) 2 0 1 : ℕ) : ℝ) /
            ((3 * a + 5).choose 3 : ℝ) := by
    intro i σ f
    have hperm := multisetRecoveryExpectation_perm σ i (S ∪ Xset)
    rw [Equiv.swap_apply_left, Set.image_union] at hperm
    have hfS := (isBalancedQuasiArc_image_permLinearEquiv_iff σ).mpr hS
    have hfX : f '' Xset = {f X₁, f X₂, f X₃} := by
      simp only [Xset, Set.image_insert_eq, Set.image_singleton]
    have hnotE : ∀ X, X ∉ simplexEdges (fundamentalPoint 2 F) →
        f X ∉ simplexEdges (fundamentalPoint 2 F) := fun X hX hE ↦ by
      rw [← image_permLinearEquiv_simplexEdges (F := F) σ] at hE
      obtain ⟨Y, hYE, hYf⟩ := hE; exact hX (f.injective hYf ▸ hYE)
    have hgen_f : ∀ {U V : PG 2 F},
        (∀ m : Fin 3, fundamentalPoint 2 F m ∉ Projectivization.joinLine U V) →
        ∀ m : Fin 3, fundamentalPoint 2 F m ∉ Projectivization.joinLine (f U) (f V) := by
      intro U V hUV m hm
      rw [← σ.apply_symm_apply m, ← mapEquiv_permLinearEquiv_fundamentalPoint σ (σ.symm m)] at hm
      exact hUV (σ.symm m) ((mem_joinLine_mapEquiv_iff (permLinearEquiv F σ)).mp hm)
    have hcirc_f : IsWeakArc (fundamentalPoint 2 F) ((f '' S) ∪ {f X₁, f X₂, f X₃}) := by
      rw [← hfX, ← Set.image_union]; exact (isWeakArc_image_permLinearEquiv_iff σ).mpr hS_circ
    rw [hperm, hfX]
    exact multisetRecoveryExpectation_fundamentalPoint_zero_offSide hfS
      (hnotE X₁ hX₁) (hnotE X₂ hX₂) (hnotE X₃ hX₃)
      (f.injective.ne hX₁₂) (f.injective.ne hX₁₃) (f.injective.ne hX₂₃)
      hcirc_f (hgen_f hgen₁₂) (hgen_f hgen₁₃) (hgen_f hgen₂₃)
  have hexp1 : multisetRecoveryExpectation (fundamentalPoint 2 F 1) (setMultiset (S ∪ Xset)) =
      3 + sidePhi (3 * a + 6) a - (h₁ : ℝ) / ((3 * a + 5).choose 2 : ℝ) +
        ((h₀ + h₂ : ℕ) : ℝ) / ((3 * a + 5).choose 3 : ℝ) := by
    have hp := hexp_perm 1; dsimp only at hp
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 0
    have c0 := offSideHitCount_perm σ S Xset 1 0 2
    have c1 := offSideHitCount_perm σ S Xset 0 1 2
    have c2 := offSideHitCount_perm σ S Xset 2 1 0
    rw [show σ 1 = 0 from rfl, show σ 0 = 1 from rfl, show σ 2 = 2 from rfl] at c0 c1 c2
    rw [offSideHitCount_swap_edges S Xset 2 1 0] at c2
    rw [c0, c1, c2] at hp; exact hp
  have hexp2 : multisetRecoveryExpectation (fundamentalPoint 2 F 2) (setMultiset (S ∪ Xset)) =
      3 + sidePhi (3 * a + 6) a - (h₂ : ℝ) / ((3 * a + 5).choose 2 : ℝ) +
        ((h₀ + h₁ : ℕ) : ℝ) / ((3 * a + 5).choose 3 : ℝ) := by
    have hp := hexp_perm 2; dsimp only at hp
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 2 0
    have c0 := offSideHitCount_perm σ S Xset 2 1 0
    have c1 := offSideHitCount_perm σ S Xset 1 2 0
    have c2 := offSideHitCount_perm σ S Xset 0 2 1
    rw [show σ 2 = 0 from rfl, show σ 1 = 1 from rfl, show σ 0 = 2 from rfl] at c0 c1 c2
    rw [offSideHitCount_swap_edges S Xset 2 1 0] at c0
    rw [offSideHitCount_swap_edges S Xset 1 2 0] at c1
    rw [offSideHitCount_swap_edges S Xset 0 2 1] at c2
    rw [c0, c1, c2, Nat.add_comm h₁ h₀] at hp; exact hp
  have hH_le : h₀ + h₁ + h₂ ≤ 9 := by
    have hX_le3 : Set.ncard Xset ≤ 3 := (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
      ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])) 1)
    have le0 := (offSideHitCount_le_ncard S Xset 0 1 2).trans hX_le3
    have le1 := (offSideHitCount_le_ncard S Xset 1 0 2).trans hX_le3
    have le2 := (offSideHitCount_le_ncard S Xset 2 0 1).trans hX_le3
    omega
  have hpos := three_mul_sidePhi_diff_sub_hit_pos a (h₀ + h₁ + h₂) hH_le
  have hsum_gt : 3 * (3 + sidePhi (3 * a + 6) (a + 1)) <
      multisetRecoveryExpectation (fundamentalPoint 2 F 0) (setMultiset (S ∪ Xset)) +
      multisetRecoveryExpectation (fundamentalPoint 2 F 1) (setMultiset (S ∪ Xset)) +
      multisetRecoveryExpectation (fundamentalPoint 2 F 2) (setMultiset (S ∪ Xset)) := by
    rw [hexp0, hexp1, hexp2]; push_cast at hpos ⊢
    have hring :
        (3 + sidePhi (3 * a + 6) a - (h₀ : ℝ) / ((3 * a + 5).choose 2 : ℝ) +
          ((h₁ : ℝ) + (h₂ : ℝ)) / ((3 * a + 5).choose 3 : ℝ)) +
        (3 + sidePhi (3 * a + 6) a - (h₁ : ℝ) / ((3 * a + 5).choose 2 : ℝ) +
          ((h₀ : ℝ) + (h₂ : ℝ)) / ((3 * a + 5).choose 3 : ℝ)) +
        (3 + sidePhi (3 * a + 6) a - (h₂ : ℝ) / ((3 * a + 5).choose 2 : ℝ) +
          ((h₀ : ℝ) + (h₁ : ℝ)) / ((3 * a + 5).choose 3 : ℝ)) -
        3 * (3 + sidePhi (3 * a + 6) (a + 1)) =
        3 * (sidePhi (3 * a + 6) a - sidePhi (3 * a + 6) (a + 1)) -
          ((h₀ : ℝ) + (h₁ : ℝ) + (h₂ : ℝ)) / ((3 * a + 5).choose 2 : ℝ) +
          2 * ((h₀ : ℝ) + (h₁ : ℝ) + (h₂ : ℝ)) / ((3 * a + 5).choose 3 : ℝ) := by ring
    linarith
  have hm0 := multisetRecoveryExpectation_le_worstCase
    (fundamentalPoint 2 F) (setMultiset (S ∪ Xset)) 0
  have hm1 := multisetRecoveryExpectation_le_worstCase
    (fundamentalPoint 2 F) (setMultiset (S ∪ Xset)) 1
  have hm2 := multisetRecoveryExpectation_le_worstCase
    (fundamentalPoint 2 F) (setMultiset (S ∪ Xset)) 2
  rw [hM_plus]; dsimp only [Xset] at hm0 hm1 hm2; linarith

/-- Local primality witness `Fact (Nat.Prime 7)` providing `Field (ZMod 7)` for the explicit
$\mathbb{F}_7$ joint witness of Proposition . -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

private def pg7Point (x y z : ZMod 7) (h : ![x, y, z] ≠ 0) : PG 2 (ZMod 7) :=
  Projectivization.mk (ZMod 7) ![x, y, z] h

private lemma pg7Point_notMem_simplexEdges {x y z : ZMod 7} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : ![x, y, z] ≠ 0) :
    pg7Point x y z h ∉ simplexEdges (fundamentalPoint 2 (ZMod 7)) := by
  intro hE
  have hsupp : pointSupport (pg7Point x y z h) = Finset.univ := by
    ext i; rw [pg7Point, mem_pointSupport_mk_iff]; fin_cases i <;> simp [hx, hy, hz]
  rcases mem_simplexEdges_pg_two_iff.mp hE with ⟨i, hi⟩ | h01 | h12 | h02
  · have hm := congrArg pointSupport hi; rw [hsupp, pointSupport_fundamentalPoint] at hm
    exact absurd (Finset.ext_iff.mp hm (i + 1)) (by fin_cases i <;> decide)
  · rw [← range_planarSidePoint12] at h01; obtain ⟨u, hu⟩ := h01
    have hm := congrArg pointSupport hu; rw [pointSupport_planarSidePoint12, hsupp] at hm
    exact absurd (Finset.ext_iff.mp hm 2) (by decide)
  · rw [← range_planarSidePoint23] at h12; obtain ⟨u, hu⟩ := h12
    have hm := congrArg pointSupport hu; rw [pointSupport_planarSidePoint23, hsupp] at hm
    exact absurd (Finset.ext_iff.mp hm 0) (by decide)
  · rw [← range_planarSidePoint13] at h02; obtain ⟨u, hu⟩ := h02
    have hm := congrArg pointSupport hu; rw [pointSupport_planarSidePoint13, hsupp] at hm
    exact absurd (Finset.ext_iff.mp hm 1) (by decide)

private lemma pg7_joinLine_notMem_fundamentalPoint {x₁ y₁ z₁ x₂ y₂ z₂ : ZMod 7}
    (h₁ : ![x₁, y₁, z₁] ≠ 0) (h₂ : ![x₂, y₂, z₂] ≠ 0)
    (c₀ c₁ c₂ : ZMod 7) (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hdot1 : c₀ * x₁ + c₁ * y₁ + c₂ * z₁ = 0)
    (hdot2 : c₀ * x₂ + c₁ * y₂ + c₂ * z₂ = 0) (i : Fin 3) :
    fundamentalPoint 2 (ZMod 7) i ∉
      Projectivization.joinLine (pg7Point x₁ y₁ z₁ h₁) (pg7Point x₂ y₂ z₂ h₂) := by
  let H := coordHyperplane (![c₀, c₁, c₂] : Fin 3 → ZMod 7)
  have hp1 : pg7Point x₁ y₁ z₁ h₁ ∈ H := by
    rw [pg7Point, mem_coordHyperplane_mk_iff, Fin.sum_univ_three]; exact hdot1
  have hp2 : pg7Point x₂ y₂ z₂ h₂ ∈ H := by
    rw [pg7Point, mem_coordHyperplane_mk_iff, Fin.sum_univ_three]; exact hdot2
  intro hi
  have hiH := Projectivization.joinLine_le_iff.mpr ⟨hp1, hp2⟩ hi
  rw [fundamentalPoint_mem_coordHyperplane_iff] at hiH
  fin_cases i <;> contradiction

private lemma pg7_offSide_weakArc_check :
    ∀ x y : ZMod 7, x ≠ 0 → y ≠ 0 →
      (if x = 1 then 1 else 0) + (if y = 1 then 1 else 0) + (if x * y = 3 then 1 else 0) +
      (if x * y + y - 1 = 0 then 1 else 0) +
      (if x * y + 2 * y - 4 = 0 then 1 else 0) +
      (if x * y + 6 * y - 3 = 0 then 1 else 0) ≤ 2 := by
  decide

private lemma pg7Point_ne_of_first_one {y₁ z₁ y₂ z₂ : ZMod 7}
    (h₁ : ![(1 : ZMod 7), y₁, z₁] ≠ 0) (h₂ : ![(1 : ZMod 7), y₂, z₂] ≠ 0) (hy : y₁ ≠ y₂) :
    pg7Point 1 y₁ z₁ h₁ ≠ pg7Point 1 y₂ z₂ h₂ := by
  intro h; rw [pg7Point, pg7Point, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨t, ht⟩ := h
  have h0 : t * 1 = 1 := by simpa using congr_fun ht 0
  have h1' : t * y₂ = y₁ := by simpa using congr_fun ht 1
  rw [mul_one] at h0; subst h0; rw [one_mul] at h1'; exact hy h1'.symm

/-- Concrete non-vacuity witness over $\mathbb{F}_7$ ($a = 1$) jointly satisfying all hypotheses of
Proposition
(`worstCaseRecoveryExpectation_side_extension_lt_offSide_extension`). -/
theorem exists_three_point_side_extension_witness_zmod_seven :
    ∃ (S : Set (PG 2 (ZMod 7))) (Y₁ Y₂ Y₃ X₁ X₂ X₃ : PG 2 (ZMod 7)),
      IsBalancedQuasiArc (fundamentalPoint 2 (ZMod 7)) 1 S ∧
      Y₁ ∈ Projectivization.joinLine (fundamentalPoint 2 (ZMod 7) 1)
        (fundamentalPoint 2 (ZMod 7) 2) ∧
      Y₂ ∈ Projectivization.joinLine (fundamentalPoint 2 (ZMod 7) 0)
        (fundamentalPoint 2 (ZMod 7) 2) ∧
      Y₃ ∈ Projectivization.joinLine (fundamentalPoint 2 (ZMod 7) 0)
        (fundamentalPoint 2 (ZMod 7) 1) ∧
      Y₁ ∉ S ∧ Y₂ ∉ S ∧ Y₃ ∉ S ∧
      IsBalancedQuasiArc (fundamentalPoint 2 (ZMod 7)) 2 (S ∪ {Y₁, Y₂, Y₃}) ∧
      X₁ ∉ simplexEdges (fundamentalPoint 2 (ZMod 7)) ∧
      X₂ ∉ simplexEdges (fundamentalPoint 2 (ZMod 7)) ∧
      X₃ ∉ simplexEdges (fundamentalPoint 2 (ZMod 7)) ∧
      X₁ ≠ X₂ ∧ X₁ ≠ X₃ ∧ X₂ ≠ X₃ ∧
      IsWeakArc (fundamentalPoint 2 (ZMod 7)) (S ∪ {X₁, X₂, X₃}) ∧
      (∀ i : Fin 3, fundamentalPoint 2 (ZMod 7) i ∉ Projectivization.joinLine X₁ X₂) ∧
      (∀ i : Fin 3, fundamentalPoint 2 (ZMod 7) i ∉ Projectivization.joinLine X₁ X₃) ∧
      (∀ i : Fin 3, fundamentalPoint 2 (ZMod 7) i ∉ Projectivization.joinLine X₂ X₃) := by
  let u₁ : (ZMod 7)ˣ := Units.mk0 1 (by decide); let u₂ : (ZMod 7)ˣ := Units.mk0 2 (by decide)
  let u₃ : (ZMod 7)ˣ := Units.mk0 3 (by decide); let u₅ : (ZMod 7)ˣ := Units.mk0 5 (by decide)
  let S := planarQuasiArcSet ({u₁} : Set (ZMod 7)ˣ) ({u₁} : Set (ZMod 7)ˣ) ({u₃} : Set (ZMod 7)ˣ)
  let Y₁ := planarSidePoint23 u₂; let Y₂ := planarSidePoint13 u₅; let Y₃ := planarSidePoint12 u₂
  have h1 : (![(1 : ZMod 7), 1, 1] ≠ 0) := by decide
  have h2 : (![(1 : ZMod 7), 2, 4] ≠ 0) := by decide
  have h3 : (![(1 : ZMod 7), 6, 3] ≠ 0) := by decide
  let X₁ := pg7Point 1 1 1 h1; let X₂ := pg7Point 1 2 4 h2; let X₃ := pg7Point 1 6 3 h3
  have hnot_fp : ∀ {Q : PG 2 (ZMod 7)} {i j : Fin 3},
      Q ∈ edgeInterior (fundamentalPoint 2 (ZMod 7)) i j →
      Q ∉ Set.range (fundamentalPoint 2 (ZMod 7)) := fun hQ ↦
    Set.disjoint_left.mp (disjoint_edgeInterior_range (independent_fundamentalPoint 2 (ZMod 7))) hQ
  refine ⟨S, Y₁, Y₂, Y₃, X₁, X₂, X₃, ?_,
    (mem_edgeInterior_iff.mp (planarSidePoint23_mem_edgeInterior u₂)).1,
    (mem_edgeInterior_iff.mp (planarSidePoint13_mem_edgeInterior u₅)).1,
    (mem_edgeInterior_iff.mp (planarSidePoint12_mem_edgeInterior u₂)).1,
    ?_, ?_, ?_, ?_,
    pg7Point_notMem_simplexEdges (by decide) (by decide) (by decide) h1,
    pg7Point_notMem_simplexEdges (by decide) (by decide) (by decide) h2,
    pg7Point_notMem_simplexEdges (by decide) (by decide) (by decide) h3,
    pg7Point_ne_of_first_one h1 h2 (by decide), pg7Point_ne_of_first_one h1 h3 (by decide),
    pg7Point_ne_of_first_one h2 h3 (by decide), ?_,
    pg7_joinLine_notMem_fundamentalPoint h1 h2 2 4 1 (by decide) (by decide) (by decide)
      (by decide) (by decide),
    pg7_joinLine_notMem_fundamentalPoint h1 h3 4 5 5 (by decide) (by decide) (by decide)
      (by decide) (by decide),
    pg7_joinLine_notMem_fundamentalPoint h2 h3 3 1 4 (by decide) (by decide) (by decide)
      (by decide) (by decide)⟩
  · rw [isBalancedQuasiArc_planarQuasiArcSet_iff]
    refine ⟨Set.disjoint_left.mpr ?_, Set.ncard_singleton _, Set.ncard_singleton _,
      Set.ncard_singleton _⟩
    rintro z ⟨a, ha, b, hb, rfl⟩ hc; rw [Set.mem_singleton_iff] at ha hb hc; subst ha hb
    exact absurd (congr_arg Units.val hc) (by decide)
  · intro hY; change planarSidePoint23 u₂ ∈ planarQuasiArcSet {u₁} {u₁} {u₃} at hY
    rw [planarQuasiArcSet_def] at hY
    exact hY.elim (fun hs ↦ absurd (congr_arg Units.val
        (Set.mem_singleton_iff.mp (mem_planarSideSet_23_iff.mp hs))) (by decide))
      (hnot_fp (planarSidePoint23_mem_edgeInterior u₂))
  · intro hY; change planarSidePoint13 u₅ ∈ planarQuasiArcSet {u₁} {u₁} {u₃} at hY
    rw [planarQuasiArcSet_def] at hY
    exact hY.elim (fun hs ↦ absurd (congr_arg Units.val
        (Set.mem_singleton_iff.mp (mem_planarSideSet_13_iff.mp hs))) (by decide))
      (hnot_fp (planarSidePoint13_mem_edgeInterior u₅))
  · intro hY; change planarSidePoint12 u₂ ∈ planarQuasiArcSet {u₁} {u₁} {u₃} at hY
    rw [planarQuasiArcSet_def] at hY
    exact hY.elim (fun hs ↦ absurd (congr_arg Units.val
        (Set.mem_singleton_iff.mp (mem_planarSideSet_12_iff.mp hs))) (by decide))
      (hnot_fp (planarSidePoint12_mem_edgeInterior u₂))
  · have hSunion : S ∪ {Y₁, Y₂, Y₃} =
        planarQuasiArcSet ({u₁, u₂} : Set (ZMod 7)ˣ) ({u₁, u₂} : Set (ZMod 7)ˣ)
          ({u₃, u₅} : Set (ZMod 7)ˣ) := by
      ext Q; simp only [S, Y₁, Y₂, Y₃, planarQuasiArcSet_def, planarSideSet_def,
        Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
        exists_eq_or_imp, exists_eq_left]; tauto
    have hcard2 : ∀ {a b : (ZMod 7)ˣ}, a.val ≠ b.val → Set.ncard ({a, b} : Set (ZMod 7)ˣ) = 2 :=
      fun hab ↦ by
        rw [Set.ncard_insert_of_notMem
          (fun h ↦ hab (congr_arg Units.val (Set.mem_singleton_iff.mp h))), Set.ncard_singleton]
    rw [hSunion, isBalancedQuasiArc_planarQuasiArcSet_iff]
    refine ⟨Set.disjoint_left.mpr ?_, hcard2 (by decide), hcard2 (by decide), hcard2 (by decide)⟩
    rintro z ⟨a, ha, b, hb, rfl⟩ hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with hc | hc
    all_goals exact absurd (congr_arg Units.val hc) (by decide)
  · rw [← isWeakCap_iff_isWeakArc_pg_two, isWeakCap_iff]; intro L hL
    have _ : Finite (Fin 3 → ZMod 7) := Pi.finite
    refine ⟨Set.toFinite _, ?_⟩
    obtain ⟨u, rfl⟩ := (isGeneralHyperplane_fundamentalPoint_iff L).mp (isGeneralHyperplane_iff.mpr
      ⟨isProjectiveLine_iff_isHyperplane_pg_two.mp (isGeneralLine_iff.mp hL).1,
       (isGeneralLine_iff.mp hL).2⟩)
    let x : (ZMod 7)ˣ := u 0 * (u 1)⁻¹; let y : (ZMod 7)ˣ := -(u 1 * (u 2)⁻¹)
    let w : Fin 3 → (ZMod 7)ˣ := ![x * y, y, -1]
    have hLeq : coordHyperplane (fun i ↦ (u i : ZMod 7)) =
        coordHyperplane (fun i ↦ (w i : ZMod 7)) := by
      refine (coordHyperplane_eq_coordHyperplane_iff.mpr ⟨-(u 2), funext fun i ↦ ?_⟩).symm
      fin_cases i
      · change -(u 2 : ZMod 7) * ((x * y : (ZMod 7)ˣ) : ZMod 7) = (u 0 : ZMod 7)
        simp only [x, y, Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val]
        field_simp [(u 1).ne_zero, (u 2).ne_zero]
      · change -(u 2 : ZMod 7) * (y : ZMod 7) = (u 1 : ZMod 7)
        simp only [y, Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val]
        field_simp [(u 2).ne_zero]
      · simp [w, Units.smul_def]
    rw [hLeq]; let H := coordHyperplane (fun i ↦ (w i : ZMod 7))
    have hS_H : ((H : Set (PG 2 (ZMod 7))) ∩ S) ⊆
        (if (x : ZMod 7) = 1 then {planarSidePoint12 x} else ∅) ∪
        (if (y : ZMod 7) = 1 then {planarSidePoint23 y} else ∅) ∪
        (if (x : ZMod 7) * (y : ZMod 7) = 3 then {planarSidePoint13 (x * y)} else ∅) := by
      rintro Q ⟨hQH, hQS⟩; rw [SetLike.mem_coe] at hQH
      rcases mem_simplexEdges_pg_two_iff.mp
          (planarQuasiArcSet_subset_simplexEdges {u₁} {u₁} {u₃} hQS) with
        ⟨i, rfl⟩ | h01 | h12 | h02
      · exact absurd ((fundamentalPoint_mem_coordHyperplane_iff ..).mp hQH) (w i).ne_zero
      · rw [← range_planarSidePoint12] at h01; obtain ⟨a, rfl⟩ := h01
        have hax : a = x := by
          simpa [H, w, mul_assoc] using (planarSidePoint12_mem_coordHyperplane_iff ..).mp hQH
        subst hax
        change planarSidePoint12 x ∈ planarQuasiArcSet {u₁} {u₁} {u₃} at hQS
        rw [planarQuasiArcSet_def] at hQS
        have hx1 := hQS.elim mem_planarSideSet_12_iff.mp
          (fun h ↦ False.elim (hnot_fp (planarSidePoint12_mem_edgeInterior x) h))
        exact Or.inl (Or.inl (by simp [congr_arg Units.val hx1, u₁]))
      · rw [← range_planarSidePoint23] at h12; obtain ⟨b, rfl⟩ := h12
        have hby : b = y := by
          simpa [H, w] using (planarSidePoint23_mem_coordHyperplane_iff ..).mp hQH
        subst hby
        change planarSidePoint23 y ∈ planarQuasiArcSet {u₁} {u₁} {u₃} at hQS
        rw [planarQuasiArcSet_def] at hQS
        have hy1 := hQS.elim mem_planarSideSet_23_iff.mp
          (fun h ↦ False.elim (hnot_fp (planarSidePoint23_mem_edgeInterior y) h))
        exact Or.inl (Or.inr (by simp [congr_arg Units.val hy1, u₁]))
      · rw [← range_planarSidePoint13] at h02; obtain ⟨c, rfl⟩ := h02
        have hcxy : c = x * y := by
          simpa [H, w] using (planarSidePoint13_mem_coordHyperplane_iff ..).mp hQH
        subst hcxy
        change planarSidePoint13 (x * y) ∈ planarQuasiArcSet {u₁} {u₁} {u₃} at hQS
        rw [planarQuasiArcSet_def] at hQS
        have hxy3 := hQS.elim mem_planarSideSet_13_iff.mp
          (fun h ↦ False.elim (hnot_fp (planarSidePoint13_mem_edgeInterior (x * y)) h))
        exact Or.inr (by simp [← Units.val_mul, congr_arg Units.val hxy3, u₃])
    have hX_H : ((H : Set (PG 2 (ZMod 7))) ∩ {X₁, X₂, X₃}) ⊆
        (if (x : ZMod 7) * (y : ZMod 7) + (y : ZMod 7) - 1 = 0 then {X₁} else ∅) ∪
        (if (x : ZMod 7) * (y : ZMod 7) + 2 * (y : ZMod 7) - 4 = 0 then {X₂} else ∅) ∪
        (if (x : ZMod 7) * (y : ZMod 7) + 6 * (y : ZMod 7) - 3 = 0 then {X₃} else ∅) := by
      have hdot : ∀ (b c : ZMod 7) (hp : ![(1 : ZMod 7), b, c] ≠ 0),
          pg7Point 1 b c hp ∈ H → (x : ZMod 7) * (y : ZMod 7) + b * (y : ZMod 7) - c = 0 := by
        intro b c hp hm; rw [pg7Point, mem_coordHyperplane_mk_iff, Fin.sum_univ_three] at hm
        have h' : (x : ZMod 7) * (y : ZMod 7) * 1 + (y : ZMod 7) * b + (-1) * c = 0 := by
          simpa [w, Units.val_mul] using hm
        linear_combination h'
      rintro Q ⟨hQH, rfl | rfl | rfl⟩
      · have h' := hdot 1 1 h1 hQH; rw [one_mul] at h'; exact Or.inl (Or.inl (by simp [h']))
      · exact Or.inl (Or.inr (by simp [hdot 2 4 h2 hQH]))
      · exact Or.inr (by simp [hdot 6 3 h3 hQH])
    have hncard_ite : ∀ (P : Prop) [Decidable P] (z : PG 2 (ZMod 7)),
        Set.ncard (if P then ({z} : Set (PG 2 (ZMod 7))) else ∅) = if P then 1 else 0 := by
      intro P _ z; split_ifs <;> simp
    have hleS := (Set.ncard_le_ncard hS_H (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans
      ((Nat.add_le_add_right (Set.ncard_union_le _ _) _).trans
        (by rw [hncard_ite, hncard_ite, hncard_ite])))
    have hleX := (Set.ncard_le_ncard hX_H (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans
      ((Nat.add_le_add_right (Set.ncard_union_le _ _) _).trans
        (by rw [hncard_ite, hncard_ite, hncard_ite])))
    have hchk := pg7_offSide_weakArc_check x y x.ne_zero y.ne_zero
    change Set.ncard ((H : Set (PG 2 (ZMod 7))) ∩ (S ∪ {X₁, X₂, X₃})) ≤ 2
    rw [Set.inter_union_distrib_left]; exact (Set.ncard_union_le _ _).trans (by omega)

end ThreePointSideExtension

end Papers.arxiv_2608_19550
