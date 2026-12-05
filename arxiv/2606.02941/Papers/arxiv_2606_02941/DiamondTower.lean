module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Agnew, "On Local Finiteness of
   Modal K4 Algebras", arXiv:2606.02941, https://arxiv.org/abs/2606.02941. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02941.Splitting

/-!
# Absence of Infinite Descending $\Diamond$-Towers Implies $K4$ Local Finiteness

This module formalizes Theorem 3.4 (and its two inner layer-extraction claims) of Gabriel Agnew,
*On Local Finiteness of Modal K4 Algebras* (`arXiv:2606.02941`):

1. **Iterative layer construction and claims (`stepCell`, `stepTop`, `stepTop_claims`)**: given a
   complemented partition `P` of `Y = Set.univ \ U` in a transitive general frame `(X, R, V)`,
   the top stabilized layer `stepTop R Y U P` satisfies `Disjoint T (diamondRel R (Y \ T))` and
   `Y \ T ⊆ diamondRel R T`, and carries a finite admissible $R$-tuned refinement `F` of `P ↾ T`.
2. **Theorem 3.4 (`isTunable_of_not_hasInfiniteDiamondTower`,
   `isLocallyFinite_of_not_hasInfiniteDiamondTower`)**: if a $K4$ modal algebra has no infinite
   descending $\Diamond$-tower, then it is locally finite, proved via iterative tuning on the
   canonical Jónsson–Tarski general frame.

## Main declarations

- `Papers.arxiv_2606_02941.stepCell`, `Papers.arxiv_2606_02941.stepTop`,
  `Papers.arxiv_2606_02941.stepTop_claims`: iterative layer definition and the two claims inside
  Steps 1 and $n+1$ of Theorem 3.4.
- `Papers.arxiv_2606_02941.isTunable_of_not_hasInfiniteDiamondTower`: every transitive general
  frame whose dual modal algebra lacks an infinite descending $\Diamond$-tower is tunable.
- `Papers.arxiv_2606_02941.isLocallyFinite_of_not_hasInfiniteDiamondTower`: every $K4$ modal
  algebra without an infinite descending $\Diamond$-tower is locally finite.

## Source correspondence

Corresponds to `main__3_.tex` (`arXiv:2606.02941`):

- Step 1 and Step $n+1$ inner `Claim`s (lines 227–261 and lines 280–308): `stepCell`, `stepTop`,
  `stepTop_claims`.
- `\label{thm:no_tower_implies_locally_finite}` (lines 217–328):
  `isTunable_of_not_hasInfiniteDiamondTower`, `isLocallyFinite_of_not_hasInfiniteDiamondTower`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Proposition 3.6).
-/

@[expose] public section

namespace Papers.arxiv_2606_02941

open KripkeFrame ModalAlgebra BooleanAlgebra
open scoped Function

section Theorem34

variable {X : Type*} {R : X → X → Prop}

/-- Profile cell $\phi_{n+1}(\mathcal{A}) = U \cup \bigl(\bigcap_{A \in \mathcal{A}} \Diamond A
\cap \bigcap_{B \in P \setminus \mathcal{A}} \Box(X \setminus B)\bigr)$ used in the iterative
tuning construction of Theorem 3.4 (with `U = ∅` at Step 1 and $U = \bigcup_{i=1}^n T_i$ at
Step $n+1$). -/
def stepCell (R : X → X → Prop) (U : Set X) (P 𝒜 : Set (Set X)) : Set X :=
  U ∪ ((⋂ A ∈ 𝒜, diamondRel R A) ∩ ⋂ B ∈ P \ 𝒜, boxRel R Bᶜ)

lemma stepCell_def (R : X → X → Prop) (U : Set X) (P 𝒜 : Set (Set X)) :
    stepCell R U P 𝒜 = U ∪ ((⋂ A ∈ 𝒜, diamondRel R A) ∩ ⋂ B ∈ P \ 𝒜, boxRel R Bᶜ) := rfl

/-- Next stable layer $T_{n+1} = Y \cap \bigl(\Box U \cup \bigcup_{\emptyset \ne \mathcal{A}
\subseteq P} (\phi(\mathcal{A}) \cap \Box \phi(\mathcal{A}))\bigr)$ extracted from the
unprocessed region `Y` and partition `P` of `Y`. -/
def stepTop (R : X → X → Prop) (Y U : Set X) (P : Set (Set X)) : Set X :=
  Y ∩ (boxRel R U ∪ ⋃ (𝒜 : Set (Set X)) (_ : 𝒜 ⊆ P) (_ : 𝒜.Nonempty),
    stepCell R U P 𝒜 ∩ boxRel R (stepCell R U P 𝒜))

lemma stepTop_def (R : X → X → Prop) (Y U : Set X) (P : Set (Set X)) :
    stepTop R Y U P = Y ∩ (boxRel R U ∪ ⋃ (𝒜 : Set (Set X)) (_ : 𝒜 ⊆ P) (_ : 𝒜.Nonempty),
      stepCell R U P 𝒜 ∩ boxRel R (stepCell R U P 𝒜)) := rfl

private lemma stepCell_memSet (V : GeneralFrame R) {U : Set X} {P 𝒜 : Set (Set X)}
    (hUV : V.MemSet U) (hPfin : P.Finite) (hPV : ∀ A ∈ P, V.MemSet A) (h𝒜P : 𝒜 ⊆ P) :
    V.MemSet (stepCell R U P 𝒜) := by
  have h𝒜fin : 𝒜.Finite := hPfin.subset h𝒜P
  have hdiff_fin : (P \ 𝒜).Finite := hPfin.subset Set.sdiff_subset
  refine V.union_memSet hUV (V.inter_memSet ?_ ?_)
  · have heq : (⋂ A ∈ 𝒜, diamondRel R A) = ⋂₀ (diamondRel R '' 𝒜) := by ext x; simp
    rw [heq]; refine V.sInter_memSet (h𝒜fin.image _) ?_
    rintro _ ⟨A, hA, rfl⟩; exact V.diamondRel_memSet (hPV A (h𝒜P hA))
  · have heq : (⋂ B ∈ P \ 𝒜, boxRel R Bᶜ) = ⋂₀ ((fun B ↦ boxRel R Bᶜ) '' (P \ 𝒜)) := by
      ext x; simp
    rw [heq]; refine V.sInter_memSet (hdiff_fin.image _) ?_
    rintro _ ⟨B, hB, rfl⟩; exact V.boxRel_memSet (V.compl_memSet (hPV B hB.1))

private lemma stepTop_memSet (V : GeneralFrame R) {Y U : Set X} {P : Set (Set X)}
    (hYV : V.MemSet Y) (hUV : V.MemSet U) (hPfin : P.Finite) (hPV : ∀ A ∈ P, V.MemSet A) :
    V.MemSet (stepTop R Y U P) := by
  let 𝒢 : Set (Set X) :=
    {G : Set X | ∃ 𝒜 ⊆ P, 𝒜.Nonempty ∧ G = stepCell R U P 𝒜 ∩ boxRel R (stepCell R U P 𝒜)}
  have h𝒢fin : 𝒢.Finite := by
    refine (hPfin.powerset.image
      (fun 𝒜 ↦ stepCell R U P 𝒜 ∩ boxRel R (stepCell R U P 𝒜))).subset ?_
    rintro G ⟨𝒜, h𝒜P, _, rfl⟩
    exact ⟨𝒜, h𝒜P, rfl⟩
  have h𝒢_union : (⋃ (𝒜 : Set (Set X)) (_ : 𝒜 ⊆ P) (_ : 𝒜.Nonempty),
      stepCell R U P 𝒜 ∩ boxRel R (stepCell R U P 𝒜)) = ⋃₀ 𝒢 := by
    ext x; simp only [Set.mem_iUnion, Set.mem_sUnion, 𝒢, Set.mem_ofPred_eq]
    exact ⟨fun ⟨𝒜, h𝒜P, hne, hx⟩ ↦ ⟨_, ⟨𝒜, h𝒜P, hne, rfl⟩, hx⟩,
      fun ⟨_, ⟨𝒜, h𝒜P, hne, rfl⟩, hx⟩ ↦ ⟨𝒜, h𝒜P, hne, hx⟩⟩
  rw [stepTop, h𝒢_union]
  refine V.inter_memSet hYV (V.union_memSet (V.boxRel_memSet hUV) (V.sUnion_memSet h𝒢fin ?_))
  rintro _ ⟨𝒜, h𝒜P, _, rfl⟩
  have hc := stepCell_memSet V hUV hPfin hPV h𝒜P
  exact V.inter_memSet hc (V.boxRel_memSet hc)

/-- Claims (i) and (ii) inside Steps 1 and $n+1$ of Theorem 3.4: for a transitive relation `R`,
setting `T = stepTop R Y U P` yields (i) `Disjoint T (diamondRel R (Y \ T))` and
(ii) `Y \ T ⊆ diamondRel R T`. -/
theorem stepTop_claims [IsTrans X R] {Y U : Set X} {P : Set (Set X)}
    (hYU_disj : Disjoint Y U) (hYU_univ : Y ∪ U = Set.univ) (hPfin : P.Finite)
    (hPpart : IsSetPartition P Y) :
    let T := stepTop R Y U P
    Disjoint T (diamondRel R (Y \ T)) ∧ Y \ T ⊆ diamondRel R T := by
  intro T
  have hY_compl_U : Y = Uᶜ := by
    ext x
    exact ⟨fun hxY hxU ↦ Set.disjoint_left.mp hYU_disj hxY hxU,
      fun hxU ↦ (hYU_univ ▸ Set.mem_univ x).resolve_right hxU⟩
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro x hxT ⟨y, ⟨hyY, hyNotT⟩, hxy⟩
    have hyNotU : y ∉ U := Set.disjoint_left.mp hYU_disj hyY
    rcases hxT.2 with hxBoxU | hxUnion
    · exact hyNotU (hxBoxU y hxy)
    · simp only [Set.mem_iUnion] at hxUnion
      obtain ⟨𝒜, h𝒜P, h𝒜ne, _, hxBoxCell⟩ := hxUnion
      refine hyNotT ⟨hyY, Or.inr ?_⟩
      simp only [Set.mem_iUnion]
      exact ⟨𝒜, h𝒜P, h𝒜ne, hxBoxCell y hxy, fun z hyz ↦ hxBoxCell z (IsTrans.trans x y z hxy hyz)⟩
  · have hdesc : ∀ k : ℕ, ∀ x : X, x ∈ Y \ T →
        {A ∈ P | x ∈ diamondRel R A}.ncard = k → x ∈ diamondRel R T := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro x ⟨hxY, hxNotT⟩ hk
        let 𝒜x : Set (Set X) := {A ∈ P | x ∈ diamondRel R A}
        have h𝒜xP : 𝒜x ⊆ P := fun _ hA ↦ hA.1
        have h𝒜x_fin : 𝒜x.Finite := hPfin.subset h𝒜xP
        have hNotBoxU : x ∉ boxRel R U := fun h ↦ hxNotT ⟨hxY, Or.inl h⟩
        simp only [mem_boxRel_iff] at hNotBoxU; push Not at hNotBoxU
        obtain ⟨y₀, hxy₀, hy₀NotU⟩ := hNotBoxU
        have hy₀Y : y₀ ∈ Y := hY_compl_U ▸ hy₀NotU
        obtain ⟨A₀, hA₀P, hy₀A₀⟩ := hPpart.exists_mem_of_mem hy₀Y
        have h𝒜x_ne : 𝒜x.Nonempty := ⟨A₀, hA₀P, y₀, hy₀A₀, hxy₀⟩
        have hxCell : x ∈ stepCell R U P 𝒜x :=
          Or.inr ⟨by simp only [Set.mem_iInter]; exact fun _ hA ↦ hA.2,
            by simp only [Set.mem_iInter, Set.mem_sdiff, ← compl_diamondRel, Set.mem_compl_iff]
               exact fun B ⟨hBP, hBnot⟩ hxB ↦ hBnot ⟨hBP, hxB⟩⟩
        have hxNotBoxCell : x ∉ boxRel R (stepCell R U P 𝒜x) := fun hbox ↦
          hxNotT ⟨hxY, Or.inr <| Set.mem_iUnion.mpr ⟨𝒜x, Set.mem_iUnion.mpr ⟨h𝒜xP,
            Set.mem_iUnion.mpr ⟨h𝒜x_ne, hxCell, hbox⟩⟩⟩⟩
        simp only [mem_boxRel_iff] at hxNotBoxCell; push Not at hxNotBoxCell
        obtain ⟨x₂, hxx₂, hx₂NotCell⟩ := hxNotBoxCell
        have hx₂Y : x₂ ∈ Y := hY_compl_U ▸ fun hU ↦ hx₂NotCell (Or.inl hU)
        by_cases hx₂T : x₂ ∈ T
        · exact ⟨x₂, hx₂T, hxx₂⟩
        · let 𝒜₂ : Set (Set X) := {A ∈ P | x₂ ∈ diamondRel R A}
          have h𝒜₂_sub : 𝒜₂ ⊆ 𝒜x := fun A ⟨hAP, z, hzA, hx₂z⟩ ↦
            ⟨hAP, z, hzA, IsTrans.trans x x₂ z hxx₂ hx₂z⟩
          have h𝒜₂_ne : 𝒜₂ ≠ 𝒜x := fun hEq ↦ hx₂NotCell <| Or.inr
            ⟨by simp only [Set.mem_iInter]; intro A hA; exact (hEq ▸ hA : A ∈ 𝒜₂).2,
             by simp only [Set.mem_iInter, Set.mem_sdiff, ← compl_diamondRel, Set.mem_compl_iff]
                intro B ⟨hBP, hBnot⟩ hx₂B; exact hBnot (hEq ▸ ⟨hBP, hx₂B⟩)⟩
          have hlt : 𝒜₂.ncard < k :=
            hk ▸ Set.ncard_lt_ncard (lt_of_le_of_ne h𝒜₂_sub h𝒜₂_ne) h𝒜x_fin
          obtain ⟨z, hzT, hx₂z⟩ := ih 𝒜₂.ncard hlt x₂ ⟨hx₂Y, hx₂T⟩ rfl
          exact ⟨z, hzT, IsTrans.trans x x₂ z hxx₂ hx₂z⟩
    exact fun x hx ↦ hdesc {A ∈ P | x ∈ diamondRel R A}.ncard x hx rfl

private lemma exists_tuned_partition_on_stepTop [IsTrans X R] (V : GeneralFrame R)
    {Y U : Set X} {P : Set (Set X)} (hYU_disj : Disjoint Y U) (hYU_univ : Y ∪ U = Set.univ)
    (hUV : V.MemSet U) (hPfin : P.Finite) (hPpart : IsSetPartition P Y)
    (hPV : ∀ A ∈ P, V.MemSet A) :
    let T := stepTop R Y U P
    ∃ F : Set (Set X), F.Finite ∧ IsSetPartition F T ∧
      (∀ B ∈ F, V.MemSet B) ∧ (∀ B ∈ F, ∃ A ∈ P, B ⊆ A) ∧ IsRTuned R F := by
  intro T
  have hTY : T ⊆ Y := Set.inter_subset_left
  have hYV : V.MemSet Y := hPpart.sUnion_eq ▸ V.sUnion_memSet hPfin hPV
  have hTV : V.MemSet T := stepTop_memSet V hYV hUV hPfin hPV
  obtain ⟨hT_disj_YT, -⟩ := stepTop_claims (R := R) hYU_disj hYU_univ hPfin hPpart
  let PT : Set (Set X) := {B : Set X | B.Nonempty ∧ ∃ A ∈ P, B = A ∩ T}
  have hPTfin : PT.Finite := by
    refine (hPfin.image (· ∩ T)).subset ?_
    rintro B ⟨_, A, hA, rfl⟩; exact ⟨A, hA, rfl⟩
  have hPTV : ∀ B ∈ PT, V.MemSet B := by
    rintro B ⟨_, A, hA, rfl⟩; exact V.inter_memSet (hPV A hA) hTV
  have hPTpart : IsSetPartition PT T := by
    refine ⟨fun hB ↦ hB.1, ?_, ?_⟩
    · rintro B₁ ⟨_, A₁, hA₁, rfl⟩ B₂ ⟨_, A₂, hA₂, rfl⟩ hne
      exact (hPpart.pairwiseDisjoint hA₁ hA₂ fun h ↦ hne (by subst h; rfl)).mono
        Set.inter_subset_left Set.inter_subset_left
    · ext x; simp only [Set.mem_sUnion, PT, Set.mem_ofPred_eq]
      refine ⟨fun ⟨_, ⟨_, _, _, rfl⟩, hx⟩ ↦ hx.2, fun hxT ↦ ?_⟩
      obtain ⟨A, hAP, hxA⟩ := hPpart.exists_mem_of_mem (hTY hxT)
      exact ⟨A ∩ T, ⟨⟨x, hxA, hxT⟩, A, hAP, rfl⟩, hxA, hxT⟩
  let ℱ : Set (Set X) :=
    {C : Set X | C.Nonempty ∧
      (C = Y ∩ boxRel R U ∨ ∃ 𝒜 ⊆ P, 𝒜.Nonempty ∧ C = Y ∩ stepCell R U P 𝒜)}
  have hℱfin : ℱ.Finite := by
    refine ((Set.finite_singleton (Y ∩ boxRel R U)).union
      (hPfin.powerset.image fun 𝒜 ↦ Y ∩ stepCell R U P 𝒜)).subset ?_
    rintro C ⟨_, rfl | ⟨𝒜, h𝒜P, _, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨𝒜, h𝒜P, rfl⟩
  have hcell_eq : ∀ {𝒜₁ 𝒜₂ : Set (Set X)}, 𝒜₁ ⊆ P → 𝒜₂ ⊆ P →
      ∀ {x : X}, x ∈ Y → x ∈ stepCell R U P 𝒜₁ → x ∈ stepCell R U P 𝒜₂ → 𝒜₁ = 𝒜₂ := by
    intro 𝒜₁ 𝒜₂ h₁ h₂ x hxY hx₁ hx₂
    have hxNotU : x ∉ U := Set.disjoint_left.mp hYU_disj hxY
    rcases hx₁ with hU | ⟨hd₁, hb₁⟩; · exact False.elim (hxNotU hU)
    rcases hx₂ with hU | ⟨hd₂, hb₂⟩; · exact False.elim (hxNotU hU)
    simp only [Set.mem_iInter, Set.mem_sdiff, ← compl_diamondRel, Set.mem_compl_iff]
      at hd₁ hb₁ hd₂ hb₂
    ext A
    exact ⟨fun hA₁ ↦ by by_contra hA₂; exact hb₂ A ⟨h₁ hA₁, hA₂⟩ (hd₁ A hA₁),
      fun hA₂ ↦ by by_contra hA₁; exact hb₁ A ⟨h₂ hA₂, hA₁⟩ (hd₂ A hA₂)⟩
  have hℱpart : IsSetPartition ℱ (⋃₀ ℱ) := by
    refine ⟨fun hC ↦ hC.1, ?_, rfl⟩
    rintro C₁ ⟨_, h₁⟩ C₂ ⟨_, h₂⟩ hne
    change Disjoint C₁ C₂
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases h₁ with rfl | ⟨𝒜₁, h𝒜₁P, ⟨A₁, hA₁⟩, rfl⟩ <;>
      rcases h₂ with rfl | ⟨𝒜₂, h𝒜₂P, ⟨A₂, hA₂⟩, rfl⟩
    · exact hne rfl
    · rcases hx₂.2 with hxU | ⟨hd₂, _⟩
      · exact Set.disjoint_left.mp hYU_disj hx₂.1 hxU
      · simp only [Set.mem_iInter] at hd₂
        obtain ⟨y, hyA₂, hxy⟩ := hd₂ A₂ hA₂
        exact Set.disjoint_left.mp hYU_disj (hPpart.subset_of_mem (h𝒜₂P hA₂) hyA₂) (hx₁.2 y hxy)
    · rcases hx₁.2 with hxU | ⟨hd₁, _⟩
      · exact Set.disjoint_left.mp hYU_disj hx₁.1 hxU
      · simp only [Set.mem_iInter] at hd₁
        obtain ⟨y, hyA₁, hxy⟩ := hd₁ A₁ hA₁
        exact Set.disjoint_left.mp hYU_disj (hPpart.subset_of_mem (h𝒜₁P hA₁) hyA₁) (hx₂.2 y hxy)
    · exact hne (congrArg (Y ∩ stepCell R U P ·) (hcell_eq h𝒜₁P h𝒜₂P hx₁.1 hx₁.2 hx₂.2))
  have hℱV : ∀ C ∈ ℱ, V.MemSet C := by
    rintro C ⟨_, rfl | ⟨𝒜, h𝒜P, _, rfl⟩⟩
    · exact V.inter_memSet hYV (V.boxRel_memSet hUV)
    · exact V.inter_memSet hYV (stepCell_memSet V hUV hPfin hPV h𝒜P)
  have hT_sub_ℱ : T ⊆ ⋃₀ ℱ := by
    intro x hxT
    rcases hxT.2 with hxBoxU | hxUnion
    · exact ⟨Y ∩ boxRel R U, ⟨⟨x, hxT.1, hxBoxU⟩, Or.inl rfl⟩, hxT.1, hxBoxU⟩
    · simp only [Set.mem_iUnion] at hxUnion
      obtain ⟨𝒜, h𝒜P, h𝒜ne, hxCell, _⟩ := hxUnion
      exact ⟨Y ∩ stepCell R U P 𝒜, ⟨⟨x, hxT.1, hxCell⟩, Or.inr ⟨𝒜, h𝒜P, h𝒜ne, rfl⟩⟩,
        hxT.1, hxCell⟩
  have hPTsU : ⋃₀ PT = T := hPTpart.sUnion_eq
  obtain ⟨hFfin, hFpart', _, hFV⟩ :=
    splitPartition_finite_isSetPartition_refinement_aux V hPTfin hℱfin
      (hPTsU.symm ▸ hPTpart) hℱpart hPTV hℱV
  rw [hPTsU] at hFpart'
  refine ⟨splitPartition PT ℱ, hFfin, hFpart', hFV, fun B hB ↦ ?_, ?_⟩
  · obtain ⟨B₀, ⟨_, A, hAP, rfl⟩, hBB₀⟩ := exists_subset_of_mem_splitPartition hB
    exact ⟨A, hAP, hBB₀.trans Set.inter_subset_left⟩
  · intro B₁ hB₁ B₂ hB₂ ⟨a, haB₁, b, hbB₂, hab⟩ c hcB₁
    have haT : a ∈ T := hFpart'.subset_of_mem hB₁ haB₁
    have hbT : b ∈ T := hFpart'.subset_of_mem hB₂ hbB₂
    have hcT : c ∈ T := hFpart'.subset_of_mem hB₁ hcB₁
    have hbNotU : b ∉ U := Set.disjoint_left.mp hYU_disj hbT.1
    rcases haT.2 with haBoxU | haUnion
    · exact False.elim (hbNotU (haBoxU b hab))
    · simp only [Set.mem_iUnion] at haUnion
      obtain ⟨𝒜, h𝒜P, h𝒜ne, haCell, haBoxCell⟩ := haUnion
      have hbCell : b ∈ stepCell R U P 𝒜 := haBoxCell b hab
      rcases (mem_splitPartition_iff.mp hB₂).2 with ⟨B₀₂, ⟨_, A₂, hA₂P, rfl⟩, C₂, hC₂ℱ, rfl⟩ |
        ⟨B₀₂, _, rfl⟩
      · rcases (mem_splitPartition_iff.mp hB₁).2 with ⟨B₀₁, _, C₁, hC₁ℱ, rfl⟩ | ⟨B₀₁, _, rfl⟩
        · have hC₁_eq : C₁ = Y ∩ stepCell R U P 𝒜 :=
            hℱpart.eq_of_mem_of_mem hC₁ℱ
              ⟨⟨a, haT.1, haCell⟩, Or.inr ⟨𝒜, h𝒜P, h𝒜ne, rfl⟩⟩ haB₁.2 ⟨haT.1, haCell⟩
          have hcCell : c ∈ stepCell R U P 𝒜 := (hC₁_eq ▸ hcB₁.2).2
          have hC₂_eq : C₂ = Y ∩ stepCell R U P 𝒜 :=
            hℱpart.eq_of_mem_of_mem hC₂ℱ
              ⟨⟨b, hbT.1, hbCell⟩, Or.inr ⟨𝒜, h𝒜P, h𝒜ne, rfl⟩⟩ hbB₂.2 ⟨hbT.1, hbCell⟩
          have hA₂𝒜 : A₂ ∈ 𝒜 := by
            rcases haCell with haU | ⟨_, haBoxCompl⟩
            · exact False.elim (Set.disjoint_left.mp hYU_disj haT.1 haU)
            · by_contra hnot
              simp only [Set.mem_iInter, Set.mem_sdiff] at haBoxCompl
              exact haBoxCompl A₂ ⟨hA₂P, hnot⟩ b hab hbB₂.1.1
          have hcd_ex : ∃ d ∈ A₂, R c d := by
            rcases hcCell with hcU | ⟨hcDiam, _⟩
            · exact False.elim (Set.disjoint_left.mp hYU_disj hcT.1 hcU)
            · simp only [Set.mem_iInter] at hcDiam
              exact hcDiam A₂ hA₂𝒜
          obtain ⟨d, hdA₂, hcd⟩ := hcd_ex
          have hdY : d ∈ Y := hPpart.subset_of_mem hA₂P hdA₂
          have hdT : d ∈ T := by
            by_contra hdNotT
            exact Set.disjoint_left.mp hT_disj_YT hcT ⟨d, ⟨hdY, hdNotT⟩, hcd⟩
          have hcBoxCell : c ∈ boxRel R (stepCell R U P 𝒜) := by
            rcases hcT.2 with hcBoxU | hcUnion
            · exact False.elim (Set.disjoint_left.mp hYU_disj hdY (hcBoxU d hcd))
            · simp only [Set.mem_iUnion] at hcUnion
              obtain ⟨𝒜', h𝒜'P, _, hcCell', hcBox'⟩ := hcUnion
              have h𝒜'_eq : 𝒜' = 𝒜 := hcell_eq h𝒜'P h𝒜P hcT.1 hcCell' hcCell
              exact h𝒜'_eq ▸ hcBox'
          have hdC₂ : d ∈ C₂ := hC₂_eq ▸ ⟨hdY, hcBoxCell d hcd⟩
          exact ⟨d, ⟨⟨hdA₂, hdT⟩, hdC₂⟩, hcd⟩
        · exact False.elim (haB₁.2 (hT_sub_ℱ haT))
      · exact False.elim (hbB₂.2 (hT_sub_ℱ hbT))

private structure TuningIter (V : GeneralFrame R) (P₁ : Set (Set X)) (n : ℕ) where
  Y : Set X
  U : Set X
  P : Set (Set X)
  layer : Fin n → Set X
  part : Fin n → Set (Set X)
  disj_YU : Disjoint Y U
  union_YU : Y ∪ U = Set.univ
  mem_U : V.MemSet U
  fin_P : P.Finite
  part_P : IsSetPartition P Y
  mem_P : ∀ A ∈ P, V.MemSet A
  sub_P₁_P : ∀ A ∈ P, ∃ A₀ ∈ P₁, A ⊆ A₀
  u_eq : U = ⋃ i : Fin n, layer i
  mem_layer : ∀ i : Fin n, V.MemSet (layer i)
  ne_layer : ∀ i : Fin n, (layer i).Nonempty
  disj_layer : Pairwise (Disjoint on layer)
  y_sub_diam_last : ∀ (k : ℕ) (h : n = k + 1), Y ⊆ diamondRel R (layer (h ▸ Fin.last k))
  succ_le_diam : ∀ (i j : Fin n), i.1 + 1 = j.1 → layer j ⊆ diamondRel R (layer i)
  disj_diam_Y : ∀ i : Fin n, Disjoint (layer i) (diamondRel R Y)
  disj_diam_gt : ∀ (i j : Fin n), i < j → Disjoint (layer i) (diamondRel R (layer j))
  fin_part : ∀ i : Fin n, (part i).Finite
  isPart_part : ∀ i : Fin n, IsSetPartition (part i) (layer i)
  mem_part : ∀ (i : Fin n) (B : Set X), B ∈ part i → V.MemSet B
  sub_P₁_part : ∀ (i : Fin n) (B : Set X), B ∈ part i → ∃ A₀ ∈ P₁, B ⊆ A₀
  tuned_part : ∀ i : Fin n, IsRTuned R (part i)
  tunedWrt_lt : ∀ (i j : Fin n), i < j →
    ∀ B ∈ part j, ∀ C ∈ part i, (∃ b ∈ B, ∃ c ∈ C, R b c) → ∀ b ∈ B, ∃ c ∈ C, R b c
  tunedWrt_P : ∀ i : Fin n,
    ∀ A ∈ P, ∀ C ∈ part i, (∃ a ∈ A, ∃ c ∈ C, R a c) → ∀ a ∈ A, ∃ c ∈ C, R a c

private lemma complete_tuning_of_stepTop_eq [IsTrans X R] {V : GeneralFrame R} {P₁ : Set (Set X)}
    (hP₁part : IsSetPartition P₁ Set.univ) {n : ℕ} (s : TuningIter V P₁ n)
    (hterm : stepTop R s.Y s.U s.P = s.Y) :
    ∃ Q : Set (Set X), Q.Finite ∧ IsSetPartition Q Set.univ ∧ (∀ B ∈ Q, V.MemSet B) ∧
      IsPartitionRefinement Q P₁ ∧ IsRTuned R Q := by
  obtain ⟨Fn, hFn_fin, hFn_part, hFn_V, hFn_subP, hFn_tuned⟩ :=
    exists_tuned_partition_on_stepTop V s.disj_YU s.union_YU s.mem_U s.fin_P s.part_P s.mem_P
  rw [hterm] at hFn_part
  let Q : Set (Set X) := Fn ∪ ⋃ i : Fin n, s.part i
  have hQfin : Q.Finite := hFn_fin.union (Set.finite_iUnion s.fin_part)
  have hQV : ∀ B ∈ Q, V.MemSet B := by
    rintro B (hB | hB)
    · exact hFn_V B hB
    · obtain ⟨i, hBi⟩ := Set.mem_iUnion.mp hB; exact s.mem_part i B hBi
  have hQsubP₁ : ∀ B ∈ Q, ∃ A₀ ∈ P₁, B ⊆ A₀ := by
    rintro B (hB | hB)
    · obtain ⟨A, hAP, hBA⟩ := hFn_subP B hB
      obtain ⟨A₀, hA₀, hAA₀⟩ := s.sub_P₁_P A hAP
      exact ⟨A₀, hA₀, hBA.trans hAA₀⟩
    · obtain ⟨i, hBi⟩ := Set.mem_iUnion.mp hB; exact s.sub_P₁_part i B hBi
  have hQpart : IsSetPartition Q Set.univ := by
    refine ⟨?_, ?_, ?_⟩
    · rintro B (hB | hB)
      · exact hFn_part.nonempty_of_mem hB
      · obtain ⟨i, hBi⟩ := Set.mem_iUnion.mp hB; exact (s.isPart_part i).nonempty_of_mem hBi
    · intro B₁ hB₁ B₂ hB₂ hne
      rcases hB₁ with h₁ | h₁ <;> rcases hB₂ with h₂ | h₂
      · exact hFn_part.pairwiseDisjoint h₁ h₂ hne
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h₂
        exact s.disj_YU.mono (hFn_part.subset_of_mem h₁)
          (((s.isPart_part j).subset_of_mem hj).trans (s.u_eq ▸ Set.subset_iUnion s.layer j))
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h₁
        exact s.disj_YU.symm.mono
          (((s.isPart_part i).subset_of_mem hi).trans (s.u_eq ▸ Set.subset_iUnion s.layer i))
          (hFn_part.subset_of_mem h₂)
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h₁
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h₂
        by_cases hij : i = j
        · subst hij; exact (s.isPart_part i).pairwiseDisjoint hi hj hne
        · exact (s.disj_layer hij).mono
            ((s.isPart_part i).subset_of_mem hi) ((s.isPart_part j).subset_of_mem hj)
    · ext x; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      rcases (s.union_YU ▸ Set.mem_univ x : x ∈ s.Y ∪ s.U) with hxY | hxU
      · obtain ⟨B, hB, hxB⟩ := hFn_part.exists_mem_of_mem hxY
        exact ⟨B, Or.inl hB, hxB⟩
      · rw [s.u_eq, Set.mem_iUnion] at hxU
        obtain ⟨i, hxi⟩ := hxU
        obtain ⟨B, hB, hxB⟩ := (s.isPart_part i).exists_mem_of_mem hxi
        exact ⟨B, Or.inr (Set.mem_iUnion.mpr ⟨i, hB⟩), hxB⟩
  have hQref : IsPartitionRefinement Q P₁ :=
    (isPartitionRefinement_iff_forall_subset hQpart hP₁part).mpr hQsubP₁
  have hQtuned : IsRTuned R Q := by
    intro B₁ hB₁ B₂ hB₂ ⟨a, haB₁, b, hbB₂, hab⟩ c hcB₁
    rcases hB₁ with h₁ | h₁ <;> rcases hB₂ with h₂ | h₂
    · exact hFn_tuned B₁ h₁ B₂ h₂ ⟨a, haB₁, b, hbB₂, hab⟩ c hcB₁
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h₂
      obtain ⟨A, hAP, hB₁A⟩ := hFn_subP B₁ h₁
      exact s.tunedWrt_P i A hAP B₂ hi ⟨a, hB₁A haB₁, b, hbB₂, hab⟩ c (hB₁A hcB₁)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h₁
      exact False.elim (Set.disjoint_left.mp (s.disj_diam_Y i)
        ((s.isPart_part i).subset_of_mem hi haB₁) ⟨b, hFn_part.subset_of_mem h₂ hbB₂, hab⟩)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h₁
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h₂
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact False.elim (Set.disjoint_left.mp (s.disj_diam_gt i j hij)
          ((s.isPart_part i).subset_of_mem hi haB₁)
          ⟨b, (s.isPart_part j).subset_of_mem hj hbB₂, hab⟩)
      · exact s.tuned_part i B₁ hi B₂ hj ⟨a, haB₁, b, hbB₂, hab⟩ c hcB₁
      · exact s.tunedWrt_lt j i hji B₁ hi B₂ hj ⟨a, haB₁, b, hbB₂, hab⟩ c hcB₁
  exact ⟨Q, hQfin, hQpart, hQV, hQref, hQtuned⟩

private def initTuningIter (V : GeneralFrame R) (P₁ : Set (Set X))
    (hP₁fin : P₁.Finite) (hP₁part : IsSetPartition P₁ Set.univ)
    (hP₁V : ∀ A ∈ P₁, V.MemSet A) : TuningIter V P₁ 0 where
  Y := Set.univ
  U := ∅
  P := P₁
  layer := Fin.elim0
  part := Fin.elim0
  disj_YU := disjoint_bot_right
  union_YU := Set.union_empty Set.univ
  mem_U := V.empty_memSet
  fin_P := hP₁fin
  part_P := hP₁part
  mem_P := hP₁V
  sub_P₁_P A hA := ⟨A, hA, Set.Subset.rfl⟩
  u_eq := by simp
  mem_layer i := Fin.elim0 i
  ne_layer i := Fin.elim0 i
  disj_layer i := Fin.elim0 i
  y_sub_diam_last _ hk := by omega
  succ_le_diam i := Fin.elim0 i
  disj_diam_Y i := Fin.elim0 i
  disj_diam_gt i := Fin.elim0 i
  fin_part i := Fin.elim0 i
  isPart_part i := Fin.elim0 i
  mem_part i := Fin.elim0 i
  sub_P₁_part i := Fin.elim0 i
  tuned_part i := Fin.elim0 i
  tunedWrt_lt i := Fin.elim0 i
  tunedWrt_P i := Fin.elim0 i

private noncomputable def nextTuningIter [IsTrans X R] {V : GeneralFrame R}
    {P₁ : Set (Set X)} {n : ℕ} (s : TuningIter V P₁ n)
    (hnot : stepTop R s.Y s.U s.P ≠ s.Y) : TuningIter V P₁ (n + 1) := by
  let Tn := stepTop R s.Y s.U s.P
  have hTn_sub_Y : Tn ⊆ s.Y := Set.inter_subset_left
  have hClaims := stepTop_claims (R := R) s.disj_YU s.union_YU s.fin_P s.part_P
  have hTn_disj_rem := hClaims.1
  have hrem_sub_diam := hClaims.2
  have hTn_ne : Tn.Nonempty := by
    have hY_rem_ne : (s.Y \ Tn).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      refine hnot (Set.Subset.antisymm hTn_sub_Y fun x hx ↦ ?_)
      by_contra hxTn
      exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx, hxTn⟩
    obtain ⟨x_rem, hx_rem⟩ := hY_rem_ne
    obtain ⟨x_tn, hx_tn, _⟩ := hrem_sub_diam hx_rem
    exact ⟨x_tn, hx_tn⟩
  have hYV : V.MemSet s.Y := s.part_P.sUnion_eq ▸ V.sUnion_memSet s.fin_P s.mem_P
  have hTnV : V.MemSet Tn := stepTop_memSet V hYV s.mem_U s.fin_P s.mem_P
  have hexFn := exists_tuned_partition_on_stepTop V s.disj_YU s.union_YU s.mem_U s.fin_P s.part_P
    s.mem_P
  let Fn := Classical.choose hexFn
  have hFn_spec := Classical.choose_spec hexFn
  let Y' := s.Y \ Tn
  let U' := s.U ∪ Tn
  let Prem : Set (Set X) := {B : Set X | B.Nonempty ∧ ∃ A ∈ s.P, B = A ∩ Y'}
  have hY'V : V.MemSet Y' := V.sdiff_memSet hYV hTnV
  have hPrem_fin : Prem.Finite := by
    refine (s.fin_P.image (· ∩ Y')).subset ?_
    rintro B ⟨_, A, hA, rfl⟩; exact ⟨A, hA, rfl⟩
  have hPrem_V : ∀ B ∈ Prem, V.MemSet B := by
    rintro B ⟨_, A, hA, rfl⟩; exact V.inter_memSet (s.mem_P A hA) hY'V
  have hPrem_part : IsSetPartition Prem Y' := by
    refine ⟨fun hB ↦ hB.1, ?_, ?_⟩
    · rintro B₁ ⟨_, A₁, hA₁, rfl⟩ B₂ ⟨_, A₂, hA₂, rfl⟩ hne
      exact (s.part_P.pairwiseDisjoint hA₁ hA₂ fun h ↦ hne (by subst h; rfl)).mono
        Set.inter_subset_left Set.inter_subset_left
    · ext x; simp only [Set.mem_sUnion, Prem, Set.mem_ofPred_eq]
      refine ⟨fun ⟨_, ⟨_, _, _, rfl⟩, hx⟩ ↦ hx.2, fun hxY' ↦ ?_⟩
      obtain ⟨A, hAP, hxA⟩ := s.part_P.exists_mem_of_mem hxY'.1
      exact ⟨A ∩ Y', ⟨⟨x, hxA, hxY'⟩, A, hAP, rfl⟩, hxA, hxY'⟩
  have hexP' := exists_refinement_isRTunedWrt_aux V hPrem_fin hFn_spec.1
    (hPrem_part.sUnion_eq.symm ▸ hPrem_part) hPrem_V hFn_spec.2.2.1
  let P' := Classical.choose hexP'
  have hP'_spec := Classical.choose_spec hexP'
  have hP'part : IsSetPartition P' Y' := hPrem_part.sUnion_eq ▸ hP'_spec.2.1
  have hP'_sub_Prem : ∀ B ∈ P', ∃ A ∈ s.P, B ⊆ A := by
    intro B hB
    obtain ⟨B₀, ⟨_, A, hAP, rfl⟩, hBB₀⟩ :=
      (isPartitionRefinement_iff_forall_subset hP'part hPrem_part).mp hP'_spec.2.2.2.1 B hB
    exact ⟨A, hAP, hBB₀.trans Set.inter_subset_left⟩
  have hP'_tuned_Fn : ∀ A ∈ P', ∀ C ∈ Fn, (∃ a ∈ A, ∃ c ∈ C, R a c) → ∀ a ∈ A, ∃ c ∈ C, R a c :=
    (isRTunedWrt_iff_block (hP'_spec.2.1.sUnion_eq.symm ▸ hP'_spec.2.1)).mp hP'_spec.2.2.2.2
  exact
    { Y := Y'
      U := U'
      P := P'
      layer := Fin.snoc s.layer Tn
      part := Fin.snoc s.part Fn
      disj_YU := by
        rw [Set.disjoint_left]
        rintro x ⟨hxY, hxNotTn⟩ (hxU | hxTn)
        · exact Set.disjoint_left.mp s.disj_YU hxY hxU
        · exact hxNotTn hxTn
      union_YU := by
        ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_univ, iff_true, Y', U']
        by_cases hxTn : x ∈ Tn
        · exact Or.inr (Or.inr hxTn)
        · exact (s.union_YU ▸ Set.mem_univ x).elim
            (fun hxY ↦ Or.inl ⟨hxY, hxTn⟩) (fun hxU ↦ Or.inr (Or.inl hxU))
      mem_U := V.union_memSet s.mem_U hTnV
      fin_P := hP'_spec.1
      part_P := hP'part
      mem_P := hP'_spec.2.2.1
      sub_P₁_P := fun B hB ↦ by
        obtain ⟨A, hAP, hBA⟩ := hP'_sub_Prem B hB
        obtain ⟨A₀, hA₀, hAA₀⟩ := s.sub_P₁_P A hAP
        exact ⟨A₀, hA₀, hBA.trans hAA₀⟩
      u_eq := by
        ext x
        simp only [U', s.u_eq, Set.mem_union, Set.mem_iUnion]
        refine ⟨?_, ?_⟩
        · rintro (⟨i, hi⟩ | hxTn)
          · exact ⟨Fin.castSucc i, by rw [Fin.snoc_castSucc]; exact hi⟩
          · exact ⟨Fin.last n, by rw [Fin.snoc_last]; exact hxTn⟩
        · rintro ⟨i, hi⟩
          induction i using Fin.lastCases with
          | cast i₀ => rw [Fin.snoc_castSucc] at hi; exact Or.inl ⟨i₀, hi⟩
          | last => rw [Fin.snoc_last] at hi; exact Or.inr hi
      mem_layer := fun i ↦ by
        induction i using Fin.lastCases with
        | cast i₀ => rw [Fin.snoc_castSucc]; exact s.mem_layer i₀
        | last => rw [Fin.snoc_last]; exact hTnV
      ne_layer := fun i ↦ by
        induction i using Fin.lastCases with
        | cast i₀ => rw [Fin.snoc_castSucc]; exact s.ne_layer i₀
        | last => rw [Fin.snoc_last]; exact hTn_ne
      disj_layer := fun i j hij ↦ by
        dsimp only [Function.onFun]
        induction i using Fin.lastCases with
        | cast i₀ =>
          induction j using Fin.lastCases with
          | cast j₀ =>
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact s.disj_layer fun h ↦ hij (congrArg Fin.castSucc h)
          | last =>
            rw [Fin.snoc_castSucc, Fin.snoc_last]
            exact s.disj_YU.symm.mono (s.u_eq ▸ Set.subset_iUnion s.layer i₀) hTn_sub_Y
        | last =>
          induction j using Fin.lastCases with
          | cast j₀ =>
            rw [Fin.snoc_last, Fin.snoc_castSucc]
            exact s.disj_YU.mono hTn_sub_Y (s.u_eq ▸ Set.subset_iUnion s.layer j₀)
          | last => exact False.elim (hij rfl)
      y_sub_diam_last := fun k hk ↦ by
        have hkn : n = k := Nat.succ.inj hk
        subst hkn
        rw [Fin.snoc_last]
        exact hrem_sub_diam
      succ_le_diam := fun i j hij ↦ by
        induction j using Fin.lastCases with
        | cast j₀ =>
          have hi_lt : i.1 < n := by
            have hj₀ : j₀.1 < n := j₀.2
            have : (Fin.castSucc j₀).1 = j₀.1 := Fin.val_castSucc j₀
            omega
          obtain ⟨i₀, rfl⟩ : ∃ i₀ : Fin n, i = Fin.castSucc i₀ := ⟨⟨i.1, hi_lt⟩, Fin.ext rfl⟩
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact s.succ_le_diam i₀ j₀ (by simpa [Fin.val_castSucc] using hij)
        | last =>
          cases n with
          | zero => simp at hij
          | succ k =>
            have hi_val : i.1 = k := by simp at hij; omega
            have hi_eq : i = Fin.castSucc (Fin.last k) := Fin.ext (by simp [hi_val])
            rw [hi_eq, Fin.snoc_last, Fin.snoc_castSucc]
            exact hTn_sub_Y.trans (s.y_sub_diam_last k rfl)
      disj_diam_Y := fun i ↦ by
        induction i using Fin.lastCases with
        | cast i₀ =>
          rw [Fin.snoc_castSucc]
          exact (s.disj_diam_Y i₀).mono_right (diamondRel_mono Set.sdiff_subset)
        | last =>
          rw [Fin.snoc_last]
          exact hTn_disj_rem
      disj_diam_gt := fun i j hij ↦ by
        induction j using Fin.lastCases with
        | cast j₀ =>
          have hi_lt : i.1 < n := lt_trans hij j₀.2
          obtain ⟨i₀, rfl⟩ : ∃ i₀ : Fin n, i = Fin.castSucc i₀ := ⟨⟨i.1, hi_lt⟩, Fin.ext rfl⟩
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact s.disj_diam_gt i₀ j₀ (by simpa [Fin.castSucc_lt_castSucc_iff] using hij)
        | last =>
          have hi_lt : i.1 < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2)
            (Fin.val_ne_of_ne (ne_of_lt hij))
          obtain ⟨i₀, rfl⟩ : ∃ i₀ : Fin n, i = Fin.castSucc i₀ := ⟨⟨i.1, hi_lt⟩, Fin.ext rfl⟩
          rw [Fin.snoc_castSucc, Fin.snoc_last]
          exact (s.disj_diam_Y i₀).mono_right (diamondRel_mono hTn_sub_Y)
      fin_part := fun i ↦ by
        induction i using Fin.lastCases with
        | cast i₀ => rw [Fin.snoc_castSucc]; exact s.fin_part i₀
        | last => rw [Fin.snoc_last]; exact hFn_spec.1
      isPart_part := fun i ↦ by
        induction i using Fin.lastCases with
        | cast i₀ => rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact s.isPart_part i₀
        | last => rw [Fin.snoc_last, Fin.snoc_last]; exact hFn_spec.2.1
      mem_part := fun i ↦ by
        induction i using Fin.lastCases with
        | cast i₀ => rw [Fin.snoc_castSucc]; exact s.mem_part i₀
        | last => rw [Fin.snoc_last]; exact hFn_spec.2.2.1
      sub_P₁_part := fun i ↦ by
        induction i using Fin.lastCases with
        | cast i₀ => rw [Fin.snoc_castSucc]; exact s.sub_P₁_part i₀
        | last =>
          rw [Fin.snoc_last]
          intro B hB
          obtain ⟨A, hAP, hBA⟩ := hFn_spec.2.2.2.1 B hB
          obtain ⟨A₀, hA₀, hAA₀⟩ := s.sub_P₁_P A hAP
          exact ⟨A₀, hA₀, hBA.trans hAA₀⟩
      tuned_part := fun i ↦ by
        induction i using Fin.lastCases with
        | cast i₀ => rw [Fin.snoc_castSucc]; exact s.tuned_part i₀
        | last => rw [Fin.snoc_last]; exact hFn_spec.2.2.2.2
      tunedWrt_lt := fun i j hij ↦ by
        induction j using Fin.lastCases with
        | cast j₀ =>
          have hi_lt : i.1 < n := lt_trans hij j₀.2
          obtain ⟨i₀, rfl⟩ : ∃ i₀ : Fin n, i = Fin.castSucc i₀ := ⟨⟨i.1, hi_lt⟩, Fin.ext rfl⟩
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact s.tunedWrt_lt i₀ j₀ (by simpa [Fin.castSucc_lt_castSucc_iff] using hij)
        | last =>
          have hi_lt : i.1 < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2)
            (Fin.val_ne_of_ne (ne_of_lt hij))
          obtain ⟨i₀, rfl⟩ : ∃ i₀ : Fin n, i = Fin.castSucc i₀ := ⟨⟨i.1, hi_lt⟩, Fin.ext rfl⟩
          rw [Fin.snoc_last, Fin.snoc_castSucc]
          intro B hB C hC ⟨b, hbB, c, hcC, hbc⟩ b' hb'B
          obtain ⟨A, hAP, hBA⟩ := hFn_spec.2.2.2.1 B hB
          exact s.tunedWrt_P i₀ A hAP C hC ⟨b, hBA hbB, c, hcC, hbc⟩ b' (hBA hb'B)
      tunedWrt_P := fun i ↦ by
        induction i using Fin.lastCases with
        | cast i₀ =>
          rw [Fin.snoc_castSucc]
          intro B hB C hC ⟨a, haB, c, hcC, hac⟩ a' ha'B
          obtain ⟨A, hAP, hBA⟩ := hP'_sub_Prem B hB
          exact s.tunedWrt_P i₀ A hAP C hC ⟨a, hBA haB, c, hcC, hac⟩ a' (hBA ha'B)
        | last =>
          rw [Fin.snoc_last]
          exact hP'_tuned_Fn }

private lemma nextTuningIter_layer_castSucc [IsTrans X R] {V : GeneralFrame R}
    {P₁ : Set (Set X)} {n : ℕ} (s : TuningIter V P₁ n)
    (hnot : stepTop R s.Y s.U s.P ≠ s.Y) (i : Fin n) :
    (nextTuningIter s hnot).layer (Fin.castSucc i) = s.layer i := by
  dsimp only [nextTuningIter]
  exact Fin.snoc_castSucc ..

/-- On a transitive frame $(X, R)$, if the dual modal algebra of a general frame $V$ contains no
infinite descending $\Diamond$-tower, then $(X, R, V)$ is tunable. -/
theorem isTunable_of_not_hasInfiniteDiamondTower [IsTrans X R] (V : GeneralFrame R)
    (hNoTower : ¬ HasInfiniteDiamondTower V) : V.IsTunable := by
  intro P₁ hP₁fin hP₁part hP₁V
  by_contra hNoRef
  have hNonTerm : ∀ {n : ℕ} (s : TuningIter V P₁ n), stepTop R s.Y s.U s.P ≠ s.Y :=
    fun s hterm ↦ hNoRef (complete_tuning_of_stepTop_eq hP₁part s hterm)
  let seq : ∀ n : ℕ, TuningIter V P₁ n :=
    Nat.rec (initTuningIter V P₁ hP₁fin hP₁part hP₁V)
      fun _ s ↦ nextTuningIter s (hNonTerm s)
  have hlayer_le : ∀ {m n : ℕ} (hmn : m < n) (i : Fin m),
      (seq n).layer ⟨i.1, lt_trans i.2 hmn⟩ = (seq m).layer i := by
    intro m n hmn i
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    suffices ∀ (k : ℕ) (h : m < m + k + 1),
        (seq (m + k + 1)).layer ⟨i.1, lt_trans i.2 h⟩ = (seq m).layer i from this k hmn
    intro k h
    induction k with
    | zero => exact nextTuningIter_layer_castSucc (seq m) (hNonTerm (seq m)) i
    | succ k ih =>
      exact (nextTuningIter_layer_castSucc (seq (m + k + 1))
        (hNonTerm (seq (m + k + 1))) ⟨i.1, by omega⟩).trans (ih (by omega))
  let T_set : ℕ → Set X := fun i ↦ (seq (i + 1)).layer (Fin.last i)
  have hT_mem : ∀ i : ℕ, V.MemSet (T_set i) := fun i ↦ (seq (i + 1)).mem_layer (Fin.last i)
  let T : ℕ → V := fun i ↦ ⟨ComplexAlgebra.ofSet (R := R) (T_set i), hT_mem i⟩
  have hT_in_later : ∀ {i n : ℕ} (hin : i < n), (seq n).layer ⟨i, hin⟩ = T_set i := by
    intro i n hin
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hin) with rfl | hlt
    · rfl
    · exact hlayer_le hlt (Fin.last i)
  refine hNoTower ⟨T, ?_⟩
  refine
    { ne_bot := fun i hbot ↦ by
        obtain ⟨x, hx⟩ := (seq (i + 1)).ne_layer (Fin.last i)
        have hbot' : ComplexAlgebra.ofSet (R := R) (T_set i) = ⊥ := congrArg Subtype.val hbot
        have hemp : T_set i = ∅ := ComplexAlgebra.ofSet.injective hbot'
        change x ∈ T_set i at hx
        rw [hemp] at hx
        exact hx
      pairwise_disjoint := fun i j hij ↦ by
        let N := max i j + 1
        have hiN : i < N := by omega
        have hjN : j < N := by omega
        have hdisj_set : Disjoint (T_set i) (T_set j) := by
          rw [← hT_in_later hiN, ← hT_in_later hjN]
          exact (seq N).disj_layer fun h ↦ hij (Fin.mk.inj h)
        change Disjoint (T i) (T j)
        rw [disjoint_iff]
        apply Subtype.ext
        rw [ModalAlgebra.Subalgebra.coe_inf, ModalAlgebra.Subalgebra.coe_bot,
          ← ComplexAlgebra.ofSet_inter, Set.disjoint_iff_inter_eq_empty.mp hdisj_set,
          ComplexAlgebra.ofSet_bot]
      succ_le_diamond := fun i ↦ by
        have hsub : T_set (i + 1) ⊆ diamondRel R (T_set i) := by
          have h1 := hT_in_later (Nat.lt_succ_of_lt (Nat.lt_succ_self i))
          have h2 : (seq (i + 2)).layer (Fin.last (i + 1)) = T_set (i + 1) := rfl
          rw [← h1, ← h2]
          exact (seq (i + 2)).succ_le_diam ⟨i, by omega⟩ (Fin.last (i + 1)) rfl
        change ComplexAlgebra.ofSet (R := R) (T_set (i + 1)) ≤
          (ModalAlgebra.diamond (T i) : V).1
        rw [ModalAlgebra.Subalgebra.coe_diamond, show (T i : ComplexAlgebra R) =
          ComplexAlgebra.ofSet (T_set i) from rfl, ComplexAlgebra.diamond_ofSet,
          ComplexAlgebra.ofSet_le_ofSet]
        exact hsub
      disjoint_diamond_succ := fun i ↦ by
        have hdisj_set : Disjoint (T_set i) (diamondRel R (T_set (i + 1))) := by
          have h1 := hT_in_later (Nat.lt_succ_of_lt (Nat.lt_succ_self i))
          have h2 : (seq (i + 2)).layer (Fin.last (i + 1)) = T_set (i + 1) := rfl
          rw [← h1, ← h2]
          exact (seq (i + 2)).disj_diam_gt ⟨i, by omega⟩ (Fin.last (i + 1))
            (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
        rw [disjoint_iff]
        apply Subtype.ext
        rw [ModalAlgebra.Subalgebra.coe_inf, ModalAlgebra.Subalgebra.coe_bot,
          ModalAlgebra.Subalgebra.coe_diamond,
          show (T i : ComplexAlgebra R) = ComplexAlgebra.ofSet (T_set i) from rfl,
          show (T (i + 1) : ComplexAlgebra R) = ComplexAlgebra.ofSet (T_set (i + 1)) from rfl,
          ComplexAlgebra.diamond_ofSet, ← ComplexAlgebra.ofSet_inter,
          Set.disjoint_iff_inter_eq_empty.mp hdisj_set, ComplexAlgebra.ofSet_bot] }

/-- Let $(V, \Diamond)$ be a $K4$ modal algebra. If $(V, \Diamond)$ does not contain an infinite
descending $\Diamond$-tower, then $(V, \Diamond)$ is locally finite. -/
theorem isLocallyFinite_of_not_hasInfiniteDiamondTower (α : Type*) [ModalAlgebra α] [IsK4 α]
    (h : ¬ HasInfiniteDiamondTower α) : IsLocallyFinite α := by
  rw [(stoneGeneralFrameEquiv α).isLocallyFinite_iff,
    GeneralFrame.isLocallyFinite_iff_isTunable]
  refine isTunable_of_not_hasInfiniteDiamondTower (canonicalGeneralFrame α) ?_
  rwa [← (hasInfiniteDiamondTower_iff_of_modalEquiv (stoneGeneralFrameEquiv α))]

end Theorem34

end Papers.arxiv_2606_02941
