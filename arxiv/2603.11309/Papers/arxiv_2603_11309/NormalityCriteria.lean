module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexa Gopaulsingh, "When are Two Subgroups
   Independent?", arXiv:2603.11309 (v2), https://arxiv.org/abs/2603.11309v2. Original paper
   copyright (c) 2026 Alexa Gopaulsingh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2603_11309.Separation

/-!
# Normality, Commutativity, Order, and Conjugacy Criteria

Formalizes the second half of Section 2.2 (lines 327–584) of Alexa Gopaulsingh,
*When are Two Subgroups Independent?* (`arXiv:2603.11309v2`,
`When_are_Two_Subgroups_Independent.tex`), covering normal
subgroups in the join, elementwise commutativity equivalences, the hereditary independence theorem
for subgroups of disjoint normal-in-join subgroups, the asymmetry obstruction, the
order-divisibility test and Remark 1 on commuting finite-order elements, and the conjugacy-class
preservation test.

## Main declarations

- `Papers.arxiv_2603_11309.separated_of_disjoint_normal_in_join`:
  almost disjoint subgroups normal in their join are mutually separated.
- `list_prod_fst_and_snd_eq_one_of_normal_in_join`: factor cancellation in alternating relations
  for normal-in-join
  almost disjoint subgroups.
- `Papers.arxiv_2603_11309.commute_of_normal_disjoint`: almost disjoint normal subgroups commute
  elementwise.
- `Papers.arxiv_2603_11309.normal_in_join_of_commute`: elementwise commuting subgroups are
  normal in their join.
- `Papers.arxiv_2603_11309.normal_in_join_iff_commute`:
  characterization of normality in the join via elementwise commutativity.
- `Papers.arxiv_2603_11309.isIndependent_of_normal_disjoint`:
  almost disjoint subgroups normal in their join are independent.
- `Papers.arxiv_2603_11309.isIndependent_of_commGroup_disjoint`: almost disjoint subgroups of an
  abelian group are independent.
- `Papers.arxiv_2603_11309.isIndependent_of_disjoint_commute`:
  almost disjoint elementwise-commuting subgroups are independent.
- `Papers.arxiv_2603_11309.subgroups_normal_and_isIndependent_of_normal_disjoint`:
  subgroups of disjoint normal-in-join subgroups remain normal in their own join and independent.
- `Papers.arxiv_2603_11309.not_isIndependent_of_normal_and_not_normal`:
  if `A` is normal in `A ⊔ B` and `B` is not, then `A` and `B` are not independent.
- `Papers.arxiv_2603_11309.not_isIndependent_of_orderOf_not_dvd`,
  `Papers.arxiv_2603_11309.orderOf_dvd_orderOf_mul_of_commute_of_disjoint` (Remark 1):
  order-divisibility obstruction for non-independence and commuting finite-order behavior.
- `Papers.arxiv_2603_11309.isConj_in_subgroup_of_isSeparatedFrom`,
  `Papers.arxiv_2603_11309.isConj_classes_preserved_of_isIndependent`:
  separation and independence prevent conjugacy-class merging inside `A ⊔ B`.

## Source correspondence

- `When_are_Two_Subgroups_Independent.tex`, Section 2.2:
  - Lemma `\label{normalLemma1}` (lines 327–336): `separated_of_disjoint_normal_in_join`.
  - Corollary `\label{normalLemma2}` (lines 338–345):
    `list_prod_fst_and_snd_eq_one_of_normal_in_join`.
  - Proposition `\label{normal-subgroups-and-commuting-elements-1}` (lines 353–359):
    `commute_of_normal_disjoint`.
  - Proposition `\label{normal-subgroups-and-commuting-elements-2}` (lines 363–369):
    `normal_in_join_of_commute`.
  - Lemma `\label{normalsCommute}` (lines 373–380): `normal_in_join_iff_commute`.
  - Theorem `\label{normalTheorem}` (lines 384–389): `isIndependent_of_normal_disjoint`.
  - Unlabelled Corollary (lines 391–397): `isIndependent_of_commGroup_disjoint`.
  - Theorem `\label{normalsC}` (lines 410–418): `isIndependent_of_disjoint_commute`.
  - Unlabelled Proposition (lines 424–430):
    `subgroups_normal_and_isIndependent_of_normal_disjoint`.
  - Theorem `\label{ppp}` (lines 435–443): `not_isIndependent_of_normal_and_not_normal`.
  - Proposition `\label{OrderTheorem}` (lines 485–508):
    `not_isIndependent_of_orderOf_not_dvd`.
  - Remark 1 (line 517): `orderOf_dvd_orderOf_mul_of_commute_of_disjoint`.
  - Lemma `\label{ConjLemma}` (lines 529–549): `isConj_in_subgroup_of_isSeparatedFrom`.
  - Theorem `\label{ConjCheck}` (lines 556–569): `isConj_classes_preserved_of_isIndependent`.

## Formalization Notes

See `Papers/arxiv_2603_11309/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2603_11309/ErrataCounterexamples.lean` regarding the setwise-permutability claim
(lines 521–523) and the missing disjointness hypothesis in Remark 1 (line 517).
-/

public section

namespace Papers.arxiv_2603_11309

open Subgroup

variable {G : Type*} [Group G]

section NormalityAndCommuting

/-- If `A` and `B` are almost disjoint and both are normal in `A ⊔ B`, then `A` is `B`-separated
and `B` is `A`-separated. -/
theorem separated_of_disjoint_normal_in_join {A B : Subgroup G} (hdisj : A ⊓ B = ⊥)
    (hNA : (A.subgroupOf (A ⊔ B)).Normal) (hNB : (B.subgroupOf (A ⊔ B)).Normal) :
    IsSeparatedFrom A B ∧ IsSeparatedFrom B A := by
  have hncB : normalClosureOfIn B (A ⊔ B) = B.subgroupOf (A ⊔ B) :=
    normalClosureOfIn_eq_subgroupOf B (A ⊔ B) hNB
  have hncA : normalClosureOfIn A (A ⊔ B) = A.subgroupOf (A ⊔ B) :=
    normalClosureOfIn_eq_subgroupOf A (A ⊔ B) hNA
  have hdisj' : A.subgroupOf (A ⊔ B) ⊓ B.subgroupOf (A ⊔ B) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x, _⟩ ⟨hxA, hxB⟩
    have hx1 : x ∈ A ⊓ B := ⟨hxA, hxB⟩
    rw [hdisj, mem_bot] at hx1
    exact Subtype.ext hx1
  refine ⟨?_, ?_⟩
  · rw [isSeparatedFrom_iff, hncB]
    exact hdisj'
  · rw [← inf_normalClosureOfIn_left_eq_bot_iff A B, hncA, inf_comm]
    exact hdisj'

/-- If `A` and `B` are almost disjoint and normal in `A ⊔ B`, then every alternating product
`∏ (aᵢ * bᵢ) = 1` satisfies `∏ aᵢ = 1` and `∏ bᵢ = 1`. -/
theorem list_prod_fst_and_snd_eq_one_of_normal_in_join {A B : Subgroup G} (hdisj : A ⊓ B = ⊥)
    (hNA : (A.subgroupOf (A ⊔ B)).Normal) (hNB : (B.subgroupOf (A ⊔ B)).Normal)
    (l : List (A × B)) (hl : (l.map fun p ↦ (p.1 : G) * (p.2 : G)).prod = 1) :
    (l.map Prod.fst).prod = 1 ∧ (l.map Prod.snd).prod = 1 := by
  obtain ⟨hAB, hBA⟩ := separated_of_disjoint_normal_in_join hdisj hNA hNB
  exact list_prod_fst_and_snd_eq_one_of_separated hAB hBA l hl

/-- Almost disjoint normal subgroups of a group commute elementwise. -/
theorem commute_of_normal_disjoint {A B : Subgroup G} (hNA : A.Normal) (hNB : B.Normal)
    (hdisj : A ⊓ B = ⊥) {a b : G} (ha : a ∈ A) (hb : b ∈ B) : a * b = b * a :=
  (Subgroup.commute_of_normal_of_disjoint A B hNA hNB (disjoint_iff.mpr hdisj) a b ha hb).eq

/-- If every element of `A` commutes with every element of `B`, then both `A` and `B` are normal
subgroups of `A ⊔ B`. -/
theorem normal_in_join_of_commute {A B : Subgroup G}
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    (A.subgroupOf (A ⊔ B)).Normal ∧ (B.subgroupOf (A ⊔ B)).Normal := by
  have hnorm_left : ∀ {X Y : Subgroup G}, (∀ x ∈ X, ∀ y ∈ Y, x * y = y * x) →
      (X.subgroupOf (X ⊔ Y)).Normal := by
    intro X Y hxy
    refine ⟨fun a ha ⟨g, hg⟩ ↦ ?_⟩
    change g * a.1 * g⁻¹ ∈ X
    have hconj : ∀ z ∈ X ⊔ Y, ∀ x ∈ X, z * x * z⁻¹ ∈ X ∧ z⁻¹ * x * z ∈ X := by
      intro z hz
      rw [sup_eq_closure] at hz
      induction hz using Subgroup.closure_induction with
      | mem u hu =>
        intro x hx
        rcases hu with huX | huY
        · exact ⟨X.mul_mem (X.mul_mem huX hx) (X.inv_mem huX),
            X.mul_mem (X.mul_mem (X.inv_mem huX) hx) huX⟩
        · have hux : u * x * u⁻¹ = x := by
            rw [← hxy x hx u huY, mul_assoc, mul_inv_cancel, mul_one]
          have hxu : u⁻¹ * x * u = x := by
            calc u⁻¹ * x * u = u⁻¹ * (x * u) := mul_assoc _ _ _
              _ = u⁻¹ * (u * x) := by rw [hxy x hx u huY]
              _ = (u⁻¹ * u) * x := (mul_assoc _ _ _).symm
              _ = x := by simp
          exact ⟨hux.symm ▸ hx, hxu.symm ▸ hx⟩
      | one => intro x hx; simpa using hx
      | mul u v _ _ ihu ihv =>
        intro x hx
        refine ⟨?_, ?_⟩
        · have hv := (ihv x hx).1
          have huv := (ihu (v * x * v⁻¹) hv).1
          simpa [mul_assoc] using huv
        · have hu := (ihu x hx).2
          have hvu := (ihv (u⁻¹ * x * u) hu).2
          simpa [mul_assoc] using hvu
      | inv u _ ihu =>
        intro x hx
        simpa using And.symm (ihu x hx)
    exact (hconj g hg a.1 ha).1
  refine ⟨hnorm_left hcomm, ?_⟩
  have hB := hnorm_left (fun b hb a ha ↦ (hcomm a ha b hb).symm)
  refine ⟨fun b hb ⟨g, hg⟩ ↦ ?_⟩
  exact hB.conj_mem ⟨b.1, sup_comm A B ▸ b.2⟩ hb ⟨g, sup_comm A B ▸ hg⟩

/-- Almost disjoint subgroups `A` and `B` are both normal in `A ⊔ B` if and only if their elements
commute pairwise. -/
theorem normal_in_join_iff_commute {A B : Subgroup G} (hdisj : A ⊓ B = ⊥) :
    ((A.subgroupOf (A ⊔ B)).Normal ∧ (B.subgroupOf (A ⊔ B)).Normal) ↔
      ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := by
  refine ⟨fun ⟨hNA, hNB⟩ a ha b hb ↦ ?_, normal_in_join_of_commute⟩
  have hdisj' : Disjoint (A.subgroupOf (A ⊔ B)) (B.subgroupOf (A ⊔ B)) := by
    rw [disjoint_iff, eq_bot_iff]
    rintro ⟨x, _⟩ ⟨hxA, hxB⟩
    have hx1 : x ∈ A ⊓ B := ⟨hxA, hxB⟩
    rw [hdisj, mem_bot] at hx1
    exact Subtype.ext hx1
  have hc := Subgroup.commute_of_normal_of_disjoint (A.subgroupOf (A ⊔ B))
    (B.subgroupOf (A ⊔ B)) hNA hNB hdisj'
    (⟨a, (le_sup_left : A ≤ A ⊔ B) ha⟩)
    (⟨b, (le_sup_right : B ≤ A ⊔ B) hb⟩) ha hb
  exact congrArg Subtype.val hc.eq

/-- Almost disjoint subgroups that are both normal in their join are independent. -/
theorem isIndependent_of_normal_disjoint {A B : Subgroup G} (hdisj : A ⊓ B = ⊥)
    (hNA : (A.subgroupOf (A ⊔ B)).Normal) (hNB : (B.subgroupOf (A ⊔ B)).Normal) :
    IsIndependent A B := by
  have hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a :=
    (normal_in_join_iff_commute hdisj).mp ⟨hNA, hNB⟩
  rw [isIndependent_iff]
  intro α β
  rw [isJoinCompatible_iff_forall_list_prod_eq_one]
  intro l hl
  obtain ⟨hA1, hB1⟩ := list_prod_fst_and_snd_eq_one_of_normal_in_join hdisj hNA hNB l hl
  have hsplit : ∀ (m : List (A × B)),
      (m.map fun p ↦ ((α p.1 : A) : G) * ((β p.2 : B) : G)).prod =
        (m.map fun p ↦ ((α p.1 : A) : G)).prod *
        (m.map fun p ↦ ((β p.2 : B) : G)).prod := by
    intro m
    induction m with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [ih]
      have hcomm_list : ∀ (b : G) (lA : List G),
          (∀ a ∈ lA, a * b = b * a) → lA.prod * b = b * lA.prod := by
        intro b lA hlA
        induction lA with
        | nil => simp
        | cons x xs ihxs =>
          simp only [List.prod_cons]
          have hxb : x * b = b * x := hlA x (by simp)
          have hxsb : xs.prod * b = b * xs.prod := ihxs (fun y hy ↦ hlA y (by simp [hy]))
          calc x * xs.prod * b = x * (xs.prod * b) := mul_assoc _ _ _
            _ = x * (b * xs.prod) := by rw [hxsb]
            _ = (x * b) * xs.prod := (mul_assoc _ _ _).symm
            _ = (b * x) * xs.prod := by rw [hxb]
            _ = b * (x * xs.prod) := mul_assoc _ _ _
      have hcb : (ps.map fun q ↦ ((α q.1 : A) : G)).prod * ((β p.2 : B) : G) =
          ((β p.2 : B) : G) * (ps.map fun q ↦ ((α q.1 : A) : G)).prod := by
        apply hcomm_list
        intro a ha
        rw [List.mem_map] at ha
        rcases ha with ⟨q, _, rfl⟩
        exact hcomm _ (α q.1).2 _ (β p.2).2
      calc ((α p.1 : A) : G) * ((β p.2 : B) : G) *
              ((ps.map fun q ↦ ((α q.1 : A) : G)).prod *
                (ps.map fun q ↦ ((β q.2 : B) : G)).prod)
          = ((α p.1 : A) : G) * (((β p.2 : B) : G) *
              (ps.map fun q ↦ ((α q.1 : A) : G)).prod) *
                (ps.map fun q ↦ ((β q.2 : B) : G)).prod := by simp [mul_assoc]
        _ = ((α p.1 : A) : G) * ((ps.map fun q ↦ ((α q.1 : A) : G)).prod *
              ((β p.2 : B) : G)) * (ps.map fun q ↦ ((β q.2 : B) : G)).prod := by
              rw [← hcb]
        _ = (((α p.1 : A) : G) * (ps.map fun q ↦ ((α q.1 : A) : G)).prod) *
              (((β p.2 : B) : G) * (ps.map fun q ↦ ((β q.2 : B) : G)).prod) := by
              simp [mul_assoc]
  rw [hsplit l]
  have hcoeA : ∀ (m : List A), (m.map fun a : A ↦ ((α a : A) : G)).prod =
      ((α m.prod : A) : G) := by
    intro m
    induction m with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, Subgroup.coe_mul]
      rw [ih]
  have hcoeB : ∀ (m : List B), (m.map fun b : B ↦ ((β b : B) : G)).prod =
      ((β m.prod : B) : G) := by
    intro m
    induction m with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, Subgroup.coe_mul]
      rw [ih]
  have hαprod : (l.map fun p ↦ ((α p.1 : A) : G)).prod = 1 := by
    have hm : (l.map fun p ↦ ((α p.1 : A) : G)) =
        (l.map Prod.fst).map (fun a : A ↦ ((α a : A) : G)) := by
      simp [List.map_map, Function.comp_def]
    rw [hm, hcoeA, hA1, map_one, OneMemClass.coe_one]
  have hβprod : (l.map fun p ↦ ((β p.2 : B) : G)).prod = 1 := by
    have hm : (l.map fun p ↦ ((β p.2 : B) : G)) =
        (l.map Prod.snd).map (fun b : B ↦ ((β b : B) : G)) := by
      simp [List.map_map, Function.comp_def]
    rw [hm, hcoeB, hB1, map_one, OneMemClass.coe_one]
  rw [hαprod, hβprod, mul_one]

/-- Almost disjoint subgroups of an abelian group are independent. -/
theorem isIndependent_of_commGroup_disjoint {H : Type*} [CommGroup H] {A B : Subgroup H}
    (hdisj : A ⊓ B = ⊥) : IsIndependent A B := by
  obtain ⟨hNA, hNB⟩ :=
    normal_in_join_of_commute (G := H) (A := A) (B := B) (fun a _ b _ ↦ mul_comm a b)
  exact isIndependent_of_normal_disjoint hdisj hNA hNB

/-- Almost disjoint subgroups whose elements commute pairwise are independent. -/
theorem isIndependent_of_disjoint_commute {A B : Subgroup G} (hdisj : A ⊓ B = ⊥)
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) : IsIndependent A B := by
  obtain ⟨hNA, hNB⟩ := normal_in_join_of_commute hcomm
  exact isIndependent_of_normal_disjoint hdisj hNA hNB

/-- If `A` and `B` are almost disjoint and normal in `A ⊔ B`, then for any subgroups `A' ≤ A` and
`B' ≤ B`, `A'` and `B'` are normal in `A' ⊔ B'` and independent. -/
theorem subgroups_normal_and_isIndependent_of_normal_disjoint {A B A' B' : Subgroup G}
    (hdisj : A ⊓ B = ⊥) (hNA : (A.subgroupOf (A ⊔ B)).Normal)
    (hNB : (B.subgroupOf (A ⊔ B)).Normal) (hA' : A' ≤ A) (hB' : B' ≤ B) :
    (A'.subgroupOf (A' ⊔ B')).Normal ∧ (B'.subgroupOf (A' ⊔ B')).Normal ∧
      IsIndependent A' B' := by
  have hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a :=
    (normal_in_join_iff_commute hdisj).mp ⟨hNA, hNB⟩
  have hcomm' : ∀ a ∈ A', ∀ b ∈ B', a * b = b * a :=
    fun a ha b hb ↦ hcomm a (hA' ha) b (hB' hb)
  have hdisj' : A' ⊓ B' = ⊥ :=
    disjoint_iff.mp ((disjoint_iff.mpr hdisj).mono hA' hB')
  obtain ⟨hNA', hNB'⟩ := normal_in_join_of_commute hcomm'
  exact ⟨hNA', hNB', isIndependent_of_normal_disjoint hdisj' hNA' hNB'⟩

/-- If `A` is normal in `A ⊔ B` while `B` is not normal in `A ⊔ B`, then `A` and `B` are not
independent. -/
theorem not_isIndependent_of_normal_and_not_normal {A B : Subgroup G}
    (hNA : (A.subgroupOf (A ⊔ B)).Normal) (hNB : ¬ (B.subgroupOf (A ⊔ B)).Normal) :
    ¬ IsIndependent A B := by
  intro hind
  have hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := by
    intro a ha b hb
    rw [isIndependent_iff] at hind
    obtain ⟨γ, hA, hB⟩ := (isJoinCompatible_iff A B _ _).mp (hind (MonoidHom.id A) 1)
    have hconj_mem : b * a * b⁻¹ ∈ A :=
      hNA.conj_mem ⟨a, (le_sup_left : A ≤ A ⊔ B) ha⟩ ha ⟨b, (le_sup_right : B ≤ A ⊔ B) hb⟩
    have hγ1 : γ (⟨b, (le_sup_right : B ≤ A ⊔ B) hb⟩ : ↥(A ⊔ B)) = 1 := by
      have hinc : inclusion (le_sup_right : B ≤ A ⊔ B) ⟨b, hb⟩ =
          ⟨b, (le_sup_right : B ≤ A ⊔ B) hb⟩ := Subtype.ext rfl
      simpa [hinc] using DFunLike.congr_fun hB ⟨b, hb⟩
    have hγa : γ (⟨a, (le_sup_left : A ≤ A ⊔ B) ha⟩ : ↥(A ⊔ B)) =
        ⟨a, (le_sup_left : A ≤ A ⊔ B) ha⟩ := by
      have hinc : inclusion (le_sup_left : A ≤ A ⊔ B) ⟨a, ha⟩ =
          ⟨a, (le_sup_left : A ≤ A ⊔ B) ha⟩ := Subtype.ext rfl
      simpa [hinc] using DFunLike.congr_fun hA ⟨a, ha⟩
    have hγc : γ (⟨b * a * b⁻¹, (le_sup_left : A ≤ A ⊔ B) hconj_mem⟩ : ↥(A ⊔ B)) =
        ⟨b * a * b⁻¹, (le_sup_left : A ≤ A ⊔ B) hconj_mem⟩ := by
      have hinc : inclusion (le_sup_left : A ≤ A ⊔ B) ⟨b * a * b⁻¹, hconj_mem⟩ =
          ⟨b * a * b⁻¹, (le_sup_left : A ≤ A ⊔ B) hconj_mem⟩ := Subtype.ext rfl
      simpa [hinc] using DFunLike.congr_fun hA ⟨b * a * b⁻¹, hconj_mem⟩
    have hmul : (⟨b * a * b⁻¹, (le_sup_left : A ≤ A ⊔ B) hconj_mem⟩ : ↥(A ⊔ B)) =
        ⟨b, (le_sup_right : B ≤ A ⊔ B) hb⟩ * ⟨a, (le_sup_left : A ≤ A ⊔ B) ha⟩ *
          (⟨b, (le_sup_right : B ≤ A ⊔ B) hb⟩ : ↥(A ⊔ B))⁻¹ :=
      Subtype.ext rfl
    have hcalc : γ (⟨b * a * b⁻¹, (le_sup_left : A ≤ A ⊔ B) hconj_mem⟩ : ↥(A ⊔ B)) =
        ⟨a, (le_sup_left : A ≤ A ⊔ B) ha⟩ := by
      rw [hmul, map_mul, map_mul, map_inv, hγ1, hγa, inv_one, one_mul, mul_one]
    have heq := congrArg Subtype.val (hγc.symm.trans hcalc)
    change b * a * b⁻¹ = a at heq
    calc a * b = (b * a * b⁻¹) * b := by rw [heq]
      _ = b * a := by simp [mul_assoc]
  exact hNB (normal_in_join_of_commute hcomm).2

end NormalityAndCommuting

section OrderAndConjugacyTests

/-- If `a ∈ A` and `b ∈ B`, `a * b` has finite order, and `¬ orderOf a ∣ orderOf (a * b)`, then
`(id, 1)` is not compatible with `(A, B)`. -/
theorem not_isJoinCompatible_id_one_of_not_orderOf_dvd {A B : Subgroup G}
    {a b : G} (ha : a ∈ A) (hb : b ∈ B) (hfin : IsOfFinOrder (a * b))
    (hdvd : ¬ orderOf a ∣ orderOf (a * b)) :
    ¬ IsJoinCompatible A B (MonoidHom.id A) 1 := by
  rw [isJoinCompatible_iff]
  rintro ⟨γ, hA, hB⟩
  have hγa : γ (inclusion (le_sup_left : A ≤ A ⊔ B) ⟨a, ha⟩) =
      inclusion (le_sup_left : A ≤ A ⊔ B) ⟨a, ha⟩ := by
    simpa using DFunLike.congr_fun hA ⟨a, ha⟩
  have hγb : γ (inclusion (le_sup_right : B ≤ A ⊔ B) ⟨b, hb⟩) = 1 := by
    simpa using DFunLike.congr_fun hB ⟨b, hb⟩
  let x : ↥(A ⊔ B) := inclusion le_sup_left ⟨a, ha⟩ * inclusion le_sup_right ⟨b, hb⟩
  have hxpow : x ^ orderOf (a * b) = 1 := by
    apply Subtype.ext
    simp [x, pow_orderOf_eq_one]
  have hγx : γ x = inclusion le_sup_left ⟨a, ha⟩ := by
    simp [x, map_mul, hγa, hγb]
  have hapow : (inclusion (le_sup_left : A ≤ A ⊔ B) ⟨a, ha⟩) ^ orderOf (a * b) = 1 := by
    calc (inclusion (le_sup_left : A ≤ A ⊔ B) ⟨a, ha⟩) ^ orderOf (a * b)
        = (γ x) ^ orderOf (a * b) := by rw [hγx]
      _ = γ (x ^ orderOf (a * b)) := (map_pow γ x _).symm
      _ = γ 1 := by rw [hxpow]
      _ = 1 := map_one γ
  have hne0 : orderOf (a * b) ≠ 0 := hfin.orderOf_pos.ne'
  have hapowG : a ^ orderOf (a * b) = 1 := by
    simpa using congrArg (fun z : ↥(A ⊔ B) ↦ (z : G)) hapow
  have hdvd_pos : orderOf a ∣ orderOf (a * b) := orderOf_dvd_of_pow_eq_one hapowG
  exact hdvd (by simpa [hne0] using hdvd_pos)

/-- Order-divisibility test for non-independence: if `a ∈ A` and `b ∈ B`, `a * b` has finite
order, and either `¬ orderOf a ∣ orderOf (a * b)` or `¬ orderOf b ∣ orderOf (a * b)`, then `A` and
`B` are not independent (non-commutativity `a * b ≠ b * a` is not required for soundness). -/
theorem not_isIndependent_of_orderOf_not_dvd {A B : Subgroup G}
    {a b : G} (ha : a ∈ A) (hb : b ∈ B) (hfin : IsOfFinOrder (a * b))
    (hdvd : ¬ orderOf a ∣ orderOf (a * b) ∨ ¬ orderOf b ∣ orderOf (a * b)) :
    ¬ IsIndependent A B := by
  intro hind
  have hind' := (isIndependent_iff A B).mp hind
  rcases hdvd with hna | hnb
  · exact not_isJoinCompatible_id_one_of_not_orderOf_dvd ha hb hfin hna (hind' (MonoidHom.id A) 1)
  · have hord : orderOf (a * b) = orderOf (b * a) := by
      have hconj : MulAut.conj b (a * b) = b * a := by
        simp [MulAut.conj_apply, mul_assoc]
      rw [← hconj, (MulAut.conj b).orderOf_eq]
    have hfin' : IsOfFinOrder (b * a) := isOfFinOrder_iff_pow_eq_one.mpr <| by
      obtain ⟨n, hn, hnp⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
      refine ⟨n, hn, ?_⟩
      have hconj : MulAut.conj b (a * b) = b * a := by
        simp [MulAut.conj_apply, mul_assoc]
      rw [← hconj, ← map_pow, hnp, map_one]
    have hnb' : ¬ orderOf b ∣ orderOf (b * a) := hord ▸ hnb
    have hindBA := (isIndependent_iff B A).mp ((isIndependent_comm A B).mp hind)
    exact not_isJoinCompatible_id_one_of_not_orderOf_dvd hb ha hfin' hnb'
      (hindBA (MonoidHom.id B) 1)

/-- Commuting elements of finite order in almost disjoint subgroups `A` and `B` satisfy
`orderOf a ∣ orderOf (a * b)` and `orderOf b ∣ orderOf (a * b)`. -/
theorem orderOf_dvd_orderOf_mul_of_commute_of_disjoint {A B : Subgroup G} (hdisj : A ⊓ B = ⊥)
    {a b : G} (ha : a ∈ A) (hb : b ∈ B) (hcomm : a * b = b * a)
    (hfa : IsOfFinOrder a) (hfb : IsOfFinOrder b) :
    IsOfFinOrder (a * b) ∧ orderOf a ∣ orderOf (a * b) ∧ orderOf b ∣ orderOf (a * b) := by
  have hc : Commute a b := hcomm
  have hfin_ab : IsOfFinOrder (a * b) := isOfFinOrder_iff_pow_eq_one.mpr <| by
    obtain ⟨n, hn, hna⟩ := isOfFinOrder_iff_pow_eq_one.mp hfa
    obtain ⟨m, hm, hmb⟩ := isOfFinOrder_iff_pow_eq_one.mp hfb
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    rw [hc.mul_pow, pow_mul, hna, one_pow, one_mul, mul_comm n m, pow_mul, hmb, one_pow]
  have hab_pow : (a * b) ^ orderOf (a * b) = 1 := pow_orderOf_eq_one (a * b)
  rw [hc.mul_pow] at hab_pow
  have heq : a ^ orderOf (a * b) = (b ^ orderOf (a * b))⁻¹ :=
    eq_inv_of_mul_eq_one_left hab_pow
  have hmem : a ^ orderOf (a * b) ∈ A ⊓ B := by
    refine ⟨A.pow_mem ha _, ?_⟩
    rw [heq]
    exact B.inv_mem (B.pow_mem hb _)
  rw [hdisj, mem_bot] at hmem
  have hbp : b ^ orderOf (a * b) = 1 := by
    have hinv := congrArg Inv.inv hmem
    rw [heq, inv_inv, inv_one] at hinv
    exact hinv
  exact ⟨hfin_ab, orderOf_dvd_of_pow_eq_one hmem, orderOf_dvd_of_pow_eq_one hbp⟩

/-- If `A` is `B`-separated, then elements of `A` conjugate in `A ⊔ B` are already conjugate in
`A`, proved via the `(id, 1)` extension homomorphism. -/
theorem IsSeparatedFrom.isConj_of_isConj_inclusion {A B : Subgroup G}
    (hsep : IsSeparatedFrom A B) {a₁ a₂ : A}
    (hconj : IsConj (inclusion (le_sup_left : A ≤ A ⊔ B) a₁)
      (inclusion (le_sup_left : A ≤ A ⊔ B) a₂)) :
    IsConj a₁ a₂ := by
  obtain ⟨γ, hA, hB⟩ :=
    (isJoinCompatible_iff A B _ _).mp ((isSeparatedFrom_iff_isJoinCompatible_id_one A B).mp hsep)
  obtain ⟨z, hz⟩ := isConj_iff.mp hconj
  obtain ⟨lz, hlz⟩ := (mem_sup_iff_exists_list_prod A B z.1).mp z.2
  have hzJ : z = joinListEval A B (MonoidHom.id A) (MonoidHom.id B) lz := by
    apply Subtype.ext
    rw [coe_joinListEval]
    exact hlz.symm
  let c : A := (lz.map Prod.fst).prod
  have hγz : γ z = inclusion le_sup_left c := by
    rw [hzJ, joinExtension_eval_joinListEval hA hB]
    apply Subtype.ext
    rw [coe_joinListEval]
    have hm :
        (lz.map fun p : A × B ↦ (((MonoidHom.id A p.1 : A) : G) * (((1 : B →* B) p.2 : B) : G))) =
          (lz.map Prod.fst).map (fun a : A ↦ (a : G)) := by
      simp [List.map_map, Function.comp_def]
    rw [hm]
    clear hm
    induction lz with
    | nil => simp [c]
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons]
      simp [c]
  have hpush := congrArg γ hz
  rw [map_mul, map_mul, map_inv, hγz] at hpush
  have hγa₁ : γ (inclusion le_sup_left a₁) = inclusion le_sup_left a₁ := by
    simpa using DFunLike.congr_fun hA a₁
  have hγa₂ : γ (inclusion le_sup_left a₂) = inclusion le_sup_left a₂ := by
    simpa using DFunLike.congr_fun hA a₂
  rw [hγa₁, hγa₂] at hpush
  rw [isConj_iff]
  refine ⟨c, ?_⟩
  apply inclusion_injective (le_sup_left : A ≤ A ⊔ B)
  simpa [map_mul, map_inv] using hpush

/-- If `A` is `B`-separated, then no two elements of `A` that are non-conjugate in `A` become
conjugate in `A ⊔ B`. -/
theorem isConj_in_subgroup_of_isSeparatedFrom {A B : Subgroup G} (hsep : IsSeparatedFrom A B) :
    ¬ ∃ (a₁ a₂ : A), ¬ IsConj a₁ a₂ ∧
      IsConj (inclusion (le_sup_left : A ≤ A ⊔ B) a₁)
        (inclusion (le_sup_left : A ≤ A ⊔ B) a₂) := by
  rintro ⟨a₁, a₂, hnc, hcj⟩
  exact hnc (hsep.isConj_of_isConj_inclusion hcj)

/-- If `A` and `B` are independent, elements of `A` conjugate in `A ⊔ B` are conjugate in `A`. -/
theorem IsIndependent.isConj_left {A B : Subgroup G} (h : IsIndependent A B) {a₁ a₂ : A}
    (hconj : IsConj (inclusion (le_sup_left : A ≤ A ⊔ B) a₁)
      (inclusion (le_sup_left : A ≤ A ⊔ B) a₂)) :
    IsConj a₁ a₂ :=
  h.isSeparatedFrom.isConj_of_isConj_inclusion hconj

/-- If `A` and `B` are independent, elements of `B` conjugate in `A ⊔ B` are conjugate in `B`. -/
theorem IsIndependent.isConj_right {A B : Subgroup G} (h : IsIndependent A B) {b₁ b₂ : B}
    (hconj : IsConj (inclusion (le_sup_right : B ≤ A ⊔ B) b₁)
      (inclusion (le_sup_right : B ≤ A ⊔ B) b₂)) :
    IsConj b₁ b₂ :=
  ((isIndependent_comm A B).mp h).isConj_left
    (by
      let e : ↥(A ⊔ B) ≃* ↥(B ⊔ A) := MulEquiv.subgroupCongr (sup_comm A B)
      have he₁ : e (inclusion le_sup_right b₁) = inclusion (le_sup_left : B ≤ B ⊔ A) b₁ :=
        Subtype.ext rfl
      have he₂ : e (inclusion le_sup_right b₂) = inclusion (le_sup_left : B ≤ B ⊔ A) b₂ :=
        Subtype.ext rfl
      rw [← he₁, ← he₂]
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      exact isConj_iff.mpr ⟨e c, by simpa [map_mul, map_inv] using congrArg e hc⟩)

/-- If `A` and `B` are independent, then conjugacy classes in `A` cannot merge in `A ⊔ B`, and
conjugacy classes in `B` cannot merge in `A ⊔ B`. -/
theorem isConj_classes_preserved_of_isIndependent {A B : Subgroup G} (h : IsIndependent A B) :
    (¬ ∃ (a₁ a₂ : A), ¬ IsConj a₁ a₂ ∧
        IsConj (inclusion (le_sup_left : A ≤ A ⊔ B) a₁)
          (inclusion (le_sup_left : A ≤ A ⊔ B) a₂)) ∧
    (¬ ∃ (b₁ b₂ : B), ¬ IsConj b₁ b₂ ∧
        IsConj (inclusion (le_sup_right : B ≤ A ⊔ B) b₁)
          (inclusion (le_sup_right : B ≤ A ⊔ B) b₂)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a₁, a₂, hnc, hcj⟩
    exact hnc (h.isConj_left hcj)
  · rintro ⟨b₁, b₂, hnc, hcj⟩
    exact hnc (h.isConj_right hcj)

end OrderAndConjugacyTests

end Papers.arxiv_2603_11309
