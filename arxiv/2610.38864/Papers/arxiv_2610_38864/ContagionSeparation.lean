module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kalmanovich, Gabriel Nivasch,
   "All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$", arXiv:2610.38864 (v1),
   https://arxiv.org/abs/2610.38864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38864.Contagion

/-!
# Contagion Hierarchy and Separation Examples ($Q_7$ and $Q_6$)

Formalization of Sections 5.3–5.4 of Kalmanovich and Nivasch (*All-even sets in $\mathbb{R}^2$
and $\mathbb{R}^3$*), proving the hierarchy equivalences and concrete planar separation witnesses
under standard Lean axioms:

* **Hierarchy (Section 5.3)**:
  * `IsContagiousTriangle.isKContagiousPair_three`: any two side directions of a contagious
    triangle form a $3$-contagious pair.
  * `hasContagiousTriangle_iff_hasDirectionContagion_three`: $C(A) \iff P_3(A)$ for finite
    non-collinear planar sets.
  * `hasDirectionContagion_card_iff_isHeightRigid`: $P_{|A|}(A) \iff \mathrm{IsHeightRigid}(A)$
    for finite non-collinear planar sets.
* **Separation examples (Section 5.4)**:
  * `sepQ7`: the $7$-point set
    $Q_7 = \{(0,0), (0,1), (1,2), (2,0), (3,2), (4,0), (4,3)\}$, which is not all-even
    (`not_isAllEven_sepQ7`), admits a contagious triangle (`hasContagiousTriangle_sepQ7`), and
    admits no monotonically contagious triangle (`not_hasMonotoneContagiousTriangle_sepQ7`).
  * `sepQ6`: the $6$-point set
    $Q_6 = \{(1,5), (0,4), (2,4), (4,3), (2,1), (4,0)\}$, which is not all-even
    (`not_isAllEven_sepQ6`), satisfies $P_4(Q_6)$ (`hasDirectionContagion_four_sepQ6`), and
    satisfies neither $C(Q_6)$ nor $P_3(Q_6)$ (`not_hasContagiousTriangle_sepQ6`,
    `not_hasDirectionContagion_three_sepQ6`).
-/

public section

namespace Papers.arxiv_2610_38864

open EuclideanGeometry
open scoped LinearAlgebra.Projectivization

/-! ### Private Geometric Helpers -/

private theorem projectivization_mk_neg_sub_sep (x y : EuclideanSpace ℝ (Fin 2)) (hxy : x ≠ y) :
    Projectivization.mk ℝ (x - y) (sub_ne_zero.mpr hxy) =
      Projectivization.mk ℝ (y - x) (sub_ne_zero.mpr (Ne.symm hxy)) := by
  rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff]
  refine ⟨-1, by norm_num, ?_⟩
  rw [neg_one_smul, neg_sub]

private theorem secantDirections_mono_sep {S A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hSA : S ⊆ A) : secantDirections S ⊆ secantDirections A := by
  intro d hd
  rcases mem_secantDirections_iff.mp hd with ⟨p, hp, q, hq, hpq, rfl⟩
  exact mem_secantDirections_iff.mpr ⟨p, hSA hp, q, hSA hq, hpq, rfl⟩

private theorem card_three_of_ne_sep {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private theorem collinear_of_card_le_two_sep {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : S.card ≤ 2) :
    Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  rcases Nat.le_succ_iff.mp hcard with hle1 | h2
  · rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨p, hp⟩
    exact (collinear_singleton ℝ p).subset (by simpa using Finset.coe_subset.mpr hp)
  · rcases Finset.card_eq_two.mp h2 with ⟨p, q, _, rfl⟩
    simpa using collinear_pair ℝ p q

private theorem not_collinear_third_ne_sep {a b c : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; exact hcol (by simpa using collinear_pair ℝ a c)
  · rintro rfl; exact hcol (by simpa using collinear_pair ℝ b a)
  · rintro rfl; exact hcol (by simpa using collinear_pair ℝ a b)

private theorem exists_noncollinear_triple_sep
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
      ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  have h1lt : 1 < S.card := by
    by_contra hle
    exact hS (collinear_of_card_le_two_sep (by omega))
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
  by_contra hnone
  push Not at hnone
  apply hS
  rw [collinear_iff_of_mem (Finset.mem_coe.mpr ha)]
  refine ⟨b - a, fun c hc ↦ ?_⟩
  have hcol := hnone a ha b hb c (Finset.mem_coe.mp hc)
  rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))] at hcol
  rcases hcol with ⟨v, hv⟩
  obtain ⟨r₁, hr₁⟩ := hv b (by simp)
  obtain ⟨r₂, hr₂⟩ := hv c (by simp)
  have hr₁_ne : r₁ ≠ 0 := by rintro rfl; apply hab; simpa using hr₁.symm
  refine ⟨r₂ / r₁, ?_⟩
  have hba : b - a = r₁ • v := by rw [hr₁, vadd_eq_add, add_sub_cancel_right]
  rw [hr₂, vadd_eq_add, vadd_eq_add, hba, smul_smul, div_mul_cancel₀ _ hr₁_ne]

private theorem secantDirections_three_of_noncollinear_sep
    {a b c : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ d₁ d₂ d₃ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)),
      d₁ ∈ secantDirections (by classical exact ({a, b, c} : Finset _)) ∧
      d₂ ∈ secantDirections (by classical exact ({a, b, c} : Finset _)) ∧
      d₃ ∈ secantDirections (by classical exact ({a, b, c} : Finset _)) ∧
      d₁ ≠ d₂ ∧ d₁ ≠ d₃ ∧ d₂ ≠ d₃ := by
  classical
  obtain ⟨hab, hac, hbc⟩ := not_collinear_third_ne_sep hcol
  let d₁ := Projectivization.mk ℝ (b - a) (sub_ne_zero.mpr hab.symm)
  let d₂ := Projectivization.mk ℝ (c - a) (sub_ne_zero.mpr hac.symm)
  let d₃ := Projectivization.mk ℝ (c - b) (sub_ne_zero.mpr hbc.symm)
  have hnot_par : ∀ (x y z : EuclideanSpace ℝ (Fin 2)),
      Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) =
        Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ (hyx : y ≠ x) (hzx : z ≠ x),
      Projectivization.mk ℝ (y - x) (sub_ne_zero.mpr hyx) ≠
        Projectivization.mk ℝ (z - x) (sub_ne_zero.mpr hzx) := by
    intro x y z hset _ _ h
    rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff] at h
    rcases h with ⟨r, _, hr⟩
    apply hcol; rw [← hset]
    rw [collinear_iff_of_mem (by simp : x ∈ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))))]
    refine ⟨z - x, fun p hp ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨r, by rw [vadd_eq_add, ← hr]; abel⟩
    · exact ⟨1, by simp⟩
  have hset_cba : Collinear ℝ ({c, b, a} : Set (EuclideanSpace ℝ (Fin 2))) =
      Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  refine ⟨d₁, d₂, d₃,
    mem_secantDirections_iff.mpr ⟨a, by simp, b, by simp, hab, rfl⟩,
    mem_secantDirections_iff.mpr ⟨a, by simp, c, by simp, hac, rfl⟩,
    mem_secantDirections_iff.mpr ⟨b, by simp, c, by simp, hbc, rfl⟩,
    hnot_par a b c rfl hab.symm hac.symm, ?_, fun h ↦ hnot_par c b a hset_cba hbc hac
      (by rw [projectivization_mk_neg_sub_sep b c hbc, projectivization_mk_neg_sub_sep a c hac]
          exact h.symm)⟩
  intro h
  rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff] at h
  rcases h with ⟨r, _, hr⟩
  apply hcol
  rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))]
  refine ⟨c - b, fun p hp ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨r, by rw [vadd_eq_add, ← hr]; abel⟩
  · exact ⟨r + 1, by rw [vadd_eq_add, add_smul, one_smul, ← hr]; abel⟩

private theorem trianglePartitionRel_mem_iff_sep {A T : Finset (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} (h : trianglePartitionRel A T x y) :
    x ∈ A ↔ y ∈ A := by
  induction h with
  | refl _ => exact Iff.rfl
  | base hx hy _ _ => exact iff_of_true hx hy
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | merge _ _ _ _ hx hy _ => exact iff_of_true hx hy

private theorem reflTransGen_partitionMergeStep_le_sep
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {S₁ S₂ : Setoid A} (h : Relation.ReflTransGen (PartitionMergeStep A) S₁ S₂) :
    ∀ u v : A, S₁ u v → S₂ u v := by
  induction h with
  | refl => exact fun _ _ h ↦ h
  | tail _ hstep ih =>
    rcases (partitionMergeStep_iff.mp hstep) with ⟨_, _, _, _, _, _, _, _, rfl⟩
    exact fun u v huv ↦ Relation.EqvGen.rel _ _ (Or.inl (ih u v huv))

/-! ### Section 5.3: Hierarchy of Contagion Strategies -/

section Hierarchy

/-- Any two side directions of a contagious triangle form a $3$-contagious pair. -/
theorem IsContagiousTriangle.isKContagiousPair_three {A T : Finset (EuclideanSpace ℝ (Fin 2))}
    (hT : IsContagiousTriangle A T) {d₁ d₂ : ℙ ℝ (EuclideanSpace ℝ (Fin 2))}
    (hd₁ : d₁ ∈ secantDirections T) (hd₂ : d₂ ∈ secantDirections T) (hd12 : d₁ ≠ d₂) :
    IsKContagiousPair A 3 d₁ d₂ := by
  classical
  rcases (isContagiousTriangle_iff.mp hT) with ⟨hTA, hTcard, hTcol, hTall⟩
  have hd₁A : d₁ ∈ secantDirections A := secantDirections_mono_sep hTA hd₁
  have hd₂A : d₂ ∈ secantDirections A := secantDirections_mono_sep hTA hd₂
  let L₀ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2))) := {d₁, d₂}
  have hL₀A : L₀ ⊆ secantDirections A := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact hd₁A
    · have h := Finset.mem_singleton.mp hd'; rw [h]; exact hd₂A
  let U := directionClosure A 3 L₀
  have hU_closed : ∀ S ∈ rigidSubsetsLe A 3,
      (∃ e₁ ∈ secantDirections S, e₁ ∈ U ∧ ∃ e₂ ∈ secantDirections S, e₂ ∈ U ∧ e₁ ≠ e₂) →
      secantDirections S ⊆ U := by
    intro S hS hex e he
    rcases hex with ⟨e₁, he₁S, he₁U, e₂, he₂S, he₂U, he12⟩
    rcases (mem_directionClosure_iff hL₀A).mp he₁U with ⟨t₁, ht₁⟩
    rcases (mem_directionClosure_iff hL₀A).mp he₂U with ⟨t₂, ht₂⟩
    rw [mem_directionClosure_iff hL₀A]
    refine ⟨max t₁ t₂ + 1, ?_⟩
    rw [directionIter_succ, mem_directionStep_iff]
    exact Or.inr ⟨S, hS,
      ⟨e₁, he₁S, directionIter_mono A 3 L₀ (le_max_left _ _) ht₁,
       e₂, he₂S, directionIter_mono A 3 L₀ (le_max_right _ _) ht₂, he12⟩, he⟩
  let relU : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop := fun x y ↦
    x = y ∨ ∃ hxy : x ≠ y, Projectivization.mk ℝ (y - x) (sub_ne_zero.mpr hxy.symm) ∈ U
  have hsymm : ∀ x y, relU x y → relU y x := by
    rintro x y (rfl | ⟨hxy, hmem⟩)
    · exact Or.inl rfl
    · right
      refine ⟨Ne.symm hxy, ?_⟩
      rw [projectivization_mk_neg_sub_sep x y hxy]
      exact hmem
  have htrans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, relU x y → relU y z → relU x z := by
    rintro x hx y hy z hz (rfl | ⟨hxy, h1⟩) (rfl | ⟨hyz, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hyz, h2⟩
    · exact Or.inr ⟨hxy, h1⟩
    · by_cases hxz : x = z
      · exact Or.inl hxz
      · refine Or.inr ⟨hxz, ?_⟩
        by_cases hcol3 : Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))
        · rw [collinear_iff_of_mem (by simp : x ∈ ({x, y, z} : Set _))] at hcol3
          rcases hcol3 with ⟨v, hv⟩
          obtain ⟨r₁, hr₁⟩ := hv y (by simp)
          obtain ⟨r₂, hr₂⟩ := hv z (by simp)
          have hr₁_ne : r₁ ≠ 0 := by rintro rfl; apply hxy; simpa using hr₁.symm
          have hr₂_ne : r₂ ≠ 0 := by rintro rfl; apply hxz; simpa using hr₂.symm
          have heq_dir : Projectivization.mk ℝ (z - x) (sub_ne_zero.mpr (Ne.symm hxz)) =
              Projectivization.mk ℝ (y - x) (sub_ne_zero.mpr (Ne.symm hxy)) := by
            rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff]
            refine ⟨r₂ / r₁, div_ne_zero hr₂_ne hr₁_ne, ?_⟩
            have hyx : y - x = r₁ • v := by rw [hr₁, vadd_eq_add, add_sub_cancel_right]
            rw [hr₂, vadd_eq_add, add_sub_cancel_right, hyx, smul_smul, div_mul_cancel₀ _ hr₁_ne]
          rwa [heq_dir]
        · have he12 : Projectivization.mk ℝ (y - x) (sub_ne_zero.mpr (Ne.symm hxy)) ≠
              Projectivization.mk ℝ (z - y) (sub_ne_zero.mpr (Ne.symm hyz)) := by
            intro heq
            rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff] at heq
            rcases heq with ⟨r, _, hr⟩
            apply hcol3
            rw [collinear_iff_of_mem (by simp : x ∈ ({x, y, z} : Set _))]
            refine ⟨z - y, fun p hp ↦ ?_⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
            rcases hp with rfl | rfl | rfl
            · exact ⟨0, by simp⟩
            · exact ⟨r, by rw [vadd_eq_add, ← hr]; abel⟩
            · exact ⟨r + 1, by rw [vadd_eq_add, add_smul, one_smul, ← hr]; abel⟩
          let S : Finset (EuclideanSpace ℝ (Fin 2)) := {x, y, z}
          have hS : S ∈ rigidSubsetsLe A 3 := by
            refine mem_rigidSubsetsLe_iff.mpr ⟨?_, by simpa [S] using hcol3,
              isHeightRigid_of_noncollinear_triple (by simpa using hcol3), Finset.card_le_three⟩
            intro w hw
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          refine hU_closed S hS ⟨_, ?_, h1, _, ?_, h2, he12⟩ ?_
          · exact mem_secantDirections_iff.mpr ⟨x, by simp [S], y, by simp [S], hxy, rfl⟩
          · exact mem_secantDirections_iff.mpr ⟨y, by simp [S], z, by simp [S], hyz, rfl⟩
          · exact mem_secantDirections_iff.mpr ⟨x, by simp [S], z, by simp [S], hxz, rfl⟩
  have hT_in : T ∈ rigidSubsetsLe A 3 :=
    mem_rigidSubsetsLe_iff.mpr ⟨hTA, hTcol,
      by
        rcases Finset.card_eq_three.mp hTcard with ⟨a, b, c, _, _, _, rfl⟩
        exact isHeightRigid_of_noncollinear_triple (by simpa using hTcol),
      by omega⟩
  have hd₁U : d₁ ∈ U := (mem_directionClosure_iff hL₀A).mpr
    ⟨0, by rw [directionIter_zero]; exact Finset.mem_insert.mpr (Or.inl rfl)⟩
  have hd₂U : d₂ ∈ U := (mem_directionClosure_iff hL₀A).mpr
    ⟨0, by
      rw [directionIter_zero]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))⟩
  have hT_sub_U : secantDirections T ⊆ U := hU_closed T hT_in ⟨d₁, hd₁, hd₁U, d₂, hd₂, hd₂U, hd12⟩
  have hT_relU : ∀ x ∈ T, ∀ y ∈ T, relU x y := by
    intro x hxT y hyT
    by_cases hxy : x = y
    · exact Or.inl hxy
    · exact Or.inr ⟨hxy, hT_sub_U (mem_secantDirections_iff.mpr ⟨x, hxT, y, hyT, hxy, rfl⟩)⟩
  have hpart_relU : ∀ u v : EuclideanSpace ℝ (Fin 2), trianglePartitionRel A T u v →
      u ∈ A → v ∈ A → relU u v := by
    intro u v huv
    induction huv with
    | refl _ => exact fun _ _ ↦ Or.inl rfl
    | base _ _ hxT hyT => exact fun _ _ ↦ hT_relU _ hxT _ hyT
    | symm _ ih => exact fun hu hv ↦ hsymm _ _ (ih hv hu)
    | trans h₁ _ ih₁ ih₂ =>
      intro hu hv
      have hw : _ ∈ A := (trianglePartitionRel_mem_iff_sep h₁).mp hu
      exact htrans _ hu _ hw _ hv (ih₁ hu hw) (ih₂ hw hv)
    | @merge p q x y hp hq hpq _ _ _ hpar ih =>
      intro hu hv
      by_cases hxy : x = y
      · exact Or.inl hxy
      · refine Or.inr ⟨hxy, ?_⟩
        rcases ih hp hq with hpq_eq | ⟨_, hpq_mem⟩
        · exact False.elim (hpq hpq_eq)
        · have hdir_eq : Projectivization.mk ℝ (y - x) (sub_ne_zero.mpr (Ne.symm hxy)) =
              Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr (Ne.symm hpq)) :=
            (projectivization_mk_eq_iff_areParallelVec _ _ _ _).mpr hpar
          rwa [hdir_eq]
  refine isKContagiousPair_iff.mpr ⟨hd₁A, hd₂A, hd12, Finset.Subset.antisymm
    (directionClosure_subset_secantDirections 3 hL₀A) fun d hd ↦ ?_⟩
  rcases mem_secantDirections_iff.mp hd with ⟨p, hp, q, hq, hpq, rfl⟩
  rcases hpart_relU p q (hTall p hp q hq) hp hq with hpq_eq | ⟨_, hmem⟩
  · exact False.elim (hpq hpq_eq)
  · exact hmem

private theorem directionIter_fixpoint_sep (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L₀ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))) (heq : directionIter A k L₀ 1 = L₀) :
    ∀ m, directionIter A k L₀ m = L₀ := by
  intro m
  induction m with
  | zero => exact directionIter_zero A k L₀
  | succ m ih =>
    calc directionIter A k L₀ (m + 1) = directionStep A k (directionIter A k L₀ m) :=
          directionIter_succ A k L₀ m
      _ = directionStep A k L₀ := by rw [ih]
      _ = directionStep A k (directionIter A k L₀ 0) := by rw [directionIter_zero]
      _ = directionIter A k L₀ 1 := (directionIter_succ A k L₀ 0).symm
      _ = L₀ := heq

private theorem setoid_all_related_of_two_secants
    {A T' : Finset (EuclideanSpace ℝ (Fin 2))} (hT'A : T' ⊆ A) (hT'le : T'.card ≤ 3)
    {S : Setoid A}
    {x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin 2)}
    (hx₁ : x₁ ∈ T') (hy₁ : y₁ ∈ T') (hxy₁ : x₁ ≠ y₁)
    (hx₂ : x₂ ∈ T') (hy₂ : y₂ ∈ T') (hxy₂ : x₂ ≠ y₂)
    (hd12 : Projectivization.mk ℝ (y₁ - x₁) (sub_ne_zero.mpr hxy₁.symm) ≠
      Projectivization.mk ℝ (y₂ - x₂) (sub_ne_zero.mpr hxy₂.symm))
    (hS1 : S ⟨x₁, hT'A hx₁⟩ ⟨y₁, hT'A hy₁⟩)
    (hS2 : S ⟨x₂, hT'A hx₂⟩ ⟨y₂, hT'A hy₂⟩) :
    ∀ (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ T')
      (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ T'),
      S ⟨x, hT'A hx⟩ ⟨y, hT'A hy⟩ := by
  classical
  let U₄ : Finset (EuclideanSpace ℝ (Fin 2)) := {x₁, y₁, x₂, y₂}
  have hU₄_sub : U₄ ⊆ T' := by
    intro z hz
    simp only [U₄, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h | h <;> rw [h] <;> assumption
  have hU₄_ge3 : 3 ≤ U₄.card := by
    by_contra hlt3
    have hle2 : U₄.card ≤ 2 := by omega
    have hp₁_sub : ({x₁, y₁} : Finset _) ⊆ U₄ := by
      intro z hz; simp only [U₄, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    have hp₂_sub : ({x₂, y₂} : Finset _) ⊆ U₄ := by
      intro z hz; simp only [U₄, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    have heq1 : ({x₁, y₁} : Finset _) = U₄ :=
      Finset.eq_of_subset_of_card_le hp₁_sub (by rw [Finset.card_pair hxy₁]; omega)
    have heq2 : ({x₂, y₂} : Finset _) = U₄ :=
      Finset.eq_of_subset_of_card_le hp₂_sub (by rw [Finset.card_pair hxy₂]; omega)
    have hpairs : ({x₂, y₂} : Finset _) = {x₁, y₁} := heq2.trans heq1.symm
    have hx₂_in : x₂ ∈ ({x₁, y₁} : Finset _) := hpairs ▸ by simp
    have hy₂_in : y₂ ∈ ({x₁, y₁} : Finset _) := hpairs ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₂_in hy₂_in
    apply hd12
    rcases hx₂_in with hx₂_eq | hx₂_eq <;> rcases hy₂_in with hy₂_eq | hy₂_eq
    · exact False.elim (hxy₂ (hx₂_eq.trans hy₂_eq.symm))
    · simp only [hx₂_eq, hy₂_eq]
    · simp only [hx₂_eq, hy₂_eq]
      exact (projectivization_mk_neg_sub_sep x₁ y₁ hxy₁).symm
    · exact False.elim (hxy₂ (hx₂_eq.trans hy₂_eq.symm))
  have hU₄_eq : U₄ = T' :=
    Finset.eq_of_subset_of_card_le hU₄_sub (le_trans hT'le hU₄_ge3)
  have hnot_disj : ¬ Disjoint ({x₁, y₁} : Finset _) ({x₂, y₂} : Finset _) := by
    intro hdisj
    have hunion_sub : ({x₁, y₁} : Finset _) ∪ {x₂, y₂} ⊆ U₄ :=
      Finset.union_subset
        (fun z hz ↦ by simp only [U₄, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
        (fun z hz ↦ by simp only [U₄, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
    have h4 : 4 ≤ U₄.card := by
      calc 4 = ({x₁, y₁} : Finset _).card + ({x₂, y₂} : Finset _).card := by
              rw [Finset.card_pair hxy₁, Finset.card_pair hxy₂]
        _ = (({x₁, y₁} : Finset _) ∪ {x₂, y₂}).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ U₄.card := Finset.card_le_card hunion_sub
    have := Finset.card_le_card hU₄_sub
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨c, hc1, hc2⟩
  have hcT' : c ∈ T' :=
    hU₄_sub (by simp only [U₄, Finset.mem_insert, Finset.mem_singleton] at hc1 ⊢; tauto)
  have hSc_all : ∀ (z : EuclideanSpace ℝ (Fin 2)) (hz : z ∈ T'),
      S ⟨c, hT'A hcT'⟩ ⟨z, hT'A hz⟩ := by
    intro z hz
    rw [← hU₄_eq] at hz
    simp only [U₄, Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc1 hc2
    rcases hz with rfl | rfl | rfl | rfl
    · rcases hc1 with rfl | rfl
      · exact S.refl _
      · exact S.symm hS1
    · rcases hc1 with rfl | rfl
      · exact hS1
      · exact S.refl _
    · rcases hc2 with rfl | rfl
      · exact S.refl _
      · exact S.symm hS2
    · rcases hc2 with rfl | rfl
      · exact hS2
      · exact S.refl _
  exact fun x hx y hy ↦ S.trans (S.symm (hSc_all x hx)) (hSc_all y hy)

/-- Equivalence between having a contagious triangle and $3$-direction contagion ($C(A) \iff
P_3(A)$) for finite non-collinear planar sets. -/
theorem hasContagiousTriangle_iff_hasDirectionContagion_three
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcol : ¬ Collinear ℝ (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    HasContagiousTriangle A ↔ HasDirectionContagion A 3 := by
  classical
  rw [hasContagiousTriangle_iff, hasDirectionContagion_iff]
  constructor
  · rintro ⟨T, hT⟩
    rcases (isContagiousTriangle_iff.mp hT) with ⟨hTA, hTcard, hTcol, hTall⟩
    rcases Finset.card_eq_three.mp hTcard with ⟨a, b, c, _, _, _, hTeq⟩
    have hcol3 : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
      simpa [hTeq] using hTcol
    obtain ⟨d₁, d₂, _, hd₁, hd₂, _, hd12, _, _⟩ :=
      secantDirections_three_of_noncollinear_sep hcol3
    rw [← hTeq] at hd₁ hd₂
    exact ⟨d₁, d₂, IsContagiousTriangle.isKContagiousPair_three hT hd₁ hd₂ hd12⟩
  · rintro ⟨d₁, d₂, hpair⟩
    rcases (isKContagiousPair_iff.mp hpair) with ⟨hd₁, hd₂, hd12, hcl⟩
    let L₀ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2))) := {d₁, d₂}
    have hL₀A : L₀ ⊆ secantDirections A := by
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd'
      · exact hd₁
      · have h := Finset.mem_singleton.mp hd'; rw [h]; exact hd₂
    obtain ⟨a, ha, b, hb, c, hc, hcol3⟩ := exists_noncollinear_triple_sep hcol
    obtain ⟨e₁, e₂, e₃, he₁, he₂, he₃, he12, he13, he23⟩ :=
      secantDirections_three_of_noncollinear_sep hcol3
    have hTA : ({a, b, c} : Finset _) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hsub3 : ({e₁, e₂, e₃} : Finset _) ⊆ secantDirections A := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact secantDirections_mono_sep hTA he₁
      · exact secantDirections_mono_sep hTA he₂
      · exact secantDirections_mono_sep hTA he₃
    have hcard_ge3 : 3 ≤ (secantDirections A).card := by
      calc 3 = ({e₁, e₂, e₃} : Finset _).card := (card_three_of_ne_sep he12 he13 he23).symm
        _ ≤ (secantDirections A).card := Finset.card_le_card hsub3
    have hcard_L₀ : L₀.card = 2 := Finset.card_pair hd12
    have hU1_ne : directionIter A 3 L₀ 1 ≠ directionIter A 3 L₀ 0 := by
      rw [directionIter_zero]
      intro heq
      have hfix := directionIter_fixpoint_sep A 3 L₀ heq
      have hcl_eq : directionClosure A 3 L₀ = L₀ := by
        ext d
        rw [mem_directionClosure_iff hL₀A]
        exact ⟨fun ⟨t, ht⟩ ↦ hfix t ▸ ht, fun hd ↦ ⟨0, by rw [directionIter_zero]; exact hd⟩⟩
      have hcard_eq : 2 = (secantDirections A).card := by
        calc 2 = L₀.card := hcard_L₀.symm
          _ = (directionClosure A 3 L₀).card := congrArg Finset.card hcl_eq.symm
          _ = (secantDirections A).card := congrArg Finset.card hcl
      omega
    obtain ⟨_, heU1, heL₀⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨directionIter_subset_succ A 3 L₀ 0, Ne.symm hU1_ne⟩)
    rw [directionIter_zero] at heL₀
    rw [directionIter_succ, directionIter_zero, mem_directionStep_iff] at heU1
    rcases heU1 with heL₀' | ⟨T, hT, ⟨f₁, hf₁S, hf₁U, f₂, hf₂S, hf₂U, hf12⟩, _⟩
    · exact False.elim (heL₀ heL₀')
    · rcases mem_rigidSubsetsLe_iff.mp hT with ⟨hTA', hTcol, _, hTle3⟩
      have hTcard : T.card = 3 := by
        have hgt2 : 2 < T.card := by
          by_contra hle2
          exact hTcol (collinear_of_card_le_two_sep (by omega))
        omega
      have hf_eq : ({f₁, f₂} : Finset _) = L₀ := by
        refine Finset.eq_of_subset_of_card_le (fun d hd ↦ ?_)
          (by rw [hcard_L₀, Finset.card_pair hf12])
        rcases Finset.mem_insert.mp hd with rfl | hd'
        · exact hf₁U
        · have h := Finset.mem_singleton.mp hd'; rw [h]; exact hf₂U
      have hd₁T : d₁ ∈ secantDirections T := by
        have : d₁ ∈ ({f₁, f₂} : Finset _) := hf_eq ▸ Finset.mem_insert.mpr (Or.inl rfl)
        rcases Finset.mem_insert.mp this with rfl | h'
        · exact hf₁S
        · have h := Finset.mem_singleton.mp h'; rw [h]; exact hf₂S
      have hd₂T : d₂ ∈ secantDirections T := by
        have : d₂ ∈ ({f₁, f₂} : Finset _) :=
          hf_eq ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
        rcases Finset.mem_insert.mp this with rfl | h'
        · exact hf₁S
        · have h := Finset.mem_singleton.mp h'; rw [h]; exact hf₂S
      obtain ⟨S, hreach, hterm⟩ := partitionMergeStep_terminates A (initTriangleSetoid A T)
      let F := (A.attach ×ˢ A.attach).filter fun pq ↦ pq.1.1 ≠ pq.2.1 ∧ S pq.1 pq.2
      let V : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2))) :=
        F.attach.image fun pq ↦
          Projectivization.mk ℝ (pq.1.2.1 - pq.1.1.1)
            (sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp pq.2).2.1))
      have hV_char : ∀ d : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), d ∈ V ↔
          ∃ (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ A) (q : EuclideanSpace ℝ (Fin 2))
            (hq : q ∈ A) (hpq : p ≠ q),
            S ⟨p, hp⟩ ⟨q, hq⟩ ∧ Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr hpq.symm) = d := by
        intro d
        simp only [V, F, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_filter, Finset.mem_product, Prod.exists]
        refine ⟨?_, ?_⟩
        · rintro ⟨p, hp, q, hq, hmemF, hdir⟩
          exact ⟨p, hp, q, hq, hmemF.1, hmemF.2, hdir⟩
        · rintro ⟨p, hp, q, hq, hpq, hSpq, hdir⟩
          exact ⟨p, hp, q, hq, ⟨hpq, hSpq⟩, hdir⟩
      have hV_secant : ∀ d ∈ V, ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ A)
          (q : EuclideanSpace ℝ (Fin 2)) (hq : q ∈ A) (hpq : p ≠ q),
          Projectivization.mk ℝ (q - p) (sub_ne_zero.mpr hpq.symm) = d → S ⟨p, hp⟩ ⟨q, hq⟩ := by
        intro d hd p hp q hq hpq hdir
        rcases (hV_char d).mp hd with ⟨p', hp', q', hq', hpq', hSpq', hdir'⟩
        have hpar : AreParallelVec (q - p) (q' - p') :=
          (projectivization_mk_eq_iff_areParallelVec _ _ _ _).mp (hdir.trans hdir'.symm)
        exact (isTerminalPartition_iff.mp hterm) ⟨p', hp'⟩ ⟨q', hq'⟩ ⟨p, hp⟩ ⟨q, hq⟩
          (fun h ↦ hpq' (congrArg Subtype.val h)) hSpq' hpar
      have hT_sub_V : secantDirections T ⊆ V := by
        intro d hd
        rcases mem_secantDirections_iff.mp hd with ⟨p, hpT, q, hqT, hpq, rfl⟩
        exact (hV_char _).mpr ⟨p, hTA' hpT, q, hTA' hqT, hpq,
          reflTransGen_partitionMergeStep_le_sep hreach ⟨p, hTA' hpT⟩ ⟨q, hTA' hqT⟩
            (initTriangleSetoid_iff.mpr (Or.inr ⟨hpT, hqT⟩)), rfl⟩
      have hU_sub_V : ∀ t, directionIter A 3 L₀ t ⊆ V := by
        intro t
        induction t with
        | zero =>
          intro d hd
          rw [directionIter_zero] at hd
          rcases Finset.mem_insert.mp hd with rfl | hd'
          · exact hT_sub_V hd₁T
          · have h := Finset.mem_singleton.mp hd'; rw [h]; exact hT_sub_V hd₂T
        | succ t ih =>
          intro d hd
          rw [directionIter_succ, mem_directionStep_iff] at hd
          rcases hd with hd | ⟨T', hT', ⟨g₁, hg₁S, hg₁U, g₂, hg₂S, hg₂U, hg12⟩, hdT'⟩
          · exact ih hd
          · rcases mem_rigidSubsetsLe_iff.mp hT' with ⟨hT'A, _, _, hT'le⟩
            rcases mem_secantDirections_iff.mp hg₁S with ⟨x₁, hx₁, y₁, hy₁, hxy₁, rfl⟩
            rcases mem_secantDirections_iff.mp hg₂S with ⟨x₂, hx₂, y₂, hy₂, hxy₂, rfl⟩
            rcases mem_secantDirections_iff.mp hdT' with ⟨x, hx, y, hy, hxy, rfl⟩
            have hS1 : S ⟨x₁, hT'A hx₁⟩ ⟨y₁, hT'A hy₁⟩ :=
              hV_secant _ (ih hg₁U) x₁ (hT'A hx₁) y₁ (hT'A hy₁) hxy₁ rfl
            have hS2 : S ⟨x₂, hT'A hx₂⟩ ⟨y₂, hT'A hy₂⟩ :=
              hV_secant _ (ih hg₂U) x₂ (hT'A hx₂) y₂ (hT'A hy₂) hxy₂ rfl
            have hSxy := setoid_all_related_of_two_secants hT'A hT'le
              hx₁ hy₁ hxy₁ hx₂ hy₂ hxy₂ hg12 hS1 hS2 x hx y hy
            exact (hV_char _).mpr ⟨x, hT'A hx, y, hT'A hy, hxy, hSxy, rfl⟩
      refine ⟨T, isContagiousTriangle_iff.mpr ⟨hTA', hTcard, hTcol, fun x hx y hy ↦ ?_⟩⟩
      by_cases hxy : x = y
      · rw [hxy]; exact trianglePartitionRel.refl y
      · have hdir : Projectivization.mk ℝ (y - x) (sub_ne_zero.mpr (Ne.symm hxy)) ∈
            secantDirections A :=
          mem_secantDirections_iff.mpr ⟨x, hx, y, hy, hxy, rfl⟩
        rw [← hcl, mem_directionClosure_iff hL₀A] at hdir
        rcases hdir with ⟨t, hdt⟩
        have hSxy : S ⟨x, hx⟩ ⟨y, hy⟩ := hV_secant _ (hU_sub_V t hdt) x hx y hy hxy rfl
        exact (trianglePartitionRel_confluence hreach hterm ⟨x, hx⟩ ⟨y, hy⟩).mp hSxy

/-- For a non-collinear planar set $A$, $P_{|A|}(A)$ holds if and only if $A$ is height-rigid. -/
theorem hasDirectionContagion_card_iff_isHeightRigid
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcol : ¬ Collinear ℝ (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    HasDirectionContagion A A.card ↔ IsHeightRigid A := by
  classical
  constructor
  · exact isHeightRigid_of_hasDirectionContagion
  · intro hrig
    rw [hasDirectionContagion_iff]
    obtain ⟨a, ha, b, hb, c, hc, hcol3⟩ := exists_noncollinear_triple_sep hcol
    obtain ⟨d₁, d₂, _, hd₁, hd₂, _, hd12, _, _⟩ :=
      secantDirections_three_of_noncollinear_sep hcol3
    have hTA : ({a, b, c} : Finset _) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hd₁A : d₁ ∈ secantDirections A := secantDirections_mono_sep hTA hd₁
    have hd₂A : d₂ ∈ secantDirections A := secantDirections_mono_sep hTA hd₂
    let L₀ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2))) := {d₁, d₂}
    have hL₀A : L₀ ⊆ secantDirections A := by
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd'
      · exact hd₁A
      · have h := Finset.mem_singleton.mp hd'; rw [h]; exact hd₂A
    refine ⟨d₁, d₂, isKContagiousPair_iff.mpr ⟨hd₁A, hd₂A, hd12, Finset.Subset.antisymm
      (directionClosure_subset_secantDirections A.card hL₀A) fun d hd ↦ ?_⟩⟩
    rw [mem_directionClosure_iff hL₀A]
    refine ⟨1, ?_⟩
    rw [directionIter_succ, directionIter_zero, mem_directionStep_iff]
    exact Or.inr ⟨A, mem_rigidSubsetsLe_iff.mpr ⟨Finset.Subset.refl _, hcol, hrig, le_rfl⟩,
      ⟨d₁, hd₁A, Finset.mem_insert.mpr (Or.inl rfl),
       d₂, hd₂A, Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl)), hd12⟩, hd⟩

end Hierarchy

/-! ### Section 5.4: Separation Between Contagion Properties ($Q_7$ and $Q_6$) -/

section Separation

private noncomputable def intPt2 (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(p.1 : ℝ), (p.2 : ℝ)]

private theorem intPt2_zero (p : ℤ × ℤ) : intPt2 p 0 = (p.1 : ℝ) := rfl

private theorem intPt2_one (p : ℤ × ℤ) : intPt2 p 1 = (p.2 : ℝ) := rfl

private theorem intPt2_injective : Function.Injective intPt2 := by
  intro p q h
  have h0 : (p.1 : ℝ) = (q.1 : ℝ) := by
    simpa only [intPt2_zero] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 : (p.2 : ℝ) = (q.2 : ℝ) := by
    simpa only [intPt2_one] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  exact Prod.ext (Int.cast_injective h0) (Int.cast_injective h1)

private def intParBool (p₁ p₂ p₃ p₄ : ℤ × ℤ) : Bool :=
  decide ((p₂.1 - p₁.1) * (p₄.2 - p₃.2) = (p₂.2 - p₁.2) * (p₄.1 - p₃.1))

private theorem intParBool_eq_true_iff {p₁ p₂ p₃ p₄ : ℤ × ℤ} :
    intParBool p₁ p₂ p₃ p₄ = true ↔
      (p₂.1 - p₁.1) * (p₄.2 - p₃.2) = (p₂.2 - p₁.2) * (p₄.1 - p₃.1) := by
  simp [intParBool]

private theorem areParallelVec_intPt2_iff {p₁ p₂ p₃ p₄ : ℤ × ℤ}
    (hp12 : p₁ ≠ p₂) (hp34 : p₃ ≠ p₄) :
    AreParallelVec (intPt2 p₂ - intPt2 p₁) (intPt2 p₄ - intPt2 p₃) ↔
      intParBool p₁ p₂ p₃ p₄ = true := by
  rw [areParallelVec_iff, intParBool_eq_true_iff]
  constructor
  · rintro ⟨c, _, hvec⟩
    have hx : ((p₂.1 - p₁.1 : ℤ) : ℝ) = c * ((p₄.1 - p₃.1 : ℤ) : ℝ) := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hvec
      simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, intPt2_zero, Int.cast_sub]
    have hy : ((p₂.2 - p₁.2 : ℤ) : ℝ) = c * ((p₄.2 - p₃.2 : ℤ) : ℝ) := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hvec
      simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, intPt2_one, Int.cast_sub]
    have hreal : ((p₂.1 - p₁.1 : ℤ) : ℝ) * ((p₄.2 - p₃.2 : ℤ) : ℝ) =
        ((p₂.2 - p₁.2 : ℤ) : ℝ) * ((p₄.1 - p₃.1 : ℤ) : ℝ) := by
      rw [hx, hy]; ring
    exact_mod_cast hreal
  · intro hpar
    have hreal : ((p₂.1 - p₁.1 : ℤ) : ℝ) * ((p₄.2 - p₃.2 : ℤ) : ℝ) =
        ((p₂.2 - p₁.2 : ℤ) : ℝ) * ((p₄.1 - p₃.1 : ℤ) : ℝ) := by
      exact_mod_cast hpar
    by_cases hx34 : p₄.1 - p₃.1 = 0
    · have hy34 : p₄.2 - p₃.2 ≠ 0 := by
        intro hy0; apply hp34; ext <;> omega
      have hy34R : ((p₄.2 - p₃.2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy34
      have hx34R : ((p₄.1 - p₃.1 : ℤ) : ℝ) = 0 := Int.cast_eq_zero.mpr hx34
      have hx12R : ((p₂.1 - p₁.1 : ℤ) : ℝ) = 0 := by
        rw [hx34R, mul_zero] at hreal
        exact (mul_eq_zero.mp hreal).resolve_right hy34R
      have hy12 : p₂.2 - p₁.2 ≠ 0 := by
        intro hy0
        have hx12 : p₂.1 - p₁.1 = 0 := Int.cast_eq_zero.mp hx12R
        apply hp12; ext <;> omega
      refine ⟨((p₂.2 - p₁.2 : ℤ) : ℝ) / ((p₄.2 - p₃.2 : ℤ) : ℝ),
        div_ne_zero (Int.cast_ne_zero.mpr hy12) hy34R, ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          intPt2_zero, ← Int.cast_sub, hx12R, hx34R, mul_zero]
      · simp only [Fin.mk_one, Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          intPt2_one, ← Int.cast_sub]
        rw [div_mul_cancel₀ _ hy34R]
    · have hx34R : ((p₄.1 - p₃.1 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx34
      have hx12 : p₂.1 - p₁.1 ≠ 0 := by
        intro hx0
        have hx12R : ((p₂.1 - p₁.1 : ℤ) : ℝ) = 0 := Int.cast_eq_zero.mpr hx0
        rw [hx12R, zero_mul] at hreal
        have hy12R : ((p₂.2 - p₁.2 : ℤ) : ℝ) = 0 := (mul_eq_zero.mp hreal.symm).resolve_right hx34R
        have hy12 : p₂.2 - p₁.2 = 0 := Int.cast_eq_zero.mp hy12R
        apply hp12; ext <;> omega
      refine ⟨((p₂.1 - p₁.1 : ℤ) : ℝ) / ((p₄.1 - p₃.1 : ℤ) : ℝ),
        div_ne_zero (Int.cast_ne_zero.mpr hx12) hx34R, ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          intPt2_zero, ← Int.cast_sub]
        rw [div_mul_cancel₀ _ hx34R]
      · simp only [Fin.mk_one, Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          intPt2_one, ← Int.cast_sub]
        rw [div_mul_eq_mul_div, hreal, mul_div_cancel_right₀ _ hx34R]

private theorem not_collinear_intPt2_triple {p₁ p₂ p₃ : ℤ × ℤ}
    (hp12 : p₁ ≠ p₂) (hp13 : p₁ ≠ p₃) (hnpar : intParBool p₁ p₂ p₁ p₃ = false) :
    ¬ Collinear ℝ ({intPt2 p₁, intPt2 p₂, intPt2 p₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  rw [collinear_iff_of_mem (by simp : intPt2 p₁ ∈ ({intPt2 p₁, intPt2 p₂, intPt2 p₃} : Set _))]
    at hcol
  rcases hcol with ⟨v, hv⟩
  obtain ⟨r₁, hr₁⟩ := hv (intPt2 p₂) (by simp)
  obtain ⟨r₂, hr₂⟩ := hv (intPt2 p₃) (by simp)
  have hr₁_ne : r₁ ≠ 0 := by
    rintro rfl; apply hp12; apply intPt2_injective; simpa using hr₁.symm
  have hr₂_ne : r₂ ≠ 0 := by
    rintro rfl; apply hp13; apply intPt2_injective; simpa using hr₂.symm
  have htrue : intParBool p₁ p₂ p₁ p₃ = true := by
    rw [← areParallelVec_intPt2_iff hp12 hp13, areParallelVec_iff]
    refine ⟨r₁ / r₂, div_ne_zero hr₁_ne hr₂_ne, ?_⟩
    have h21 : intPt2 p₂ - intPt2 p₁ = r₁ • v := by rw [hr₁, vadd_eq_add, add_sub_cancel_right]
    have h31 : intPt2 p₃ - intPt2 p₁ = r₂ • v := by rw [hr₂, vadd_eq_add, add_sub_cancel_right]
    rw [h21, h31, smul_smul, div_mul_cancel₀ _ hr₂_ne]
  rw [hnpar] at htrue
  exact Bool.false_ne_true htrue

/-! #### Separation $M \not\Leftarrow C$: The $7$-Point Set $Q_7$ -/

private def q7Coords : Fin 7 → ℤ × ℤ :=
  ![(0, 0), (0, 1), (1, 2), (2, 0), (3, 2), (4, 0), (4, 3)]

private theorem q7Coords_injective : Function.Injective q7Coords := by
  decide

private noncomputable def q7Pt (i : Fin 7) : EuclideanSpace ℝ (Fin 2) :=
  intPt2 (q7Coords i)

private theorem q7Pt_injective : Function.Injective q7Pt :=
  intPt2_injective.comp q7Coords_injective

/-- The $7$-point planar configuration
$Q_7 = \{(0,0), (0,1), (1,2), (2,0), (3,2), (4,0), (4,3)\}$. -/
noncomputable def sepQ7 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image q7Pt

/-- Cardinality of `sepQ7`. -/
theorem sepQ7_card : sepQ7.card = 7 := by
  change (Finset.univ.image q7Pt).card = 7
  rw [Finset.card_image_of_injective _ q7Pt_injective, Finset.card_univ, Fintype.card_fin]

/-- `sepQ7` is not an all-even set (since $|Q_7| = 7$ is odd). -/
theorem not_isAllEven_sepQ7 : ¬ IsAllEven sepQ7 := by
  intro heven
  have hodd : ¬ Even sepQ7.card := by
    rw [sepQ7_card]; decide
  exact hodd (heven.even_card (by omega))

private theorem q7Pt_mem_sepQ7 (i : Fin 7) : q7Pt i ∈ sepQ7 :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- `sepQ7` admits a contagious triangle ($C(Q_7)$ holds), witnessed by
$\{(0,0), (0,1), (1,2)\}$. -/
theorem hasContagiousTriangle_sepQ7 : HasContagiousTriangle sepQ7 := by
  classical
  let T : Finset (EuclideanSpace ℝ (Fin 2)) := {q7Pt 0, q7Pt 1, q7Pt 2}
  have hTA : T ⊆ sepQ7 := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact q7Pt_mem_sepQ7 0
    · exact q7Pt_mem_sepQ7 1
    · exact q7Pt_mem_sepQ7 2
  have hTcard : T.card = 3 :=
    card_three_of_ne_sep (q7Pt_injective.ne (by decide))
      (q7Pt_injective.ne (by decide)) (q7Pt_injective.ne (by decide))
  have hTcol : ¬ Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hset : (T : Set (EuclideanSpace ℝ (Fin 2))) =
        {intPt2 (q7Coords 0), intPt2 (q7Coords 1), intPt2 (q7Coords 2)} := by
      simp [T, q7Pt]
    rw [hset]
    exact not_collinear_intPt2_triple (by decide) (by decide) (by decide)
  have hpar_idx : ∀ (i j k l : Fin 7), i ≠ j → k ≠ l →
      intParBool (q7Coords i) (q7Coords j) (q7Coords k) (q7Coords l) = true →
      AreParallelVec (q7Pt j - q7Pt i) (q7Pt l - q7Pt k) := fun i j k l hij hkl h ↦
    (areParallelVec_intPt2_iff (q7Coords_injective.ne hij) (q7Coords_injective.ne hkl)).mpr h
  have hrel01 : trianglePartitionRel sepQ7 T (q7Pt 0) (q7Pt 1) :=
    trianglePartitionRel.base (q7Pt_mem_sepQ7 0) (q7Pt_mem_sepQ7 1) (by simp [T]) (by simp [T])
  have hrel02 : trianglePartitionRel sepQ7 T (q7Pt 0) (q7Pt 2) :=
    trianglePartitionRel.base (q7Pt_mem_sepQ7 0) (q7Pt_mem_sepQ7 2) (by simp [T]) (by simp [T])
  have hrel12 : trianglePartitionRel sepQ7 T (q7Pt 1) (q7Pt 2) :=
    trianglePartitionRel.base (q7Pt_mem_sepQ7 1) (q7Pt_mem_sepQ7 2) (by simp [T]) (by simp [T])
  have hrel34 : trianglePartitionRel sepQ7 T (q7Pt 3) (q7Pt 4) :=
    trianglePartitionRel.merge (q7Pt_mem_sepQ7 0) (q7Pt_mem_sepQ7 2)
      (q7Pt_injective.ne (by decide)) hrel02 (q7Pt_mem_sepQ7 3) (q7Pt_mem_sepQ7 4)
      (hpar_idx 3 4 0 2 (by decide) (by decide) (by decide))
  have hrel46 : trianglePartitionRel sepQ7 T (q7Pt 4) (q7Pt 6) :=
    trianglePartitionRel.merge (q7Pt_mem_sepQ7 1) (q7Pt_mem_sepQ7 2)
      (q7Pt_injective.ne (by decide)) hrel12 (q7Pt_mem_sepQ7 4) (q7Pt_mem_sepQ7 6)
      (hpar_idx 4 6 1 2 (by decide) (by decide) (by decide))
  have hrel56 : trianglePartitionRel sepQ7 T (q7Pt 5) (q7Pt 6) :=
    trianglePartitionRel.merge (q7Pt_mem_sepQ7 0) (q7Pt_mem_sepQ7 1)
      (q7Pt_injective.ne (by decide)) hrel01 (q7Pt_mem_sepQ7 5) (q7Pt_mem_sepQ7 6)
      (hpar_idx 5 6 0 1 (by decide) (by decide) (by decide))
  have hrel35 : trianglePartitionRel sepQ7 T (q7Pt 3) (q7Pt 5) :=
    trianglePartitionRel.trans (trianglePartitionRel.trans hrel34 hrel46)
      (trianglePartitionRel.symm hrel56)
  have hrel24 : trianglePartitionRel sepQ7 T (q7Pt 2) (q7Pt 4) :=
    trianglePartitionRel.merge (q7Pt_mem_sepQ7 3) (q7Pt_mem_sepQ7 5)
      (q7Pt_injective.ne (by decide)) hrel35 (q7Pt_mem_sepQ7 2) (q7Pt_mem_sepQ7 4)
      (hpar_idx 2 4 3 5 (by decide) (by decide) (by decide))
  have hall0 : ∀ i : Fin 7, trianglePartitionRel sepQ7 T (q7Pt 0) (q7Pt i) := by
    intro i; fin_cases i
    · exact trianglePartitionRel.refl _
    · exact hrel01
    · exact hrel02
    · exact trianglePartitionRel.trans (trianglePartitionRel.trans hrel02 hrel24)
        (trianglePartitionRel.symm hrel34)
    · exact trianglePartitionRel.trans hrel02 hrel24
    · exact trianglePartitionRel.trans (trianglePartitionRel.trans hrel02 hrel24)
        (trianglePartitionRel.trans (trianglePartitionRel.symm hrel34) hrel35)
    · exact trianglePartitionRel.trans (trianglePartitionRel.trans hrel02 hrel24) hrel46
  refine hasContagiousTriangle_iff.mpr ⟨T, isContagiousTriangle_iff.mpr
    ⟨hTA, hTcard, hTcol, fun x hx y hy ↦ ?_⟩⟩
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
  exact trianglePartitionRel.trans (trianglePartitionRel.symm (hall0 i)) (hall0 j)

private def stepQ7Mask (mask : Fin 7 → Bool) : Fin 7 → Bool := fun m ↦
  if mask m then true else
    (List.finRange 7).any fun u ↦
      if mask u then
        (List.finRange 7).any fun v ↦
          if mask v && (u != v) then
            (List.finRange 7).any fun w ↦
              mask w && intParBool (q7Coords w) (q7Coords m) (q7Coords u) (q7Coords v)
          else false
      else false

private def tripleMaskQ7 (a b c : Fin 7) : Fin 7 → Bool := fun i ↦
  (i == a) || (i == b) || (i == c)

private theorem stepQ7Mask_spec {mask : Fin 7 → Bool} {m : Fin 7} :
    stepQ7Mask mask m = true ↔
      mask m = true ∨ ∃ u v w : Fin 7, mask u = true ∧ mask v = true ∧ mask w = true ∧
        u ≠ v ∧ intParBool (q7Coords w) (q7Coords m) (q7Coords u) (q7Coords v) = true := by
  by_cases hm : mask m = true
  · simp [stepQ7Mask, hm]
  · have hm0 : mask m = false := Bool.eq_false_iff.mpr hm
    simp only [stepQ7Mask, hm0, Bool.false_eq_true, ↓reduceIte, false_or, List.any_eq_true,
      List.mem_finRange, true_and]
    constructor
    · rintro ⟨u, hu⟩
      by_cases hmu : mask u = true
      · simp only [hmu, ↓reduceIte, List.any_eq_true, List.mem_finRange, true_and] at hu
        rcases hu with ⟨v, hv⟩
        by_cases hmv : mask v = true ∧ u ≠ v
        · have hcond : (mask v && (u != v)) = true := by simp [hmv.1, hmv.2]
          simp only [hcond, ↓reduceIte, List.any_eq_true, List.mem_finRange, true_and,
            Bool.and_eq_true] at hv
          rcases hv with ⟨w, hmw, hpar⟩
          exact ⟨u, v, w, hmu, hmv.1, hmw, hmv.2, hpar⟩
        · have hcond : (mask v && (u != v)) = false :=
            Bool.eq_false_iff.mpr fun h ↦ hmv (by simpa [Bool.and_eq_true, bne_iff_ne] using h)
          simp [hcond] at hv
      · have hmu0 : mask u = false := Bool.eq_false_iff.mpr hmu
        simp [hmu0] at hu
    · rintro ⟨u, v, w, hmu, hmv, hmw, huv, hpar⟩
      have hcond : (mask v && (u != v)) = true := by simp [hmv, huv]
      refine ⟨u, ?_⟩
      simp only [hmu, ↓reduceIte, List.any_eq_true, List.mem_finRange, true_and]
      refine ⟨v, ?_⟩
      simp only [hcond, ↓reduceIte, List.any_eq_true, List.mem_finRange, true_and,
        Bool.and_eq_true]
      exact ⟨w, hmw, hpar⟩

private theorem stepQ7Mask_mono {m₁ m₂ : Fin 7 → Bool} (h : ∀ i, m₁ i = true → m₂ i = true) :
    ∀ i, stepQ7Mask m₁ i = true → stepQ7Mask m₂ i = true := by
  intro i hi
  rw [stepQ7Mask_spec] at hi ⊢
  rcases hi with hm | ⟨u, v, w, hu, hv, hw, huv, hpar⟩
  · exact Or.inl (h i hm)
  · exact Or.inr ⟨u, v, w, h u hu, h v hv, h w hw, huv, hpar⟩

private theorem no_four_step_closure_q7_ordered :
    ∀ (a b c : Fin 7), a < b → b < c →
      (List.finRange 7).all (fun i ↦ (stepQ7Mask^[4]) (tripleMaskQ7 a b c) i) = false := by
  decide

private theorem no_four_step_closure_q7 {a b c : Fin 7}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ i : Fin 7, (stepQ7Mask^[4]) (tripleMaskQ7 a b c) i = false := by
  have hall_false :
      (List.finRange 7).all (fun i ↦ (stepQ7Mask^[4]) (tripleMaskQ7 a b c) i) = false := by
    have hsort : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c →
        ∃ x y z : Fin 7, x < y ∧ y < z ∧
          ∀ i : Fin 7, tripleMaskQ7 a b c i = tripleMaskQ7 x y z i := by
      decide
    rcases hsort a b c hab hac hbc with ⟨x, y, z, hxy, hyz, hmask⟩
    rw [funext hmask]
    exact no_four_step_closure_q7_ordered x y z hxy hyz
  by_contra hnot
  push Not at hnot
  have htrue :
      (List.finRange 7).all (fun i ↦ (stepQ7Mask^[4]) (tripleMaskQ7 a b c) i) = true := by
    rw [List.all_eq_true]
    intro i _
    cases hval : (stepQ7Mask^[4]) (tripleMaskQ7 a b c) i
    · exact False.elim (hnot i hval)
    · rfl
  rw [hall_false] at htrue
  exact Bool.false_ne_true htrue

/-- `sepQ7` has no monotonically contagious triangle ($\neg M(Q_7)$). -/
theorem not_hasMonotoneContagiousTriangle_sepQ7 : ¬ HasMonotoneContagiousTriangle sepQ7 := by
  classical
  intro hM
  rcases (hasMonotoneContagiousTriangle_iff.mp hM) with ⟨T, hMT⟩
  rcases (isMonotoneContagiousTriangle_iff.mp hMT) with ⟨hTA, hTcard, hTcol, ha_ord⟩
  have hreach := (isMonotoneContagiousTriangle_iff_reflTransGen_monotoneAddStep hTA hTcard hTcol).mp
    hMT
  let pull : Finset (EuclideanSpace ℝ (Fin 2)) → Finset (Fin 7) := fun U ↦
    Finset.univ.filter fun i : Fin 7 ↦ q7Pt i ∈ U
  let maskOf : Finset (EuclideanSpace ℝ (Fin 2)) → Fin 7 → Bool := fun U i ↦
    decide (q7Pt i ∈ U)
  have hpull_image : ∀ {U : Finset (EuclideanSpace ℝ (Fin 2))}, U ⊆ sepQ7 →
      (pull U).image q7Pt = U := by
    intro U hUA
    ext x
    simp only [pull, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hiU, rfl⟩; exact hiU
    · intro hxU
      rcases Finset.mem_image.mp (hUA hxU) with ⟨i, _, rfl⟩
      exact ⟨i, hxU, rfl⟩
  have hpull_card : ∀ {U : Finset (EuclideanSpace ℝ (Fin 2))}, U ⊆ sepQ7 →
      (pull U).card = U.card := by
    intro U hUA
    calc (pull U).card = ((pull U).image q7Pt).card :=
          (Finset.card_image_of_injective _ q7Pt_injective).symm
      _ = U.card := congrArg Finset.card (hpull_image hUA)
  suffices hinv : ∀ U : Finset (EuclideanSpace ℝ (Fin 2)),
      Relation.ReflTransGen (MonotoneAddStep sepQ7) T U →
      U ⊆ sepQ7 ∧ ∃ t : ℕ, U.card = 3 + t ∧
        ∀ i : Fin 7, maskOf U i = true → (stepQ7Mask^[t]) (maskOf T) i = true by
    obtain ⟨_, t, ht_card, hsub_univ⟩ := hinv sepQ7 hreach
    have ht4 : t = 4 := by rw [sepQ7_card] at ht_card; omega
    subst ht4
    have hT0_card : (pull T).card = 3 := (hpull_card hTA).trans hTcard
    rcases Finset.card_eq_three.mp hT0_card with ⟨a, b, c, hab, hac, hbc, hT0_eq⟩
    have hmaskT : maskOf T = tripleMaskQ7 a b c := by
      ext i
      have hi_iff : i ∈ pull T ↔ i = a ∨ i = b ∨ i = c := by
        rw [hT0_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
      simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and] at hi_iff
      apply Bool.eq_iff_iff.mpr
      simp only [maskOf, tripleMaskQ7, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, or_assoc]
      exact hi_iff
    obtain ⟨i₀, hi₀_false⟩ := no_four_step_closure_q7 hab hac hbc
    have hi₀_true : (stepQ7Mask^[4]) (tripleMaskQ7 a b c) i₀ = true := by
      rw [← hmaskT]
      exact hsub_univ i₀ (by simp [maskOf, q7Pt_mem_sepQ7])
    rw [hi₀_false] at hi₀_true
    exact Bool.false_ne_true hi₀_true
  intro U hU
  induction hU with
  | refl => exact ⟨hTA, 0, hTcard, fun _ h ↦ h⟩
  | @tail U₁ U₂ _ hstep ih =>
    rcases ih with ⟨hU₁A, t, hcard₁, hsub₁⟩
    rcases (monotoneAddStep_iff.mp hstep) with
      ⟨y, hyA, hyU₁, x, hxU₁, p, hpU₁, q, hqU₁, hpq, hpar, rfl⟩
    refine ⟨Finset.insert_subset hyA hU₁A, t + 1, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hyU₁, hcard₁]; omega
    · rcases Finset.mem_image.mp hyA with ⟨my, _, rfl⟩
      rcases Finset.mem_image.mp (hU₁A hxU₁) with ⟨mx, _, rfl⟩
      rcases Finset.mem_image.mp (hU₁A hpU₁) with ⟨mp, _, rfl⟩
      rcases Finset.mem_image.mp (hU₁A hqU₁) with ⟨mq, _, rfl⟩
      have hmpq : mp ≠ mq := fun h ↦ hpq (congrArg q7Pt h)
      have hint_par : intParBool (q7Coords mx) (q7Coords my) (q7Coords mp) (q7Coords mq) = true :=
        (areParallelVec_intPt2_iff
          (q7Coords_injective.ne fun h ↦ hyU₁ (congrArg q7Pt h ▸ hxU₁))
          (q7Coords_injective.ne hmpq)).mp hpar
      have hstep_my : stepQ7Mask (maskOf U₁) my = true :=
        stepQ7Mask_spec.mpr (Or.inr ⟨mp, mq, mx,
          by simp [maskOf, hpU₁], by simp [maskOf, hqU₁], by simp [maskOf, hxU₁],
          hmpq, hint_par⟩)
      have hmask_ins : ∀ i : Fin 7,
          maskOf (insert (q7Pt my) U₁) i = true → stepQ7Mask (maskOf U₁) i = true := by
        intro i hi
        simp only [maskOf, decide_eq_true_eq, Finset.mem_insert] at hi
        rcases hi with heq | hiU₁
        · rw [q7Pt_injective heq]; exact hstep_my
        · exact stepQ7Mask_spec.mpr (Or.inl (by simp [maskOf, hiU₁]))
      intro i hi
      rw [Function.iterate_succ_apply']
      exact stepQ7Mask_mono hsub₁ i (hmask_ins i hi)

/-! #### Separation $P_3 \not\Leftarrow P_4$: The $6$-Point Set $Q_6$ -/

private def q6Coords : Fin 6 → ℤ × ℤ :=
  ![(1, 5), (0, 4), (2, 4), (4, 3), (2, 1), (4, 0)]

private theorem q6Coords_injective : Function.Injective q6Coords := by
  decide

private noncomputable def q6Pt (i : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  intPt2 (q6Coords i)

private theorem q6Pt_injective : Function.Injective q6Pt :=
  intPt2_injective.comp q6Coords_injective

/-- The $6$-point planar configuration
$Q_6 = \{(1,5), (0,4), (2,4), (4,3), (2,1), (4,0)\}$. -/
noncomputable def sepQ6 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image q6Pt

/-- Cardinality of `sepQ6`. -/
theorem sepQ6_card : sepQ6.card = 6 := by
  change (Finset.univ.image q6Pt).card = 6
  rw [Finset.card_image_of_injective _ q6Pt_injective, Finset.card_univ, Fintype.card_fin]

private theorem q6Pt_mem_sepQ6 (i : Fin 6) : q6Pt i ∈ sepQ6 :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

private theorem q6_singly_horizontal :
    ∀ i j : Fin 6, i ≠ j → intParBool (q6Coords i) (q6Coords j) (0, 4) (2, 4) = true →
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  decide

/-- `sepQ6` is not an all-even set (its horizontal direction $(1, 0)$ is singly determined by
$(0, 4)$ and $(2, 4)$). -/
theorem not_isAllEven_sepQ6 : ¬ IsAllEven sepQ6 := by
  have h12 : q6Pt 1 ≠ q6Pt 2 := q6Pt_injective.ne (by decide)
  let d₀ := Projectivization.mk ℝ (q6Pt 2 - q6Pt 1) (sub_ne_zero.mpr h12.symm)
  have hsd : SinglyDetermines sepQ6 d₀ := by
    rw [singlyDetermines_iff]
    refine ⟨q6Pt 1, q6Pt_mem_sepQ6 1, q6Pt 2, q6Pt_mem_sepQ6 2, h12, rfl, ?_⟩
    intro r hr s hs hrs hdir
    rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hs with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h ↦ hrs (congrArg q6Pt h)
    have hpar : AreParallelVec (q6Pt j - q6Pt i) (q6Pt 2 - q6Pt 1) :=
      (projectivization_mk_eq_iff_areParallelVec _ _ _ _).mp hdir
    have hint : intParBool (q6Coords i) (q6Coords j) (0, 4) (2, 4) = true :=
      (areParallelVec_intPt2_iff (q6Coords_injective.ne hij) (by decide)).mp hpar
    rcases q6_singly_horizontal i j hij hint with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  exact hsd.not_isAllEven (by omega)

private noncomputable def q6Dir (i j : Fin 6) (hij : i ≠ j) :
    ℙ ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Projectivization.mk ℝ (q6Pt j - q6Pt i) (sub_ne_zero.mpr (q6Pt_injective.ne hij).symm)

private theorem q6Dir_eq_of_intPar {i₁ j₁ i₂ j₂ : Fin 6}
    (h1 : i₁ ≠ j₁) (h2 : i₂ ≠ j₂)
    (hp : intParBool (q6Coords i₁) (q6Coords j₁) (q6Coords i₂) (q6Coords j₂) = true) :
    q6Dir i₁ j₁ h1 = q6Dir i₂ j₂ h2 :=
  (projectivization_mk_eq_iff_areParallelVec _ _ _ _).mpr
    ((areParallelVec_intPt2_iff (q6Coords_injective.ne h1) (q6Coords_injective.ne h2)).mpr hp)

private theorem q6_triple_rigid {i j k : Fin 6}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hnpar : intParBool (q6Coords i) (q6Coords j) (q6Coords i) (q6Coords k) = false) :
    ({q6Pt i, q6Pt j, q6Pt k} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ rigidSubsetsLe sepQ6 4 := by
  classical
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {q6Pt i, q6Pt j, q6Pt k}
  have hSA : S ⊆ sepQ6 := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact q6Pt_mem_sepQ6 _
  have hcol : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hset : (S : Set (EuclideanSpace ℝ (Fin 2))) =
        {intPt2 (q6Coords i), intPt2 (q6Coords j), intPt2 (q6Coords k)} := by
      simp [S, q6Pt]
    rw [hset]
    exact not_collinear_intPt2_triple (q6Coords_injective.ne hij)
      (q6Coords_injective.ne hik) hnpar
  have hcard : S.card = 3 :=
    card_three_of_ne_sep (q6Pt_injective.ne hij) (q6Pt_injective.ne hik) (q6Pt_injective.ne hjk)
  exact mem_rigidSubsetsLe_iff.mpr ⟨hSA, hcol,
    isHeightRigid_of_noncollinear_triple (by simpa [S] using hcol),
    le_trans (le_of_eq hcard) (by decide)⟩

private theorem q6_quad_rigid {i j k l : Fin 6}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hncol3 : intParBool (q6Coords i) (q6Coords j) (q6Coords i) (q6Coords k) = false)
    (hpar_disj : intParBool (q6Coords i) (q6Coords k) (q6Coords j) (q6Coords l) = true) :
    ({q6Pt i, q6Pt j, q6Pt k, q6Pt l} : Finset (EuclideanSpace ℝ (Fin 2))) ∈
      rigidSubsetsLe sepQ6 4 := by
  classical
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {q6Pt i, q6Pt j, q6Pt k, q6Pt l}
  have hSA : S ⊆ sepQ6 := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact q6Pt_mem_sepQ6 _
  have hcard : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem (by
      simp [q6Pt_injective.ne hij, q6Pt_injective.ne hik, q6Pt_injective.ne hil]),
      card_three_of_ne_sep (q6Pt_injective.ne hjk) (q6Pt_injective.ne hjl)
        (q6Pt_injective.ne hkl)]
  have hcol : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hcolS
    have hsub3 : ({intPt2 (q6Coords i), intPt2 (q6Coords j), intPt2 (q6Coords k)} :
        Set (EuclideanSpace ℝ (Fin 2))) ⊆ (S : Set _) := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> simp [S, q6Pt]
    exact not_collinear_intPt2_triple (q6Coords_injective.ne hij)
      (q6Coords_injective.ne hik) hncol3 (hcolS.subset hsub3)
  have hrig : IsHeightRigid S := by
    rw [fourPoint_isHeightRigid_iff hcard hcol]
    refine Or.inr ⟨q6Pt i, by simp [S], q6Pt k, by simp [S], q6Pt j, by simp [S],
      q6Pt l, by simp [S], q6Pt_injective.ne hij, q6Pt_injective.ne hil,
      (q6Pt_injective.ne hjk).symm, q6Pt_injective.ne hkl, q6Pt_injective.ne hik,
      q6Pt_injective.ne hjl, ?_⟩
    exact (areParallelVec_intPt2_iff (q6Coords_injective.ne hik)
      (q6Coords_injective.ne hjl)).mpr hpar_disj
  exact mem_rigidSubsetsLe_iff.mpr ⟨hSA, hcol, hrig, le_of_eq hcard⟩

/-- `sepQ6` satisfies $4$-direction contagion ($P_4(Q_6)$ holds, starting from slopes $-1$ and
$1$). -/
theorem hasDirectionContagion_four_sepQ6 : HasDirectionContagion sepQ6 4 := by
  classical
  rw [hasDirectionContagion_iff]
  let d₁ := q6Dir 0 2 (by decide)
  let d₂ := q6Dir 0 1 (by decide)
  let L₀ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin 2))) := {d₁, d₂}
  have hd₁A : d₁ ∈ secantDirections sepQ6 :=
    mem_secantDirections_iff.mpr ⟨q6Pt 0, q6Pt_mem_sepQ6 0, q6Pt 2, q6Pt_mem_sepQ6 2,
      q6Pt_injective.ne (by decide), rfl⟩
  have hd₂A : d₂ ∈ secantDirections sepQ6 :=
    mem_secantDirections_iff.mpr ⟨q6Pt 0, q6Pt_mem_sepQ6 0, q6Pt 1, q6Pt_mem_sepQ6 1,
      q6Pt_injective.ne (by decide), rfl⟩
  have hne_dirs : ∀ {p₁ q₁ p₂ q₂ : Fin 6} (h1 : p₁ ≠ q₁) (h2 : p₂ ≠ q₂),
      intParBool (q6Coords p₁) (q6Coords q₁) (q6Coords p₂) (q6Coords q₂) = false →
      q6Dir p₁ q₁ h1 ≠ q6Dir p₂ q₂ h2 := by
    intro p₁ q₁ p₂ q₂ h1 h2 hfalse heq
    have hpar : AreParallelVec (intPt2 (q6Coords q₁) - intPt2 (q6Coords p₁))
        (intPt2 (q6Coords q₂) - intPt2 (q6Coords p₂)) :=
      (projectivization_mk_eq_iff_areParallelVec _ _ _ _).mp heq
    have htrue : intParBool (q6Coords p₁) (q6Coords q₁) (q6Coords p₂) (q6Coords q₂) = true :=
      (areParallelVec_intPt2_iff (q6Coords_injective.ne h1) (q6Coords_injective.ne h2)).mp hpar
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue
  have hd12 : d₁ ≠ d₂ := hne_dirs _ _ (by decide)
  have hL₀A : L₀ ⊆ secantDirections sepQ6 := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact hd₁A
    · have h := Finset.mem_singleton.mp hd'; rw [h]; exact hd₂A
  let U₁ := directionIter sepQ6 4 L₀ 1
  let U₂ := directionIter sepQ6 4 L₀ 2
  let U₃ := directionIter sepQ6 4 L₀ 3
  have hd₁_U₀ : d₁ ∈ directionIter sepQ6 4 L₀ 0 := by
    rw [directionIter_zero]; exact Finset.mem_insert.mpr (Or.inl rfl)
  have hd₂_U₀ : d₂ ∈ directionIter sepQ6 4 L₀ 0 := by
    rw [directionIter_zero]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
  have hd₁_U₁ : d₁ ∈ U₁ := directionIter_subset_succ sepQ6 4 L₀ 0 hd₁_U₀
  have hd₂_U₁ : d₂ ∈ U₁ := directionIter_subset_succ sepQ6 4 L₀ 0 hd₂_U₀
  have hS1 : ({q6Pt 0, q6Pt 1, q6Pt 2, q6Pt 5} : Finset _) ∈ rigidSubsetsLe sepQ6 4 :=
    q6_quad_rigid (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have hS1_step : ∀ {p q : Fin 6} (hpq : p ≠ q), q6Pt p ∈ ({q6Pt 0, q6Pt 1, q6Pt 2, q6Pt 5} :
      Finset _) → q6Pt q ∈ ({q6Pt 0, q6Pt 1, q6Pt 2, q6Pt 5} : Finset _) →
      q6Dir p q hpq ∈ U₁ := by
    intro p q hpq hpS hqS
    change q6Dir p q hpq ∈ directionIter sepQ6 4 L₀ 1
    rw [directionIter_succ, directionIter_zero, mem_directionStep_iff]
    refine Or.inr ⟨_, hS1, ⟨d₁, mem_secantDirections_iff.mpr ⟨q6Pt 0, by simp, q6Pt 2, by simp,
      q6Pt_injective.ne (by decide), rfl⟩, Finset.mem_insert.mpr (Or.inl rfl),
      d₂, mem_secantDirections_iff.mpr ⟨q6Pt 0, by simp, q6Pt 1, by simp,
      q6Pt_injective.ne (by decide), rfl⟩,
      Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl)), hd12⟩,
      mem_secantDirections_iff.mpr ⟨q6Pt p, hpS, q6Pt q, hqS,
        q6Pt_injective.ne hpq, rfl⟩⟩
  have h25_U₁ : q6Dir 2 5 (by decide) ∈ U₁ := hS1_step (by decide) (by simp) (by simp)
  have h12_U₁ : q6Dir 1 2 (by decide) ∈ U₁ := hS1_step (by decide) (by simp) (by simp)
  have h05_U₁ : q6Dir 0 5 (by decide) ∈ U₁ := hS1_step (by decide) (by simp) (by simp)
  have hS2 : ({q6Pt 2, q6Pt 3, q6Pt 4, q6Pt 5} : Finset _) ∈ rigidSubsetsLe sepQ6 4 :=
    q6_quad_rigid (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have h34_eq_d₂ : q6Dir 3 4 (by decide) = d₂ :=
    q6Dir_eq_of_intPar (by decide) (by decide) (by decide)
  have hne_25_34 : q6Dir 2 5 (by decide) ≠ q6Dir 3 4 (by decide) := hne_dirs _ _ (by decide)
  have h23_U₂ : q6Dir 2 3 (by decide) ∈ U₂ := by
    change q6Dir 2 3 (by decide) ∈ directionIter sepQ6 4 L₀ 2
    rw [directionIter_succ, mem_directionStep_iff]
    refine Or.inr ⟨_, hS2, ⟨q6Dir 2 5 (by decide),
      mem_secantDirections_iff.mpr ⟨q6Pt 2, by simp, q6Pt 5, by simp,
        q6Pt_injective.ne (by decide), rfl⟩, h25_U₁,
      q6Dir 3 4 (by decide),
      mem_secantDirections_iff.mpr ⟨q6Pt 3, by simp, q6Pt 4, by simp,
        q6Pt_injective.ne (by decide), rfl⟩, h34_eq_d₂ ▸ hd₂_U₁, hne_25_34⟩,
      mem_secantDirections_iff.mpr ⟨q6Pt 2, by simp, q6Pt 3, by simp,
        q6Pt_injective.ne (by decide), rfl⟩⟩
  have h24_U₂ : q6Dir 2 4 (by decide) ∈ U₂ := by
    change q6Dir 2 4 (by decide) ∈ directionIter sepQ6 4 L₀ 2
    rw [directionIter_succ, mem_directionStep_iff]
    refine Or.inr ⟨_, hS2, ⟨q6Dir 2 5 (by decide),
      mem_secantDirections_iff.mpr ⟨q6Pt 2, by simp, q6Pt 5, by simp,
        q6Pt_injective.ne (by decide), rfl⟩, h25_U₁,
      q6Dir 3 4 (by decide),
      mem_secantDirections_iff.mpr ⟨q6Pt 3, by simp, q6Pt 4, by simp,
        q6Pt_injective.ne (by decide), rfl⟩, h34_eq_d₂ ▸ hd₂_U₁, hne_25_34⟩,
      mem_secantDirections_iff.mpr ⟨q6Pt 2, by simp, q6Pt 4, by simp,
        q6Pt_injective.ne (by decide), rfl⟩⟩
  have hd₁_U₂ : d₁ ∈ U₂ := directionIter_subset_succ sepQ6 4 L₀ 1 hd₁_U₁
  have h12_U₂ : q6Dir 1 2 (by decide) ∈ U₂ := directionIter_subset_succ sepQ6 4 L₀ 1 h12_U₁
  have h05_U₂ : q6Dir 0 5 (by decide) ∈ U₂ := directionIter_subset_succ sepQ6 4 L₀ 1 h05_U₁
  have htri_step : ∀ {p q r : Fin 6} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r),
      intParBool (q6Coords p) (q6Coords q) (q6Coords p) (q6Coords r) = false →
      q6Dir p q hpq ∈ U₂ → q6Dir q r hqr ∈ U₂ →
      q6Dir p q hpq ≠ q6Dir q r hqr → q6Dir p r hpr ∈ U₃ := by
    intro p q r hpq hpr hqr hncol h1 h2 hne
    change q6Dir p r hpr ∈ directionIter sepQ6 4 L₀ 3
    rw [directionIter_succ, mem_directionStep_iff]
    refine Or.inr ⟨_, q6_triple_rigid hpq hpr hqr hncol,
      ⟨q6Dir p q hpq, mem_secantDirections_iff.mpr ⟨q6Pt p, by simp, q6Pt q, by simp,
        q6Pt_injective.ne hpq, rfl⟩, h1,
       q6Dir q r hqr, mem_secantDirections_iff.mpr ⟨q6Pt q, by simp, q6Pt r, by simp,
        q6Pt_injective.ne hqr, rfl⟩, h2, hne⟩,
      mem_secantDirections_iff.mpr ⟨q6Pt p, by simp, q6Pt r, by simp,
        q6Pt_injective.ne hpr, rfl⟩⟩
  have h03_U₃ : q6Dir 0 3 (by decide) ∈ U₃ :=
    htri_step (by decide) (by decide) (by decide) (by decide) hd₁_U₂ h23_U₂
      (hne_dirs _ _ (by decide))
  have h14_U₃ : q6Dir 1 4 (by decide) ∈ U₃ :=
    htri_step (by decide) (by decide) (by decide) (by decide) h12_U₂ h24_U₂
      (hne_dirs _ _ (by decide))
  have h04_U₃ : q6Dir 0 4 (by decide) ∈ U₃ :=
    htri_step (by decide) (by decide) (by decide) (by decide) hd₁_U₂ h24_U₂
      (hne_dirs _ _ (by decide))
  have h13_U₃ : q6Dir 1 3 (by decide) ∈ U₃ :=
    htri_step (by decide) (by decide) (by decide) (by decide) h12_U₂ h23_U₂
      (hne_dirs _ _ (by decide))
  have hall_U₃ : ∀ (i j : Fin 6) (hij : i ≠ j), q6Dir i j hij ∈ U₃ := by
    have h02_U₃ : q6Dir 0 2 (by decide) ∈ U₃ := directionIter_subset_succ sepQ6 4 L₀ 2 hd₁_U₂
    have h01_U₃ : q6Dir 0 1 (by decide) ∈ U₃ :=
      directionIter_subset_succ sepQ6 4 L₀ 2 (directionIter_subset_succ sepQ6 4 L₀ 1 hd₂_U₁)
    have h25_U₃ : q6Dir 2 5 (by decide) ∈ U₃ :=
      directionIter_subset_succ sepQ6 4 L₀ 2 (directionIter_subset_succ sepQ6 4 L₀ 1 h25_U₁)
    have h05_U₃ : q6Dir 0 5 (by decide) ∈ U₃ := directionIter_subset_succ sepQ6 4 L₀ 2 h05_U₂
    have h12_U₃ : q6Dir 1 2 (by decide) ∈ U₃ := directionIter_subset_succ sepQ6 4 L₀ 2 h12_U₂
    have h23_U₃ : q6Dir 2 3 (by decide) ∈ U₃ := directionIter_subset_succ sepQ6 4 L₀ 2 h23_U₂
    have h24_U₃ : q6Dir 2 4 (by decide) ∈ U₃ := directionIter_subset_succ sepQ6 4 L₀ 2 h24_U₂
    have hlt_U₃ : ∀ (i j : Fin 6) (hij : i < j), q6Dir i j (ne_of_lt hij) ∈ U₃ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact h01_U₃
      · exact h02_U₃
      · exact h03_U₃
      · exact h04_U₃
      · exact h05_U₃
      · exact h12_U₃
      · exact h13_U₃
      · exact h14_U₃
      · rw [q6Dir_eq_of_intPar (i₂ := 0) (j₂ := 2) (by decide) (by decide) (by decide)]
        exact h02_U₃
      · exact h23_U₃
      · exact h24_U₃
      · exact h25_U₃
      · rw [q6Dir_eq_of_intPar (i₂ := 0) (j₂ := 1) (by decide) (by decide) (by decide)]
        exact h01_U₃
      · rw [q6Dir_eq_of_intPar (i₂ := 2) (j₂ := 4) (by decide) (by decide) (by decide)]
        exact h24_U₃
      · rw [q6Dir_eq_of_intPar (i₂ := 2) (j₂ := 3) (by decide) (by decide) (by decide)]
        exact h23_U₃
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hlt_U₃ i j hlt
    · rw [q6Dir_eq_of_intPar hij (ne_of_lt hgt) (by simp [intParBool]; ring)]
      exact hlt_U₃ j i hgt
  refine ⟨d₁, d₂, isKContagiousPair_iff.mpr ⟨hd₁A, hd₂A, hd12, Finset.Subset.antisymm
    (directionClosure_subset_secantDirections 4 hL₀A) fun d hd ↦ ?_⟩⟩
  rcases mem_secantDirections_iff.mp hd with ⟨p, hp, q, hq, hpq, rfl⟩
  rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
  have hij : i ≠ j := fun h ↦ hpq (congrArg q6Pt h)
  rw [mem_directionClosure_iff hL₀A]
  exact ⟨3, hall_U₃ i j hij⟩

private def q6Part : Fin 9 → Fin 6 → Fin 3 :=
  ![![0, 0, 0, 1, 1, 0],
    ![0, 0, 1, 0, 0, 2],
    ![0, 1, 0, 0, 1, 1],
    ![0, 1, 0, 1, 0, 1],
    ![0, 1, 2, 0, 2, 0],
    ![0, 1, 2, 2, 0, 0],
    ![0, 1, 1, 1, 2, 2],
    ![0, 1, 1, 2, 1, 2],
    ![0, 0, 1, 1, 1, 1]]

private theorem q6Part_terminal :
    ∀ (k : Fin 9) (p q : Fin 6), p < q → q6Part k p = q6Part k q →
      ∀ (x y : Fin 6), x < y →
        intParBool (q6Coords x) (q6Coords y) (q6Coords p) (q6Coords q) = true →
        q6Part k x = q6Part k y := by
  decide

private theorem q6Part_covers_triples :
    ∀ (u v w : Fin 6), ∃ k : Fin 9,
      q6Part k u = q6Part k v ∧ q6Part k u = q6Part k w := by
  decide

private theorem q6Part_nontrivial :
    ∀ k : Fin 9, ∃ i j : Fin 6, q6Part k i ≠ q6Part k j := by
  decide

/-- `sepQ6` has no contagious triangle ($\neg C(Q_6)$), since every triangle is trapped inside one
of the nine terminal partitions of $Q_6$. -/
theorem not_hasContagiousTriangle_sepQ6 : ¬ HasContagiousTriangle sepQ6 := by
  classical
  intro hC
  rcases (hasContagiousTriangle_iff.mp hC) with ⟨T, hT⟩
  rcases (isContagiousTriangle_iff.mp hT) with ⟨hTA, hTcard, _, hTall⟩
  rcases Finset.card_eq_three.mp hTcard with ⟨a, b, c, _, _, _, hTeq⟩
  subst hTeq
  rcases Finset.mem_image.mp (hTA (by simp : a ∈ ({a, b, c} : Finset _))) with ⟨u, _, rfl⟩
  rcases Finset.mem_image.mp (hTA (by simp : b ∈ ({q6Pt u, b, c} : Finset _))) with ⟨v, _, rfl⟩
  rcases Finset.mem_image.mp (hTA (by simp : c ∈ ({q6Pt u, q6Pt v, c} : Finset _))) with ⟨w, _, rfl⟩
  obtain ⟨k, huv, huw⟩ := q6Part_covers_triples u v w
  have hpart_inv : ∀ x y : EuclideanSpace ℝ (Fin 2),
      trianglePartitionRel sepQ6 {q6Pt u, q6Pt v, q6Pt w} x y →
      ∀ (i j : Fin 6), q6Pt i = x → q6Pt j = y → q6Part k i = q6Part k j := by
    intro x y hrel
    induction hrel with
    | refl _ =>
      intro i j hi hj
      rw [q6Pt_injective (hi.trans hj.symm)]
    | base _ _ hxT hyT =>
      intro i j hi hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxT hyT
      have hiu : q6Part k i = q6Part k u := by
        rcases hxT with h1 | h2 | h3
        · rw [q6Pt_injective (hi.trans h1)]
        · rw [q6Pt_injective (hi.trans h2)]; exact huv.symm
        · rw [q6Pt_injective (hi.trans h3)]; exact huw.symm
      have hju : q6Part k j = q6Part k u := by
        rcases hyT with h1 | h2 | h3
        · rw [q6Pt_injective (hj.trans h1)]
        · rw [q6Pt_injective (hj.trans h2)]; exact huv.symm
        · rw [q6Pt_injective (hj.trans h3)]; exact huw.symm
      exact hiu.trans hju.symm
    | symm _ ih =>
      intro i j hi hj
      exact (ih j i hj hi).symm
    | trans h₁ h₂ ih₁ ih₂ =>
      intro i j hi hj
      have hzA : _ ∈ sepQ6 := (trianglePartitionRel_mem_iff_sep h₁).mp
        (hi ▸ q6Pt_mem_sepQ6 i)
      rcases Finset.mem_image.mp hzA with ⟨m, _, hm⟩
      exact (ih₁ i m hi hm).trans (ih₂ m j hm hj)
    | @merge p q x₀ y₀ hp hq hpq _ hx hy hpar ih =>
      intro i j hi hj
      by_cases hij : i = j
      · rw [hij]
      · rcases Finset.mem_image.mp hp with ⟨ip, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨iq, _, rfl⟩
        have hipq : ip ≠ iq := fun h ↦ hpq (congrArg q6Pt h)
        have hpart_pq : q6Part k ip = q6Part k iq := ih ip iq rfl rfl
        have hint : intParBool (q6Coords i) (q6Coords j) (q6Coords ip) (q6Coords iq) = true := by
          rw [← hi, ← hj] at hpar
          exact (areParallelVec_intPt2_iff (q6Coords_injective.ne hij)
            (q6Coords_injective.ne hipq)).mp hpar
        have h_ord : ∀ (a₁ a₂ b₁ b₂ : Fin 6), a₁ ≠ a₂ → b₁ ≠ b₂ →
            q6Part k b₁ = q6Part k b₂ →
            intParBool (q6Coords a₁) (q6Coords a₂) (q6Coords b₁) (q6Coords b₂) = true →
            q6Part k a₁ = q6Part k a₂ := by
          intro a₁ a₂ b₁ b₂ ha12 hb12 hb hpar_ab
          have hflip : ∀ (p₁ p₂ q₁ q₂ : Fin 6),
              intParBool (q6Coords p₁) (q6Coords p₂) (q6Coords q₁) (q6Coords q₂) = true →
              intParBool (q6Coords p₂) (q6Coords p₁) (q6Coords q₁) (q6Coords q₂) = true := by
            intro p₁ p₂ q₁ q₂ h
            simp only [intParBool_eq_true_iff] at h ⊢; linarith
          have hflipR : ∀ (p₁ p₂ q₁ q₂ : Fin 6),
              intParBool (q6Coords p₁) (q6Coords p₂) (q6Coords q₁) (q6Coords q₂) = true →
              intParBool (q6Coords p₁) (q6Coords p₂) (q6Coords q₂) (q6Coords q₁) = true := by
            intro p₁ p₂ q₁ q₂ h
            simp only [intParBool_eq_true_iff] at h ⊢; linarith
          rcases lt_or_gt_of_ne ha12 with ha_lt | ha_gt
          · rcases lt_or_gt_of_ne hb12 with hb_lt | hb_gt
            · exact q6Part_terminal k b₁ b₂ hb_lt hb a₁ a₂ ha_lt hpar_ab
            · exact q6Part_terminal k b₂ b₁ hb_gt hb.symm a₁ a₂ ha_lt (hflipR _ _ _ _ hpar_ab)
          · rcases lt_or_gt_of_ne hb12 with hb_lt | hb_gt
            · exact (q6Part_terminal k b₁ b₂ hb_lt hb a₂ a₁ ha_gt (hflip _ _ _ _ hpar_ab)).symm
            · exact (q6Part_terminal k b₂ b₁ hb_gt hb.symm a₂ a₁ ha_gt
                (hflip _ _ _ _ (hflipR _ _ _ _ hpar_ab))).symm
        exact h_ord i j ip iq hij hipq hpart_pq hint
  obtain ⟨i₀, j₀, hne⟩ := q6Part_nontrivial k
  exact hne (hpart_inv (q6Pt i₀) (q6Pt j₀)
    (hTall (q6Pt i₀) (q6Pt_mem_sepQ6 i₀) (q6Pt j₀) (q6Pt_mem_sepQ6 j₀)) i₀ j₀ rfl rfl)

/-- `sepQ6` does not satisfy $3$-direction contagion ($\neg P_3(Q_6)$). -/
theorem not_hasDirectionContagion_three_sepQ6 : ¬ HasDirectionContagion sepQ6 3 := by
  have hcol : ¬ Collinear ℝ (sepQ6 : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hcol6
    have hsub3 : ({intPt2 (q6Coords 0), intPt2 (q6Coords 1), intPt2 (q6Coords 2)} :
        Set (EuclideanSpace ℝ (Fin 2))) ⊆ (sepQ6 : Set _) := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_coe.mpr (q6Pt_mem_sepQ6 0)
      · exact Finset.mem_coe.mpr (q6Pt_mem_sepQ6 1)
      · exact Finset.mem_coe.mpr (q6Pt_mem_sepQ6 2)
    exact not_collinear_intPt2_triple (by decide) (by decide) (by decide) (hcol6.subset hsub3)
  rw [← hasContagiousTriangle_iff_hasDirectionContagion_three hcol]
  exact not_hasContagiousTriangle_sepQ6

end Separation

end Papers.arxiv_2610_38864
