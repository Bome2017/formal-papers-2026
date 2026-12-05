module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnus Boman, "A Catalogue of Properties of
   Binary Relations: Entailments, Incompatibilities, and Independence Results", arXiv:2609.13317
   (v1), https://arxiv.org/abs/2609.13317. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13317.CertifiedModels
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat

/-!
# Certified Model Existence for the 37 Meet-Irreducible Horn-Closed Profiles

This module formalizes the universe-polymorphic model existence theorems for all 37
meet-irreducible consistent Horn-closed profiles `wProfile01`--`wProfile37` and their critical
negative sets `wCritNeg01`--`wCritNeg37` (,
,  in `arXiv:2609.13317v1`).

## Main declarations

- `RelProperty.exists_model_wProfile01`--`RelProperty.exists_model_wProfile37`: universe-polymorphic
  (`Type u`) model existence for each of the 37 profiles and refutation of its critical negative
  properties.
- `RelProperty.wProfile`, `RelProperty.wCritNeg`, `RelProperty.exists_model_wProfile`.

## Source correspondence

- `binary_relations_catalogue_Final.tex`:
  `RelProperty.exists_model_wProfile01`--`RelProperty.exists_model_wProfile37`,
  `RelProperty.wProfile`, `RelProperty.wCritNeg`, `RelProperty.exists_model_wProfile`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_13317

open SetRel

universe u

namespace RelProperty

/-! ### Certified model existence theorems for `W01`--`W37` in any universe `u` -/

/-- Certified model for `W01` (`{.p2, .p3, .p5, .p6, .p8}`, refuting `.p14`): the binary tree
$y \in \{2x + 1, 2x + 2\}$ on $\mathbb{N}$. -/
theorem exists_model_wProfile01 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile01 ∧ ∀ q ∈ wCritNeg01, ¬ q.Holds R := by
  refine exists_model_ulift.{u, 0} natBinaryTree ?_ ?_
  · have h6 : IsAsymm natBinaryTree := by
      intro x y hxy hyx
      simp only [mem_natBinaryTree_iff] at hxy hyx
      omega
    rintro p (rfl | rfl | rfl | rfl | rfl)
    · exact isIrrefl_of_isAsymm h6
    · exact fun x ↦ ⟨2 * x + 1, Or.inl rfl⟩
    · exact isAntisymm_of_isAsymm h6
    · exact h6
    · intro x y z hxy hyz hxz
      simp only [mem_natBinaryTree_iff] at hxy hyz hxz
      omega
  · rintro q (rfl : q = .p14) h14
    obtain ⟨w, h1w, h2w⟩ := h14 (x := 0) (y := 1) (z := 2) (Or.inl rfl) (Or.inr rfl)
    simp only [mem_natBinaryTree_iff] at h1w h2w
    omega

/-- Certified model for `W02` (`{.p2, .p5, .p6, .p7, .p8, .p9}`, refuting `.p15`): two diverging
edges `[(0, 1), (0, 2)]` on `Fin 3`. -/
theorem exists_model_wProfile02 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile02 ∧ ∀ q ∈ wCritNeg02, ¬ q.Holds R :=
  exists_model_ulift.{u, 0} (ofPairList (D := Fin 3) [(0, 1), (0, 2)]) (by decide) (by decide)

/-- Certified model for `W03` (`{.p1, .p3, .p5, .p7, .p10}`, refuting `.p14`): reflexive 3-point
fork `[(0, 0), (0, 1), (0, 2), (1, 1), (2, 2)]` on `Fin 3`. -/
theorem exists_model_wProfile03 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile03 ∧ ∀ q ∈ wCritNeg03, ¬ q.Holds R :=
  exists_model_ulift.{u, 0}
    (ofPairList (D := Fin 3) [(0, 0), (0, 1), (0, 2), (1, 1), (2, 2)]) (by decide) (by decide)

/-- Certified model for `W04` (`{.p2, .p3, .p5, .p6, .p7, .p10}`, refuting `.p14`): the dense fork
`ratDenseFork` on $\mathbb{Q} \times \mathrm{Bool}$. -/
theorem exists_model_wProfile04 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile04 ∧ ∀ q ∈ wCritNeg04, ¬ q.Holds R := by
  refine exists_model_ulift.{u, 0} ratDenseFork ?_ ?_
  · have h2 : ratDenseFork.IsIrrefl := ⟨fun u hu ↦ lt_irrefl u.1 hu.1⟩
    have h7 : ratDenseFork.IsTrans :=
      ⟨fun _ _ _ ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨lt_trans h1 h3, fun hu ↦ (h2 hu).trans (h4 (lt_trans hu h1))⟩⟩
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact h2
    · exact fun ⟨a, b⟩ ↦ ⟨(a + 1, b), lt_add_one a, fun _ ↦ rfl⟩
    · exact isAntisymm_of_isIrrefl_of_isTrans h2 h7
    · exact isAsymm_of_isIrrefl_of_isTrans h2 h7
    · exact h7
    · exact fun ⟨a, _⟩ ⟨b, j⟩ ⟨hab, hij⟩ ↦ ⟨((a + b) / 2, j),
        ⟨left_lt_add_div_two.mpr hab, hij⟩, ⟨add_div_two_lt_right.mpr hab, fun _ ↦ rfl⟩⟩
  · rintro q (rfl : q = .p14) h14
    have h01f : (((0 : ℚ), false), ((1 : ℚ), false)) ∈ ratDenseFork :=
      ⟨zero_lt_one, fun h ↦ False.elim (lt_irrefl 0 h)⟩
    have h01t : (((0 : ℚ), false), ((1 : ℚ), true)) ∈ ratDenseFork :=
      ⟨zero_lt_one, fun h ↦ False.elim (lt_irrefl 0 h)⟩
    obtain ⟨w, hfw, htw⟩ := h14 h01f h01t
    exact Bool.false_ne_true ((hfw.2 zero_lt_one).trans (htw.2 zero_lt_one).symm)

/-- Certified model for `W05` (`{.p2, .p3, .p5, .p6, .p8, .p14}`, refuting `.p15`): 4-point
diamond cycle `[(0, 1), (1, 2), (1, 3), (2, 0), (3, 0)]` on `Fin 4`. -/
theorem exists_model_wProfile05 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile05 ∧ ∀ q ∈ wCritNeg05, ¬ q.Holds R :=
  exists_model_ulift.{u, 0}
    (ofPairList (D := Fin 4) [(0, 1), (1, 2), (1, 3), (2, 0), (3, 0)]) (by decide) (by decide)

/-- Certified model for `W06` (`{.p2, .p3, .p4, .p8, .p9, .p14}`, refuting `.p12, .p15`): symmetric
star `[(0, 1), (0, 2), (1, 0), (2, 0)]` on `Fin 3`. -/
theorem exists_model_wProfile06 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile06 ∧ ∀ q ∈ wCritNeg06, ¬ q.Holds R :=
  exists_model_ulift.{u, 0}
    (ofPairList (D := Fin 3) [(0, 1), (0, 2), (1, 0), (2, 0)]) (by decide) (by decide)

/-- Certified model for `W07` (`{.p1, .p3, .p4, .p10, .p14}`, refuting `.p7, .p13, .p15`):
reflexive symmetric star `[(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 2)]` on `Fin 3`. -/
theorem exists_model_wProfile07 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile07 ∧ ∀ q ∈ wCritNeg07, ¬ q.Holds R :=
  exists_model_ulift.{u, 0}
    (ofPairList (D := Fin 3) [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 2)])
    (by decide) (by decide)

/-- Certified model for `W08` (`{.p1, .p3, .p5, .p7, .p10, .p14}`, refuting `.p15`): 4-element
boolean diamond poset on `Fin 4`. -/
theorem exists_model_wProfile08 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile08 ∧ ∀ q ∈ wCritNeg08, ¬ q.Holds R :=
  exists_model_ulift.{u, 0}
    (ofPairList (D := Fin 4)
      [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 3), (2, 2), (2, 3), (3, 3)])
    (by decide) (by decide)

/-- Certified model for `W09` (`{.p2, .p3, .p4, .p9, .p10, .p14}`, refuting `.p12, .p15`):
complete tripartite-like irreflexive symmetric graph on `Fin 4` missing edge `{2, 3}`. -/
theorem exists_model_wProfile09 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile09 ∧ ∀ q ∈ wCritNeg09, ¬ q.Holds R :=
  exists_model_ulift.{u, 0}
    (ofPairList (D := Fin 4)
      [(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (3, 0), (3, 1)])
    (by decide) (by decide)

/-- Certified model for `W10` (`{.p2, .p3, .p5, .p6, .p7, .p9, .p10, .p14}`, refuting `.p15`):
strict weak order `pullbackLt Prod.fst` with 2-point indifference classes on
$\mathbb{Q} \times \mathrm{Bool}$. -/
theorem exists_model_wProfile10 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile10 ∧ ∀ q ∈ wCritNeg10, ¬ q.Holds R := by
  have h3 : (pullbackLt (Prod.fst : ℚ × Bool → ℚ)).IsSerial :=
    fun ⟨q, b⟩ ↦ ⟨(q + 1, b), lt_add_one q⟩
  have h10 : IsDense (pullbackLt (Prod.fst : ℚ × Bool → ℚ)) := by
    intro ⟨q, _⟩ ⟨r, _⟩ (hqr : q < r)
    exact ⟨((q + r) / 2, false), left_lt_add_div_two.mpr hqr, add_div_two_lt_right.mpr hqr⟩
  refine exists_model_ulift.{u, 0} (pullbackLt (Prod.fst : ℚ × Bool → ℚ))
    (satisfiesTheory_of_pullbackLt (fun _ ↦ h3) (fun _ ↦ h10)
      (fun h ↦ by have h' := mem_wProfile10_iff.mp h; simp at h')
      (fun _ ↦ isConvergent_pullbackLt_of_isSerial h3)
      (fun h ↦ by have h' := mem_wProfile10_iff.mp h; simp at h') (by decide)) ?_
  rintro q (rfl : q = .p15) h15
  rcases h15 (x := (0, false)) (y := (1, false)) (z := (1, true))
    (zero_lt_one : (0 : ℚ) < 1) (zero_lt_one : (0 : ℚ) < 1) with hlt | hgt | heq
  · exact lt_irrefl (1 : ℚ) hlt
  · exact lt_irrefl (1 : ℚ) hgt
  · exact Bool.false_ne_true (congrArg Prod.snd heq)

/-- Certified model for `W11` (`{.p2, .p5, .p6, .p7, .p8, .p15}`, refuting `.p9`): single edge
`[(0, 1)]` with an isolated third point on `Fin 3`. -/
theorem exists_model_wProfile11 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile11 ∧ ∀ q ∈ wCritNeg11, ¬ q.Holds R :=
  exists_model_ulift.{u, 0} (ofPairList (D := Fin 3) [(0, 1)]) (by decide) (by decide)

/-- Certified model for `W12` (`{.p2, .p5, .p6, .p7, .p8, .p9, .p12, .p15}`, refuting
`.p4, .p10, .p13, .p14`): single edge `[(0, 1)]` on `Fin 2`. -/
theorem exists_model_wProfile12 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile12 ∧ ∀ q ∈ wCritNeg12, ¬ q.Holds R :=
  exists_model_ulift.{u, 0} (ofPairList (D := Fin 2) [(0, 1)]) (by decide) (by decide)

/-- Certified model for `W13` (`{.p2, .p3, .p5, .p6, .p10, .p12, .p15}`, refuting `.p14`):
blown-up 4-vertex tournament `ratBlownUpTour4` on `(Fin 3 × ℚ) ⊕ Unit`. -/
theorem exists_model_wProfile13 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile13 ∧ ∀ q ∈ wCritNeg13, ¬ q.Holds R := by
  refine exists_model_ulift.{u, 0} ratBlownUpTour4 ?_ ?_
  · have h3 : ratBlownUpTour4.IsSerial := by
      rintro (⟨i, q⟩ | ⟨⟩)
      · exact ⟨.inl (i, q + 1), Or.inl ⟨rfl, lt_add_one q⟩⟩
      · exact ⟨.inl (2, 0), rfl⟩
    have h6 : IsAsymm ratBlownUpTour4 := by
      rintro (⟨i, q⟩ | ⟨⟩) (⟨j, r⟩ | ⟨⟩) huv hvu
      · rcases huv with ⟨rfl, hqr⟩ | htuv
        · rcases hvu with ⟨_, hrq⟩ | htvu
          · exact lt_asymm hqr hrq
          · exact Bool.false_ne_true ((tour4Edge_irrefl (.inl i)).symm.trans htvu)
        · rcases hvu with ⟨rfl, _⟩ | htvu
          · exact Bool.false_ne_true ((tour4Edge_irrefl (.inl j)).symm.trans htuv)
          · exact Bool.false_ne_true ((tour4Edge_asymm _ _ htuv).symm.trans htvu)
      · exact Bool.false_ne_true ((tour4Edge_asymm _ _ huv).symm.trans hvu)
      · exact Bool.false_ne_true ((tour4Edge_asymm _ _ huv).symm.trans hvu)
      · exact huv
    have h10 : IsDense ratBlownUpTour4 := by
      rintro (⟨i, q⟩ | ⟨⟩) (⟨j, r⟩ | ⟨⟩) huv
      · rcases huv with ⟨rfl, hqr⟩ | htuv
        · exact ⟨.inl (i, (q + r) / 2), Or.inl ⟨rfl, left_lt_add_div_two.mpr hqr⟩,
            Or.inl ⟨rfl, add_div_two_lt_right.mpr hqr⟩⟩
        · exact ⟨.inl (i, q + 1), Or.inl ⟨rfl, lt_add_one q⟩, Or.inr htuv⟩
      · exact ⟨.inl (i, q + 1), Or.inl ⟨rfl, lt_add_one q⟩, huv⟩
      · have hj : j = 2 := (tour4Edge_inr_inl_iff j).mp huv
        subst hj
        exact ⟨.inl (2, r - 1), rfl, Or.inl ⟨rfl, sub_one_lt r⟩⟩
      · exact False.elim huv
    have h12 : IsConnex ratBlownUpTour4 := by
      rintro (⟨i, q⟩ | ⟨⟩) (⟨j, r⟩ | ⟨⟩)
      · by_cases hij : i = j
        · subst hij
          rcases lt_trichotomy q r with hlt | rfl | hgt
          · exact Or.inl (Or.inl ⟨rfl, hlt⟩)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl (Or.inl ⟨rfl, hgt⟩))
        · rcases tour4Edge_total (.inl i) (.inl j) (fun h ↦ hij (Sum.inl.inj h)) with hab | hba
          · exact Or.inl (Or.inr hab)
          · exact Or.inr (Or.inl (Or.inr hba))
      · rcases tour4Edge_total (.inl i) (.inr ()) Sum.inl_ne_inr with hab | hba
        · exact Or.inl hab
        · exact Or.inr (Or.inl hba)
      · rcases tour4Edge_total (.inr ()) (.inl j) Sum.inr_ne_inl with hab | hba
        · exact Or.inl hab
        · exact Or.inr (Or.inl hba)
      · exact Or.inr (Or.inr rfl)
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact isIrrefl_of_isAsymm h6
    · exact h3
    · exact isAntisymm_of_isAsymm h6
    · exact h6
    · exact h10
    · exact h12
    · exact isWeaklyConnex_of_isConnex h12
  · rintro q (rfl : q = .p14) h14
    have hxy : (.inl (0, 0), .inl (1, 0)) ∈ ratBlownUpTour4 := Or.inr rfl
    have hxz : (.inl (0, 0), .inr ()) ∈ ratBlownUpTour4 := rfl
    obtain ⟨⟨j, r⟩ | ⟨⟩, hyw, hzw⟩ := h14 hxy hxz
    · have hj : j = 2 := (tour4Edge_inr_inl_iff j).mp hzw
      subst hj
      rcases hyw with ⟨h12, _⟩ | ht12
      · exact absurd h12 (by decide)
      · exact Bool.false_ne_true ht12
    · exact hzw

/-- Certified model for `W14` (`{.p2, .p3, .p9, .p10, .p12, .p15}`, refuting `.p14`):
`fin3BoolComplPO` on `Fin 3 × Bool`. -/
theorem exists_model_wProfile14 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile14 ∧ ∀ q ∈ wCritNeg14, ¬ q.Holds R :=
  exists_model_ulift.{u, 0} fin3BoolComplPO (by decide) (by decide)

/-- Certified model for `W15` (`{.p2, .p5, .p6, .p7, .p9, .p10, .p12, .p15}`, refuting `.p14`):
the strict order on non-positive rationals `{q : ℚ // q ≤ 0}`. -/
theorem exists_model_wProfile15 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile15 ∧ ∀ q ∈ wCritNeg15, ¬ q.Holds R := by
  let D := {q : ℚ // q ≤ 0}
  have : Nonempty D := ⟨⟨0, le_rfl⟩⟩
  have h10 : IsDense (pullbackLt (Subtype.val : D → ℚ)) := by
    intro u v (huv : u.1 < v.1)
    exact ⟨⟨(u.1 + v.1) / 2, div_nonpos_of_nonpos_of_nonneg (add_nonpos u.2 v.2) zero_le_two⟩,
      left_lt_add_div_two.mpr huv, add_div_two_lt_right.mpr huv⟩
  refine exists_model_ulift.{u, 0} (pullbackLt (Subtype.val : D → ℚ))
    (satisfiesTheory_of_pullbackLt
      (fun h ↦ by have h' := mem_wProfile15_iff.mp h; simp at h')
      (fun _ ↦ h10)
      (fun _ ↦ isConnex_pullbackLt_of_injective Subtype.val_injective)
      (fun h ↦ by have h' := mem_wProfile15_iff.mp h; simp at h')
      (fun _ ↦ isWeaklyConnex_pullbackLt_of_injective Subtype.val_injective)
      (by decide)) ?_
  rintro q (rfl : q = .p14) h14
  have hx0 : ((⟨-1, by norm_num⟩ : D), (⟨0, le_rfl⟩ : D)) ∈
      pullbackLt (Subtype.val : D → ℚ) := by simp
  obtain ⟨w, h0w, _⟩ := h14 hx0 hx0
  exact not_lt_of_ge w.2 h0w

/-- Certified model for `W16` (`{.p2, .p3, .p4, .p8, .p14, .p15}`, refuting `.p9, .p12`): two
disjoint symmetric edges `[(0, 3), (1, 2), (2, 1), (3, 0)]` on `Fin 4`. -/
theorem exists_model_wProfile16 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile16 ∧ ∀ q ∈ wCritNeg16, ¬ q.Holds R :=
  exists_model_ulift.{u, 0}
    (ofPairList (D := Fin 4) [(0, 3), (1, 2), (2, 1), (3, 0)]) (by decide) (by decide)

/-- Certified model for `W17` (`{.p2, .p3, .p5, .p6, .p8, .p14, .p15}`, refuting `.p12`): 3-cycle
with an extra incoming tail `[(0, 1), (1, 2), (2, 0), (3, 0)]` on `Fin 4`. -/
theorem exists_model_wProfile17 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile17 ∧ ∀ q ∈ wCritNeg17, ¬ q.Holds R :=
  exists_model_ulift.{u, 0}
    (ofPairList (D := Fin 4) [(0, 1), (1, 2), (2, 0), (3, 0)]) (by decide) (by decide)

/-- Certified model for `W18` (`{.p2, .p3, .p4, .p10, .p14, .p15}`, refuting `.p9, .p12`): two
disjoint copies of $K_3$ (`fin3BoolTwoK3`) on `Fin 3 × Bool`. -/
theorem exists_model_wProfile18 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile18 ∧ ∀ q ∈ wCritNeg18, ¬ q.Holds R :=
  exists_model_ulift.{u, 0} fin3BoolTwoK3 (by decide) (by decide)

/-- Certified model for `W19` (`{.p2, .p3, .p5, .p6, .p7, .p10, .p14, .p15}`, refuting `.p9`): two
disjoint rational chains `ratTwoChains` on $\mathbb{Q} \times \mathrm{Bool}$. -/
theorem exists_model_wProfile19 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile19 ∧ ∀ q ∈ wCritNeg19, ¬ q.Holds R := by
  refine exists_model_ulift.{u, 0} ratTwoChains ?_ ?_
  · have h2 : ratTwoChains.IsIrrefl := ⟨fun u hu ↦ lt_irrefl u.1 hu.2⟩
    have h3 : ratTwoChains.IsSerial := fun ⟨q, b⟩ ↦ ⟨(q + 1, b), rfl, lt_add_one q⟩
    have h7 : ratTwoChains.IsTrans :=
      ⟨fun _ _ _ ⟨hb1, hlt1⟩ ⟨hb2, hlt2⟩ ↦ ⟨hb1.trans hb2, lt_trans hlt1 hlt2⟩⟩
    have h15 : IsWeaklyConnex ratTwoChains := by
      intro x y z ⟨hxyb, _⟩ ⟨hxzb, _⟩
      have hyzb : y.2 = z.2 := hxyb.symm.trans hxzb
      rcases lt_trichotomy y.1 z.1 with hlt | heq | hgt
      · exact Or.inl ⟨hyzb, hlt⟩
      · exact Or.inr (Or.inr (Prod.ext heq hyzb))
      · exact Or.inr (Or.inl ⟨hyzb.symm, hgt⟩)
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact h2
    · exact h3
    · exact isAntisymm_of_isIrrefl_of_isTrans h2 h7
    · exact isAsymm_of_isIrrefl_of_isTrans h2 h7
    · exact h7
    · exact fun ⟨q, _⟩ ⟨r, b⟩ ⟨hb, hqr⟩ ↦ ⟨((q + r) / 2, b),
        ⟨hb, left_lt_add_div_two.mpr hqr⟩, ⟨rfl, add_div_two_lt_right.mpr hqr⟩⟩
    · exact isConvergent_of_isSerial_of_isTrans_of_isWeaklyConnex h3 h7 h15
    · exact h15
  · rintro q (rfl : q = .p9) h9
    have h1 : (((0 : ℚ), false), ((0 : ℚ), true)) ∉ ratTwoChains := fun h ↦ Bool.noConfusion h.1
    have h2 : (((0 : ℚ), true), ((1 : ℚ), false)) ∉ ratTwoChains := fun h ↦ Bool.noConfusion h.1
    exact h9 h1 h2 ⟨rfl, zero_lt_one⟩

/-- Certified model for `W20` (`{.p2, .p3, .p5, .p6, .p7, .p9, .p10, .p14, .p15}`, refuting
`.p12`): two incomparable bottom elements below $\mathbb{Q}_{>0}$ via
`pullbackLt twoBottomLevel`. -/
theorem exists_model_wProfile20 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile20 ∧ ∀ q ∈ wCritNeg20, ¬ q.Holds R := by
  have h3 : (pullbackLt twoBottomLevel).IsSerial := fun u ↦
    ⟨.inr ⟨twoBottomLevel u + 1,
      add_pos_of_nonneg_of_pos (twoBottomLevel_nonneg u) zero_lt_one⟩,
      lt_add_one (twoBottomLevel u)⟩
  have h10 : IsDense (pullbackLt twoBottomLevel) := by
    intro u v (huv : twoBottomLevel u < twoBottomLevel v)
    have hpos : 0 < (twoBottomLevel u + twoBottomLevel v) / 2 :=
      lt_of_le_of_lt (twoBottomLevel_nonneg u) (left_lt_add_div_two.mpr huv)
    exact ⟨.inr ⟨(twoBottomLevel u + twoBottomLevel v) / 2, hpos⟩,
      left_lt_add_div_two.mpr huv, add_div_two_lt_right.mpr huv⟩
  have h15 : IsWeaklyConnex (pullbackLt twoBottomLevel) := by
    intro x y z hxy hxz
    cases y with
    | inl _ =>
      exact False.elim (not_lt_of_ge (twoBottomLevel_nonneg x) hxy)
    | inr qy =>
      cases z with
      | inl _ =>
        exact False.elim (not_lt_of_ge (twoBottomLevel_nonneg x) hxz)
      | inr qz =>
        rcases lt_trichotomy qy.1 qz.1 with hlt | heq | hgt
        · exact Or.inl hlt
        · exact Or.inr (Or.inr (congrArg Sum.inr (Subtype.ext heq)))
        · exact Or.inr (Or.inl hgt)
  refine exists_model_ulift.{u, 0} (pullbackLt twoBottomLevel)
    (satisfiesTheory_of_pullbackLt (fun _ ↦ h3) (fun _ ↦ h10)
      (fun h ↦ by have h' := mem_wProfile20_iff.mp h; simp at h')
      (fun _ ↦ isConvergent_pullbackLt_of_isSerial h3)
      (fun _ ↦ h15) (by decide)) ?_
  rintro q (rfl : q = .p12) h12
  rcases h12 (.inl false) (.inl true) with hlt | hgt | heq
  · exact lt_irrefl (0 : ℚ) hlt
  · exact lt_irrefl (0 : ℚ) hgt
  · exact Bool.false_ne_true (Sum.inl.inj heq)

/-- Certified model for `W21` ($=\mathrm{M5}$, `{.p2, .p3, .p5, .p6, .p8, .p12, .p14, .p15}`,
refuting `.p1, .p4, .p7, .p9, .p10, .p11, .p13`): directed 3-cycle `[(0, 1), (1, 2), (2, 0)]` on
`Fin 3`. -/
theorem exists_model_wProfile21 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile21 ∧ ∀ q ∈ wCritNeg21, ¬ q.Holds R :=
  exists_model_ulift.{u, 0}
    (ofPairList (D := Fin 3) [(0, 1), (1, 2), (2, 0)]) (by decide) (by decide)

/-- Certified model for `W22` (`{.p2, .p3, .p5, .p6, .p7, .p9, .p12, .p14, .p15}`, refuting
`.p10`): the standard strict order $(\mathbb{N}, <)$. -/
theorem exists_model_wProfile22 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile22 ∧ ∀ q ∈ wCritNeg22, ¬ q.Holds R := by
  have h3 : (pullbackLt (id : ℕ → ℕ)).IsSerial := fun n ↦ ⟨n + 1, Nat.lt_succ_self n⟩
  refine exists_model_ulift.{u, 0} (pullbackLt (id : ℕ → ℕ))
    (satisfiesTheory_of_pullbackLt (fun _ ↦ h3)
      (fun h ↦ by have h' := mem_wProfile22_iff.mp h; simp at h')
      (fun _ ↦ isConnex_pullbackLt_of_injective Function.injective_id)
      (fun _ ↦ isConvergent_pullbackLt_of_isSerial h3)
      (fun _ ↦ isWeaklyConnex_pullbackLt_of_injective Function.injective_id)
      (by decide)) ?_
  rintro q (rfl : q = .p10) h10
  obtain ⟨z, hz1, hz2⟩ := h10 (x := 0) (y := 1) Nat.zero_lt_one
  change 0 < z at hz1
  change z < 1 at hz2
  omega

/-- Certified model for `W23` ($=\mathrm{M2}$, `{.p2, .p3, .p4, .p8, .p9, .p12, .p14, .p15}`,
refuting `.p1, .p5, .p6, .p7, .p10, .p11, .p13`): 2-cycle `[(0, 1), (1, 0)]` on `Fin 2`. -/
theorem exists_model_wProfile23 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile23 ∧ ∀ q ∈ wCritNeg23, ¬ q.Holds R :=
  exists_model_ulift.{u, 0} (ofPairList (D := Fin 2) [(0, 1), (1, 0)]) (by decide) (by decide)

private lemma fin3_ne_succ_self : ∀ i : Fin 3, i ≠ i + 1 := by
  decide

private lemma fin3_cycle_asymm : ∀ i j : Fin 3, j = i + 1 → i ≠ j + 1 := by
  decide

private lemma fin3_cycle_trichotomy : ∀ i j : Fin 3, i = j ∨ j = i + 1 ∨ i = j + 1 := by
  decide

/-- Certified model for `W24` (`{.p2, .p3, .p5, .p6, .p10, .p12, .p14, .p15}`, refuting
`.p7, .p9`): the lexicographic product `fin3CycleLexRat` of the directed 3-cycle with
$(\mathbb{Q}, <)$ on `Fin 3 × ℚ`. -/
theorem exists_model_wProfile24 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile24 ∧ ∀ q ∈ wCritNeg24, ¬ q.Holds R := by
  refine exists_model_ulift.{u, 0} fin3CycleLexRat ?_ ?_
  · have h6 : IsAsymm fin3CycleLexRat := by
      rintro ⟨i, q⟩ ⟨j, r⟩ (⟨hij, hqr⟩ | h1) (⟨hji, hrq⟩ | h2)
      · exact lt_asymm hqr hrq
      · exact fin3_ne_succ_self j (hij.symm.trans h2)
      · exact fin3_ne_succ_self i (hji.symm.trans h1)
      · exact fin3_cycle_asymm i j h1 h2
    have h12 : IsConnex fin3CycleLexRat := by
      rintro ⟨i, q⟩ ⟨j, r⟩
      rcases fin3_cycle_trichotomy i j with rfl | h1 | h2
      · rcases lt_trichotomy q r with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨rfl, hlt⟩)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl (Or.inl ⟨rfl, hgt⟩))
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inl (Or.inr h2))
    have h14 : IsConvergent fin3CycleLexRat := by
      rintro _ ⟨i, q⟩ ⟨j, r⟩ _ _
      rcases fin3_cycle_trichotomy i j with rfl | h1 | h2
      · exact ⟨(i, max q r + 1),
          Or.inl ⟨rfl, lt_of_le_of_lt (le_max_left q r) (lt_add_one _)⟩,
          Or.inl ⟨rfl, lt_of_le_of_lt (le_max_right q r) (lt_add_one _)⟩⟩
      · exact ⟨(j, r + 1), Or.inr h1, Or.inl ⟨rfl, lt_add_one r⟩⟩
      · exact ⟨(i, q + 1), Or.inl ⟨rfl, lt_add_one q⟩, Or.inr h2⟩
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact isIrrefl_of_isAsymm h6
    · exact fun ⟨i, q⟩ ↦ ⟨(i, q + 1), Or.inl ⟨rfl, lt_add_one q⟩⟩
    · exact isAntisymm_of_isAsymm h6
    · exact h6
    · rintro ⟨i, q⟩ ⟨j, r⟩ (⟨rfl, hqr⟩ | h1)
      · exact ⟨(i, (q + r) / 2), Or.inl ⟨rfl, left_lt_add_div_two.mpr hqr⟩,
          Or.inl ⟨rfl, add_div_two_lt_right.mpr hqr⟩⟩
      · exact ⟨(i, q + 1), Or.inl ⟨rfl, lt_add_one q⟩, Or.inr h1⟩
    · exact h12
    · exact h14
    · exact isWeaklyConnex_of_isConnex h12
  · rintro q (rfl | rfl) h
    · have h01 : (((0 : Fin 3), (0 : ℚ)), ((1 : Fin 3), (0 : ℚ))) ∈ fin3CycleLexRat := Or.inr rfl
      have h12 : (((1 : Fin 3), (0 : ℚ)), ((2 : Fin 3), (0 : ℚ))) ∈ fin3CycleLexRat := Or.inr rfl
      rcases h.trans _ _ _ h01 h12 with ⟨heq, _⟩ | hstep
      · exact absurd heq (by decide)
      · exact absurd hstep (by decide)
    · have hn1 : (((0 : Fin 3), (0 : ℚ)), ((2 : Fin 3), (0 : ℚ))) ∉ fin3CycleLexRat := by
        rintro (⟨heq, _⟩ | hstep)
        · exact absurd heq (by decide)
        · exact absurd hstep (by decide)
      have hn2 : (((2 : Fin 3), (0 : ℚ)), ((1 : Fin 3), (0 : ℚ))) ∉ fin3CycleLexRat := by
        rintro (⟨heq, _⟩ | hstep)
        · exact absurd heq (by decide)
        · exact absurd hstep (by decide)
      exact h hn1 hn2 (Or.inr rfl)

/-- Certified model for `W25` ($=\mathrm{M3}$, `{.p2, .p3, .p4, .p9, .p10, .p12, .p14, .p15}`,
refuting `.p1, .p5, .p6, .p7, .p8, .p11, .p13`): complete irreflexive relation $K_3$ on
`Fin 3`. -/
theorem exists_model_wProfile25 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile25 ∧ ∀ q ∈ wCritNeg25, ¬ q.Holds R :=
  exists_model_ulift.{u, 0}
    (ofPairList (D := Fin 3) [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)])
    (by decide) (by decide)

/-- Certified model for `W26` ($=\mathrm{M4}$,
`{.p2, .p3, .p5, .p6, .p7, .p9, .p10, .p12, .p14, .p15}`, refuting
`.p1, .p4, .p8, .p11, .p13`): the dense unbounded strict total order $(\mathbb{Q}, <)$. -/
theorem exists_model_wProfile26 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile26 ∧ ∀ q ∈ wCritNeg26, ¬ q.Holds R := by
  have h3 : (pullbackLt (id : ℚ → ℚ)).IsSerial := fun q ↦ ⟨q + 1, lt_add_one q⟩
  have h10 : IsDense (pullbackLt (id : ℚ → ℚ)) := by
    intro q r (hqr : q < r)
    exact ⟨(q + r) / 2, left_lt_add_div_two.mpr hqr, add_div_two_lt_right.mpr hqr⟩
  refine exists_model_ulift.{u, 0} (pullbackLt (id : ℚ → ℚ))
    (satisfiesTheory_of_pullbackLt (fun _ ↦ h3) (fun _ ↦ h10)
      (fun _ ↦ isConnex_pullbackLt_of_injective Function.injective_id)
      (fun _ ↦ isConvergent_pullbackLt_of_isSerial h3)
      (fun _ ↦ isWeaklyConnex_pullbackLt_of_injective Function.injective_id)
      (by decide)) ?_
  have h01 : ((0 : ℚ), (1 : ℚ)) ∈ pullbackLt (id : ℚ → ℚ) := mem_pullbackLt_iff.mpr zero_lt_one
  have h12 : ((1 : ℚ), (2 : ℚ)) ∈ pullbackLt (id : ℚ → ℚ) := mem_pullbackLt_iff.mpr one_lt_two
  have h02 : ((0 : ℚ), (2 : ℚ)) ∈ pullbackLt (id : ℚ → ℚ) := mem_pullbackLt_iff.mpr zero_lt_two
  rintro q (rfl | rfl | rfl | rfl | rfl) h
  · exact lt_irrefl (0 : ℚ) (h.refl 0)
  · exact lt_asymm (zero_lt_one : (0 : ℚ) < 1) (h.symm 0 1 h01)
  · exact h h01 h12 h02
  · rcases h 0 0 with h0 | h0 <;> exact lt_irrefl (0 : ℚ) h0
  · exact lt_irrefl (1 : ℚ) (h h01 h01)

/-- Certified model for `W27` (`{.p1, .p3, .p5, .p10, .p11, .p12, .p14, .p15}`, refuting
`.p7, .p9`): reflexive directed 3-cycle `[(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 2)]` on
`Fin 3`. -/
theorem exists_model_wProfile27 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile27 ∧ ∀ q ∈ wCritNeg27, ¬ q.Holds R :=
  exists_model_ulift.{u, 0}
    (ofPairList (D := Fin 3) [(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 2)])
    (by decide) (by decide)

/-- Certified model for `W28` (`{.p1, .p3, .p9, .p10, .p11, .p12, .p14, .p15}`, refuting `.p7`):
8-edge reflexive strongly connex relation on `Fin 3` missing only `(2, 1)`. -/
theorem exists_model_wProfile28 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile28 ∧ ∀ q ∈ wCritNeg28, ¬ q.Holds R :=
  exists_model_ulift.{u, 0}
    (ofPairList (D := Fin 3)
      [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)])
    (by decide) (by decide)

/-- Certified model for `W29` (`{.p1, .p3, .p5, .p7, .p9, .p10, .p11, .p12, .p14, .p15}`, refuting
`.p4, .p13`): 2-element reflexive linear order `[(0, 0), (0, 1), (1, 1)]` on `Fin 2`. -/
theorem exists_model_wProfile29 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile29 ∧ ∀ q ∈ wCritNeg29, ¬ q.Holds R :=
  exists_model_ulift.{u, 0}
    (ofPairList (D := Fin 2) [(0, 0), (0, 1), (1, 1)]) (by decide) (by decide)

/-- Certified model for `W30` (`{.p3, .p10, .p13, .p14, .p15}`, refuting `.p7`): 5-edge serial
Euclidean non-transitive relation `[(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)]` on `Fin 3`. -/
theorem exists_model_wProfile30 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile30 ∧ ∀ q ∈ wCritNeg30, ¬ q.Holds R :=
  exists_model_ulift.{u, 0}
    (ofPairList (D := Fin 3) [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)]) (by decide) (by decide)

/-- Certified model for `W31` (`{.p1, .p3, .p4, .p5, .p7, .p10, .p13, .p14, .p15}`, refuting
`.p9, .p11, .p12`): identity relation `[(0, 0), (1, 1)]` on `Fin 2`. -/
theorem exists_model_wProfile31 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile31 ∧ ∀ q ∈ wCritNeg31, ¬ q.Holds R :=
  exists_model_ulift.{u, 0} (ofPairList (D := Fin 2) [(0, 0), (1, 1)]) (by decide) (by decide)

/-- Certified model for `W32` (`{.p3, .p5, .p7, .p9, .p10, .p13, .p14, .p15}`, refuting `.p12`):
constant-target relation `[(0, 0), (1, 0), (2, 0)]` on `Fin 3`. -/
theorem exists_model_wProfile32 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile32 ∧ ∀ q ∈ wCritNeg32, ¬ q.Holds R :=
  exists_model_ulift.{u, 0}
    (ofPairList (D := Fin 3) [(0, 0), (1, 0), (2, 0)]) (by decide) (by decide)

/-- Certified model for `W33` (`{.p2, .p4, .p5, .p6, .p7, .p8, .p9, .p10, .p13, .p14, .p15}`,
refuting `.p12`): empty relation `[]` on `Fin 2`. -/
theorem exists_model_wProfile33 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile33 ∧ ∀ q ∈ wCritNeg33, ¬ q.Holds R :=
  exists_model_ulift.{u, 0} (ofPairList (D := Fin 2) []) (by decide) (by decide)

/-- Certified model for `W34` (`{.p3, .p5, .p7, .p9, .p10, .p12, .p13, .p14, .p15}`, refuting
`.p1, .p4, .p11`): constant-target relation `[(0, 0), (1, 0)]` on `Fin 2`. -/
theorem exists_model_wProfile34 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile34 ∧ ∀ q ∈ wCritNeg34, ¬ q.Holds R :=
  exists_model_ulift.{u, 0} (ofPairList (D := Fin 2) [(0, 0), (1, 0)]) (by decide) (by decide)

/-- Certified model for `W35` ($=\mathrm{M6}$,
`{.p2, .p4, .p5, .p6, .p7, .p8, .p9, .p10, .p12, .p13, .p14, .p15}`, refuting `.p1, .p3, .p11`):
empty relation `[]` on `Fin 1`. -/
theorem exists_model_wProfile35 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile35 ∧ ∀ q ∈ wCritNeg35, ¬ q.Holds R :=
  exists_model_ulift.{u, 0} (ofPairList (D := Fin 1) []) (by decide) (by decide)

/-- Certified model for `W36`
(`{.p1, .p3, .p4, .p7, .p9, .p10, .p11, .p12, .p13, .p14, .p15}`, refuting `.p5`): universal
relation `[(0, 0), (0, 1), (1, 0), (1, 1)]` on `Fin 2`. -/
theorem exists_model_wProfile36 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile36 ∧ ∀ q ∈ wCritNeg36, ¬ q.Holds R :=
  exists_model_ulift.{u, 0}
    (ofPairList (D := Fin 2) [(0, 0), (0, 1), (1, 0), (1, 1)]) (by decide) (by decide)

/-- Certified model for `W37` ($=\mathrm{M1}$,
`{.p1, .p3, .p4, .p5, .p7, .p9, .p10, .p11, .p12, .p13, .p14, .p15}`, refuting
`.p2, .p6, .p8`): universal relation `[(0, 0)]` on `Fin 1`. -/
theorem exists_model_wProfile37 :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R wProfile37 ∧ ∀ q ∈ wCritNeg37, ¬ q.Holds R :=
  exists_model_ulift.{u, 0} (ofPairList (D := Fin 1) [(0, 0)]) (by decide) (by decide)

/-- Indexed lookup table for the 37 meet-irreducible Horn-closed profiles
`wProfile01`--`wProfile37`. -/
def wProfile (k : Fin 37) : Set RelProperty :=
  match k.1 with
  | 0  => wProfile01
  | 1  => wProfile02
  | 2  => wProfile03
  | 3  => wProfile04
  | 4  => wProfile05
  | 5  => wProfile06
  | 6  => wProfile07
  | 7  => wProfile08
  | 8  => wProfile09
  | 9  => wProfile10
  | 10 => wProfile11
  | 11 => wProfile12
  | 12 => wProfile13
  | 13 => wProfile14
  | 14 => wProfile15
  | 15 => wProfile16
  | 16 => wProfile17
  | 17 => wProfile18
  | 18 => wProfile19
  | 19 => wProfile20
  | 20 => wProfile21
  | 21 => wProfile22
  | 22 => wProfile23
  | 23 => wProfile24
  | 24 => wProfile25
  | 25 => wProfile26
  | 26 => wProfile27
  | 27 => wProfile28
  | 28 => wProfile29
  | 29 => wProfile30
  | 30 => wProfile31
  | 31 => wProfile32
  | 32 => wProfile33
  | 33 => wProfile34
  | 34 => wProfile35
  | 35 => wProfile36
  | _  => wProfile37

/-- Indexed lookup table for the 37 critical negative sets `wCritNeg01`--`wCritNeg37`. -/
def wCritNeg (k : Fin 37) : Set RelProperty :=
  match k.1 with
  | 0  => wCritNeg01
  | 1  => wCritNeg02
  | 2  => wCritNeg03
  | 3  => wCritNeg04
  | 4  => wCritNeg05
  | 5  => wCritNeg06
  | 6  => wCritNeg07
  | 7  => wCritNeg08
  | 8  => wCritNeg09
  | 9  => wCritNeg10
  | 10 => wCritNeg11
  | 11 => wCritNeg12
  | 12 => wCritNeg13
  | 13 => wCritNeg14
  | 14 => wCritNeg15
  | 15 => wCritNeg16
  | 16 => wCritNeg17
  | 17 => wCritNeg18
  | 18 => wCritNeg19
  | 19 => wCritNeg20
  | 20 => wCritNeg21
  | 21 => wCritNeg22
  | 22 => wCritNeg23
  | 23 => wCritNeg24
  | 24 => wCritNeg25
  | 25 => wCritNeg26
  | 26 => wCritNeg27
  | 27 => wCritNeg28
  | 28 => wCritNeg29
  | 29 => wCritNeg30
  | 30 => wCritNeg31
  | 31 => wCritNeg32
  | 32 => wCritNeg33
  | 33 => wCritNeg34
  | 34 => wCritNeg35
  | 35 => wCritNeg36
  | _  => wCritNeg37

/-- Unified universe-polymorphic certified model existence theorem for all 37 meet-irreducible
closed profiles `k : Fin 37`. -/
theorem exists_model_wProfile (k : Fin 37) :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R (wProfile k) ∧ ∀ q ∈ wCritNeg k, ¬ q.Holds R := by
  rcases k with ⟨k, hk⟩
  rcases (by omega :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
      k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨
      k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 ∨ k = 36) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_model_wProfile01.{u}
  · exact exists_model_wProfile02.{u}
  · exact exists_model_wProfile03.{u}
  · exact exists_model_wProfile04.{u}
  · exact exists_model_wProfile05.{u}
  · exact exists_model_wProfile06.{u}
  · exact exists_model_wProfile07.{u}
  · exact exists_model_wProfile08.{u}
  · exact exists_model_wProfile09.{u}
  · exact exists_model_wProfile10.{u}
  · exact exists_model_wProfile11.{u}
  · exact exists_model_wProfile12.{u}
  · exact exists_model_wProfile13.{u}
  · exact exists_model_wProfile14.{u}
  · exact exists_model_wProfile15.{u}
  · exact exists_model_wProfile16.{u}
  · exact exists_model_wProfile17.{u}
  · exact exists_model_wProfile18.{u}
  · exact exists_model_wProfile19.{u}
  · exact exists_model_wProfile20.{u}
  · exact exists_model_wProfile21.{u}
  · exact exists_model_wProfile22.{u}
  · exact exists_model_wProfile23.{u}
  · exact exists_model_wProfile24.{u}
  · exact exists_model_wProfile25.{u}
  · exact exists_model_wProfile26.{u}
  · exact exists_model_wProfile27.{u}
  · exact exists_model_wProfile28.{u}
  · exact exists_model_wProfile29.{u}
  · exact exists_model_wProfile30.{u}
  · exact exists_model_wProfile31.{u}
  · exact exists_model_wProfile32.{u}
  · exact exists_model_wProfile33.{u}
  · exact exists_model_wProfile34.{u}
  · exact exists_model_wProfile35.{u}
  · exact exists_model_wProfile36.{u}
  · exact exists_model_wProfile37.{u}

end RelProperty

end Papers.arxiv_2609_13317
