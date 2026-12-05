module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, "Unrestricted Boolean
   Multiplicative Complexity of Four-Term Binary Polynomial Multiplication: Rational Places,
   Hasse Jets, and the Failure of Nonlinear Feedback", arXiv:2608.30238,
   https://arxiv.org/abs/2608.30238. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30238.QuarticExclusion
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cubic Low-Product Normal Form and Tail-Place Annihilators (Section 7.1–7.2)

Formalizes the first half of Section 7:

* Target annihilator `targetAnn h := {t ∈ T4 | h ∧ t = 0}` and first-jet target space
  `S4 := span {E_0, E_1, E_6, r_1}`.
* **Lemma `lem:lownf`** (`low_product_normal_form`, `eq:nfquad`): normal form for any low-wire
  product `u * v` (`u, v ∈ Aff + R4`) with zero quartic part and nonzero cubic part.
* Bidegree-`(3, 2)` and `(2, 3)` Boolean exterior evaluator `wedge5All` for
  `linForm M ∧ targetForm g ∧ targetForm c`.
* **Lemma `lem:tail`** (`tail_place_classification`): exact classification of `targetAnn (M ∧ r_0)`
  into `dim = 3` (the three tail planes `P'_0, P'_∞, P'_1`) and `dim = 2` (`⟨E_0, E_1⟩`).
-/

public section

namespace Papers.arxiv_2608_30238

open Finset BoolANF
open scoped Matrix

/-! ## Target annihilator, first-jet space `S_4`, and Lemma `lem:lownf` -/

section LowNormalFormAndDefs

/-- Target annihilator `Ann_T(h) = {t ∈ T4 | h ∧ t = 0}` of a Boolean ANF `h`. -/
def targetAnn (h : BoolANF (Fin 8)) : Submodule (ZMod 2) (BoolANF (Fin 8)) where
  carrier := {t | t ∈ T4 ∧ wedge h t = 0}
  add_mem' := fun {a b} ha hb ↦
    ⟨Submodule.add_mem _ ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem T4, map_zero _⟩
  smul_mem' := fun c {a} ha ↦
    ⟨Submodule.smul_mem _ _ ha.1, by rw [map_smul, ha.2, smul_zero]⟩

/-- Membership characterization of `targetAnn h`. -/
theorem mem_targetAnn_iff {h t : BoolANF (Fin 8)} :
    t ∈ targetAnn h ↔ t ∈ T4 ∧ wedge h t = 0 := by
  rfl

/-- First-jet target space `S_4 = span {E_0, E_1, E_6, r_1}` exposed after gate five. -/
def S4 : Submodule (ZMod 2) (BoolANF (Fin 8)) :=
  Submodule.span (ZMod 2) {E4 0, E4 1, E4 6, r1}

/-- Spanning description of `S4`. -/
theorem S4_eq_span : S4 = Submodule.span (ZMod 2) {E4 0, E4 1, E4 6, r1} := by rfl

/-- The rational-place space `R4` is contained in `S4`. -/
theorem R4_le_S4 : R4 ≤ S4 := by
  rw [R4_eq_span, S4_eq_span, Submodule.span_le]
  rintro _ (rfl | rfl | rfl)
  · rw [r0_eq_E4_zero]; exact Submodule.subset_span (Set.mem_insert _ _)
  · exact Submodule.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  · rw [rInf_eq_E4_six]
    exact Submodule.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

/-- The first Hasse jet `E_1` belongs to `S4`. -/
theorem E4_1_mem_S4 : E4 1 ∈ S4 := by
  rw [S4_eq_span]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

/-- `S4` is contained in the four-term target space `T4`. -/
theorem S4_le_T4 : S4 ≤ T4 := by
  rw [S4_eq_span, Submodule.span_le]
  rintro _ (rfl | rfl | rfl | rfl)
  · rw [← r0_eq_E4_zero]; exact R4_le_T4 r0_mem_R4
  · rw [T4_eq_span]; exact Submodule.subset_span ⟨1, rfl⟩
  · rw [← rInf_eq_E4_six]; exact R4_le_T4 rInf_mem_R4
  · exact R4_le_T4 r1_mem_R4

/-- `S4` is obtained by adjoining the first jet `E_1` to `R4`. -/
theorem S4_eq_R4_sup_E4_1 : S4 = R4 ⊔ Submodule.span (ZMod 2) {E4 1} := by
  apply le_antisymm
  · rw [S4_eq_span, Submodule.span_le]
    rintro _ (rfl | rfl | rfl | rfl)
    · rw [← r0_eq_E4_zero]; exact Submodule.mem_sup_left r0_mem_R4
    · exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    · rw [← rInf_eq_E4_six]; exact Submodule.mem_sup_left rInf_mem_R4
    · exact Submodule.mem_sup_left r1_mem_R4
  · exact sup_le R4_le_S4 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr E4_1_mem_S4))

/-- The homogeneous quadratic part of any affine Boolean ANF vanishes. -/
theorem quadPart_eq_zero_of_mem_affSpace {n : ℕ} {f : BoolANF (Fin n)} (hf : f ∈ affSpace (Fin n)) :
    quadPart f = 0 := by
  ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
  intro h2; exact (mem_degLe_iff.mp hf) S (by omega)

/-- Elements of `Aff + R4` have quadratic part in `R4`. -/
theorem quadPart_mem_R4_of_mem_aff_R4 {f : BoolANF (Fin 8)} (hf : f ∈ affSpace (Fin 8) ⊔ R4) :
    quadPart f ∈ R4 := by
  rcases Submodule.mem_sup.mp hf with ⟨a, ha, r, hr, rfl⟩
  rw [map_add, quadPart_eq_zero_of_mem_affSpace ha, zero_add,
    homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hr))]
  exact hr

/-- Elements of `Aff + R4` have Boolean degree at most `2`. -/
theorem mem_degLe_two_of_mem_aff_R4 {f : BoolANF (Fin 8)} (hf : f ∈ affSpace (Fin 8) ⊔ R4) :
    f ∈ degLe (Fin 8) 2 :=
  (sup_le (degLe_mono (by omega))
    ((R4_le_T4.trans (mulTargetSpace_le_homogSpace 4)).trans (homogSpace_le_degLe 2))) hf

/-- Elements of `Aff + T4` have Boolean degree at most `2`. -/
theorem mem_degLe_two_of_mem_aff_T4 {f : BoolANF (Fin 8)} (hf : f ∈ affSpace (Fin 8) ⊔ T4) :
    f ∈ degLe (Fin 8) 2 :=
  (sup_le (degLe_mono (by omega))
    ((mulTargetSpace_le_homogSpace 4).trans (homogSpace_le_degLe 2))) hf

/-- On elements of degree at most `3`, `highPart 3` coincides with `homogPart 3`. -/
theorem highPart_three_eq_homogPart_three {f : BoolANF (Fin 8)} (hf : f ∈ degLe (Fin 8) 3) :
    highPart 3 f = homogPart 3 f := by
  ext S
  rw [highPart_coeff, homogPart_coeff]
  by_cases h3 : 3 ≤ S.card
  · by_cases heq : S.card = 3
    · simp [heq]
    · simp only [h3, ↓reduceIte, heq]
      exact (mem_degLe_iff.mp hf) S (by omega)
  · have hne : S.card ≠ 3 := by omega
    simp [h3, hne]

/-- **Lemma `lem:lownf`** (*low-product normal form*, `eq:nfquad`):
any product `u * v` of two low wires `u, v ∈ Aff + R4` with `homogPart 4 (u * v) = 0` and
`homogPart 3 (u * v) ≠ 0` admits `G ∈ R4 \ {0}` and `N, z : Fin 8 → ZMod 2` such that
`u * v + linForm N * (linForm z + G) ∈ Aff + R4`, `highPart 3 (u * v) = wedge (linForm N) G`,
and `quadPart (u * v) + wedge (linForm z) (linForm N) + quadPart (linForm N * G) ∈ R4`. -/
theorem low_product_normal_form {u v : BoolANF (Fin 8)}
    (hu : u ∈ affSpace (Fin 8) ⊔ R4) (hv : v ∈ affSpace (Fin 8) ⊔ R4)
    (h4 : homogPart 4 (u * v) = 0) (h3 : homogPart 3 (u * v) ≠ 0) :
    ∃ G ∈ R4, G ≠ 0 ∧ ∃ N z : Fin 8 → ZMod 2,
      u * v + linForm N * (linForm z + G) ∈ affSpace (Fin 8) ⊔ R4 ∧
      highPart 3 (u * v) = wedge (linForm N) G ∧
      quadPart (u * v) + wedge (linForm z) (linForm N) + quadPart (linForm N * G) ∈ R4 := by
  rcases Submodule.mem_sup.mp hu with ⟨au, hau, qu, hqu, rfl⟩
  rcases Submodule.mem_sup.mp hv with ⟨av, hav, qv, hqv, rfl⟩
  have hqu_eq : quadPart (au + qu) = qu := by
    rw [map_add, quadPart_eq_zero_of_mem_affSpace hau, zero_add,
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hqu))]
  have hqv_eq : quadPart (av + qv) = qv := by
    rw [map_add, quadPart_eq_zero_of_mem_affSpace hav, zero_add,
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hqv))]
  have hw0 : wedge qu qv = 0 := by
    have ht := homogPart_mul_top (p := 2) (q := 2)
      (mem_degLe_two_of_mem_aff_R4 (Submodule.add_mem_sup hau hqu))
      (mem_degLe_two_of_mem_aff_R4 (Submodule.add_mem_sup hav hqv))
    rw [hqu_eq, hqv_eq] at ht
    exact ht.symm.trans h4
  have hfinish : ∀ {G : BoolANF (Fin 8)} (hG : G ∈ R4) (hG0 : G ≠ 0) (N z : Fin 8 → ZMod 2),
      (au + qu) * (av + qv) + linForm N * (linForm z + G) ∈ affSpace (Fin 8) ⊔ R4 →
      ∃ G ∈ R4, G ≠ 0 ∧ ∃ N z : Fin 8 → ZMod 2,
        (au + qu) * (av + qv) + linForm N * (linForm z + G) ∈ affSpace (Fin 8) ⊔ R4 ∧
        highPart 3 ((au + qu) * (av + qv)) = wedge (linForm N) G ∧
        quadPart ((au + qu) * (av + qv)) + wedge (linForm z) (linForm N) +
          quadPart (linForm N * G) ∈ R4 := by
    intro G hG hG0 N z hdiff
    refine ⟨G, hG, hG0, N, z, hdiff, ?_, ?_⟩
    · have hprod_eq : (au + qu) * (av + qv) =
          linForm N * (linForm z + G) + ((au + qu) * (av + qv) + linForm N * (linForm z + G)) := by
        calc (au + qu) * (av + qv)
            = (linForm N * (linForm z + G) + linForm N * (linForm z + G)) +
              (au + qu) * (av + qv) := by rw [add_self, zero_add]
          _ = _ := by abel
      have hG_deg2 : G ∈ degLe (Fin 8) 2 :=
        homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hG))
      have hNzG_deg3 : linForm N * (linForm z + G) ∈ degLe (Fin 8) 3 :=
        mul_mem_degLe (linForm_mem_affSpace N)
          (Submodule.add_mem _ (degLe_mono (by omega) (linForm_mem_affSpace z)) hG_deg2)
      have huv_deg3 : (au + qu) * (av + qv) ∈ degLe (Fin 8) 3 := by
        rw [hprod_eq]
        exact Submodule.add_mem _ hNzG_deg3
          (degLe_mono (by omega) (mem_degLe_two_of_mem_aff_R4 hdiff))
      rw [highPart_three_eq_homogPart_three huv_deg3, hprod_eq, map_add]
      have hlow3 : ∀ f ∈ degLe (Fin 8) 2, homogPart 3 f = 0 := fun f hf ↦ by
        ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
        intro h3s; exact (mem_degLe_iff.mp hf) S (by omega)
      rw [hlow3 _ (mem_degLe_two_of_mem_aff_R4 hdiff), add_zero, mul_add, map_add,
        hlow3 _ (mul_mem_degLe (linForm_mem_affSpace N) (linForm_mem_affSpace z)), zero_add]
      have htop := homogPart_mul_top (p := 1) (q := 2) (linForm_mem_affSpace N) hG_deg2
      rwa [homogPart_eq_self_of_mem (linForm_mem_linSpace N),
        homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hG))] at htop
    · have hq := quadPart_mem_R4_of_mem_aff_R4 hdiff
      rw [map_add, mul_add (linForm N), map_add,
        quadPart_mul_lin (linForm_mem_linSpace N) (linForm_mem_linSpace z),
        wedge_comm (linForm N) (linForm z)] at hq
      simpa [add_assoc] using hq
  let α : ZMod 2 := au.coeff ∅
  let β : ZMod 2 := av.coeff ∅
  let ℓ : Fin 8 → ZMod 2 := au.linVec
  let m : Fin 8 → ZMod 2 := av.linVec
  have hau_eq : au = α • (1 : BoolANF (Fin 8)) + linForm ℓ :=
    eq_const_add_linForm_of_mem_affSpace hau
  have hav_eq : av = β • (1 : BoolANF (Fin 8)) + linForm m :=
    eq_const_add_linForm_of_mem_affSpace hav
  have hnotboth0 : ¬ (qu = 0 ∧ qv = 0) := by
    rintro ⟨rfl, rfl⟩
    apply h3
    have hdeg2 : (au + 0) * (av + 0) ∈ degLe (Fin 8) 2 := by
      simpa using mul_mem_degLe hau hav
    ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
    intro h3s; exact (mem_degLe_iff.mp hdeg2) S (by omega)
  have hchar : (2 : BoolANF (Fin 8)) = 0 := by rw [← one_add_one_eq_two]; exact add_self 1
  rcases (wedge_R4_eq_zero_iff hqu hqv).mp hw0 with hqu0 | hqv0 | hquv
  · have hqv0 : qv ≠ 0 := fun h ↦ hnotboth0 ⟨hqu0, h⟩
    apply hfinish hqv hqv0 ℓ m
    rw [hqu0, add_zero, hau_eq, hav_eq]
    have heq : (α • (1 : BoolANF (Fin 8)) + linForm ℓ) *
          (β • (1 : BoolANF (Fin 8)) + linForm m + qv) +
        linForm ℓ * (linForm m + qv) =
        (α * β) • (1 : BoolANF (Fin 8)) + α • linForm m + β • linForm ℓ + α • qv := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add]
      rw [smul_smul, mul_comm β α]; ring_nf; simp [hchar]
    rw [heq]
    exact Submodule.add_mem_sup
      (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ one_mem_affSpace)
        (Submodule.smul_mem _ _ (linForm_mem_affSpace m)))
        (Submodule.smul_mem _ _ (linForm_mem_affSpace ℓ)))
      (Submodule.smul_mem _ _ hqv)
  · have hqu0 : qu ≠ 0 := fun h ↦ hnotboth0 ⟨h, hqv0⟩
    apply hfinish hqu hqu0 m ℓ
    rw [hqv0, add_zero, hau_eq, hav_eq]
    have heq : (α • (1 : BoolANF (Fin 8)) + linForm ℓ + qu) *
          (β • (1 : BoolANF (Fin 8)) + linForm m) +
        linForm m * (linForm ℓ + qu) =
        (α * β) • (1 : BoolANF (Fin 8)) + α • linForm m + β • linForm ℓ + β • qu := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add]
      rw [smul_smul, mul_comm β α]; ring_nf; simp [hchar]
    rw [heq]
    exact Submodule.add_mem_sup
      (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ one_mem_affSpace)
        (Submodule.smul_mem _ _ (linForm_mem_affSpace m)))
        (Submodule.smul_mem _ _ (linForm_mem_affSpace ℓ)))
      (Submodule.smul_mem _ _ hqu)
  · subst hquv
    have hqu0 : qu ≠ 0 := fun h ↦ hnotboth0 ⟨h, h⟩
    apply hfinish hqu hqu0 (ℓ + m) ℓ
    rw [hau_eq, hav_eq, linForm_add]
    have hLL : linForm ℓ * linForm ℓ = linForm ℓ := mul_self _
    have hGG : qu * qu = qu := mul_self _
    have heq : (α • (1 : BoolANF (Fin 8)) + linForm ℓ + qu) *
          (β • (1 : BoolANF (Fin 8)) + linForm m + qu) +
        (linForm ℓ + linForm m) * (linForm ℓ + qu) =
        (α * β) • (1 : BoolANF (Fin 8)) + (β + 1) • linForm ℓ + α • linForm m +
          (α + β + 1) • qu := by
      have h1 : (α • (1 : BoolANF (Fin 8)) + linForm ℓ + qu) *
            (β • (1 : BoolANF (Fin 8)) + linForm m + qu) =
          (α * β) • 1 + α • linForm m + β • linForm ℓ + (α + β + 1) • qu +
            linForm ℓ * linForm m + (linForm ℓ + linForm m) * qu := by
        have : qu * qu = qu := hGG
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
          add_smul, one_smul, this]
        rw [smul_smul, mul_comm β α, mul_comm qu (linForm m)]; abel
      have h2 : (linForm ℓ + linForm m) * (linForm ℓ + qu) =
          linForm ℓ + linForm ℓ * linForm m + (linForm ℓ + linForm m) * qu := by
        rw [mul_add, add_mul, hLL, mul_comm (linForm m) (linForm ℓ)]
      rw [h1, h2]
      simp only [add_smul, one_smul]
      ring_nf; simp [hchar]
    rw [heq]
    exact Submodule.add_mem_sup
      (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ one_mem_affSpace)
        (Submodule.smul_mem _ _ (linForm_mem_affSpace ℓ)))
        (Submodule.smul_mem _ _ (linForm_mem_affSpace m)))
      (Submodule.smul_mem _ _ hqu)

end LowNormalFormAndDefs

/-! ## Decoupled bidegree 5-form evaluator and Lemma `lem:tail` -/

section TailPlaceClassification

/-- Boolean `{a_i, a_j, b_k, b_l}` coefficient of `wedge (targetForm g) (targetForm c)`. -/
@[expose] def wedge4Bool (g c : Fin 7 → Bool) (i j k l : Fin 4) : Bool :=
  xor (xor (g ⟨i.1 + k.1, by omega⟩ && c ⟨j.1 + l.1, by omega⟩)
           (g ⟨j.1 + l.1, by omega⟩ && c ⟨i.1 + k.1, by omega⟩))
      (xor (g ⟨i.1 + l.1, by omega⟩ && c ⟨j.1 + k.1, by omega⟩)
           (g ⟨j.1 + k.1, by omega⟩ && c ⟨i.1 + l.1, by omega⟩))

/-- Vanishing of `wedge (targetForm g) (targetForm c)` implies `wedge4Bool g c i j k l = false`
for all `i ≠ j` and `k ≠ l`. -/
theorem wedge4Bool_eq_false_of_wedge_eq_zero {g c : Fin 7 → Bool}
    (hw : wedge (targetForm (fun s ↦ b2z (g s))) (targetForm (fun s ↦ b2z (c s))) = 0)
    {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l) :
    wedge4Bool g c i j k l = false := by
  have hcoeff := congr_arg
    (fun f : BoolANF (Fin 8) ↦ f.coeff ({⟨i.1, by omega⟩, ⟨j.1, by omega⟩,
      ⟨4 + k.1, by omega⟩, ⟨4 + l.1, by omega⟩} : Finset (Fin 8))) hw
  rw [wedge_targetForm_coeff_aabb _ _ hij hkl, zero_coeff] at hcoeff
  have hb2z : ∀ (a b : Bool), b2z a * b2z b = b2z (a && b) := by decide
  have hb2z_add : ∀ (a b : Bool), b2z a + b2z b = b2z (xor a b) := by decide
  have h0 : ∀ a : Bool, b2z a = 0 → a = false := by decide
  apply h0; simpa [wedge4Bool, hb2z, hb2z_add] using hcoeff

/-- Boolean `{a_p, a_q, a_r, b_s, b_t}` coefficient of `linForm M ∧ targetForm g ∧ targetForm c`. -/
@[expose] def wedge5Term (g c : Fin 7 → Bool) (m : Fin 4 → Bool) (p q r s t : Fin 4) : Bool :=
  xor (xor (m p && wedge4Bool g c q r s t) (m q && wedge4Bool g c p r s t))
      (m r && wedge4Bool g c p q s t)

/-- All four `a`-triple vanishing tests for a fixed `b`-pair `(s, t)`. -/
@[expose] def wedge5Pair (g c : Fin 7 → Bool) (m : Fin 4 → Bool) (s t : Fin 4) : Bool :=
  !wedge5Term g c m 0 1 2 s t && !wedge5Term g c m 0 1 3 s t &&
  !wedge5Term g c m 0 2 3 s t && !wedge5Term g c m 1 2 3 s t

/-- All 24 bidegree-`(3, 2)` vanishing tests for `m : Fin 4 → Bool` against `(g, c)`. -/
@[expose] def wedge5All (g c : Fin 7 → Bool) (m : Fin 4 → Bool) : Bool :=
  wedge5Pair g c m 0 1 && wedge5Pair g c m 0 2 && wedge5Pair g c m 0 3 &&
  wedge5Pair g c m 1 2 && wedge5Pair g c m 1 3 && wedge5Pair g c m 2 3

private theorem b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  cases a <;> cases b <;> rfl

private theorem b2z_and (a b : Bool) : b2z (a && b) = b2z a * b2z b := by
  cases a <;> cases b <;> rfl

private theorem b2z_eq_zero_iff (a : Bool) : b2z a = 0 ↔ a = false := by
  cases a <;> decide

private theorem targetForm_coeff_eq_zero_of_bideg_ne (c : Fin 7 → ZMod 2) (T : Finset (Fin 8))
    (h : (T.filter (fun k : Fin 8 ↦ k.1 < 4)).card ≠ 1 ∨
      (T.filter (fun k : Fin 8 ↦ 4 ≤ k.1)).card ≠ 1) :
    (targetForm c).coeff T = 0 := by
  rw [targetForm_eq_sum, sum_coeff]
  apply Finset.sum_eq_zero; intro s _
  rw [smul_coeff, E4_eq_sum]
  suffices h0 : (∑ a : Fin 4, ∑ b : Fin 4,
      if a.1 + b.1 = s.1 then
        monomial ({⟨a.1, by omega⟩, ⟨4 + b.1, by omega⟩} : Finset (Fin 8))
      else 0).coeff T = 0 by rw [h0, mul_zero]
  rw [sum_coeff]; apply Finset.sum_eq_zero; intro a _
  rw [sum_coeff]; apply Finset.sum_eq_zero; intro b _
  split_ifs
  · rw [monomial_coeff]
    have hne : T ≠ ({⟨a.1, by omega⟩, ⟨4 + b.1, by omega⟩} : Finset (Fin 8)) := by
      intro heq
      subst heq
      have h1 : (({⟨a.1, by omega⟩, ⟨4 + b.1, by omega⟩} : Finset (Fin 8)).filter
          (fun k : Fin 8 ↦ k.1 < 4)) = {⟨a.1, by omega⟩} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rfl
          · exfalso; dsimp at hx; omega
        · rintro rfl; exact ⟨Or.inl rfl, a.isLt⟩
      have h2 : (({⟨a.1, by omega⟩, ⟨4 + b.1, by omega⟩} : Finset (Fin 8)).filter
          (fun k : Fin 8 ↦ 4 ≤ k.1)) = {⟨4 + b.1, by omega⟩} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · exfalso; dsimp at hx; omega
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, by dsimp; omega⟩
      rw [h1, h2, Finset.card_singleton, Finset.card_singleton] at h
      exact h.elim (fun h' ↦ h' rfl) (fun h' ↦ h' rfl)
    simp [hne]
  · rfl

private theorem wedge_targetForm_coeff_eq_zero_of_not_aabb (g c : Fin 7 → ZMod 2)
    (S : Finset (Fin 8))
    (h : (S.filter (fun k : Fin 8 ↦ k.1 < 4)).card ≠ 2) :
    (wedge (targetForm g) (targetForm c)).coeff S = 0 := by
  rw [wedge_coeff]
  apply Finset.sum_eq_zero; intro T hTpow
  have hTsub : T ⊆ S := Finset.mem_powerset.mp hTpow
  by_cases hT1 : (T.filter (fun k : Fin 8 ↦ k.1 < 4)).card = 1
  · have hSdiff : ((S \ T).filter (fun k : Fin 8 ↦ k.1 < 4)).card ≠ 1 := by
      intro h1
      have hdisj : Disjoint (T.filter (fun k : Fin 8 ↦ k.1 < 4))
          ((S \ T).filter (fun k : Fin 8 ↦ k.1 < 4)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2 (Finset.mem_filter.mp hx1).1
      have hunion : (T.filter (fun k : Fin 8 ↦ k.1 < 4)) ∪
          ((S \ T).filter (fun k : Fin 8 ↦ k.1 < 4)) = S.filter (fun k : Fin 8 ↦ k.1 < 4) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro (⟨hxT, hlt⟩ | ⟨⟨hxS, _⟩, hlt⟩)
          · exact ⟨hTsub hxT, hlt⟩
          · exact ⟨hxS, hlt⟩
        · rintro ⟨hxS, hlt⟩
          by_cases hxT : x ∈ T
          · exact Or.inl ⟨hxT, hlt⟩
          · exact Or.inr ⟨⟨hxS, hxT⟩, hlt⟩
      have hcard := Finset.card_union_of_disjoint hdisj
      rw [hunion, hT1, h1] at hcard
      exact h hcard
    rw [targetForm_coeff_eq_zero_of_bideg_ne c (S \ T) (Or.inl hSdiff), mul_zero]
  · rw [targetForm_coeff_eq_zero_of_bideg_ne g T (Or.inl hT1), zero_mul]

private theorem wedge_linForm_coeff_sum (M : Fin 8 → ZMod 2) (Q : BoolANF (Fin 8))
    (S : Finset (Fin 8)) :
    (wedge (linForm M) Q).coeff S = ∑ x ∈ S, M x * Q.coeff (S.erase x) := by
  rw [wedge_coeff]
  have hsub : S.image (fun x ↦ ({x} : Finset (Fin 8))) ⊆ S.powerset := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨x, hx, rfl⟩
    exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [linForm_coeff_singleton, Finset.sdiff_singleton_eq_erase]
    · intro x _ y _ hxy; exact Finset.singleton_injective hxy
  · intro T hTpow hTnot
    by_cases h1 : T.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      exfalso; apply hTnot
      exact Finset.mem_image.mpr
        ⟨x, Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hTpow), rfl⟩
    · rw [linForm_coeff_of_card_ne_one M h1, zero_mul]

private theorem wedge5_coeff_aaabb (g c : Fin 7 → Bool) (M : Fin 8 → Bool)
    {p q r s t : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hst : s ≠ t) :
    (wedge (wedge (linForm (fun k ↦ b2z (M k))) (targetForm (fun i ↦ b2z (g i))))
      (targetForm (fun i ↦ b2z (c i)))).coeff
        ({⟨p.1, by omega⟩, ⟨q.1, by omega⟩, ⟨r.1, by omega⟩,
          ⟨4 + s.1, by omega⟩, ⟨4 + t.1, by omega⟩} : Finset (Fin 8)) =
      b2z (wedge5Term g c (fun i ↦ M ⟨i.1, by omega⟩) p q r s t) := by
  rw [wedge_assoc, wedge_linForm_coeff_sum]
  let ap : Fin 8 := ⟨p.1, by omega⟩
  let aq : Fin 8 := ⟨q.1, by omega⟩
  let ar : Fin 8 := ⟨r.1, by omega⟩
  let bs : Fin 8 := ⟨4 + s.1, by omega⟩
  let bt : Fin 8 := ⟨4 + t.1, by omega⟩
  let S : Finset (Fin 8) := {ap, aq, ar, bs, bt}
  have hpq8 : ap ≠ aq := fun h ↦ hpq (Fin.ext (by simpa [ap, aq] using congr_arg Fin.val h))
  have hpr8 : ap ≠ ar := fun h ↦ hpr (Fin.ext (by simpa [ap, ar] using congr_arg Fin.val h))
  have hqr8 : aq ≠ ar := fun h ↦ hqr (Fin.ext (by simpa [aq, ar] using congr_arg Fin.val h))
  have hst8 : bs ≠ bt := fun h ↦
    hst (Fin.ext (by have := congr_arg Fin.val h; dsimp [bs, bt] at this; omega))
  have hlt_ge : ∀ (a : Fin 4) (b : Fin 4), (⟨a.1, by omega⟩ : Fin 8) ≠ ⟨4 + b.1, by omega⟩ :=
    fun a b h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
  have hapbs : ap ≠ bs := hlt_ge p s
  have hapbt : ap ≠ bt := hlt_ge p t
  have haqbs : aq ≠ bs := hlt_ge q s
  have haqbt : aq ≠ bt := hlt_ge q t
  have harbs : ar ≠ bs := hlt_ge r s
  have harbt : ar ≠ bt := hlt_ge r t
  change ∑ x ∈ ({ap, aq, ar, bs, bt} : Finset (Fin 8)),
      b2z (M x) * (wedge (targetForm (fun i ↦ b2z (g i)))
        (targetForm (fun i ↦ b2z (c i)))).coeff (S.erase x) = _
  rw [Finset.sum_insert (by simp [hpq8, hpr8, hapbs, hapbt] :
        ap ∉ ({aq, ar, bs, bt} : Finset _)),
    Finset.sum_insert (by simp [hqr8, haqbs, haqbt] : aq ∉ ({ar, bs, bt} : Finset _)),
    Finset.sum_insert (by simp [harbs, harbt] : ar ∉ ({bs, bt} : Finset _)),
    Finset.sum_insert (by simp [hst8] : bs ∉ ({bt} : Finset _)),
    Finset.sum_singleton]
  have he_p : S.erase ap = {aq, ar, bs, bt} := by
    ext x; simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | h⟩
      · exact absurd rfl hne
      · exact h
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨hpq8.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hpr8.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hapbs.symm, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact ⟨hapbt.symm, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have he_q : S.erase aq = {ap, ar, bs, bt} := by
    ext x; simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | h⟩
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr h
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨hpq8, Or.inl rfl⟩
      · exact ⟨hqr8.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨haqbs.symm, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact ⟨haqbt.symm, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have he_r : S.erase ar = {ap, aq, bs, bt} := by
    ext x; simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | h⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hne
      · exact Or.inr (Or.inr h)
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨hpr8, Or.inl rfl⟩
      · exact ⟨hqr8, Or.inr (Or.inl rfl)⟩
      · exact ⟨harbs.symm, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact ⟨harbt.symm, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have he_s_card : ((S.erase bs).filter (fun k : Fin 8 ↦ k.1 < 4)).card ≠ 2 := by
    have hfilt : (S.erase bs).filter (fun k : Fin 8 ↦ k.1 < 4) = {ap, aq, ar} := by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, rfl | rfl | rfl | rfl | rfl⟩, hx⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exfalso; dsimp [bs] at hx; omega
        · exfalso; dsimp [bt] at hx; omega
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨hapbs, Or.inl rfl⟩, p.isLt⟩
        · exact ⟨⟨haqbs, Or.inr (Or.inl rfl)⟩, q.isLt⟩
        · exact ⟨⟨harbs, Or.inr (Or.inr (Or.inl rfl))⟩, r.isLt⟩
    rw [hfilt, Finset.card_insert_of_notMem (by simp [hpq8, hpr8]),
      Finset.card_insert_of_notMem (by simp [hqr8]), Finset.card_singleton]
    decide
  have he_t_card : ((S.erase bt).filter (fun k : Fin 8 ↦ k.1 < 4)).card ≠ 2 := by
    have hfilt : (S.erase bt).filter (fun k : Fin 8 ↦ k.1 < 4) = {ap, aq, ar} := by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, rfl | rfl | rfl | rfl | rfl⟩, hx⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exfalso; dsimp [bs] at hx; omega
        · exfalso; dsimp [bt] at hx; omega
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨hapbt, Or.inl rfl⟩, p.isLt⟩
        · exact ⟨⟨haqbt, Or.inr (Or.inl rfl)⟩, q.isLt⟩
        · exact ⟨⟨harbt, Or.inr (Or.inr (Or.inl rfl))⟩, r.isLt⟩
    rw [hfilt, Finset.card_insert_of_notMem (by simp [hpq8, hpr8]),
      Finset.card_insert_of_notMem (by simp [hqr8]), Finset.card_singleton]
    decide
  change b2z (M ap) * _ + (b2z (M aq) * _ + (b2z (M ar) * _ +
    (b2z (M bs) * _ + b2z (M bt) * _))) = _
  rw [he_p, he_q, he_r,
    wedge_targetForm_coeff_eq_zero_of_not_aabb _ _ _ he_s_card,
    wedge_targetForm_coeff_eq_zero_of_not_aabb _ _ _ he_t_card,
    mul_zero, mul_zero, add_zero, add_zero]
  simp only [ap, aq, ar, bs, bt, wedge_targetForm_coeff_aabb _ _ hqr hst,
    wedge_targetForm_coeff_aabb _ _ hpr hst, wedge_targetForm_coeff_aabb _ _ hpq hst,
    wedge5Term, wedge4Bool, b2z_xor, b2z_and]
  ring

private theorem wedge5_coeff_aabbb (g c : Fin 7 → Bool) (M : Fin 8 → Bool)
    {p q r s t : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hst : s ≠ t) :
    (wedge (wedge (linForm (fun k ↦ b2z (M k))) (targetForm (fun i ↦ b2z (g i))))
      (targetForm (fun i ↦ b2z (c i)))).coeff
        ({⟨s.1, by omega⟩, ⟨t.1, by omega⟩,
          ⟨4 + p.1, by omega⟩, ⟨4 + q.1, by omega⟩, ⟨4 + r.1, by omega⟩} : Finset (Fin 8)) =
      b2z (wedge5Term g c (fun i ↦ M ⟨4 + i.1, by omega⟩) p q r s t) := by
  rw [wedge_assoc, wedge_linForm_coeff_sum]
  let as_ : Fin 8 := ⟨s.1, by omega⟩
  let at_ : Fin 8 := ⟨t.1, by omega⟩
  let bp : Fin 8 := ⟨4 + p.1, by omega⟩
  let bq : Fin 8 := ⟨4 + q.1, by omega⟩
  let br : Fin 8 := ⟨4 + r.1, by omega⟩
  let S : Finset (Fin 8) := {as_, at_, bp, bq, br}
  have hst8 : as_ ≠ at_ := fun h ↦ hst (Fin.ext (by simpa [as_, at_] using congr_arg Fin.val h))
  have hpq8 : bp ≠ bq := fun h ↦
    hpq (Fin.ext (by have := congr_arg Fin.val h; dsimp [bp, bq] at this; omega))
  have hpr8 : bp ≠ br := fun h ↦
    hpr (Fin.ext (by have := congr_arg Fin.val h; dsimp [bp, br] at this; omega))
  have hqr8 : bq ≠ br := fun h ↦
    hqr (Fin.ext (by have := congr_arg Fin.val h; dsimp [bq, br] at this; omega))
  have hlt_ge : ∀ (a : Fin 4) (b : Fin 4), (⟨a.1, by omega⟩ : Fin 8) ≠ ⟨4 + b.1, by omega⟩ :=
    fun a b h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
  have hsbp : as_ ≠ bp := hlt_ge s p
  have hsbq : as_ ≠ bq := hlt_ge s q
  have hsbr : as_ ≠ br := hlt_ge s r
  have htbp : at_ ≠ bp := hlt_ge t p
  have htbq : at_ ≠ bq := hlt_ge t q
  have htbr : at_ ≠ br := hlt_ge t r
  change ∑ x ∈ ({as_, at_, bp, bq, br} : Finset (Fin 8)),
      b2z (M x) * (wedge (targetForm (fun i ↦ b2z (g i)))
        (targetForm (fun i ↦ b2z (c i)))).coeff (S.erase x) = _
  rw [Finset.sum_insert (by simp [hst8, hsbp, hsbq, hsbr] :
        as_ ∉ ({at_, bp, bq, br} : Finset _)),
    Finset.sum_insert (by simp [htbp, htbq, htbr] : at_ ∉ ({bp, bq, br} : Finset _)),
    Finset.sum_insert (by simp [hpq8, hpr8] : bp ∉ ({bq, br} : Finset _)),
    Finset.sum_insert (by simp [hqr8] : bq ∉ ({br} : Finset _)),
    Finset.sum_singleton]
  have he_s_card : ((S.erase as_).filter (fun k : Fin 8 ↦ k.1 < 4)).card ≠ 2 := by
    have hfilt : (S.erase as_).filter (fun k : Fin 8 ↦ k.1 < 4) = {at_} := by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hne, rfl | rfl | rfl | rfl | rfl⟩, hx⟩
        · exact absurd rfl hne
        · rfl
        · exfalso; dsimp [bp] at hx; omega
        · exfalso; dsimp [bq] at hx; omega
        · exfalso; dsimp [br] at hx; omega
      · rintro rfl; exact ⟨⟨hst8.symm, Or.inr (Or.inl rfl)⟩, t.isLt⟩
    rw [hfilt, Finset.card_singleton]; decide
  have he_t_card : ((S.erase at_).filter (fun k : Fin 8 ↦ k.1 < 4)).card ≠ 2 := by
    have hfilt : (S.erase at_).filter (fun k : Fin 8 ↦ k.1 < 4) = {as_} := by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hne, rfl | rfl | rfl | rfl | rfl⟩, hx⟩
        · rfl
        · exact absurd rfl hne
        · exfalso; dsimp [bp] at hx; omega
        · exfalso; dsimp [bq] at hx; omega
        · exfalso; dsimp [br] at hx; omega
      · rintro rfl; exact ⟨⟨hst8, Or.inl rfl⟩, s.isLt⟩
    rw [hfilt, Finset.card_singleton]; decide
  have he_p : S.erase bp = {as_, at_, bq, br} := by
    ext x; simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | h⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hne
      · exact Or.inr (Or.inr h)
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨hsbp, Or.inl rfl⟩
      · exact ⟨htbp, Or.inr (Or.inl rfl)⟩
      · exact ⟨hpq8.symm, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact ⟨hpr8.symm, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have he_q : S.erase bq = {as_, at_, bp, br} := by
    ext x; simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd rfl hne
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨hsbq, Or.inl rfl⟩
      · exact ⟨htbq, Or.inr (Or.inl rfl)⟩
      · exact ⟨hpq8, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hqr8.symm, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have he_r : S.erase br = {as_, at_, bp, bq} := by
    ext x; simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd rfl hne
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨hsbr, Or.inl rfl⟩
      · exact ⟨htbr, Or.inr (Or.inl rfl)⟩
      · exact ⟨hpr8, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hqr8, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  change b2z (M as_) * _ + (b2z (M at_) * _ + (b2z (M bp) * _ +
    (b2z (M bq) * _ + b2z (M br) * _))) = _
  rw [wedge_targetForm_coeff_eq_zero_of_not_aabb _ _ _ he_s_card,
    wedge_targetForm_coeff_eq_zero_of_not_aabb _ _ _ he_t_card,
    mul_zero, mul_zero, zero_add, zero_add, he_p, he_q, he_r]
  have hw4_symm : ∀ a b u v : Fin 4,
      b2z (g ⟨u.1 + a.1, by omega⟩) * b2z (c ⟨v.1 + b.1, by omega⟩) +
      b2z (g ⟨v.1 + b.1, by omega⟩) * b2z (c ⟨u.1 + a.1, by omega⟩) +
      b2z (g ⟨u.1 + b.1, by omega⟩) * b2z (c ⟨v.1 + a.1, by omega⟩) +
      b2z (g ⟨v.1 + a.1, by omega⟩) * b2z (c ⟨u.1 + b.1, by omega⟩) =
      b2z (wedge4Bool g c a b u v) := by
    intro a b u v
    simp only [wedge4Bool, b2z_xor, b2z_and]
    have h1 : (⟨u.1 + a.1, by omega⟩ : Fin 7) = ⟨a.1 + u.1, by omega⟩ := Fin.ext (Nat.add_comm _ _)
    have h2 : (⟨v.1 + b.1, by omega⟩ : Fin 7) = ⟨b.1 + v.1, by omega⟩ := Fin.ext (Nat.add_comm _ _)
    have h3 : (⟨u.1 + b.1, by omega⟩ : Fin 7) = ⟨b.1 + u.1, by omega⟩ := Fin.ext (Nat.add_comm _ _)
    have h4 : (⟨v.1 + a.1, by omega⟩ : Fin 7) = ⟨a.1 + v.1, by omega⟩ := Fin.ext (Nat.add_comm _ _)
    rw [h1, h2, h3, h4]; abel
  simp only [as_, at_, bp, bq, br, wedge_targetForm_coeff_aabb _ _ hst hqr,
    wedge_targetForm_coeff_aabb _ _ hst hpr, wedge_targetForm_coeff_aabb _ _ hst hpq,
    hw4_symm, wedge5Term, b2z_xor, b2z_and]
  abel

/-- Forward bridge: vanishing of `linForm M ∧ targetForm g ∧ targetForm c` forces `wedge5All`
on both the `a`-block and the `b`-block of `M`. -/
theorem wedge5All_of_wedge_eq_zero (g c : Fin 7 → Bool) (M : Fin 8 → Bool)
    (hw : wedge (wedge (linForm (fun k ↦ b2z (M k))) (targetForm (fun i ↦ b2z (g i))))
      (targetForm (fun i ↦ b2z (c i))) = 0) :
    wedge5All g c (fun i ↦ M ⟨i.1, by omega⟩) = true ∧
    wedge5All g c (fun j ↦ M ⟨4 + j.1, by omega⟩) = true := by
  have ha : ∀ p q r s t : Fin 4, p ≠ q → p ≠ r → q ≠ r → s ≠ t →
      !wedge5Term g c (fun i ↦ M ⟨i.1, by omega⟩) p q r s t = true := by
    intro p q r s t hpq hpr hqr hst
    have h0 := congr_arg
      (fun f : BoolANF (Fin 8) ↦ f.coeff ({⟨p.1, by omega⟩, ⟨q.1, by omega⟩, ⟨r.1, by omega⟩,
        ⟨4 + s.1, by omega⟩, ⟨4 + t.1, by omega⟩} : Finset (Fin 8))) hw
    rw [wedge5_coeff_aaabb g c M hpq hpr hqr hst, zero_coeff, b2z_eq_zero_iff] at h0
    simp [h0]
  have hb : ∀ p q r s t : Fin 4, p ≠ q → p ≠ r → q ≠ r → s ≠ t →
      !wedge5Term g c (fun j ↦ M ⟨4 + j.1, by omega⟩) p q r s t = true := by
    intro p q r s t hpq hpr hqr hst
    have h0 := congr_arg
      (fun f : BoolANF (Fin 8) ↦ f.coeff ({⟨s.1, by omega⟩, ⟨t.1, by omega⟩,
        ⟨4 + p.1, by omega⟩, ⟨4 + q.1, by omega⟩, ⟨4 + r.1, by omega⟩} : Finset (Fin 8))) hw
    rw [wedge5_coeff_aabbb g c M hpq hpr hqr hst, zero_coeff, b2z_eq_zero_iff] at h0
    simp [h0]
  constructor
  · simp only [wedge5All, wedge5Pair, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      exact ⟨⟨⟨ha _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
        ha _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)⟩,
        ha _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)⟩,
        ha _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)⟩
  · simp only [wedge5All, wedge5Pair, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      exact ⟨⟨⟨hb _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
        hb _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)⟩,
        hb _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)⟩,
        hb _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)⟩

/-- Lift any `ZMod 2`-valued vector to a `Bool`-valued vector via `b2z`. -/
theorem vec_eq_b2z {n : ℕ} (v : Fin n → ZMod 2) :
    ∃ vb : Fin n → Bool, v = fun i ↦ b2z (vb i) :=
  ⟨fun i ↦ decide (v i = 1), funext fun i ↦ by
    have h : ∀ z : ZMod 2, z = b2z (decide (z = 1)) := by decide
    exact h (v i)⟩

private theorem finrank_span2_target (x y : Fin 7 → ZMod 2)
    (h : (Finset.univ.image (fun a : Fin 2 → ZMod 2 ↦ a 0 • x + a 1 • y)).card = 4) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({targetForm x, targetForm y} :
      Set (BoolANF (Fin 8)))) = 2 := by
  classical
  let T := Submodule.span (ZMod 2) ({targetForm x, targetForm y} : Set (BoolANF (Fin 8)))
  let A : Finset (Fin 7 → ZMod 2) := Finset.univ.image (fun a : Fin 2 → ZMod 2 ↦ a 0 • x + a 1 • y)
  have hmem : ∀ f : BoolANF (Fin 8), f ∈ T ↔ ∃ v ∈ A, targetForm v = f := by
    intro f
    rw [Submodule.mem_span_pair]
    constructor
    · rintro ⟨a, b, rfl⟩
      exact ⟨a • x + b • y, Finset.mem_image.mpr ⟨![a, b], Finset.mem_univ _, rfl⟩, by simp⟩
    · rintro ⟨v, hv, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩
      exact ⟨a 0, a 1, by simp⟩
  have hcard : Fintype.card T = 4 := by
    have heq : Fintype.card T = A.card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun f ↦ ⟨Classical.choose ((hmem f.1).mp f.2),
            (Classical.choose_spec ((hmem f.1).mp f.2)).1⟩
          invFun := fun v ↦ ⟨targetForm v.1, (hmem _).mpr ⟨v.1, v.2, rfl⟩⟩
          left_inv := fun f ↦ Subtype.ext (Classical.choose_spec ((hmem f.1).mp f.2)).2
          right_inv := fun v ↦ Subtype.ext (targetForm_injective
            (Classical.choose_spec ((hmem (targetForm v.1)).mp
              ((hmem _).mpr ⟨v.1, v.2, rfl⟩))).2) }
    rw [heq]; exact h
  have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := T)
  rw [ZMod.card, hcard] at hpow
  exact (Nat.pow_right_injective (by omega)
    (show 2 ^ 2 = 2 ^ Module.finrank (ZMod 2) T from hpow)).symm

private theorem finrank_span3_target (x y z : Fin 7 → ZMod 2)
    (h : (Finset.univ.image (fun a : Fin 3 → ZMod 2 ↦ a 0 • x + a 1 • y + a 2 • z)).card = 8) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({targetForm x, targetForm y, targetForm z} :
      Set (BoolANF (Fin 8)))) = 3 := by
  classical
  let T := Submodule.span (ZMod 2) ({targetForm x, targetForm y, targetForm z} :
    Set (BoolANF (Fin 8)))
  let A : Finset (Fin 7 → ZMod 2) :=
    Finset.univ.image (fun a : Fin 3 → ZMod 2 ↦ a 0 • x + a 1 • y + a 2 • z)
  have hmem : ∀ f : BoolANF (Fin 8), f ∈ T ↔ ∃ v ∈ A, targetForm v = f := by
    intro f
    constructor
    · intro hf
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
      · rintro _ (rfl | rfl | rfl)
        · exact ⟨x, Finset.mem_image.mpr ⟨![1, 0, 0], Finset.mem_univ _, by simp⟩, rfl⟩
        · exact ⟨y, Finset.mem_image.mpr ⟨![0, 1, 0], Finset.mem_univ _, by simp⟩, rfl⟩
        · exact ⟨z, Finset.mem_image.mpr ⟨![0, 0, 1], Finset.mem_univ _, by simp⟩, rfl⟩
      · exact ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩, targetForm_zero⟩
      · rintro _ _ _ _ ⟨v1, hv1, rfl⟩ ⟨v2, hv2, rfl⟩
        rcases Finset.mem_image.mp hv1 with ⟨a1, _, rfl⟩
        rcases Finset.mem_image.mp hv2 with ⟨a2, _, rfl⟩
        refine ⟨(a1 + a2) 0 • x + (a1 + a2) 1 • y + (a1 + a2) 2 • z,
          Finset.mem_image.mpr ⟨a1 + a2, Finset.mem_univ _, rfl⟩, ?_⟩
        simp only [Pi.add_apply, add_smul, targetForm_add, targetForm_smul]; abel
      · rintro d _ _ ⟨v1, hv1, rfl⟩
        rcases Finset.mem_image.mp hv1 with ⟨a1, _, rfl⟩
        refine ⟨(d • a1) 0 • x + (d • a1) 1 • y + (d • a1) 2 • z,
          Finset.mem_image.mpr ⟨d • a1, Finset.mem_univ _, rfl⟩, ?_⟩
        rw [← targetForm_smul]; apply congr_arg targetForm
        funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · rintro ⟨v, hv, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩
      simp only [targetForm_add, targetForm_smul]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
          (Set.mem_insert _ _)))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ rfl))))
  have hcard : Fintype.card T = 8 := by
    have heq : Fintype.card T = A.card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun f ↦ ⟨Classical.choose ((hmem f.1).mp f.2),
            (Classical.choose_spec ((hmem f.1).mp f.2)).1⟩
          invFun := fun v ↦ ⟨targetForm v.1, (hmem _).mpr ⟨v.1, v.2, rfl⟩⟩
          left_inv := fun f ↦ Subtype.ext (Classical.choose_spec ((hmem f.1).mp f.2)).2
          right_inv := fun v ↦ Subtype.ext (targetForm_injective
            (Classical.choose_spec ((hmem (targetForm v.1)).mp
              ((hmem _).mpr ⟨v.1, v.2, rfl⟩))).2) }
    rw [heq]; exact h
  have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := T)
  rw [ZMod.card, hcard] at hpow
  exact (Nat.pow_right_injective (by omega)
    (show 2 ^ 3 = 2 ^ Module.finrank (ZMod 2) T from hpow)).symm

private theorem wedge_linForm_monomial_eq_zero_of_mem {v : Fin 8 → ZMod 2} {T : Finset (Fin 8)}
    (hsupp : ∀ k : Fin 8, k ∉ T → v k = 0) :
    wedge (linForm v) (monomial T) = 0 := by
  ext S
  rw [wedge_linForm_coeff_sum, zero_coeff]
  apply Finset.sum_eq_zero; intro x hx
  by_cases hxT : x ∈ T
  · have hne : S.erase x ≠ T := fun h ↦ (Finset.notMem_erase x S) (h ▸ hxT)
    rw [monomial_coeff, ite_eq_right hne, mul_zero]
  · rw [hsupp x hxT, zero_mul]

/-- If `v ∈ P0`, then `wedge (linForm v) r0 = 0`. -/
theorem linForm_wedge_r0_eq_zero_of_mem_P0 {v : Fin 8 → ZMod 2} (hv : v ∈ P0) :
    wedge (linForm v) r0 = 0 := by
  have hmul := linForm_mul_r0_of_mem_P0 hv
  have h3 := homogPart_mul_top (p := 1) (q := 2) (linForm_mem_affSpace v)
    (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 (R4_le_T4 r0_mem_R4)))
  rw [homogPart_eq_self_of_mem (linForm_mem_linSpace v),
    homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 r0_mem_R4))] at h3
  rw [← h3]
  ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
  intro h3s
  exact (mem_degLe_iff.mp (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4
    (R4_le_T4 hmul)))) S (by omega)

/-- If `v ∈ P1`, then `wedge (linForm v) r1 = 0`. -/
theorem linForm_wedge_r1_eq_zero_of_mem_P1 {v : Fin 8 → ZMod 2} (hv : v ∈ P1) :
    wedge (linForm v) r1 = 0 := by
  have hmul := linForm_mul_r1_of_mem_P1 hv
  have h3 := homogPart_mul_top (p := 1) (q := 2) (linForm_mem_affSpace v)
    (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 (R4_le_T4 r1_mem_R4)))
  rw [homogPart_eq_self_of_mem (linForm_mem_linSpace v),
    homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 r1_mem_R4))] at h3
  rw [← h3]
  ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
  intro h3s
  exact (mem_degLe_iff.mp (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4
    (R4_le_T4 hmul)))) S (by omega)

/-- If `v ∈ PInf`, then `wedge (linForm v) rInf = 0`. -/
theorem linForm_wedge_rInf_eq_zero_of_mem_PInf {v : Fin 8 → ZMod 2} (hv : v ∈ PInf) :
    wedge (linForm v) rInf = 0 := by
  have hmul := linForm_mul_rInf_of_mem_PInf hv
  have h3 := homogPart_mul_top (p := 1) (q := 2) (linForm_mem_affSpace v)
    (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4 (R4_le_T4 rInf_mem_R4)))
  rw [homogPart_eq_self_of_mem (linForm_mem_linSpace v),
    homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 rInf_mem_R4))] at h3
  rw [← h3]
  ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
  intro h3s
  exact (mem_degLe_iff.mp (homogSpace_le_degLe 2 (mulTargetSpace_le_homogSpace 4
    (R4_le_T4 hmul)))) S (by omega)

/-- Decode a `7`-bit pair `(hi, lo) : Fin 8 × Fin 16` into `Fin 7 → Bool`. -/
@[expose] def decodeBool7 (hi : Fin 8) (lo : Fin 16) : Fin 7 → Bool :=
  fun i ↦ ((lo.1 + 16 * hi.1) / 2 ^ i.1) % 2 == 1

/-- Decode a `4`-bit index into `Fin 4 → Bool`. -/
@[expose] def decodeBool4 (y : Fin 16) : Fin 4 → Bool :=
  fun i ↦ (y.1 / 2 ^ i.1) % 2 == 1

/-- Every `Fin 7 → Bool` is represented by a `(hi, lo) : Fin 8 × Fin 16` pair. -/
theorem exists_decodeBool7 (c : Fin 7 → Bool) :
    ∃ (hi : Fin 8) (lo : Fin 16), decodeBool7 hi lo = c := by
  have hle : ∀ b : Bool, b.toNat ≤ 1 := by decide
  let lo : ℕ := (c 0).toNat + 2 * (c 1).toNat + 4 * (c 2).toNat + 8 * (c 3).toNat
  let hi : ℕ := (c 4).toNat + 2 * (c 5).toNat + 4 * (c 6).toNat
  have h0 := hle (c 0); have h1 := hle (c 1); have h2 := hle (c 2); have h3 := hle (c 3)
  have h4 := hle (c 4); have h5 := hle (c 5); have h6 := hle (c 6)
  refine ⟨⟨hi, by omega⟩, ⟨lo, by omega⟩, funext fun i ↦ ?_⟩
  fin_cases i <;> dsimp only [decodeBool7, lo, hi]
  all_goals first
    | (cases hc : c 0 <;> simp [hc] <;> omega)
    | (cases hc : c 1 <;> simp [hc] <;> omega)
    | (cases hc : c 2 <;> simp [hc] <;> omega)
    | (cases hc : c 3 <;> simp [hc] <;> omega)
    | (cases hc : c 4 <;> simp [hc] <;> omega)
    | (cases hc : c 5 <;> simp [hc] <;> omega)
    | (cases hc : c 6 <;> simp [hc] <;> omega)

/-- Every `Fin 4 → Bool` is represented by a `4`-bit index. -/
theorem exists_decodeBool4 (m : Fin 4 → Bool) : ∃ y : Fin 16, decodeBool4 y = m := by
  have hle : ∀ b : Bool, b.toNat ≤ 1 := by decide
  let y : ℕ := (m 0).toNat + 2 * (m 1).toNat + 4 * (m 2).toNat + 8 * (m 3).toNat
  have h0 := hle (m 0); have h1 := hle (m 1); have h2 := hle (m 2); have h3 := hle (m 3)
  refine ⟨⟨y, by omega⟩, funext fun i ↦ ?_⟩
  fin_cases i <;> dsimp only [decodeBool4, y]
  all_goals first
    | (cases hm : m 0 <;> simp [hm] <;> omega)
    | (cases hm : m 1 <;> simp [hm] <;> omega)
    | (cases hm : m 2 <;> simp [hm] <;> omega)
    | (cases hm : m 3 <;> simp [hm] <;> omega)

/-- **Lemma `lem:tail`** (*tail-place classification*):
for `h = wedge (linForm M) r_0 ≠ 0` (i.e., `M ∉ P_0`), the target annihilator `targetAnn h`
equals:
* `span {E_0, E_1, E_2}` (dimension 3) if `M ∈ K_0`,
* `span {E_0, E_1, E_6}` (dimension 3) if `M ∈ P_0 ⊔ P_∞`,
* `span {E_0, E_1, E_2 + E_3 + E_4 + E_5 + E_6}` (dimension 3) if `M ∈ P_0 ⊔ P_1`,
* `span {E_0, E_1}` (dimension 2) otherwise. -/
theorem tail_place_classification {M : Fin 8 → ZMod 2} (hM : M ∉ P0) :
    (M ∈ K0 → targetAnn (wedge (linForm M) r0) = Submodule.span (ZMod 2) {E4 0, E4 1, E4 2} ∧
      Module.finrank (ZMod 2) (targetAnn (wedge (linForm M) r0)) = 3) ∧
    (M ∈ P0 ⊔ PInf → targetAnn (wedge (linForm M) r0) = Submodule.span (ZMod 2) {E4 0, E4 1, E4 6} ∧
      Module.finrank (ZMod 2) (targetAnn (wedge (linForm M) r0)) = 3) ∧
    (M ∈ P0 ⊔ P1 → targetAnn (wedge (linForm M) r0) =
        Submodule.span (ZMod 2) {E4 0, E4 1, E4 2 + E4 3 + E4 4 + E4 5 + E4 6} ∧
      Module.finrank (ZMod 2) (targetAnn (wedge (linForm M) r0)) = 3) ∧
    (M ∉ K0 → M ∉ P0 ⊔ PInf → M ∉ P0 ⊔ P1 →
      targetAnn (wedge (linForm M) r0) = Submodule.span (ZMod 2) {E4 0, E4 1} ∧
      Module.finrank (ZMod 2) (targetAnn (wedge (linForm M) r0)) = 2) := by
  have hdec : ∀ (hi : Fin 8) (lo : Fin 16) (y : Fin 16),
      let c := decodeBool7 hi lo
      let m := decodeBool4 y
      wedge5All ![true, false, false, false, false, false, false] c m = true →
      (c 2 = false ∧ c 3 = false ∧ c 4 = false ∧ c 5 = false ∧ c 6 = false) ∨
      (m 1 = false ∧ m 2 = false ∧ m 3 = false) ∨
      (c 2 = true ∧ c 3 = false ∧ c 4 = false ∧ c 5 = false ∧ c 6 = false ∧
        m 2 = false ∧ m 3 = false) ∨
      (c 2 = false ∧ c 3 = false ∧ c 4 = false ∧ c 5 = false ∧ c 6 = true ∧
        m 1 = false ∧ m 2 = false) ∨
      (c 2 = true ∧ c 3 = true ∧ c 4 = true ∧ c 5 = true ∧ c 6 = true ∧
        m 1 = m 2 ∧ m 2 = m 3) := by
    decide
  have hE0_mem : E4 0 ∈ targetAnn (wedge (linForm M) r0) := by
    refine mem_targetAnn_iff.mpr ⟨R4_le_T4 (r0_eq_E4_zero ▸ r0_mem_R4), ?_⟩
    rw [wedge_assoc, ← r0_eq_E4_zero,
      wedge_self_eq_zero ((mem_homogSpace_iff.mp (mulTargetSpace_le_homogSpace 4
        (R4_le_T4 r0_mem_R4))) ∅ (by decide)), map_zero]
  have hE1_mem : E4 1 ∈ targetAnn (wedge (linForm M) r0) := by
    refine mem_targetAnn_iff.mpr
      ⟨by rw [T4_eq_span]; exact Submodule.subset_span ⟨1, rfl⟩, ?_⟩
    have hw01 : wedge r0 (E4 1) = 0 := by
      have hE1 : E4 1 = a4 0 * b4 1 + a4 1 * b4 0 := by
        simp [E4_eq_sum, Fin.sum_univ_four, a4_eq_var, b4_eq_var,
          monomial_pair_eq_var_mul_var]
      rw [r0_eq_mul, hE1, map_add]
      have ha : wedge (a4 0 * b4 0) (a4 0 * b4 1) = 0 := by
        simp only [a4_eq_var, b4_eq_var, ← monomial_pair_eq_var_mul_var, wedge_monomial]
        simp
      have hb : wedge (a4 0 * b4 0) (a4 1 * b4 0) = 0 := by
        simp only [a4_eq_var, b4_eq_var, ← monomial_pair_eq_var_mul_var, wedge_monomial]
        simp
      rw [ha, hb, add_zero]
    rw [wedge_assoc, hw01, map_zero]
  have hmem_P0_iff : ∀ v : Fin 8 → ZMod 2,
      v ∈ P0 ↔ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0 := fun v ↦ by
    rw [P0_eq_span, Submodule.mem_span_pair]
    constructor
    · rintro ⟨a, b, rfl⟩; simp [aVec_apply, bVec_apply]
    · rintro ⟨h1, h2, h3, h5, h6, h7⟩
      exact ⟨v 0, v 4, by
        funext k; fin_cases k <;> simp [aVec_apply, bVec_apply, h1, h2, h3, h5, h6, h7]⟩
  have hmem_K0_iff : ∀ v : Fin 8 → ZMod 2,
      v ∈ K0 ↔ v 2 = 0 ∧ v 3 = 0 ∧ v 6 = 0 ∧ v 7 = 0 := fun v ↦ by
    rw [K0_eq_span]
    constructor
    · intro hv
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
        (fun d _ _ ha ↦ by simp [ha]) hv
      rintro _ (rfl | rfl | rfl | rfl) <;> decide
    · rintro ⟨h2, h3, h6, h7⟩
      have hv : v = v 0 • aVec 0 + v 1 • aVec 1 + v 4 • bVec 0 + v 5 • bVec 1 := by
        funext k; fin_cases k <;> simp [aVec_apply, bVec_apply, h2, h3, h6, h7]
      rw [hv]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
          (Set.mem_insert _ _)))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))))
  have hmem_P0Inf_iff : ∀ v : Fin 8 → ZMod 2,
      v ∈ P0 ⊔ PInf ↔ v 1 = 0 ∧ v 2 = 0 ∧ v 5 = 0 ∧ v 6 = 0 := fun v ↦ by
    rw [Submodule.mem_sup, P0_eq_span, PInf_eq_span]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      rcases Submodule.mem_span_pair.mp hx with ⟨a0, b0, rfl⟩
      rcases Submodule.mem_span_pair.mp hy with ⟨a3, b3, rfl⟩
      simp [aVec_apply, bVec_apply]
    · rintro ⟨h1, h2, h5, h6⟩
      refine ⟨v 0 • aVec 0 + v 4 • bVec 0, Submodule.mem_span_pair.mpr ⟨v 0, v 4, rfl⟩,
        v 3 • aVec 3 + v 7 • bVec 3, Submodule.mem_span_pair.mpr ⟨v 3, v 7, rfl⟩, ?_⟩
      funext k; fin_cases k <;> simp [aVec_apply, bVec_apply, h1, h2, h5, h6]
  have hmem_P01_iff : ∀ v : Fin 8 → ZMod 2,
      v ∈ P0 ⊔ P1 ↔ v 1 = v 2 ∧ v 2 = v 3 ∧ v 5 = v 6 ∧ v 6 = v 7 := fun v ↦ by
    rw [Submodule.mem_sup, P0_eq_span, P1_eq_span]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      rcases Submodule.mem_span_pair.mp hx with ⟨a0, b0, rfl⟩
      rcases Submodule.mem_span_pair.mp hy with ⟨a1, b1, rfl⟩
      simp [aVec_apply, bVec_apply, A1Vec_apply, B1Vec_apply]
    · rintro ⟨h12, h23, h56, h67⟩
      refine ⟨(v 0 + v 1) • aVec 0 + (v 4 + v 5) • bVec 0,
        Submodule.mem_span_pair.mpr ⟨v 0 + v 1, v 4 + v 5, rfl⟩,
        v 1 • A1Vec + v 5 • B1Vec, Submodule.mem_span_pair.mpr ⟨v 1, v 5, rfl⟩, ?_⟩
      have hadd : ∀ a b : ZMod 2, a + b + b = a := by decide
      funext k; fin_cases k <;>
        simp [aVec_apply, bVec_apply, A1Vec_apply, B1Vec_apply, h12, h23, h56, h67, hadd]
  have hclassify : ∀ c : Fin 7 → ZMod 2, targetForm c ∈ targetAnn (wedge (linForm M) r0) →
      (c 2 = 0 ∧ c 3 = 0 ∧ c 4 = 0 ∧ c 5 = 0 ∧ c 6 = 0) ∨
      (M ∈ K0 ∧ c 2 = 1 ∧ c 3 = 0 ∧ c 4 = 0 ∧ c 5 = 0 ∧ c 6 = 0) ∨
      (M ∈ P0 ⊔ PInf ∧ c 2 = 0 ∧ c 3 = 0 ∧ c 4 = 0 ∧ c 5 = 0 ∧ c 6 = 1) ∨
      (M ∈ P0 ⊔ P1 ∧ c 2 = 1 ∧ c 3 = 1 ∧ c 4 = 1 ∧ c 5 = 1 ∧ c 6 = 1) := by
    intro c hc
    obtain ⟨cb, hcb⟩ := vec_eq_b2z c
    obtain ⟨Mb, hMb⟩ := vec_eq_b2z M
    have hw := (mem_targetAnn_iff.mp hc).2
    have hr0b : r0 = targetForm (fun i ↦ b2z ((![true, false, false, false, false, false, false] :
        Fin 7 → Bool) i)) := by
      rw [r0_eq_targetForm]; congr 1; funext s; fin_cases s <;> decide
    rw [hMb, hr0b, hcb] at hw
    obtain ⟨ha_all, hb_all⟩ := wedge5All_of_wedge_eq_zero _ cb Mb hw
    obtain ⟨hi, lo, hxc⟩ := exists_decodeBool7 cb
    obtain ⟨ya, hya⟩ := exists_decodeBool4 (fun i : Fin 4 ↦ Mb ⟨i.1, by omega⟩)
    obtain ⟨yb, hyb⟩ := exists_decodeBool4 (fun j : Fin 4 ↦ Mb ⟨4 + j.1, by omega⟩)
    have hca := hdec hi lo ya (by rw [hxc, hya]; exact ha_all)
    have hcb' := hdec hi lo yb (by rw [hxc, hyb]; exact hb_all)
    rw [hxc, hya] at hca
    rw [hxc, hyb] at hcb'
    change (cb 2 = false ∧ cb 3 = false ∧ cb 4 = false ∧ cb 5 = false ∧ cb 6 = false) ∨
      (Mb 1 = false ∧ Mb 2 = false ∧ Mb 3 = false) ∨
      (cb 2 = true ∧ cb 3 = false ∧ cb 4 = false ∧ cb 5 = false ∧ cb 6 = false ∧
        Mb 2 = false ∧ Mb 3 = false) ∨
      (cb 2 = false ∧ cb 3 = false ∧ cb 4 = false ∧ cb 5 = false ∧ cb 6 = true ∧
        Mb 1 = false ∧ Mb 2 = false) ∨
      (cb 2 = true ∧ cb 3 = true ∧ cb 4 = true ∧ cb 5 = true ∧ cb 6 = true ∧
        Mb 1 = Mb 2 ∧ Mb 2 = Mb 3) at hca
    change (cb 2 = false ∧ cb 3 = false ∧ cb 4 = false ∧ cb 5 = false ∧ cb 6 = false) ∨
      (Mb 5 = false ∧ Mb 6 = false ∧ Mb 7 = false) ∨
      (cb 2 = true ∧ cb 3 = false ∧ cb 4 = false ∧ cb 5 = false ∧ cb 6 = false ∧
        Mb 6 = false ∧ Mb 7 = false) ∨
      (cb 2 = false ∧ cb 3 = false ∧ cb 4 = false ∧ cb 5 = false ∧ cb 6 = true ∧
        Mb 5 = false ∧ Mb 6 = false) ∨
      (cb 2 = true ∧ cb 3 = true ∧ cb 4 = true ∧ cb 5 = true ∧ cb 6 = true ∧
        Mb 5 = Mb 6 ∧ Mb 6 = Mb 7) at hcb'
    have hM_not_both : ¬ ((Mb 1 = false ∧ Mb 2 = false ∧ Mb 3 = false) ∧
        (Mb 5 = false ∧ Mb 6 = false ∧ Mb 7 = false)) := by
      rintro ⟨⟨h1, h2, h3⟩, ⟨h5, h6, h7⟩⟩
      apply hM
      rw [hmem_P0_iff, hMb]; simp [h1, h2, h3, h5, h6, h7]
    rcases hca with ⟨h2, h3, h4, h5, h6⟩ | ⟨hm1, hm2, hm3⟩ |
        ⟨h2, h3, h4, h5, h6, hm2, hm3⟩ | ⟨h2, h3, h4, h5, h6, hm1, hm2⟩ |
        ⟨h2, h3, h4, h5, h6, hm12, hm23⟩
    · left; rw [hcb]; simp [h2, h3, h4, h5, h6]
    · rcases hcb' with ⟨h2, h3, h4, h5, h6⟩ | ⟨hn5, hn6, hn7⟩ |
          ⟨h2, h3, h4, h5, h6, hn6, hn7⟩ | ⟨h2, h3, h4, h5, h6, hn5, hn6⟩ |
          ⟨h2, h3, h4, h5, h6, hn56, hn67⟩
      · left; rw [hcb]; simp [h2, h3, h4, h5, h6]
      · exact absurd ⟨⟨hm1, hm2, hm3⟩, ⟨hn5, hn6, hn7⟩⟩ hM_not_both
      · right; left; rw [hmem_K0_iff, hMb, hcb]
        simp [hm2, hm3, hn6, hn7, h2, h3, h4, h5, h6]
      · right; right; left; rw [hmem_P0Inf_iff, hMb, hcb]
        simp [hm1, hm2, hn5, hn6, h2, h3, h4, h5, h6]
      · right; right; right; rw [hmem_P01_iff, hMb, hcb]
        simp [hm1, hm2, hm3, hn56, hn67, h2, h3, h4, h5, h6]
    · rcases hcb' with ⟨h2', _, _, _, _⟩ | ⟨hn5, hn6, hn7⟩ |
          ⟨_, _, _, _, _, hn6, hn7⟩ | ⟨h2', _, _, _, _, _, _⟩ | ⟨_, h3', _, _, _, _, _⟩
      · exact absurd (h2.symm.trans h2') (by decide)
      · right; left; rw [hmem_K0_iff, hMb, hcb]
        simp [hm2, hm3, hn6, hn7, h2, h3, h4, h5, h6]
      · right; left; rw [hmem_K0_iff, hMb, hcb]
        simp [hm2, hm3, hn6, hn7, h2, h3, h4, h5, h6]
      · exact absurd (h2.symm.trans h2') (by decide)
      · exact absurd (h3.symm.trans h3') (by decide)
    · rcases hcb' with ⟨_, _, _, _, h6'⟩ | ⟨hn5, hn6, hn7⟩ |
          ⟨_, _, _, _, h6', _, _⟩ | ⟨_, _, _, _, _, hn5, hn6⟩ | ⟨h2', _, _, _, _, _, _⟩
      · exact absurd (h6.symm.trans h6') (by decide)
      · right; right; left; rw [hmem_P0Inf_iff, hMb, hcb]
        simp [hm1, hm2, hn5, hn6, h2, h3, h4, h5, h6]
      · exact absurd (h6.symm.trans h6') (by decide)
      · right; right; left; rw [hmem_P0Inf_iff, hMb, hcb]
        simp [hm1, hm2, hn5, hn6, h2, h3, h4, h5, h6]
      · exact absurd (h2.symm.trans h2') (by decide)
    · rcases hcb' with ⟨h2', _, _, _, _⟩ | ⟨hn5, hn6, hn7⟩ |
          ⟨_, h3', _, _, _, _, _⟩ | ⟨h2', _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hn56, hn67⟩
      · exact absurd (h2.symm.trans h2') (by decide)
      · right; right; right; rw [hmem_P01_iff, hMb, hcb]
        simp [hm12, hm23, hn5, hn6, hn7, h2, h3, h4, h5, h6]
      · exact absurd (h3.symm.trans h3') (by decide)
      · exact absurd (h2.symm.trans h2') (by decide)
      · right; right; right; rw [hmem_P01_iff, hMb, hcb]
        simp [hm12, hm23, hn56, hn67, h2, h3, h4, h5, h6]
  have hdisj_K0_Inf : M ∈ K0 → M ∉ P0 ⊔ PInf := fun h1 h2 ↦ hM (by
    rw [hmem_K0_iff] at h1; rw [hmem_P0Inf_iff] at h2; rw [hmem_P0_iff]
    exact ⟨h2.1, h1.1, h1.2.1, h2.2.2.1, h1.2.2.1, h1.2.2.2⟩)
  have hdisj_K0_1 : M ∈ K0 → M ∉ P0 ⊔ P1 := fun h1 h2 ↦ hM (by
    rw [hmem_K0_iff] at h1; rw [hmem_P01_iff] at h2; rw [hmem_P0_iff]
    exact ⟨h2.1.trans h1.1, h1.1, h1.2.1, h2.2.2.1.trans h1.2.2.1, h1.2.2.1, h1.2.2.2⟩)
  have hdisj_Inf_1 : M ∈ P0 ⊔ PInf → M ∉ P0 ⊔ P1 := fun h1 h2 ↦ hM (by
    rw [hmem_P0Inf_iff] at h1; rw [hmem_P01_iff] at h2; rw [hmem_P0_iff]
    exact ⟨h1.1, h1.2.1, h2.2.1.symm.trans h1.2.1, h1.2.2.1, h1.2.2.2,
      h2.2.2.2.symm.trans h1.2.2.2⟩)
  have hE0_tf : E4 0 = targetForm ![1, 0, 0, 0, 0, 0, 0] := r0_eq_E4_zero ▸ r0_eq_targetForm
  have hE1_tf : E4 1 = targetForm ![0, 1, 0, 0, 0, 0, 0] := by
    rw [targetForm_eq_sum, Fin.sum_univ_seven]; simp
  have hE2_tf : E4 2 = targetForm ![0, 0, 1, 0, 0, 0, 0] := by
    rw [targetForm_eq_sum, Fin.sum_univ_seven]; simp
  have hE6_tf : E4 6 = targetForm ![0, 0, 0, 0, 0, 0, 1] := rInf_eq_E4_six ▸ rInf_eq_targetForm
  have hE26_tf : E4 2 + E4 3 + E4 4 + E4 5 + E4 6 = targetForm ![0, 0, 1, 1, 1, 1, 1] := by
    rw [targetForm_eq_sum, Fin.sum_univ_seven]; simp [add_assoc]
  have hspan_01 : ∀ c : Fin 7 → ZMod 2, c 2 = 0 → c 3 = 0 → c 4 = 0 → c 5 = 0 → c 6 = 0 →
      targetForm c ∈ Submodule.span (ZMod 2) {E4 0, E4 1} := fun c h2 h3 h4 h5 h6 ↦ by
    have : targetForm c = c 0 • E4 0 + c 1 • E4 1 := by
      rw [targetForm_eq_sum, Fin.sum_univ_seven]; simp [h2, h3, h4, h5, h6]
    rw [this, Submodule.mem_span_pair]; exact ⟨c 0, c 1, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hMK0
    have hE2_mem : E4 2 ∈ targetAnn (wedge (linForm M) r0) := by
      refine mem_targetAnn_iff.mpr
        ⟨by rw [T4_eq_span]; exact Submodule.subset_span ⟨2, rfl⟩, ?_⟩
      have hw02 : wedge r0 (E4 2) = monomial ({0, 4, 1, 5} : Finset (Fin 8)) := by
        have hE2 : E4 2 = monomial ({0, 6} : Finset (Fin 8)) +
            monomial ({1, 5} : Finset (Fin 8)) + monomial ({2, 4} : Finset (Fin 8)) := by
          simp [E4_eq_sum, Fin.sum_univ_four]
        have hr0m : r0 = monomial ({0, 4} : Finset (Fin 8)) := by
          rw [r0_eq_mul, a4_eq_var, b4_eq_var, ← monomial_pair_eq_var_mul_var]; rfl
        rw [hr0m, hE2, map_add, map_add, wedge_monomial, wedge_monomial, wedge_monomial]
        have h1 : ¬ Disjoint ({0, 4} : Finset (Fin 8)) {0, 6} := by decide
        have h2 : Disjoint ({0, 4} : Finset (Fin 8)) {1, 5} := by decide
        have h3 : ¬ Disjoint ({0, 4} : Finset (Fin 8)) {2, 4} := by decide
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, zero_add, add_zero]
        congr 1
      rw [wedge_assoc, hw02]
      apply wedge_linForm_monomial_eq_zero_of_mem
      intro k hk
      have hK := (hmem_K0_iff M).mp hMK0
      fin_cases k <;> simp_all
    have hEq : targetAnn (wedge (linForm M) r0) = Submodule.span (ZMod 2) {E4 0, E4 1, E4 2} := by
      apply le_antisymm
      · intro t ht
        rcases mem_T4_iff.mp (mem_targetAnn_iff.mp ht).1 with ⟨c, rfl⟩
        rcases hclassify c ht with ⟨h2, h3, h4, h5, h6⟩ | ⟨_, h2, h3, h4, h5, h6⟩ |
            ⟨hInf, _⟩ | ⟨h1, _⟩
        · exact Submodule.span_mono (by
            rintro x (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)) (hspan_01 c h2 h3 h4 h5 h6)
        · have heq : targetForm c = c 0 • E4 0 + c 1 • E4 1 + E4 2 := by
            rw [targetForm_eq_sum, Fin.sum_univ_seven]; simp [h2, h3, h4, h5, h6]
          rw [heq]
          exact Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
              (Set.mem_insert _ _)))))
            (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
        · exact absurd hInf (hdisj_K0_Inf hMK0)
        · exact absurd h1 (hdisj_K0_1 hMK0)
      · rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl) <;> assumption
    refine ⟨hEq, ?_⟩
    rw [hEq, hE0_tf, hE1_tf, hE2_tf]
    exact finrank_span3_target _ _ _ (by decide)
  · intro hMInf
    have hE6_mem : E4 6 ∈ targetAnn (wedge (linForm M) r0) := by
      refine mem_targetAnn_iff.mpr ⟨R4_le_T4 (rInf_eq_E4_six ▸ rInf_mem_R4), ?_⟩
      have hw06 : wedge r0 (E4 6) = monomial ({0, 4, 3, 7} : Finset (Fin 8)) := by
        have hr0m : r0 = monomial ({0, 4} : Finset (Fin 8)) := by
          rw [r0_eq_mul, a4_eq_var, b4_eq_var, ← monomial_pair_eq_var_mul_var]; rfl
        have hrIm : E4 6 = monomial ({3, 7} : Finset (Fin 8)) := by
          rw [← rInf_eq_E4_six, rInf_eq_mul, a4_eq_var, b4_eq_var,
            ← monomial_pair_eq_var_mul_var]; rfl
        rw [hr0m, hrIm, wedge_monomial, ite_eq_left (by decide)]
        congr 1
      rw [wedge_assoc, hw06]
      apply wedge_linForm_monomial_eq_zero_of_mem
      intro k hk
      have hI := (hmem_P0Inf_iff M).mp hMInf
      fin_cases k <;> simp_all
    have hEq : targetAnn (wedge (linForm M) r0) = Submodule.span (ZMod 2) {E4 0, E4 1, E4 6} := by
      apply le_antisymm
      · intro t ht
        rcases mem_T4_iff.mp (mem_targetAnn_iff.mp ht).1 with ⟨c, rfl⟩
        rcases hclassify c ht with ⟨h2, h3, h4, h5, h6⟩ | ⟨hK, _⟩ |
            ⟨_, h2, h3, h4, h5, h6⟩ | ⟨h1, _⟩
        · exact Submodule.span_mono (by
            rintro x (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)) (hspan_01 c h2 h3 h4 h5 h6)
        · exact absurd hMInf (hdisj_K0_Inf hK)
        · have heq : targetForm c = c 0 • E4 0 + c 1 • E4 1 + E4 6 := by
            rw [targetForm_eq_sum, Fin.sum_univ_seven]; simp [h2, h3, h4, h5, h6]
          rw [heq]
          exact Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
              (Set.mem_insert _ _)))))
            (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
        · exact absurd h1 (hdisj_Inf_1 hMInf)
      · rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl) <;> assumption
    refine ⟨hEq, ?_⟩
    rw [hEq, hE0_tf, hE1_tf, hE6_tf]
    exact finrank_span3_target _ _ _ (by decide)
  · intro hM1
    have hE26_mem : E4 2 + E4 3 + E4 4 + E4 5 + E4 6 ∈ targetAnn (wedge (linForm M) r0) := by
      have hrel : E4 2 + E4 3 + E4 4 + E4 5 + E4 6 = r1 + E4 0 + E4 1 := by
        rw [hE26_tf, r1_eq_targetForm, hE0_tf, hE1_tf, ← targetForm_add, ← targetForm_add]
        congr 1; funext s; fin_cases s <;> decide
      refine mem_targetAnn_iff.mpr ⟨hE26_tf ▸ targetForm_mem_T4 _, ?_⟩
      rw [hrel, map_add, map_add, (mem_targetAnn_iff.mp hE0_mem).2,
        (mem_targetAnn_iff.mp hE1_mem).2, add_zero, add_zero]
      rcases Submodule.mem_sup.mp hM1 with ⟨m0, hm0, m1, hm1, rfl⟩
      rw [linForm_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
        linForm_wedge_r0_eq_zero_of_mem_P0 hm0, map_zero, LinearMap.zero_apply, zero_add,
        wedge_assoc, wedge_comm r0 r1, ← wedge_assoc,
        linForm_wedge_r1_eq_zero_of_mem_P1 hm1, map_zero, LinearMap.zero_apply]
    have hEq : targetAnn (wedge (linForm M) r0) =
        Submodule.span (ZMod 2) {E4 0, E4 1, E4 2 + E4 3 + E4 4 + E4 5 + E4 6} := by
      apply le_antisymm
      · intro t ht
        rcases mem_T4_iff.mp (mem_targetAnn_iff.mp ht).1 with ⟨c, rfl⟩
        rcases hclassify c ht with ⟨h2, h3, h4, h5, h6⟩ | ⟨hK, _⟩ |
            ⟨hInf, _⟩ | ⟨_, h2, h3, h4, h5, h6⟩
        · exact Submodule.span_mono (by
            rintro x (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)) (hspan_01 c h2 h3 h4 h5 h6)
        · exact absurd hM1 (hdisj_K0_1 hK)
        · exact absurd hM1 (hdisj_Inf_1 hInf)
        · have heq : targetForm c =
              c 0 • E4 0 + c 1 • E4 1 + (E4 2 + E4 3 + E4 4 + E4 5 + E4 6) := by
            rw [targetForm_eq_sum, Fin.sum_univ_seven]; simp [h2, h3, h4, h5, h6, add_assoc]
          rw [heq]
          exact Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
              (Set.mem_insert _ _)))))
            (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
      · rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl) <;> assumption
    refine ⟨hEq, ?_⟩
    rw [hEq, hE0_tf, hE1_tf, hE26_tf]
    exact finrank_span3_target _ _ _ (by decide)
  · intro hnotK0 hnotInf hnot1
    have hEq : targetAnn (wedge (linForm M) r0) = Submodule.span (ZMod 2) {E4 0, E4 1} := by
      apply le_antisymm
      · intro t ht
        rcases mem_T4_iff.mp (mem_targetAnn_iff.mp ht).1 with ⟨c, rfl⟩
        rcases hclassify c ht with ⟨h2, h3, h4, h5, h6⟩ | ⟨hK, _⟩ | ⟨hInf, _⟩ | ⟨h1, _⟩
        · exact hspan_01 c h2 h3 h4 h5 h6
        · exact absurd hK hnotK0
        · exact absurd hInf hnotInf
        · exact absurd h1 hnot1
      · rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
    refine ⟨hEq, ?_⟩
    rw [hEq, hE0_tf, hE1_tf]
    exact finrank_span2_target _ _ (by decide)

end TailPlaceClassification

end Papers.arxiv_2608_30238
