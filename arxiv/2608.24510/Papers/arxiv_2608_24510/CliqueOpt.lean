module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kullmann, Phuoc Lucky Trinh, Leon
   Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid, "Designing Caterpillars for
   Graphs: Approximation and Hardness", arXiv:2608.24510, https://arxiv.org/abs/2608.24510.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24510.CliqueOptBase

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness, Optimality, and Exact Cost of Full Degree-`Δ` Caterpillars on Cliques

Completes the clique-optimality theory of Section 2.2 (`main.tex:842-863`, `980-982`):

1. `canonicalFullCliqueLayout Δ N`: explicit full degree-`Δ` caterpillar on `Fin N` for
   `N ≥ Δ + 2`.
2. `fullDegreeCaterpillar_iso`: for `Δ ≥ 2`, any two full degree-`Δ` caterpillars on
   equal-cardinality finite vertex sets are isomorphic.
3. `graphCost_top_of_isFullDegreeCaterpillar`, `isOptimal_top_of_isFullDegreeCaterpillar`,
   `exists_isFullDegreeCaterpillar`, and `optCost_top_eq_fullCliqueCost`: every full degree-`Δ`
   caterpillar is optimal for `K_N` and achieves cost `fullCliqueCost Δ N`.
-/

namespace Papers.arxiv_2608_24510

open SimpleGraph

public section

/-! ### Canonical full caterpillar layout on `Fin N` (`N ≥ Δ + 2`) -/

private theorem canonical_mid_total {Δ N : ℕ} (hΔ : 2 ≤ Δ) (hN : Δ + 2 ≤ N) :
    ((N - 3) / (Δ - 1) - 1) * (Δ - 2) +
        (((N - 3) / (Δ - 1) + 1) + (N - 3) % (Δ - 1) + 1) + (Δ - 1) = N := by
  have ha : 1 ≤ Δ - 1 := by omega
  have hq : 1 ≤ (N - 3) / (Δ - 1) := Nat.div_pos (by omega) ha
  have hdiv : (Δ - 1) * ((N - 3) / (Δ - 1)) + (N - 3) % (Δ - 1) = N - 3 :=
    Nat.div_add_mod (N - 3) (Δ - 1)
  have hN3 : N - 3 + 3 = N := by omega
  have h2 : (Δ - 1) * ((N - 3) / (Δ - 1)) = (Δ - 1) * ((N - 3) / (Δ - 1) - 1) + (Δ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hq]
    ring
  have h3 : ((N - 3) / (Δ - 1) - 1) * (Δ - 2) + ((N - 3) / (Δ - 1) - 1) =
      ((N - 3) / (Δ - 1) - 1) * (Δ - 1) := by
    have : Δ - 2 + 1 = Δ - 1 := by omega
    rw [← this]; ring
  nlinarith

private def canonicalSegIdxVal (Δ N : ℕ) (v : ℕ) : ℕ :=
  if v < (N - 3) / (Δ - 1) + 1 then v
  else if v < (N - 3) / (Δ - 1) + 1 + (N - 3) % (Δ - 1) + 1 then 0
  else if v + (Δ - 1) < N then
    1 + (v - ((N - 3) / (Δ - 1) + 1 + (N - 3) % (Δ - 1) + 1)) / (Δ - 2)
  else (N - 3) / (Δ - 1)

private theorem canonicalSegIdxVal_lt {Δ N : ℕ} (hΔ : 2 ≤ Δ) (hN : Δ + 2 ≤ N) (v : ℕ) :
    canonicalSegIdxVal Δ N v < (N - 3) / (Δ - 1) + 1 := by
  have ha : 1 ≤ Δ - 1 := by omega
  have hq : 1 ≤ (N - 3) / (Δ - 1) := Nat.div_pos (by omega) ha
  have htot := canonical_mid_total hΔ hN
  unfold canonicalSegIdxVal
  split_ifs with h1 h2 h3
  · exact h1
  · omega
  · have hd2 : 0 < Δ - 2 := by
      by_contra h0
      have hΔ2 : Δ = 2 := by omega
      subst hΔ2
      simp only [Nat.reduceSub, Nat.div_one, Nat.mod_one] at htot h1 h2 h3
      omega
    have hnum : v - ((N - 3) / (Δ - 1) + 1 + (N - 3) % (Δ - 1) + 1) <
        ((N - 3) / (Δ - 1) - 1) * (Δ - 2) := by omega
    have hdiv_lt :
        (v - ((N - 3) / (Δ - 1) + 1 + (N - 3) % (Δ - 1) + 1)) / (Δ - 2) <
        (N - 3) / (Δ - 1) - 1 :=
      (Nat.div_lt_iff_lt_mul hd2).mpr hnum
    omega
  · omega

/-- Canonical full degree-`Δ` caterpillar layout on `Fin N` for `2 ≤ Δ` and `Δ + 2 ≤ N`. -/
def canonicalFullCliqueLayout (Δ N : ℕ) (hΔ : 2 ≤ Δ) (hN : Δ + 2 ≤ N) :
    CaterpillarLayout (Fin N) :=
  have hk_lt : (N - 3) / (Δ - 1) + 1 < N := by
    have hle : (N - 3) / (Δ - 1) ≤ N - 3 := Nat.div_le_self _ _
    omega
  let sp : List (Fin N) :=
    List.ofFn fun i : Fin ((N - 3) / (Δ - 1) + 1) ↦ ⟨i.val, lt_trans i.isLt hk_lt⟩
  { spine := sp
    segIdx := fun v ↦
      ⟨canonicalSegIdxVal Δ N v.val, by
        rw [List.length_ofFn]
        exact canonicalSegIdxVal_lt hΔ hN v.val⟩
    spine_ne_nil := by
      intro h
      have hlen : sp.length = 0 := by rw [h]; rfl
      have hlen2 : sp.length = (N - 3) / (Δ - 1) + 1 := List.length_ofFn
      rw [hlen] at hlen2
      exact Nat.succ_ne_zero _ hlen2.symm
    spine_nodup := by
      rw [List.nodup_iff_injective_get]
      intro i j hij
      simp only [sp, List.get_eq_getElem, List.getElem_ofFn] at hij
      exact Fin.ext (congrArg (Fin.val (n := N)) hij)
    segIdx_spine := fun i ↦ by
      apply Fin.ext
      have hlen2 : sp.length = (N - 3) / (Δ - 1) + 1 := List.length_ofFn
      have hi : i.val < (N - 3) / (Δ - 1) + 1 := by
        have := i.isLt; omega
      change canonicalSegIdxVal Δ N (sp.get i).val = i.val
      have hget : (sp.get i).val = i.val := by
        dsimp only [sp]
        rw [List.get_eq_getElem, List.getElem_ofFn]
      rw [hget]
      unfold canonicalSegIdxVal
      simp only [hi, ↓reduceIte] }

private theorem canonicalFullCliqueLayout_spine_length (Δ N : ℕ) (hΔ : 2 ≤ Δ) (hN : Δ + 2 ≤ N) :
    (canonicalFullCliqueLayout Δ N hΔ hN).spine.length = (N - 3) / (Δ - 1) + 1 := by
  unfold canonicalFullCliqueLayout
  dsimp only
  exact List.length_ofFn

private theorem canonicalFullCliqueLayout_spineVert_val (Δ N : ℕ) (hΔ : 2 ≤ Δ) (hN : Δ + 2 ≤ N)
    (j : Fin (canonicalFullCliqueLayout Δ N hΔ hN).spine.length) :
    ((canonicalFullCliqueLayout Δ N hΔ hN).spineVert j).val = j.val := by
  have hk_lt : (N - 3) / (Δ - 1) + 1 < N := by
    have hle : (N - 3) / (Δ - 1) ≤ N - 3 := Nat.div_le_self _ _
    omega
  have hj : j.val < (N - 3) / (Δ - 1) + 1 := by
    have hlen := canonicalFullCliqueLayout_spine_length Δ N hΔ hN
    have := j.isLt; omega
  have hget : ((canonicalFullCliqueLayout Δ N hΔ hN).spineVert j).val =
      (List.ofFn fun i : Fin ((N - 3) / (Δ - 1) + 1) ↦
        (⟨i.val, lt_trans i.isLt hk_lt⟩ : Fin N))[j.val]'(by rw [List.length_ofFn]; exact hj) := rfl
  rw [hget, List.getElem_ofFn]

private theorem canonicalFullCliqueLayout_segIdx_val (Δ N : ℕ) (hΔ : 2 ≤ Δ) (hN : Δ + 2 ≤ N)
    (v : Fin N) :
    ((canonicalFullCliqueLayout Δ N hΔ hN).segIdx v).val = canonicalSegIdxVal Δ N v.val := rfl

private theorem canonicalFullCliqueLayout_legs_card (Δ N : ℕ) (hΔ : 2 ≤ Δ) (hN : Δ + 2 ≤ N)
    (j : Fin (canonicalFullCliqueLayout Δ N hΔ hN).spine.length) :
    ((canonicalFullCliqueLayout Δ N hΔ hN).legs j).card =
      if j.val = 0 then (N - 3) % (Δ - 1) + 1
      else if j.val + 1 < (canonicalFullCliqueLayout Δ N hΔ hN).spine.length then Δ - 2
      else Δ - 1 := by
  classical
  have ha : 1 ≤ Δ - 1 := by omega
  have hq : 1 ≤ (N - 3) / (Δ - 1) := Nat.div_pos (by omega) ha
  have hk_eq : (canonicalFullCliqueLayout Δ N hΔ hN).spine.length = (N - 3) / (Δ - 1) + 1 :=
    canonicalFullCliqueLayout_spine_length Δ N hΔ hN
  have htot := canonical_mid_total hΔ hN
  have hrem_lt : (N - 3) % (Δ - 1) < Δ - 1 := Nat.mod_lt _ ha
  have hleg_mem : ∀ v : Fin N, v ∈ (canonicalFullCliqueLayout Δ N hΔ hN).legs j ↔
      (N - 3) / (Δ - 1) + 1 ≤ v.val ∧ canonicalSegIdxVal Δ N v.val = j.val := by
    intro v
    rw [CaterpillarLayout.mem_legs]
    constructor
    · rintro ⟨hseg, hne⟩
      refine ⟨?_, by rw [← canonicalFullCliqueLayout_segIdx_val Δ N hΔ hN v, hseg]⟩
      by_contra hlt
      have hvk : v.val < (N - 3) / (Δ - 1) + 1 := by omega
      have hseg_v : ((canonicalFullCliqueLayout Δ N hΔ hN).segIdx v).val = v.val := by
        rw [canonicalFullCliqueLayout_segIdx_val]
        unfold canonicalSegIdxVal
        simp only [hvk, ↓reduceIte]
      have hjv : j.val = v.val := by rw [← congrArg Fin.val hseg, hseg_v]
      have hsp_v : ((canonicalFullCliqueLayout Δ N hΔ hN).spineVert j).val = v.val := by
        rw [canonicalFullCliqueLayout_spineVert_val, hjv]
      exact hne (Fin.ext hsp_v.symm)
    · rintro ⟨hge, hval⟩
      refine ⟨Fin.ext (by rw [canonicalFullCliqueLayout_segIdx_val]; exact hval), fun heq ↦ ?_⟩
      have hsp_lt : ((canonicalFullCliqueLayout Δ N hΔ hN).spineVert j).val <
          (N - 3) / (Δ - 1) + 1 := by
        rw [canonicalFullCliqueLayout_spineVert_val]
        have := j.isLt; omega
      rw [heq] at hge
      omega
  have hcard_Ico : ∀ (lo hi : ℕ), hi ≤ N → lo ≤ hi →
      (Finset.univ.filter fun v : Fin N ↦ lo ≤ v.val ∧ v.val < hi).card = hi - lo := by
    intro lo hi hhi hlo
    refine (Finset.card_bij (fun (v : Fin N) _ ↦ v.val) ?_ ?_ ?_).trans (Nat.card_Ico lo hi)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_Ico.mpr hv
    · intro v₁ _ v₂ _ h; exact Fin.ext h
    · intro b hb
      rw [Finset.mem_Ico] at hb
      refine ⟨⟨b, by omega⟩, ?_, rfl⟩
      simp [hb.1, hb.2]
  split_ifs with hj0 hjmid
  · have hset : (canonicalFullCliqueLayout Δ N hΔ hN).legs j =
        Finset.univ.filter fun v : Fin N ↦
          (N - 3) / (Δ - 1) + 1 ≤ v.val ∧
          v.val < (N - 3) / (Δ - 1) + 1 + (N - 3) % (Δ - 1) + 1 := by
      ext v
      rw [hleg_mem, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hge, hval⟩
        refine ⟨hge, ?_⟩
        by_contra hge2
        have hnot1 : ¬v.val < (N - 3) / (Δ - 1) + 1 := by omega
        have hnot2 : ¬v.val < (N - 3) / (Δ - 1) + 1 + (N - 3) % (Δ - 1) + 1 := by omega
        unfold canonicalSegIdxVal at hval
        simp only [hnot1, hnot2, ↓reduceIte] at hval
        rw [hj0] at hval
        split_ifs at hval
        · rw [Nat.add_comm] at hval
          exact Nat.succ_ne_zero _ hval
        · exact Nat.ne_of_gt hq hval
      · rintro ⟨hge, hlt⟩
        refine ⟨hge, ?_⟩
        have hnot1 : ¬v.val < (N - 3) / (Δ - 1) + 1 := by omega
        unfold canonicalSegIdxVal
        simp only [hnot1, hlt, ↓reduceIte]
        exact hj0.symm
    rw [hset, hcard_Ico _ _ (by omega) (by omega)]
    omega
  · have hj_lo : 1 ≤ j.val := by omega
    have hj_hi : j.val ≤ (N - 3) / (Δ - 1) - 1 := by omega
    have hset : (canonicalFullCliqueLayout Δ N hΔ hN).legs j =
        Finset.univ.filter fun v : Fin N ↦
          (N - 3) / (Δ - 1) + 1 + (N - 3) % (Δ - 1) + 1 + (j.val - 1) * (Δ - 2) ≤ v.val ∧
          v.val < (N - 3) / (Δ - 1) + 1 + (N - 3) % (Δ - 1) + 1 + j.val * (Δ - 2) := by
      ext v
      rw [hleg_mem, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      by_cases hΔ2 : Δ = 2
      · subst hΔ2
        simp only [Nat.reduceSub, Nat.div_one, Nat.mod_one, mul_zero] at htot hj_hi ⊢
        constructor
        · rintro ⟨hge, hval⟩
          have hnot1 : ¬v.val < N - 3 + 1 := by omega
          unfold canonicalSegIdxVal at hval
          simp only [Nat.reduceSub, Nat.div_one, Nat.mod_one, hnot1, ↓reduceIte] at hval
          split_ifs at hval <;> omega
        · rintro ⟨h1, h2⟩; omega
      · have hd2 : 0 < Δ - 2 := by omega
        constructor
        · rintro ⟨hge, hval⟩
          have hnot1 : ¬v.val < (N - 3) / (Δ - 1) + 1 := by omega
          unfold canonicalSegIdxVal at hval
          simp only [hnot1, ↓reduceIte] at hval
          split_ifs at hval with hlt2 hv2
          · omega
          · have hdiv_eq :
                (v.val - ((N - 3) / (Δ - 1) + 1 + (N - 3) % (Δ - 1) + 1)) / (Δ - 2) =
                  j.val - 1 := by
              omega
            have h1 := Nat.div_mul_le_self
              (v.val - ((N - 3) / (Δ - 1) + 1 + (N - 3) % (Δ - 1) + 1)) (Δ - 2)
            have h2 := Nat.lt_div_mul_add
              (a := v.val - ((N - 3) / (Δ - 1) + 1 + (N - 3) % (Δ - 1) + 1)) hd2
            rw [hdiv_eq] at h1 h2
            have h3 : (j.val - 1) * (Δ - 2) + (Δ - 2) = j.val * (Δ - 2) := by
              conv_rhs => rw [← Nat.sub_add_cancel hj_lo]
              ring
            omega
          · omega
        · rintro ⟨h1, h2⟩
          have hge : (N - 3) / (Δ - 1) + 1 ≤ v.val := by omega
          have hnot1 : ¬v.val < (N - 3) / (Δ - 1) + 1 := by omega
          have hnot2 : ¬v.val < (N - 3) / (Δ - 1) + 1 + (N - 3) % (Δ - 1) + 1 := by omega
          have hv2 : v.val + (Δ - 1) < N := by
            have : j.val * (Δ - 2) ≤ ((N - 3) / (Δ - 1) - 1) * (Δ - 2) :=
              Nat.mul_le_mul_right _ hj_hi
            omega
          refine ⟨hge, ?_⟩
          unfold canonicalSegIdxVal
          simp only [hnot1, hnot2, hv2, ↓reduceIte]
          have hge_d : (j.val - 1) * (Δ - 2) ≤
              v.val - ((N - 3) / (Δ - 1) + 1 + (N - 3) % (Δ - 1) + 1) := by omega
          have hlt_d : v.val - ((N - 3) / (Δ - 1) + 1 + (N - 3) % (Δ - 1) + 1) <
              (j.val - 1 + 1) * (Δ - 2) := by
            have : j.val - 1 + 1 = j.val := by omega
            rw [this]; omega
          have hdiv_ge := (Nat.le_div_iff_mul_le hd2).mpr hge_d
          have hdiv_lt := (Nat.div_lt_iff_lt_mul hd2).mpr hlt_d
          omega
    have hhi_le : (N - 3) / (Δ - 1) + 1 + (N - 3) % (Δ - 1) + 1 + j.val * (Δ - 2) ≤ N := by
      have : j.val * (Δ - 2) ≤ ((N - 3) / (Δ - 1) - 1) * (Δ - 2) := Nat.mul_le_mul_right _ hj_hi
      omega
    have hlo_le :
        (N - 3) / (Δ - 1) + 1 + (N - 3) % (Δ - 1) + 1 + (j.val - 1) * (Δ - 2) ≤
        (N - 3) / (Δ - 1) + 1 + (N - 3) % (Δ - 1) + 1 + j.val * (Δ - 2) := by
      have : (j.val - 1) * (Δ - 2) ≤ j.val * (Δ - 2) := Nat.mul_le_mul_right _ (by omega)
      omega
    rw [hset, hcard_Ico _ _ hhi_le hlo_le]
    have hsub : j.val * (Δ - 2) = (j.val - 1) * (Δ - 2) + (Δ - 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj_lo]
      ring
    omega
  · have hj_last : j.val = (N - 3) / (Δ - 1) := by have := j.isLt; omega
    have hset : (canonicalFullCliqueLayout Δ N hΔ hN).legs j =
        Finset.univ.filter fun v : Fin N ↦ N - (Δ - 1) ≤ v.val ∧ v.val < N := by
      ext v
      rw [hleg_mem, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hge, hval⟩
        refine ⟨?_, v.isLt⟩
        by_contra hlt
        have hnot1 : ¬v.val < (N - 3) / (Δ - 1) + 1 := by omega
        unfold canonicalSegIdxVal at hval
        simp only [hnot1, ↓reduceIte] at hval
        split_ifs at hval with h2 hv2
        · omega
        · have hd2 : 0 < Δ - 2 := by
            by_contra h0
            have hΔ2 : Δ = 2 := by omega
            subst hΔ2
            simp only [Nat.reduceSub, Nat.div_one, Nat.mod_one] at htot hnot1 h2 hv2
            omega
          have hnum : v.val - ((N - 3) / (Δ - 1) + 1 + (N - 3) % (Δ - 1) + 1) <
              ((N - 3) / (Δ - 1) - 1) * (Δ - 2) := by omega
          have hdiv_lt :
              (v.val - ((N - 3) / (Δ - 1) + 1 + (N - 3) % (Δ - 1) + 1)) / (Δ - 2) <
              (N - 3) / (Δ - 1) - 1 :=
            (Nat.div_lt_iff_lt_mul hd2).mpr hnum
          omega
        · omega
      · rintro ⟨hge, _⟩
        have hge_k : (N - 3) / (Δ - 1) + 1 ≤ v.val := by omega
        have hnot1 : ¬v.val < (N - 3) / (Δ - 1) + 1 := by omega
        have hnot2 : ¬v.val < (N - 3) / (Δ - 1) + 1 + (N - 3) % (Δ - 1) + 1 := by omega
        have hnot3 : ¬v.val + (Δ - 1) < N := by omega
        refine ⟨hge_k, ?_⟩
        unfold canonicalSegIdxVal
        simp only [hnot1, hnot2, hnot3, ↓reduceIte]
        exact hj_last.symm
    rw [hset, hcard_Ico (N - (Δ - 1)) N le_rfl (by omega)]
    omega

/-- `canonicalFullCliqueLayout Δ N` satisfies `HasMaxDegree Δ`. -/
theorem canonicalFullCliqueLayout_hasMaxDegree (Δ N : ℕ) (hΔ : 2 ≤ Δ) (hN : Δ + 2 ≤ N) :
    (canonicalFullCliqueLayout Δ N hΔ hN).HasMaxDegree Δ := by
  rw [CaterpillarLayout.hasMaxDegree_iff]
  intro j
  rw [canonicalFullCliqueLayout_legs_card]
  have hrem : (N - 3) % (Δ - 1) < Δ - 1 := Nat.mod_lt _ (by omega)
  split_ifs <;> omega

/-- Exact segment-size profile of `canonicalFullCliqueLayout Δ N`. -/
theorem canonicalFullCliqueLayout_segVerts_card (Δ N : ℕ) (hΔ : 2 ≤ Δ) (hN : Δ + 2 ≤ N)
    (j : Fin (canonicalFullCliqueLayout Δ N hΔ hN).spine.length) :
    ((canonicalFullCliqueLayout Δ N hΔ hN).segVerts j).card =
      if j.val = 0 then (N - 3) % (Δ - 1) + 2
      else if j.val + 1 < (canonicalFullCliqueLayout Δ N hΔ hN).spine.length then Δ - 1
      else Δ := by
  rw [CaterpillarLayout.card_segVerts_eq_card_legs_add_one, canonicalFullCliqueLayout_legs_card]
  split_ifs <;> omega

/-! ### Uniqueness up to isomorphism -/

/-- Two caterpillar layouts with equal spine length and equal leg cardinalities at every spine
position induce isomorphic simple graphs. -/
private theorem layout_iso_of_same_profile {V W : Type*} [Fintype V] [Fintype W]
    (L₁ : CaterpillarLayout V) (L₂ : CaterpillarLayout W)
    (hlen : L₁.spine.length = L₂.spine.length)
    (hlegs : ∀ i : Fin L₁.spine.length,
      (L₁.legs i).card = (L₂.legs ⟨i.val, hlen ▸ i.isLt⟩).card) :
    Nonempty (L₁.toSimpleGraph ≃g L₂.toSimpleGraph) := by
  classical
  let legEquiv : ∀ i : Fin L₁.spine.length,
      {x // x ∈ L₁.legs i} ≃ {y // y ∈ L₂.legs ⟨i.val, hlen ▸ i.isLt⟩} :=
    fun i ↦ Fintype.equivOfCardEq (by simp [hlegs i])
  let toFun : V → W := fun v ↦
    if hsp : L₁.IsSpine v then L₂.spineVert ⟨(L₁.segIdx v).val, hlen ▸ (L₁.segIdx v).isLt⟩
    else
      have hmem : v ∈ L₁.legs (L₁.segIdx v) := by
        rw [L₁.mem_legs]
        exact ⟨rfl, fun heq ↦ hsp ((L₁.isSpine_iff v).mpr heq.symm)⟩
      (legEquiv (L₁.segIdx v) ⟨v, hmem⟩).1
  have htoFun_sp : ∀ v : V, L₂.IsSpine (toFun v) ↔ L₁.IsSpine v := by
    intro v
    dsimp only [toFun]
    split_ifs with hsp
    · exact ⟨fun _ ↦ hsp, fun _ ↦ L₂.isSpine_spineVert _⟩
    · have hmem : v ∈ L₁.legs (L₁.segIdx v) := by
        rw [L₁.mem_legs]
        exact ⟨rfl, fun heq ↦ hsp ((L₁.isSpine_iff v).mpr heq.symm)⟩
      have h2 := (L₂.mem_legs _ _).mp (legEquiv (L₁.segIdx v) ⟨v, hmem⟩).2
      refine ⟨fun hsp2 ↦ absurd ?_ h2.2, fun h ↦ absurd h hsp⟩
      have hsp_eq := (L₂.isSpine_iff _).mp hsp2
      rw [h2.1] at hsp_eq
      exact hsp_eq.symm
  have htoFun_seg : ∀ v : V, (L₂.segIdx (toFun v)).val = (L₁.segIdx v).val := by
    intro v
    dsimp only [toFun]
    split_ifs with hsp
    · exact congrArg Fin.val (L₂.segIdx_spine _)
    · have hmem : v ∈ L₁.legs (L₁.segIdx v) := by
        rw [L₁.mem_legs]
        exact ⟨rfl, fun heq ↦ hsp ((L₁.isSpine_iff v).mpr heq.symm)⟩
      have h2 := ((L₂.mem_legs _ _).mp (legEquiv (L₁.segIdx v) ⟨v, hmem⟩).2).1
      exact congrArg Fin.val h2
  have hinj : Function.Injective toFun := by
    intro u v huv
    have hseg : L₁.segIdx u = L₁.segIdx v :=
      Fin.ext (by rw [← htoFun_seg u, ← htoFun_seg v, huv])
    have hsp_iff : L₁.IsSpine u ↔ L₁.IsSpine v := by
      rw [← htoFun_sp u, ← htoFun_sp v, huv]
    by_cases hsp : L₁.IsSpine u
    · have hspv : L₁.IsSpine v := hsp_iff.mp hsp
      rw [← (L₁.isSpine_iff u).mp hsp, ← (L₁.isSpine_iff v).mp hspv, hseg]
    · have hspv : ¬L₁.IsSpine v := fun h ↦ hsp (hsp_iff.mpr h)
      have hmemu : u ∈ L₁.legs (L₁.segIdx u) := by
        rw [L₁.mem_legs]
        exact ⟨rfl, fun heq ↦ hsp ((L₁.isSpine_iff u).mpr heq.symm)⟩
      have hmemv : v ∈ L₁.legs (L₁.segIdx u) := by
        rw [L₁.mem_legs]
        exact ⟨hseg.symm, fun heq ↦ hspv ((L₁.isSpine_iff v).mpr (by rw [← hseg]; exact heq.symm))⟩
      have hval_u : toFun u = (legEquiv (L₁.segIdx u) ⟨u, hmemu⟩).1 := by
        dsimp only [toFun]; simp only [hsp, ↓reduceDIte]
      have hval_v : toFun v = (legEquiv (L₁.segIdx u) ⟨v, hmemv⟩).1 := by
        have hcast : ∀ (i j : Fin L₁.spine.length) (hij : i = j) (x : V)
            (hx : x ∈ L₁.legs i) (hx' : x ∈ L₁.legs j),
            (legEquiv i ⟨x, hx⟩).1 = (legEquiv j ⟨x, hx'⟩).1 := by
          intro i j hij x hx hx'; subst hij; rfl
        dsimp only [toFun]
        simp only [hspv, ↓reduceDIte]
        exact hcast (L₁.segIdx v) (L₁.segIdx u) hseg.symm v _ hmemv
      have heq_sub : legEquiv (L₁.segIdx u) ⟨u, hmemu⟩ = legEquiv (L₁.segIdx u) ⟨v, hmemv⟩ :=
        Subtype.ext (by rw [← hval_u, ← hval_v, huv])
      exact congrArg Subtype.val ((legEquiv (L₁.segIdx u)).injective heq_sub)
  have hcard : Fintype.card V = Fintype.card W := by
    have h1 := L₁.sum_card_legs_add_spine_eq_card
    have h2 := L₂.sum_card_legs_add_spine_eq_card
    have hsum_eq : ∑ i : Fin L₁.spine.length, (L₁.legs i).card =
        ∑ j : Fin L₂.spine.length, (L₂.legs j).card :=
      Fintype.sum_equiv (finCongr hlen) _ _ fun i ↦ hlegs i
    omega
  have hbij : Function.Bijective toFun :=
    (Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, hcard⟩
  refine ⟨{
    toEquiv := Equiv.ofBijective toFun hbij
    map_rel_iff' := fun {a b} ↦ by
      change L₂.toSimpleGraph.Adj (toFun a) (toFun b) ↔ L₁.toSimpleGraph.Adj a b
      rw [L₂.toSimpleGraph_adj, L₁.toSimpleGraph_adj]
      have hl_a : L₂.IsLeg (toFun a) ↔ L₁.IsLeg a := by
        rw [L₂.isLeg_iff_not_isSpine, L₁.isLeg_iff_not_isSpine, htoFun_sp]
      have hl_b : L₂.IsLeg (toFun b) ↔ L₁.IsLeg b := by
        rw [L₂.isLeg_iff_not_isSpine, L₁.isLeg_iff_not_isSpine, htoFun_sp]
      have hseg_eq : L₂.segIdx (toFun a) = L₂.segIdx (toFun b) ↔ L₁.segIdx a = L₁.segIdx b := by
        constructor
        · intro h; exact Fin.ext (by rw [← htoFun_seg a, ← htoFun_seg b, h])
        · intro h; exact Fin.ext (by rw [htoFun_seg a, htoFun_seg b, h])
      simp only [htoFun_sp, hl_a, hl_b, hseg_eq, htoFun_seg]
  }⟩

private theorem oriented_full_iso_canonical {V : Type*} [Fintype V] {Δ N : ℕ}
    (hΔ : 2 ≤ Δ) (hN : Δ + 2 ≤ N) (hcard : Fintype.card V = N)
    {L : CaterpillarLayout V} (hNL : L.IsNonLeaf) (hL_len : 2 ≤ L.spine.length)
    (hdegCat : IsDegreeCaterpillar Δ L.toSimpleGraph)
    (hpos_full : ∀ j : Fin L.spine.length, 0 < j.val →
      (by classical exact L.toSimpleGraph.degree (L.spineVert j)) = Δ) :
    Nonempty (L.toSimpleGraph ≃g (canonicalFullCliqueLayout Δ N hΔ hN).toSimpleGraph) := by
  classical
  have hr_pos : ∀ j : Fin L.spine.length, 0 < j.val →
      (L.legs j).card = if j.val + 1 < L.spine.length then Δ - 2 else Δ - 1 := by
    intro j hj
    have hdeg := L.degree_toSimpleGraph_spineVert j
    have hf := hpos_full j hj
    have hf' : L.toSimpleGraph.degree (L.spineVert j) = Δ := by convert hf
    rw [hf'] at hdeg
    split_ifs at hdeg ⊢ <;> omega
  have hr0_bounds : 1 ≤ (L.legs ⟨0, by omega⟩).card ∧ (L.legs ⟨0, by omega⟩).card ≤ Δ - 1 := by
    have hmem := (CaterpillarLayout.isNonLeaf_iff.mp hNL) ⟨0, by omega⟩
    rw [mem_nonLeafSet_iff, L.degree_toSimpleGraph_spineVert ⟨0, by omega⟩] at hmem
    have hle := ((isDegreeCaterpillar_iff).mp hdegCat).2 (L.spineVert ⟨0, by omega⟩)
    rw [L.degree_toSimpleGraph_spineVert ⟨0, by omega⟩] at hle
    dsimp only at hmem hle
    have h1 : (if 0 < (0 : ℕ) then 1 else 0) = 0 := rfl
    have h2 : (if 0 + 1 < L.spine.length then 1 else 0) = 1 := by simp; omega
    omega
  have hsum := L.sum_card_legs_add_spine_eq_card
  rw [hcard] at hsum
  have hsum_legs : ∑ j : Fin L.spine.length, (L.legs j).card =
      (L.legs ⟨0, by omega⟩).card + (L.spine.length - 2) * (Δ - 2) + (Δ - 1) := by
    let i0 : Fin L.spine.length := ⟨0, by omega⟩
    let il : Fin L.spine.length := ⟨L.spine.length - 1, by omega⟩
    have hne : i0 ≠ il := fun h ↦ by have := congrArg Fin.val h; dsimp only [i0, il] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hil_mem : il ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hil_mem]
    have hl_card : (L.legs il).card = Δ - 1 := by
      rw [hr_pos il (by dsimp only [il]; omega)]
      have hnot : ¬il.val + 1 < L.spine.length := by dsimp only [il]; omega
      simp only [hnot, ↓reduceIte]
    have hmid : ∑ j ∈ (Finset.univ.erase i0).erase il, (L.legs j).card =
        (L.spine.length - 2) * (Δ - 2) := by
      calc
        ∑ j ∈ (Finset.univ.erase i0).erase il, (L.legs j).card
          = ∑ _j ∈ (Finset.univ.erase i0).erase il, (Δ - 2) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hj1 : j ≠ il := Finset.ne_of_mem_erase hj
              have hj0 : j ≠ i0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
              have hpos : 0 < j.val := by
                by_contra h0; exact hj0 (Fin.ext (by dsimp only [i0]; omega))
              have hlt : j.val + 1 < L.spine.length := by
                by_contra h1; exact hj1 (Fin.ext (by dsimp only [il]; omega))
              rw [hr_pos j hpos]
              simp only [hlt, ↓reduceIte]
        _ = ((Finset.univ.erase i0).erase il).card * (Δ - 2) := by simp
        _ = (L.spine.length - 2) * (Δ - 2) := by
              rw [Finset.card_erase_of_mem hil_mem, Finset.card_erase_of_mem (Finset.mem_univ i0),
                Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
    rw [hl_card, hmid]; ring
  have hdiv_eq : N - 3 = (Δ - 1) * (L.spine.length - 1) + ((L.legs ⟨0, by omega⟩).card - 1) := by
    have hN3 : N - 3 + 3 = N := by omega
    have hr0_1 : (L.legs ⟨0, by omega⟩).card - 1 + 1 = (L.legs ⟨0, by omega⟩).card := by omega
    have h1 : (L.spine.length - 2) * (Δ - 2) + (L.spine.length - 2) =
        (L.spine.length - 2) * (Δ - 1) := by
      have : Δ - 2 + 1 = Δ - 1 := by omega
      rw [← this]; ring
    have h2 : (Δ - 1) * (L.spine.length - 1) = (Δ - 1) * (L.spine.length - 2) + (Δ - 1) := by
      have : L.spine.length - 2 + 1 = L.spine.length - 1 := by omega
      rw [← this]; ring
    have hL2 : L.spine.length - 2 + 2 = L.spine.length := by omega
    nlinarith
  have ha_pos : 0 < Δ - 1 := by omega
  have hq_eq : (N - 3) / (Δ - 1) = L.spine.length - 1 := by
    rw [hdiv_eq, Nat.mul_add_div ha_pos, Nat.div_eq_of_lt (by omega), add_zero]
  have hrem_eq : (N - 3) % (Δ - 1) = (L.legs ⟨0, by omega⟩).card - 1 := by
    rw [hdiv_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hlen : L.spine.length = (canonicalFullCliqueLayout Δ N hΔ hN).spine.length := by
    rw [canonicalFullCliqueLayout_spine_length]; omega
  exact layout_iso_of_same_profile L (canonicalFullCliqueLayout Δ N hΔ hN) hlen fun j ↦ by
    rw [canonicalFullCliqueLayout_legs_card]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte]
      have hfin : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hfin]; omega
    · simp only [hj0, ↓reduceIte]
      rw [hr_pos j (by omega)]
      simp only [hlen]

/-- Every full degree-`Δ` caterpillar on `N ≥ Δ + 2` vertices is isomorphic to
`canonicalFullCliqueLayout Δ N`. -/
private theorem fullDegreeCaterpillar_iso_canonical {V : Type*} [Fintype V] {Δ N : ℕ}
    (hΔ : 2 ≤ Δ) (hN : Δ + 2 ≤ N) (hcard : Fintype.card V = N)
    {C : SimpleGraph V} (hfull : IsFullDegreeCaterpillar Δ C) :
    Nonempty (C ≃g (canonicalFullCliqueLayout Δ N hΔ hN).toSimpleGraph) := by
  classical
  have hfull' := isFullDegreeCaterpillar_iff.mp hfull
  have hdegCat : IsDegreeCaterpillar Δ C := hfull'.1
  have hcat : IsCaterpillar C := (isDegreeCaterpillar_iff.mp hdegCat).1
  obtain ⟨L₀, hL₀_eq, hL₀_NL⟩ :=
    CaterpillarLayout.exists_nonleaf_layout_of_isCaterpillar hcat (by omega)
  have hk2 : 2 ≤ L₀.spine.length := by
    by_contra hlt
    have hk1 : L₀.spine.length = 1 := by have := L₀.spine_length_pos; omega
    have hsum := L₀.sum_card_legs_add_spine_eq_card
    have h0 : ∑ i : Fin L₀.spine.length, (L₀.legs i).card =
        (L₀.legs ⟨0, L₀.spine_length_pos⟩).card := by
      have hu : (Finset.univ : Finset (Fin L₀.spine.length)) = {⟨0, L₀.spine_length_pos⟩} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
      rw [hu, Finset.sum_singleton]
    rw [h0] at hsum
    have hdeg := L₀.degree_toSimpleGraph_spineVert ⟨0, L₀.spine_length_pos⟩
    rw [hL₀_eq] at hdeg
    dsimp only at hdeg
    have hle := ((isDegreeCaterpillar_iff).mp hdegCat).2 (L₀.spineVert ⟨0, L₀.spine_length_pos⟩)
    have h1 : (if 0 < (0 : ℕ) then 1 else 0) = 0 := rfl
    have h2 : (if 0 + 1 < L₀.spine.length then 1 else 0) = 0 := by simp [hk1]
    omega
  obtain ⟨o, ho⟩ := hfull'.2
  have hinterior_deg : ∀ (L : CaterpillarLayout V), L.toSimpleGraph = C → L.IsNonLeaf →
      2 ≤ L.spine.length → ∀ j : Fin L.spine.length,
      0 < j.val → L.spineVert j ≠ o → L.toSimpleGraph.degree (L.spineVert j) = Δ := by
    intro L hLeq hLNL _ j _ hjne
    have hmem : L.spineVert j ∈ nonLeafSet C := by
      rw [← hLeq]; exact (CaterpillarLayout.isNonLeaf_iff.mp hLNL) j
    rcases ho (L.spineVert j) hmem with hΔeq | ⟨hvo, _⟩
    · rw [hLeq]; exact hΔeq
    · exact absurd hvo hjne
  have hinterior_Δ : ∀ (L : CaterpillarLayout V), L.toSimpleGraph = C → L.IsNonLeaf →
      ∀ j : Fin L.spine.length, 0 < j.val → j.val + 1 < L.spine.length →
      L.toSimpleGraph.degree (L.spineVert j) = Δ := by
    intro L hLeq hLNL j hj0 hlast
    have hmem : L.spineVert j ∈ nonLeafSet C := by
      rw [← hLeq]; exact (CaterpillarLayout.isNonLeaf_iff.mp hLNL) j
    rcases ho (L.spineVert j) hmem with hΔeq | ⟨_, hnbr⟩
    · rw [hLeq]; exact hΔeq
    · exfalso
      have hpair : ({L.spineVert ⟨j.val - 1, by omega⟩, L.spineVert ⟨j.val + 1, hlast⟩} :
          Finset V) ⊆ (C.neighborFinset (L.spineVert j)).filter (fun w ↦ w ∈ nonLeafSet C) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        rcases hw with rfl | rfl
        · refine ⟨by rw [← hLeq]; exact L.adj_spineVert _ _ (Or.inr (by dsimp only; omega)),
            by rw [← hLeq]; exact (CaterpillarLayout.isNonLeaf_iff.mp hLNL) _⟩
        · refine ⟨by rw [← hLeq]; exact L.adj_spineVert _ _ (Or.inl rfl),
            by rw [← hLeq]; exact (CaterpillarLayout.isNonLeaf_iff.mp hLNL) _⟩
      have hne : L.spineVert ⟨j.val - 1, by omega⟩ ≠ L.spineVert ⟨j.val + 1, hlast⟩ := fun h ↦ by
        have := congrArg Fin.val (L.spineVert_injective h); dsimp only at this; omega
      have hc2 : 2 ≤ ((C.neighborFinset (L.spineVert j)).filter
          fun w ↦ w ∈ nonLeafSet C).card := by
        calc 2 = ({L.spineVert ⟨j.val - 1, by omega⟩, L.spineVert ⟨j.val + 1, hlast⟩} :
              Finset V).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card hpair
      omega
  by_cases hor : o = L₀.spineVert ⟨L₀.spine.length - 1, by omega⟩
  · have hrev_eq : L₀.reverse.toSimpleGraph = C := by rw [L₀.reverse_toSimpleGraph, hL₀_eq]
    have hrev_len : 2 ≤ L₀.reverse.spine.length := by rw [L₀.reverse_spine_length]; exact hk2
    have hrev_NL : L₀.reverse.IsNonLeaf := isNonLeaf_reverse hL₀_NL
    obtain ⟨e⟩ := oriented_full_iso_canonical hΔ hN hcard hrev_NL hrev_len (hrev_eq.symm ▸ hdegCat)
      fun j hj ↦ by
        by_cases hlast : j.val + 1 < L₀.reverse.spine.length
        · convert hinterior_Δ L₀.reverse hrev_eq hrev_NL j hj hlast
        · have hjlast : j.val = L₀.reverse.spine.length - 1 := by omega
          have hne : L₀.reverse.spineVert j ≠ o := by
            rw [reverse_spineVert, hor]
            intro heq
            have hfin := L₀.spineVert_injective heq
            have hv := congrArg Fin.val hfin
            have hlen_r : L₀.reverse.spine.length = L₀.spine.length := List.length_reverse
            dsimp only at hv
            omega
          convert hinterior_deg L₀.reverse hrev_eq hrev_NL hrev_len j hj hne
    exact ⟨hrev_eq ▸ e⟩
  · obtain ⟨e⟩ := oriented_full_iso_canonical hΔ hN hcard hL₀_NL hk2 (hL₀_eq.symm ▸ hdegCat)
      fun j hj ↦ by
        by_cases hlast : j.val + 1 < L₀.spine.length
        · convert hinterior_Δ L₀ hL₀_eq hL₀_NL j hj hlast
        · have hjlast : j.val = L₀.spine.length - 1 := by omega
          have hne : L₀.spineVert j ≠ o := by
            have hsp : L₀.spineVert j = L₀.spineVert ⟨L₀.spine.length - 1, by omega⟩ :=
              congrArg L₀.spineVert (Fin.ext hjlast)
            rw [hsp]; exact Ne.symm hor
          convert hinterior_deg L₀ hL₀_eq hL₀_NL hk2 j hj hne
    exact ⟨hL₀_eq ▸ e⟩

private theorem adj_iff_ne_of_card_two {U : Type*} [Fintype U] {C : SimpleGraph U}
    (hU : Fintype.card U = 2) (hconn : C.Connected) (a b : U) : C.Adj a b ↔ a ≠ b := by
  classical
  refine ⟨C.ne_of_adj, fun hab ↦ ?_⟩
  have hall : ∀ x : U, x = a ∨ x = b := by
    intro x
    have hpair : ({a, b} : Finset U) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair hab, hU])
    have hx : x ∈ ({a, b} : Finset U) := hpair ▸ Finset.mem_univ x
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  obtain ⟨p⟩ := hconn a b
  cases p with
  | nil => exact absurd rfl hab
  | @cons _ w _ haw _ =>
    rcases hall w with rfl | rfl
    · exact absurd rfl (C.ne_of_adj haw)
    · exact haw

private theorem exists_star_layout_of_isFull {U : Type*} [Fintype U] {Δ : ℕ}
    {C : SimpleGraph U} (h3 : 3 ≤ Fintype.card U) (hsmall : Fintype.card U ≤ Δ + 1)
    (hfull : IsFullDegreeCaterpillar Δ C) :
    ∃ L : CaterpillarLayout U, L.toSimpleGraph = C ∧ L.spine.length = 1 := by
  classical
  have hfull' := isFullDegreeCaterpillar_iff.mp hfull
  have hcat := (isDegreeCaterpillar_iff.mp hfull'.1).1
  obtain ⟨L, hL_eq, hL_NL⟩ :=
    CaterpillarLayout.exists_nonleaf_layout_of_isCaterpillar hcat h3
  by_cases hk1 : L.spine.length = 1
  · exact ⟨L, hL_eq, hk1⟩
  · exfalso
    have hk2 : 2 ≤ L.spine.length := by have := L.spine_length_pos; omega
    obtain ⟨o, ho⟩ := hfull'.2
    let i0 : Fin L.spine.length := ⟨0, by omega⟩
    let il : Fin L.spine.length := ⟨L.spine.length - 1, by omega⟩
    have hne_i : i0 ≠ il := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [i0, il] at this; omega
    have hne_ends : L.spineVert i0 ≠ L.spineVert il := fun h ↦
      hne_i (L.spineVert_injective h)
    have hr0_ge1 : 1 ≤ (L.legs i0).card := by
      have hmem := (CaterpillarLayout.isNonLeaf_iff.mp hL_NL) i0
      rw [mem_nonLeafSet_iff, L.degree_toSimpleGraph_spineVert i0] at hmem
      have h1 : (if 0 < i0.val then 1 else 0) = 0 := rfl
      have h2 : (if i0.val + 1 < L.spine.length then 1 else 0) = 1 := by
        have : i0.val + 1 < L.spine.length := by dsimp only [i0]; omega
        simp only [this, ↓reduceIte]
      omega
    have hrl_ge1 : 1 ≤ (L.legs il).card := by
      have hmem := (CaterpillarLayout.isNonLeaf_iff.mp hL_NL) il
      rw [mem_nonLeafSet_iff, L.degree_toSimpleGraph_spineVert il] at hmem
      have h1 : (if 0 < il.val then 1 else 0) = 1 := by
        have : 0 < il.val := by dsimp only [il]; omega
        simp only [this, ↓reduceIte]
      have h2 : (if il.val + 1 < L.spine.length then 1 else 0) = 0 := by
        have : ¬il.val + 1 < L.spine.length := by dsimp only [il]; omega
        simp only [this, ↓reduceIte]
      omega
    have hex_end_Δ : (L.legs i0).card = Δ - 1 ∨ (L.legs il).card = Δ - 1 := by
      by_cases h0o : L.spineVert i0 = o
      · right
        have hne : L.spineVert il ≠ o := fun h ↦ hne_ends (h0o.trans h.symm)
        have hdegΔ : C.degree (L.spineVert il) = Δ := by
          rcases ho _ (by rw [← hL_eq]; exact (CaterpillarLayout.isNonLeaf_iff.mp hL_NL) il) with
            h | ⟨h, _⟩
          · exact h
          · exact absurd h hne
        rw [← hL_eq, L.degree_toSimpleGraph_spineVert il] at hdegΔ
        have h1 : (if 0 < il.val then 1 else 0) = 1 := by
          have : 0 < il.val := by dsimp only [il]; omega
          simp only [this, ↓reduceIte]
        have h2 : (if il.val + 1 < L.spine.length then 1 else 0) = 0 := by
          have : ¬il.val + 1 < L.spine.length := by dsimp only [il]; omega
          simp only [this, ↓reduceIte]
        omega
      · left
        have hdegΔ : C.degree (L.spineVert i0) = Δ := by
          rcases ho _ (by rw [← hL_eq]; exact (CaterpillarLayout.isNonLeaf_iff.mp hL_NL) i0) with
            h | ⟨h, _⟩
          · exact h
          · exact absurd h h0o
        rw [← hL_eq, L.degree_toSimpleGraph_spineVert i0] at hdegΔ
        have h1 : (if 0 < i0.val then 1 else 0) = 0 := rfl
        have h2 : (if i0.val + 1 < L.spine.length then 1 else 0) = 1 := by
          have : i0.val + 1 < L.spine.length := by dsimp only [i0]; omega
          simp only [this, ↓reduceIte]
        omega
    have hsum := L.sum_card_legs_add_spine_eq_card
    have hle_sum : (L.legs i0).card + (L.legs il).card ≤
        ∑ j : Fin L.spine.length, (L.legs j).card := by
      calc
        (L.legs i0).card + (L.legs il).card
          = ∑ j ∈ ({i0, il} : Finset (Fin L.spine.length)), (L.legs j).card := by
              rw [Finset.sum_pair hne_i]
        _ ≤ ∑ j : Fin L.spine.length, (L.legs j).card :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    rcases hex_end_Δ with hΔ0 | hΔl <;> omega

/-- Any two full degree-`Δ` caterpillars (`Δ ≥ 2`) on equal-cardinality finite vertex sets are
isomorphic (`main.tex:980-982`). -/
theorem fullDegreeCaterpillar_iso {V W : Type*} [Fintype V] [Fintype W] {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (hcard : Fintype.card V = Fintype.card W)
    {C₁ : SimpleGraph V} {C₂ : SimpleGraph W}
    (h1 : IsFullDegreeCaterpillar Δ C₁) (h2 : IsFullDegreeCaterpillar Δ C₂) :
    Nonempty (C₁ ≃g C₂) := by
  classical
  have h1' := isFullDegreeCaterpillar_iff.mp h1
  have h2' := isFullDegreeCaterpillar_iff.mp h2
  have htree1 : C₁.IsTree := (isCaterpillar_iff.mp (isDegreeCaterpillar_iff.mp h1'.1).1).1
  have htree2 : C₂.IsTree := (isCaterpillar_iff.mp (isDegreeCaterpillar_iff.mp h2'.1).1).1
  set N := Fintype.card V
  have hneV : Nonempty V := htree1.connected.nonempty
  have hNpos : 0 < N := Fintype.card_pos
  by_cases hN1 : N = 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let e := Fintype.equivOfCardEq hcard
    exact ⟨{
      toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        have hab : a = b := Subsingleton.elim a b
        subst hab; simp }⟩
  · by_cases hN2 : N = 2
    · let e := Fintype.equivOfCardEq hcard
      exact ⟨{
        toEquiv := e
        map_rel_iff' := fun {a b} ↦ by
          rw [adj_iff_ne_of_card_two (by omega) htree2.connected (e a) (e b),
            adj_iff_ne_of_card_two hN2 htree1.connected a b]
          exact e.injective.ne_iff }⟩
    · by_cases hNsmall : N ≤ Δ + 1
      · obtain ⟨L₁, hL₁, hk₁⟩ := exists_star_layout_of_isFull (by omega) hNsmall h1
        obtain ⟨L₂, hL₂, hk₂⟩ := exists_star_layout_of_isFull (by omega) (by omega) h2
        have hlen : L₁.spine.length = L₂.spine.length := by omega
        obtain ⟨e⟩ := layout_iso_of_same_profile L₁ L₂ hlen fun i ↦ by
          have hsum1 := L₁.sum_card_legs_add_spine_eq_card
          have hsum2 := L₂.sum_card_legs_add_spine_eq_card
          have hu1 : (Finset.univ : Finset (Fin L₁.spine.length)) = {i} := by
            ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Fin.ext (by omega)
          have hu2 : (Finset.univ : Finset (Fin L₂.spine.length)) =
              {⟨i.val, hlen ▸ i.isLt⟩} := by
            ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Fin.ext (by omega)
          rw [hu1, Finset.sum_singleton] at hsum1
          rw [hu2, Finset.sum_singleton] at hsum2
          omega
        exact ⟨hL₁ ▸ hL₂ ▸ e⟩
      · have hNge : Δ + 2 ≤ N := by omega
        obtain ⟨e₁⟩ := fullDegreeCaterpillar_iso_canonical hΔ hNge rfl h1
        obtain ⟨e₂⟩ := fullDegreeCaterpillar_iso_canonical hΔ hNge hcard.symm h2
        exact ⟨e₁.trans e₂.symm⟩

/-! ### Exact clique-cost evaluation and converse optimality -/

private theorem sum_range_abs_diff (m : ℕ) :
    3 * ∑ p : Fin m, ∑ r : Fin m, Int.natAbs ((p.val : ℤ) - (r.val : ℤ)) =
      m * (m - 1) * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : ∑ p : Fin (m + 1), ∑ r : Fin (m + 1), Int.natAbs ((p.val : ℤ) - (r.val : ℤ)) =
        (∑ p : Fin m, ∑ r : Fin m, Int.natAbs ((p.val : ℤ) - (r.val : ℤ))) +
        2 * ∑ p : Fin m, (m - p.val) := by
      rw [Fin.sum_univ_castSucc]
      simp_rw [Fin.sum_univ_castSucc]
      rw [Finset.sum_add_distrib]
      have hdiag : Int.natAbs (((Fin.last m).val : ℤ) - ((Fin.last m).val : ℤ)) = 0 := by simp
      rw [hdiag, add_zero]
      have h1 : ∀ p : Fin m,
          Int.natAbs ((p.castSucc.val : ℤ) - ((Fin.last m).val : ℤ)) = m - p.val := fun p ↦ by
        simp only [Fin.val_castSucc, Fin.val_last]; omega
      have h2 : ∀ r : Fin m,
          Int.natAbs (((Fin.last m).val : ℤ) - (r.castSucc.val : ℤ)) = m - r.val := fun r ↦ by
        simp only [Fin.val_castSucc, Fin.val_last]; omega
      simp_rw [h1, h2, Fin.val_castSucc]
      ring
    have hlin : 2 * ∑ p : Fin m, (m - p.val) = m * (m + 1) := by
      have hrev : ∑ p : Fin m, (m - p.val) = ∑ p : Fin m, (p.val + 1) := by
        refine Finset.sum_bij (fun p _ ↦ ⟨m - 1 - p.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
          (fun b _ ↦ ⟨⟨m - 1 - b.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
          (fun p _ ↦ by dsimp only; omega)
      rw [hrev]
      clear hrev ih hsplit
      induction m with
      | zero => simp
      | succ k ihk =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        nlinarith
    rw [hsplit, mul_add, ih, hlin]
    cases m with
    | zero => simp
    | succ k =>
      have hsub1 : k + 1 - 1 = k := by omega
      have hsub2 : k + 1 + 1 - 1 = k + 1 := by omega
      rw [hsub1, hsub2]
      ring

/-- The canonical full caterpillar layout on `Fin N` (`N ≥ Δ + 2`) has clique cost
`fullCliqueCost Δ N`. -/
theorem graphCost_top_canonicalFullCliqueLayout (Δ N : ℕ) (hΔ : 2 ≤ Δ) (hN : Δ + 2 ≤ N) :
    graphCost (⊤ : SimpleGraph (Fin N)) (canonicalFullCliqueLayout Δ N hΔ hN).toSimpleGraph =
      fullCliqueCost Δ N := by
  classical
  set L := canonicalFullCliqueLayout Δ N hΔ hN
  set a := Δ - 1
  set q := (N - 3) / a
  set rem := (N - 3) % a
  set k := q + 1
  set m := q - 1
  set b := Δ
  set c := rem + 2
  have ha : 1 ≤ a := by omega
  have hq : 1 ≤ q := Nat.div_pos (by omega) ha
  have hk_eq : L.spine.length = k := canonicalFullCliqueLayout_spine_length Δ N hΔ hN
  have h2 := two_mul_graphCost_top_layout L
  rw [Fintype.card_fin] at h2
  have hseg : ∀ j : Fin L.spine.length, (L.segVerts j).card =
      if j.val = 0 then c
      else if j.val + 1 < k then a
      else b := by
    intro j
    rw [L.card_segVerts_eq_card_legs_add_one, canonicalFullCliqueLayout_legs_card]
    have hlen_c : (canonicalFullCliqueLayout Δ N hΔ hN).spine.length = k := hk_eq
    dsimp only [a, b, c, q, rem, k] at hlen_c ⊢
    split_ifs <;> omega
  have hseg_sum :
      ∑ i : Fin L.spine.length, ∑ j : Fin L.spine.length,
        Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) * (L.segVerts i).card * (L.segVerts j).card =
      2 * (k - 1) * c * b + c * a * m * (k - 1) + b * a * m * (k - 1) +
        a * a * (m * (m - 1) * (m + 1) / 3) := by
    let f : Fin k → ℕ := fun j ↦ if j.val = 0 then c else if j.val + 1 < k then a else b
    have hreidx :
        ∑ i : Fin L.spine.length, ∑ j : Fin L.spine.length,
          Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) * (L.segVerts i).card * (L.segVerts j).card =
        ∑ i : Fin k, ∑ j : Fin k, Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) * f i * f j := by
      refine Fintype.sum_equiv (finCongr hk_eq) _ _ fun i ↦ ?_
      refine Fintype.sum_equiv (finCongr hk_eq) _ _ fun j ↦ ?_
      simp only [hseg, f, finCongr_apply, Fin.val_cast]
    rw [hreidx]
    let i0 : Fin k := ⟨0, by omega⟩
    let il : Fin k := ⟨k - 1, by omega⟩
    have hne : i0 ≠ il := fun h ↦ by have := congrArg Fin.val h; dsimp only [i0, il] at this; omega
    let mid : Finset (Fin k) := (Finset.univ.erase i0).erase il
    have hsplit_fn : ∀ g : Fin k → ℕ,
        ∑ i : Fin k, g i = g i0 + g il + ∑ i ∈ mid, g i := by
      intro g
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hmem : il ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem, add_assoc]
    have hmid_bij : ∀ g : Fin k → ℕ,
        ∑ i ∈ mid, g i = ∑ p : Fin m, g ⟨p.val + 1, by omega⟩ := by
      intro g
      refine Finset.sum_bij (fun (i : Fin k) hi ↦ ⟨i.val - 1, by
        simp only [mid, Finset.mem_erase, Finset.mem_univ, and_true] at hi
        have h1 : i.val ≠ k - 1 := fun h ↦ hi.1 (Fin.ext h)
        have h2 : i.val ≠ 0 := fun h ↦ hi.2 (Fin.ext h)
        omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [mid, Finset.mem_erase, Finset.mem_univ, and_true] at hi₁ hi₂
        have hv := congrArg Fin.val h
        have h1 : i₁.val ≠ 0 := fun h0 ↦ hi₁.2 (Fin.ext h0)
        have h2 : i₂.val ≠ 0 := fun h0 ↦ hi₂.2 (Fin.ext h0)
        exact Fin.ext (by dsimp only at hv; omega)
      · intro p _
        refine ⟨⟨p.val + 1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
        simp only [mid, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only [il] at this; omega,
          fun h ↦ by have := congrArg Fin.val h; dsimp only [i0] at this; omega⟩
      · intro i hi
        simp only [mid, Finset.mem_erase, Finset.mem_univ, and_true] at hi
        have h2 : i.val ≠ 0 := fun h0 ↦ hi.2 (Fin.ext h0)
        congr 1; exact Fin.ext (by dsimp only; omega)
    have hfi0 : f i0 = c := by simp [f, i0]
    have hfil : f il = b := by
      simp only [f, il]
      have h2 : ¬(k - 1 + 1 < k) := by omega
      have h1 : k - 1 ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]
    have hfmid : ∀ p : Fin m, f ⟨p.val + 1, by omega⟩ = a := fun p ↦ by
      simp only [f]
      have h2 : p.val + 1 + 1 < k := by omega
      simp [h2]
    have hlin1 : 2 * ∑ p : Fin m, (p.val + 1) = m * (m + 1) := by
      clear hreidx hsplit_fn hmid_bij hfi0 hfil hfmid h2 hseg
      induction m with
      | zero => simp
      | succ t iht =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        nlinarith
    have hlin2 : 2 * ∑ p : Fin m, (k - 1 - (p.val + 1)) = m * (m + 1) := by
      have hrev : ∑ p : Fin m, (k - 1 - (p.val + 1)) = ∑ p : Fin m, (p.val + 1) := by
        refine Finset.sum_bij (fun p _ ↦ ⟨m - 1 - p.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun x _ y _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
          (fun y _ ↦ ⟨⟨m - 1 - y.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
          (fun p _ ↦ by dsimp only; omega)
      rw [hrev, hlin1]
    have hmid_double :
        ∑ p : Fin m, ∑ r : Fin m, Int.natAbs ((p.val : ℤ) - (r.val : ℤ)) =
          m * (m - 1) * (m + 1) / 3 := by
      have h3 := sum_range_abs_diff m
      omega
    rw [hsplit_fn]
    simp_rw [hsplit_fn, hmid_bij, hfi0, hfil, hfmid]
    have hd00 : Int.natAbs ((i0.val : ℤ) - (i0.val : ℤ)) = 0 := by simp
    have hdll : Int.natAbs ((il.val : ℤ) - (il.val : ℤ)) = 0 := by simp
    have hd0l : Int.natAbs ((i0.val : ℤ) - (il.val : ℤ)) = k - 1 := by dsimp only [i0, il]; omega
    have hdl0 : Int.natAbs ((il.val : ℤ) - (i0.val : ℤ)) = k - 1 := by dsimp only [i0, il]; omega
    have hd0p : ∀ p : Fin m, Int.natAbs ((i0.val : ℤ) - ((p.val + 1 : ℕ) : ℤ)) = p.val + 1 :=
      fun p ↦ by dsimp only [i0]; omega
    have hdp0 : ∀ p : Fin m, Int.natAbs (((p.val + 1 : ℕ) : ℤ) - (i0.val : ℤ)) = p.val + 1 :=
      fun p ↦ by dsimp only [i0]; omega
    have hdlp : ∀ p : Fin m,
        Int.natAbs ((il.val : ℤ) - ((p.val + 1 : ℕ) : ℤ)) = k - 1 - (p.val + 1) :=
      fun p ↦ by dsimp only [il]; omega
    have hdpl : ∀ p : Fin m,
        Int.natAbs (((p.val + 1 : ℕ) : ℤ) - (il.val : ℤ)) = k - 1 - (p.val + 1) :=
      fun p ↦ by dsimp only [il]; omega
    have hdpr : ∀ p r : Fin m,
        Int.natAbs (((p.val + 1 : ℕ) : ℤ) - ((r.val + 1 : ℕ) : ℤ)) =
          Int.natAbs ((p.val : ℤ) - (r.val : ℤ)) := fun p r ↦ by omega
    simp_rw [hd00, hdll, hd0l, hdl0, hd0p, hdp0, hdlp, hdpl, hdpr, zero_mul, zero_add, add_zero]
    simp_rw [Finset.sum_add_distrib]
    have hca : (∑ p : Fin m, (p.val + 1) * c * a) + (∑ p : Fin m, (p.val + 1) * a * c) =
        c * a * m * (k - 1) := by
      have h1 : ∀ p : Fin m, (p.val + 1) * c * a = (p.val + 1) * (c * a) := fun _ ↦ by ring
      have h2 : ∀ p : Fin m, (p.val + 1) * a * c = (p.val + 1) * (c * a) := fun _ ↦ by ring
      simp_rw [h1, h2, ← Finset.sum_mul]
      have hk1 : k - 1 = m + 1 := by omega
      calc
        (∑ p : Fin m, (p.val + 1)) * (c * a) + (∑ p : Fin m, (p.val + 1)) * (c * a)
          = (2 * ∑ p : Fin m, (p.val + 1)) * (c * a) := by ring
        _ = m * (m + 1) * (c * a) := by rw [hlin1]
        _ = c * a * m * (k - 1) := by rw [hk1]; ring
    have hba : (∑ p : Fin m, (k - 1 - (p.val + 1)) * b * a) +
        (∑ p : Fin m, (k - 1 - (p.val + 1)) * a * b) = b * a * m * (k - 1) := by
      have h1 : ∀ p : Fin m, (k - 1 - (p.val + 1)) * b * a = (k - 1 - (p.val + 1)) * (b * a) :=
        fun _ ↦ by ring
      have h2 : ∀ p : Fin m, (k - 1 - (p.val + 1)) * a * b = (k - 1 - (p.val + 1)) * (b * a) :=
        fun _ ↦ by ring
      simp_rw [h1, h2, ← Finset.sum_mul]
      have hk1 : k - 1 = m + 1 := by omega
      calc
        (∑ p : Fin m, (k - 1 - (p.val + 1))) * (b * a) +
            (∑ p : Fin m, (k - 1 - (p.val + 1))) * (b * a)
          = (2 * ∑ p : Fin m, (k - 1 - (p.val + 1))) * (b * a) := by ring
        _ = m * (m + 1) * (b * a) := by rw [hlin2]
        _ = b * a * m * (k - 1) := by rw [hk1]; ring
    have haa : (∑ p : Fin m, ∑ r : Fin m, Int.natAbs ((p.val : ℤ) - (r.val : ℤ)) * a * a) =
        a * a * (m * (m - 1) * (m + 1) / 3) := by
      have h1 : ∀ p r : Fin m, Int.natAbs ((p.val : ℤ) - (r.val : ℤ)) * a * a =
          (a * a) * Int.natAbs ((p.val : ℤ) - (r.val : ℤ)) := fun _ _ ↦ by ring
      simp_rw [h1, ← Finset.mul_sum, hmid_double]
    linarith
  rw [hseg_sum, hk_eq] at h2
  rw [fullCliqueCost_of_ge hΔ hN]
  change graphCost ⊤ L.toSimpleGraph =
    (2 * (N - 1) * (N - k) + (2 * (k - 1) * c * b + c * a * m * (k - 1) + b * a * m * (k - 1) +
      a * a * (m * (m - 1) * (m + 1) / 3))) / 2
  omega

/-- Every full degree-`Δ` caterpillar (`Δ ≥ 2`) on `V` has clique cost `fullCliqueCost Δ |V|`. -/
theorem graphCost_top_of_isFullDegreeCaterpillar {V : Type*} [Fintype V] {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {C : SimpleGraph V} (hfull : IsFullDegreeCaterpillar Δ C) :
    graphCost (⊤ : SimpleGraph V) C = fullCliqueCost Δ (Fintype.card V) := by
  classical
  have hfull' := isFullDegreeCaterpillar_iff.mp hfull
  have hcat : IsCaterpillar C := (isDegreeCaterpillar_iff.mp hfull'.1).1
  have htree : C.IsTree := (isCaterpillar_iff.mp hcat).1
  set N := Fintype.card V
  have hne : Nonempty V := htree.connected.nonempty
  have hNpos : 0 < N := Fintype.card_pos
  by_cases hN1 : N ≤ 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hN1
    have h0 : graphCost (⊤ : SimpleGraph V) C = 0 := by
      have h2 := graphCost_top_eq C
      have hsum0 : ∑ u : V, ∑ v : V, C.dist u v = 0 :=
        Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
          rw [Subsingleton.elim u v, SimpleGraph.dist_self]
      omega
    rw [h0, fullCliqueCost_of_le_one hN1]
  · by_cases hN2 : N ≤ 2
    · have hNeq2 : N = 2 := by omega
      obtain ⟨L, hL_eq, hL_ge2⟩ :=
        CaterpillarLayout.exists_layout_len_ge_two_of_isCaterpillar hcat (by omega)
      have hlen2 : L.spine.length = 2 := by
        have h1 := L.sum_card_legs_add_spine_eq_card
        omega
      have h2 := two_mul_graphCost_top_layout L
      rw [hL_eq] at h2
      have hlegs0 : ∀ i : Fin L.spine.length, (L.segVerts i).card = 1 := by
        intro i
        have hsum := L.sum_card_legs_add_spine_eq_card
        have hle := Finset.single_le_sum (f := fun j ↦ (L.legs j).card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        rw [L.card_segVerts_eq_card_legs_add_one]
        omega
      have hsum2 : ∑ i : Fin L.spine.length, ∑ j : Fin L.spine.length,
          Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) *
            (L.segVerts i).card * (L.segVerts j).card = 2 := by
        simp_rw [hlegs0, mul_one]
        have heqv : (∑ i : Fin L.spine.length, ∑ j : Fin L.spine.length,
            Int.natAbs ((i.val : ℤ) - (j.val : ℤ))) =
            ∑ i : Fin 2, ∑ j : Fin 2, Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) :=
          Fintype.sum_equiv (finCongr hlen2) _ _ fun i ↦
            Fintype.sum_equiv (finCongr hlen2) _ _ fun j ↦ by simp [finCongr_apply]
        rw [heqv]; decide
      rw [hsum2, hlen2, show Fintype.card V = 2 from hNeq2] at h2
      rw [fullCliqueCost_of_eq_two hNeq2]
      omega
    · by_cases hNsmall : N ≤ Δ + 1
      · let starL : CaterpillarLayout (Fin N) :=
          { spine := [⟨0, hNpos⟩]
            segIdx := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
            spine_ne_nil := List.cons_ne_nil _ _
            spine_nodup := List.nodup_singleton _
            segIdx_spine := fun i ↦ Fin.ext (by
              have hi : i.val < 1 := i.isLt
              dsimp only; omega) }
        have hlen1 : starL.spine.length = 1 := rfl
        have hstar_full : IsFullDegreeCaterpillar Δ starL.toSimpleGraph := by
          have hmax : starL.HasMaxDegree Δ := by
            rw [CaterpillarLayout.hasMaxDegree_iff]
            intro i
            have hi0 : i.val = 0 := by have := i.isLt; omega
            have hsum := starL.sum_card_legs_add_spine_eq_card
            have hu : (Finset.univ : Finset (Fin starL.spine.length)) = {i} := by
              ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
              exact Fin.ext (by have := j.isLt; omega)
            rw [hu, Finset.sum_singleton, Fintype.card_fin] at hsum
            have h1 : (if 0 < i.val then 1 else 0) = 0 := by rw [hi0]; simp
            have h2 : (if i.val + 1 < starL.spine.length then 1 else 0) = 0 := by
              have : ¬i.val + 1 < starL.spine.length := by omega
              simp only [this, ↓reduceIte]
            omega
          rw [isFullDegreeCaterpillar_iff]
          refine ⟨starL.toSimpleGraph_isDegreeCaterpillar hmax (Or.inl (by omega)),
            starL.spineVert ⟨0, Nat.zero_lt_one⟩, fun v hv ↦ Or.inr ?_⟩
          have hv_sp : starL.IsSpine v := by
            by_contra hnot
            exact ((mem_nonLeafSet_iff).mp hv)
              (starL.degree_toSimpleGraph_of_isLeg ((starL.isLeg_iff_not_isSpine v).mpr hnot))
          have hidx : starL.segIdx v = ⟨0, Nat.zero_lt_one⟩ := rfl
          have hv0 : v = starL.spineVert ⟨0, Nat.zero_lt_one⟩ := by
            rw [← (starL.isSpine_iff v).mp hv_sp, hidx]
          refine ⟨hv0, ?_⟩
          rw [hv0]
          have hle := nonLeaf_neighbor_card_spineVert (L := starL) ⟨0, Nat.zero_lt_one⟩
          dsimp only at hle
          have h1 : (if 0 < (0 : ℕ) then 1 else 0) = 0 := rfl
          have h2 : (if 0 + 1 < starL.spine.length then 1 else 0) = 0 := by
            have : ¬0 + 1 < starL.spine.length := by omega
            simp only [this, ↓reduceIte]
          omega
        obtain ⟨e⟩ := fullDegreeCaterpillar_iso hΔ (by simp [N]) hfull hstar_full
        rw [graphCost_top_eq_of_iso e]
        have h2 := two_mul_graphCost_top_layout starL
        have hseg0 : ∑ i : Fin starL.spine.length, ∑ j : Fin starL.spine.length,
            Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) *
              (starL.segVerts i).card * (starL.segVerts j).card = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
            have hi : i.val = 0 := by have := i.isLt; omega
            have hj : j.val = 0 := by have := j.isLt; omega
            rw [hi, hj]; simp
        rw [hseg0, add_zero, Fintype.card_fin, hlen1] at h2
        rw [fullCliqueCost_of_le_add_one (by omega) hNsmall]
        have hmul : 2 * (N - 1) * (N - 1) = 2 * ((N - 1) * (N - 1)) := by ring
        omega
      · have hNge : Δ + 2 ≤ N := by omega
        obtain ⟨e⟩ := fullDegreeCaterpillar_iso_canonical hΔ hNge rfl hfull
        rw [graphCost_top_eq_of_iso e, graphCost_top_canonicalFullCliqueLayout Δ N hΔ hNge]

/-- Every full degree-`Δ` caterpillar (`Δ ≥ 2`) is optimal for the complete graph `K_N`
(`main.tex:980-982`). -/
theorem isOptimal_top_of_isFullDegreeCaterpillar {V : Type*} [Fintype V] {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {C : SimpleGraph V} (hfull : IsFullDegreeCaterpillar Δ C) :
    IsOptimalFor (degreeCaterpillars V Δ) (⊤ : SimpleGraph V) C := by
  classical
  have hmem : C ∈ degreeCaterpillars V Δ :=
    mem_degreeCaterpillars.mpr (isFullDegreeCaterpillar_iff.mp hfull).1
  obtain ⟨Hstar, hHstar⟩ := exists_isOptimalFor ⟨C, hmem⟩ (⊤ : SimpleGraph V)
  have hstar_full : IsFullDegreeCaterpillar Δ Hstar :=
    isFullDegreeCaterpillar_of_isOptimal_top hΔ hHstar
  obtain ⟨e⟩ := fullDegreeCaterpillar_iso hΔ rfl hfull hstar_full
  rw [isOptimalFor_iff]
  refine ⟨hmem, fun H' hH' ↦ ?_⟩
  rw [graphCost_top_eq_of_iso e]
  exact (isOptimalFor_iff.mp hHstar).2 H' hH'

/-- Existence of a full degree-`Δ` caterpillar on any nonempty finite vertex set `V` for `Δ ≥ 2`. -/
theorem exists_isFullDegreeCaterpillar {V : Type*} [Fintype V] [Nonempty V] {Δ : ℕ}
    (hΔ : 2 ≤ Δ) :
    ∃ C : SimpleGraph V, IsFullDegreeCaterpillar Δ C := by
  have hne : (degreeCaterpillars V Δ).Nonempty := by
    classical
    let π := Fintype.equivFin V
    let L : CaterpillarLayout V :=
      { spine := List.ofFn fun i : Fin (Fintype.card V) ↦ π.symm i
        segIdx := fun v ↦ ⟨(π v).val, by rw [List.length_ofFn]; exact (π v).isLt⟩
        spine_ne_nil := by
          intro h
          have h0 : (List.ofFn fun i : Fin (Fintype.card V) ↦ π.symm i).length = 0 := by
            rw [h]; rfl
          rw [List.length_ofFn] at h0
          have := Fintype.card_pos (α := V); omega
        spine_nodup := by
          rw [List.nodup_iff_injective_get]
          intro i j hij
          simp only [List.get_eq_getElem, List.getElem_ofFn] at hij
          exact Fin.ext (congrArg (Fin.val (n := Fintype.card V)) (π.symm.injective hij))
        segIdx_spine := fun i ↦ by
          apply Fin.ext
          have hget : (List.ofFn fun j : Fin (Fintype.card V) ↦ π.symm j).get i =
              π.symm ⟨i.val, by simpa [List.length_ofFn] using i.isLt⟩ := by
            rw [List.get_eq_getElem, List.getElem_ofFn]
          rw [hget]
          simp }
    have hmax : L.HasMaxDegree Δ := by
      rw [CaterpillarLayout.hasMaxDegree_iff]
      intro i
      have h0 : (L.legs i).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rw [L.mem_legs] at hv
        have hsp : L.IsSpine v := by
          rw [L.isSpine_iff_mem_spine]
          simp only [L, List.mem_ofFn]
          exact ⟨π v, by simp⟩
        exact hv.2 (by rw [← hv.1, (L.isSpine_iff v).mp hsp])
      rw [h0]; split_ifs <;> omega
    exact ⟨L.toSimpleGraph,
      mem_degreeCaterpillars.mpr (L.toSimpleGraph_isDegreeCaterpillar hmax (Or.inl (by omega)))⟩
  obtain ⟨Hstar, hHstar⟩ := exists_isOptimalFor hne (⊤ : SimpleGraph V)
  exact ⟨Hstar, isFullDegreeCaterpillar_of_isOptimal_top hΔ hHstar⟩

/-- Exact formula for `optCost (degreeCaterpillars V Δ) ⊤`: equals `fullCliqueCost Δ |V|`
for every nonempty finite type `V` and every `Δ ≥ 2`. -/
theorem optCost_top_eq_fullCliqueCost {V : Type*} [Fintype V] [Nonempty V] {Δ : ℕ}
    (hΔ : 2 ≤ Δ) :
    optCost (degreeCaterpillars V Δ) (⊤ : SimpleGraph V) = fullCliqueCost Δ (Fintype.card V) := by
  obtain ⟨C, hfull⟩ := exists_isFullDegreeCaterpillar (V := V) hΔ
  have hopt := isOptimal_top_of_isFullDegreeCaterpillar hΔ hfull
  rw [← (isOptimalFor_iff_optCost.mp hopt).2]
  exact graphCost_top_of_isFullDegreeCaterpillar hΔ hfull

end

end Papers.arxiv_2608_24510
