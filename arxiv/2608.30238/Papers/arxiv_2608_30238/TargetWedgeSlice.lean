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

public import Papers.arxiv_2608_30238.FlagNormalization
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Target-Wedge Algebra, `PGL₂(𝔽₂)` Symmetries, and Three-Slice Reduction

Shared algebraic machinery used across Sections 6, 7, and 8 of the paper:

* `PGL₂(𝔽₂)` automorphism invariance lemmas (`swap01Aut`, `swap0InfAut`, `swap1InfAut`).
* Exact `{a_i, a_j, b_k, b_l}` quartic coefficient formula `wedge_targetForm_coeff_aabb` for
  wedges of two four-term target forms, together with `wedge_T4_r0_eq_zero`, `wedge_T4_R4_eq_zero`,
  `wedge_r0_r1_rInf_ne_zero`, and `mem_span_pair_R4_of_wedge_wedge_eq_zero`.
* Explicit `(a_0, b_0)`-slice evaluation formulas on `BoolANF (Fin 6)` and the three-slice
  idempotence lemma `three_slice_c_form`.
* Rational-place absorption (`linForm_mul_r*_of_mem_P*`), plane disjointness
  (`P0_P1_PInf_disjoint`), and `GL₂(𝔽₂)` factor alignment (`align_factors_GL2`).
-/

public section

namespace Papers.arxiv_2608_30238

open Finset BoolANF
open scoped Matrix

/-! ## Target-wedge formulas and `PGL₂(𝔽₂)` invariance helpers -/

section TargetWedgeAndSymmetry

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `swap01Aut` is an involution. -/
theorem swap01Aut_invol (f : BoolANF (Fin 8)) : swap01Aut (swap01Aut f) = f := by
  rw [swap01Aut_eq_linAut]
  simpa [swap01Lin_symm] using linAut_symm_cancel swap01Lin f

/-- `swap0InfAut` is an involution. -/
theorem swap0InfAut_invol (f : BoolANF (Fin 8)) : swap0InfAut (swap0InfAut f) = f := by
  rw [swap0InfAut_eq_linAut]
  simpa [swap0InfLin_symm] using linAut_symm_cancel swap0InfLin f

/-- `swap1InfAut` fixes `r_0`. -/
theorem swap1InfAut_r0 : swap1InfAut r0 = r0 := by
  rw [swap1InfAut_eq]; simp [swap01Aut_r0, swap0InfAut_r1, swap01Aut_r1]

/-- `swap1InfAut` maps `r_1` to `r_∞`. -/
theorem swap1InfAut_r1 : swap1InfAut r1 = rInf := by
  rw [swap1InfAut_eq]; simp [swap01Aut_r1, swap0InfAut_r0, swap01Aut_rInf]

/-- `swap1InfAut` maps `r_∞` to `r_1`. -/
theorem swap1InfAut_rInf : swap1InfAut rInf = r1 := by
  rw [swap1InfAut_eq]; simp [swap01Aut_rInf, swap0InfAut_rInf, swap01Aut_r0]

/-- `swap1InfAut` is an involution. -/
theorem swap1InfAut_invol (f : BoolANF (Fin 8)) : swap1InfAut (swap1InfAut f) = f := by
  rw [swap1InfAut_eq]; simp [swap01Aut_invol, swap0InfAut_invol]

/-- `swap01Aut` preserves `affSpace (Fin 8)`. -/
theorem swap01Aut_mem_affSpace {f : BoolANF (Fin 8)} (hf : f ∈ affSpace (Fin 8)) :
    swap01Aut f ∈ affSpace (Fin 8) := by
  rw [swap01Aut_eq_linAut]; exact linAut_mem_affSpace swap01Lin hf

/-- `swap0InfAut` preserves `affSpace (Fin 8)`. -/
theorem swap0InfAut_mem_affSpace {f : BoolANF (Fin 8)} (hf : f ∈ affSpace (Fin 8)) :
    swap0InfAut f ∈ affSpace (Fin 8) := by
  rw [swap0InfAut_eq_linAut]; exact linAut_mem_affSpace swap0InfLin hf

/-- `swap1InfAut` preserves `affSpace (Fin 8)`. -/
theorem swap1InfAut_mem_affSpace {f : BoolANF (Fin 8)} (hf : f ∈ affSpace (Fin 8)) :
    swap1InfAut f ∈ affSpace (Fin 8) := by
  rw [swap1InfAut_eq]
  exact swap01Aut_mem_affSpace (swap0InfAut_mem_affSpace (swap01Aut_mem_affSpace hf))

/-- `swap1InfAut` preserves `T4`. -/
theorem swap1InfAut_mem_T4 {t : BoolANF (Fin 8)} (ht : t ∈ T4) : swap1InfAut t ∈ T4 := by
  rw [swap1InfAut_eq]
  exact swap01Aut_mem_T4 (swap0InfAut_mem_T4 (swap01Aut_mem_T4 ht))

/-- `swap1InfAut` preserves `R4`. -/
theorem swap1InfAut_mem_R4 {q : BoolANF (Fin 8)} (hq : q ∈ R4) : swap1InfAut q ∈ R4 := by
  rw [swap1InfAut_eq]
  exact swap01Aut_mem_R4 (swap0InfAut_mem_R4 (swap01Aut_mem_R4 hq))

/-- `swap01Aut` preserves `degLe (Fin 8) d`. -/
theorem swap01Aut_mem_degLe {d : ℕ} {f : BoolANF (Fin 8)} (hf : f ∈ degLe (Fin 8) d) :
    swap01Aut f ∈ degLe (Fin 8) d := by
  rw [swap01Aut_eq_linAut]; exact linAut_mem_degLe swap01Lin hf

/-- `swap0InfAut` preserves `degLe (Fin 8) d`. -/
theorem swap0InfAut_mem_degLe {d : ℕ} {f : BoolANF (Fin 8)} (hf : f ∈ degLe (Fin 8) d) :
    swap0InfAut f ∈ degLe (Fin 8) d := by
  rw [swap0InfAut_eq_linAut]; exact linAut_mem_degLe swap0InfLin hf

/-- `swap1InfAut` preserves `degLe (Fin 8) d`. -/
theorem swap1InfAut_mem_degLe {d : ℕ} {f : BoolANF (Fin 8)} (hf : f ∈ degLe (Fin 8) d) :
    swap1InfAut f ∈ degLe (Fin 8) d := by
  rw [swap1InfAut_eq]
  exact swap01Aut_mem_degLe (swap0InfAut_mem_degLe (swap01Aut_mem_degLe hf))

/-- For any `f, g ∈ homogSpace (Fin 8) 2`, `wedge f g = 0` iff `f * g ∈ degLe (Fin 8) 3`. -/
theorem wedge_eq_zero_iff_mul_mem_degLe_three {f g : BoolANF (Fin 8)}
    (hf : f ∈ homogSpace (Fin 8) 2) (hg : g ∈ homogSpace (Fin 8) 2) :
    wedge f g = 0 ↔ f * g ∈ degLe (Fin 8) 3 := by
  have hmul : f * g ∈ degLe (Fin 8) 4 :=
    mul_mem_degLe (homogSpace_le_degLe 2 hf) (homogSpace_le_degLe 2 hg)
  have htop : homogPart 4 (f * g) = wedge f g := by
    have := homogPart_mul_top (p := 2) (q := 2) (homogSpace_le_degLe 2 hf)
      (homogSpace_le_degLe 2 hg)
    rwa [homogPart_eq_self_of_mem hf, homogPart_eq_self_of_mem hg] at this
  constructor
  · intro hw
    rw [mem_degLe_iff]
    intro S hS
    by_cases h4 : S.card = 4
    · have h0 := congr_arg (fun h : BoolANF (Fin 8) ↦ h.coeff S) (htop.trans hw)
      simpa [homogPart_coeff, h4] using h0
    · exact (mem_degLe_iff.mp hmul) S (by omega)
  · intro h3
    rw [← htop]
    ext S
    rw [homogPart_coeff, zero_coeff]
    split_ifs with h4
    · exact (mem_degLe_iff.mp h3) S (by omega)
    · rfl

/-- `swap01Aut` preserves vanishing of wedges on `T4`. -/
theorem swap01Aut_wedge_T4_eq_zero_iff {f g : BoolANF (Fin 8)} (hf : f ∈ T4) (hg : g ∈ T4) :
    wedge (swap01Aut f) (swap01Aut g) = 0 ↔ wedge f g = 0 := by
  rw [wedge_eq_zero_iff_mul_mem_degLe_three (mulTargetSpace_le_homogSpace 4 (swap01Aut_mem_T4 hf))
      (mulTargetSpace_le_homogSpace 4 (swap01Aut_mem_T4 hg)),
    wedge_eq_zero_iff_mul_mem_degLe_three (mulTargetSpace_le_homogSpace 4 hf)
      (mulTargetSpace_le_homogSpace 4 hg), ← map_mul]
  exact ⟨fun h ↦ by simpa [swap01Aut_invol] using swap01Aut_mem_degLe h, swap01Aut_mem_degLe⟩

/-- `swap0InfAut` preserves vanishing of wedges on `T4`. -/
theorem swap0InfAut_wedge_T4_eq_zero_iff {f g : BoolANF (Fin 8)} (hf : f ∈ T4) (hg : g ∈ T4) :
    wedge (swap0InfAut f) (swap0InfAut g) = 0 ↔ wedge f g = 0 := by
  rw [wedge_eq_zero_iff_mul_mem_degLe_three (mulTargetSpace_le_homogSpace 4 (swap0InfAut_mem_T4 hf))
      (mulTargetSpace_le_homogSpace 4 (swap0InfAut_mem_T4 hg)),
    wedge_eq_zero_iff_mul_mem_degLe_three (mulTargetSpace_le_homogSpace 4 hf)
      (mulTargetSpace_le_homogSpace 4 hg), ← map_mul]
  exact ⟨fun h ↦ by simpa [swap0InfAut_invol] using swap0InfAut_mem_degLe h, swap0InfAut_mem_degLe⟩

/-- `swap1InfAut` preserves vanishing of wedges on `T4`. -/
theorem swap1InfAut_wedge_T4_eq_zero_iff {f g : BoolANF (Fin 8)} (hf : f ∈ T4) (hg : g ∈ T4) :
    wedge (swap1InfAut f) (swap1InfAut g) = 0 ↔ wedge f g = 0 := by
  rw [wedge_eq_zero_iff_mul_mem_degLe_three (mulTargetSpace_le_homogSpace 4 (swap1InfAut_mem_T4 hf))
      (mulTargetSpace_le_homogSpace 4 (swap1InfAut_mem_T4 hg)),
    wedge_eq_zero_iff_mul_mem_degLe_three (mulTargetSpace_le_homogSpace 4 hf)
      (mulTargetSpace_le_homogSpace 4 hg), ← map_mul]
  exact ⟨fun h ↦ by simpa [swap1InfAut_invol] using swap1InfAut_mem_degLe h, swap1InfAut_mem_degLe⟩

/-- Explicit `{a_i, b_j}` coefficient of `targetForm c`. -/
theorem targetForm_coeff_ab (c : Fin 7 → ZMod 2) (i j : Fin 4) :
    (targetForm c).coeff ({⟨i.1, by omega⟩, ⟨4 + j.1, by omega⟩} : Finset (Fin 8)) =
      c ⟨i.1 + j.1, by omega⟩ := by
  have hne : (⟨i.1, by omega⟩ : Fin 8) ≠ ⟨4 + j.1, by omega⟩ := by
    intro h; have := congr_arg Fin.val h; dsimp at this; omega
  have hM := altMatrix_targetForm_ab c i j
  simp only [altMatrix_apply, hne, ↓reduceIte] at hM
  exact hM

/-- Explicit `{a_i, a_{i'}}` coefficient of `targetForm c` vanishes. -/
theorem targetForm_coeff_aa (c : Fin 7 → ZMod 2) {i i' : Fin 4} (h : i ≠ i') :
    (targetForm c).coeff ({⟨i.1, by omega⟩, ⟨i'.1, by omega⟩} : Finset (Fin 8)) = 0 := by
  have hne : (⟨i.1, by omega⟩ : Fin 8) ≠ ⟨i'.1, by omega⟩ :=
    fun heq ↦ h (Fin.ext (congr_arg (Fin.val (n := 8)) heq))
  have hM := altMatrix_targetForm_aa c i i'
  simp only [altMatrix_apply, hne, ↓reduceIte] at hM
  exact hM

/-- Explicit `{b_j, b_{j'}}` coefficient of `targetForm c` vanishes. -/
theorem targetForm_coeff_bb (c : Fin 7 → ZMod 2) {j j' : Fin 4} (h : j ≠ j') :
    (targetForm c).coeff ({⟨4 + j.1, by omega⟩, ⟨4 + j'.1, by omega⟩} : Finset (Fin 8)) = 0 := by
  have hne : (⟨4 + j.1, by omega⟩ : Fin 8) ≠ ⟨4 + j'.1, by omega⟩ := by
    intro heq; apply h; apply Fin.ext; have := congr_arg Fin.val heq; dsimp at this; omega
  have hM := altMatrix_targetForm_bb c j j'
  simp only [altMatrix_apply, hne, ↓reduceIte] at hM
  exact hM

/-- Explicit `{a_i, a_j, b_k, b_l}` quartic coefficient formula for `wedge (targetForm c)
(targetForm d)` (shared across Sections 6, 7, and 8). -/
theorem wedge_targetForm_coeff_aabb (c d : Fin 7 → ZMod 2)
    {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l) :
    (wedge (targetForm c) (targetForm d)).coeff
      ({⟨i.1, by omega⟩, ⟨j.1, by omega⟩, ⟨4 + k.1, by omega⟩, ⟨4 + l.1, by omega⟩} :
        Finset (Fin 8)) =
      c ⟨i.1 + k.1, by omega⟩ * d ⟨j.1 + l.1, by omega⟩ +
      c ⟨j.1 + l.1, by omega⟩ * d ⟨i.1 + k.1, by omega⟩ +
      c ⟨i.1 + l.1, by omega⟩ * d ⟨j.1 + k.1, by omega⟩ +
      c ⟨j.1 + k.1, by omega⟩ * d ⟨i.1 + l.1, by omega⟩ := by
  let ai : Fin 8 := ⟨i.1, by omega⟩
  let aj : Fin 8 := ⟨j.1, by omega⟩
  let bk : Fin 8 := ⟨4 + k.1, by omega⟩
  let bl : Fin 8 := ⟨4 + l.1, by omega⟩
  let S : Finset (Fin 8) := {ai, aj, bk, bl}
  have hij8 : ai ≠ aj := fun h ↦ hij (Fin.ext (by simpa [ai, aj] using congr_arg Fin.val h))
  have hkl8 : bk ≠ bl := fun h ↦ hkl (Fin.ext (by
    have := congr_arg Fin.val h; dsimp [bk, bl] at this; omega))
  have haibk : ai ≠ bk := fun h ↦ by have := congr_arg Fin.val h; dsimp [ai, bk] at this; omega
  have haibl : ai ≠ bl := fun h ↦ by have := congr_arg Fin.val h; dsimp [ai, bl] at this; omega
  have hajbk : aj ≠ bk := fun h ↦ by have := congr_arg Fin.val h; dsimp [aj, bk] at this; omega
  have hajbl : aj ≠ bl := fun h ↦ by have := congr_arg Fin.val h; dsimp [aj, bl] at this; omega
  let T1 : Finset (Fin 8) := {ai, bk}
  let T2 : Finset (Fin 8) := {aj, bl}
  let T3 : Finset (Fin 8) := {ai, bl}
  let T4' : Finset (Fin 8) := {aj, bk}
  let P : Finset (Finset (Fin 8)) := {T1, T2, T3, T4'}
  have hPsub : P ⊆ S.powerset := by
    intro T hT
    rw [Finset.mem_powerset]
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl <;>
      intro x hx <;>
      simp only [T1, T2, T3, T4', S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢ <;>
      tauto
  rw [wedge_coeff, ← Finset.sum_subset hPsub]
  · have h12 : T1 ≠ T2 := fun h ↦ by
      have : ai ∈ T2 := h ▸ Finset.mem_insert_self _ _
      simp [T2, hij8, haibl] at this
    have h13 : T1 ≠ T3 := fun h ↦ by
      have : bk ∈ T3 := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp [T3, haibk.symm, hkl8] at this
    have h14 : T1 ≠ T4' := fun h ↦ by
      have : ai ∈ T4' := h ▸ Finset.mem_insert_self _ _
      simp [T4', hij8, haibk] at this
    have h23 : T2 ≠ T3 := fun h ↦ by
      have : aj ∈ T3 := h ▸ Finset.mem_insert_self _ _
      simp [T3, hij8.symm, hajbl] at this
    have h24 : T2 ≠ T4' := fun h ↦ by
      have : bl ∈ T4' := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp [T4', hajbl.symm, hkl8.symm] at this
    have h34 : T3 ≠ T4' := fun h ↦ by
      have : ai ∈ T4' := h ▸ Finset.mem_insert_self _ _
      simp [T4', hij8, haibk] at this
    have hs1 : S \ T1 = T2 := by
      ext x; simp only [S, T1, T2, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩ <;> simp_all
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), by simp [hij8.symm, hajbk]⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [haibl.symm, hkl8.symm]⟩
    have hs2 : S \ T2 = T1 := by
      ext x; simp only [S, T1, T2, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩ <;> simp_all
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by simp [hij8, haibl]⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [hajbk.symm, hkl8]⟩
    have hs3 : S \ T3 = T4' := by
      ext x; simp only [S, T3, T4', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩ <;> simp_all
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), by simp [hij8.symm, hajbl]⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [haibk.symm, hkl8]⟩
    have hs4 : S \ T4' = T3 := by
      ext x; simp only [S, T3, T4', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩ <;> simp_all
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by simp [hij8, haibk]⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [hajbl.symm, hkl8.symm]⟩
    change ∑ T ∈ P, (targetForm c).coeff T * (targetForm d).coeff (S \ T) = _
    simp only [P, Finset.sum_insert (by simp [h12, h13, h14] : T1 ∉ ({T2, T3, T4'} : Finset _)),
      Finset.sum_insert (by simp [h23, h24] : T2 ∉ ({T3, T4'} : Finset _)),
      Finset.sum_insert (by simp [h34] : T3 ∉ ({T4'} : Finset _)),
      Finset.sum_singleton, hs1, hs2, hs3, hs4]
    simp only [T1, T2, T3, T4', ai, aj, bk, bl, targetForm_coeff_ab]
    abel
  · intro T hTpow hTnot
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hTpow
    by_cases hcard : T.card = 2
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
      have hx : x ∈ S := hTsub (Finset.mem_insert_self _ _)
      have hy : y ∈ S := hTsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
      have hnotP : ∀ U, U ∈ P → ({x, y} : Finset (Fin 8)) ≠ U :=
        fun U hU heq ↦ hTnot (heq ▸ hU)
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact absurd rfl hxy
      · rw [targetForm_coeff_aa c hij, zero_mul]
      · exact absurd rfl (hnotP T1 (by simp [P]))
      · exact absurd rfl (hnotP T3 (by simp [P]))
      · rw [Finset.pair_comm, targetForm_coeff_aa c hij, zero_mul]
      · exact absurd rfl hxy
      · exact absurd rfl (hnotP T4' (by simp [P]))
      · exact absurd rfl (hnotP T2 (by simp [P]))
      · exact absurd (Finset.pair_comm _ _) (hnotP T1 (by simp [P]))
      · exact absurd (Finset.pair_comm _ _) (hnotP T4' (by simp [P]))
      · exact absurd rfl hxy
      · rw [targetForm_coeff_bb c hkl, zero_mul]
      · exact absurd (Finset.pair_comm _ _) (hnotP T3 (by simp [P]))
      · exact absurd (Finset.pair_comm _ _) (hnotP T2 (by simp [P]))
      · rw [Finset.pair_comm, targetForm_coeff_bb c hkl, zero_mul]
      · exact absurd rfl hxy
    · rw [(mem_homogSpace_iff.mp (targetForm_mem_homogSpace c)) T hcard, zero_mul]

/-- Any `F₂ ∈ T4 \ R4` with `wedge F₂ r_0 = 0` must equal `E_1` or `E_0 + E_1`. -/
theorem wedge_T4_r0_eq_zero {F₂ : BoolANF (Fin 8)} (hT : F₂ ∈ T4) (hnotR : F₂ ∉ R4)
    (hw : wedge F₂ r0 = 0) : F₂ = E4 1 ∨ F₂ = E4 0 + E4 1 := by
  rcases mem_T4_iff.mp hT with ⟨c, rfl⟩
  rw [r0_eq_targetForm] at hw
  have heq : ∀ {j l : Fin 4}, (0 : Fin 4) ≠ j → (0 : Fin 4) ≠ l → c ⟨j.1 + l.1, by omega⟩ = 0 := by
    intro j l hj hl
    have hcoeff := congr_arg
      (fun f : BoolANF (Fin 8) ↦
        f.coeff ({⟨(0 : Fin 4).1, by omega⟩, ⟨j.1, by omega⟩,
          ⟨4 + (0 : Fin 4).1, by omega⟩, ⟨4 + l.1, by omega⟩} : Finset (Fin 8))) hw
    rw [wedge_targetForm_coeff_aabb c r0Vec hj hl, zero_coeff] at hcoeff
    have hd0 : r0Vec 0 = 1 := rfl
    have hdj : r0Vec ⟨j.1, by omega⟩ = 0 := by
      have : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h.symm)
      fin_cases j <;> simp_all [r0Vec_apply]
    have hdl : r0Vec ⟨l.1, by omega⟩ = 0 := by
      have : l.1 ≠ 0 := fun h ↦ hl (Fin.ext h.symm)
      fin_cases l <;> simp_all [r0Vec_apply]
    have hdjl : r0Vec ⟨j.1 + l.1, by omega⟩ = 0 := by
      fin_cases j <;> fin_cases l <;> simp_all [r0Vec_apply]
    simpa [hd0, hdj, hdl, hdjl] using hcoeff
  have hc2 : c 2 = 0 := heq (j := 1) (l := 1) (by decide) (by decide)
  have hc3 : c 3 = 0 := heq (j := 1) (l := 2) (by decide) (by decide)
  have hc4 : c 4 = 0 := heq (j := 2) (l := 2) (by decide) (by decide)
  have hc5 : c 5 = 0 := heq (j := 2) (l := 3) (by decide) (by decide)
  have hc6 : c 6 = 0 := heq (j := 3) (l := 3) (by decide) (by decide)
  have hform : targetForm c = c 0 • E4 0 + c 1 • E4 1 := by
    rw [targetForm_eq_sum, Fin.sum_univ_seven]
    simp [hc2, hc3, hc4, hc5, hc6]
  rcases zmod2_eq_zero_or_one (c 1) with h1 | h1
  · exfalso; apply hnotR
    rw [hform, h1, zero_smul, add_zero, ← r0_eq_E4_zero]
    exact Submodule.smul_mem _ _ r0_mem_R4
  · rcases zmod2_eq_zero_or_one (c 0) with h0 | h0
    · left; simpa [h0, h1] using hform
    · right; simpa [h0, h1] using hform

/-- For `F₂ ∈ T4 \ R4` and nonzero `D ∈ R4`, `wedge F₂ D = 0` forces `D ∈ {r_0, r_1, r_∞}`. -/
theorem wedge_T4_R4_eq_zero {F₂ D : BoolANF (Fin 8)} (hT : F₂ ∈ T4) (hnotR : F₂ ∉ R4)
    (hD : D ∈ R4) (hD0 : D ≠ 0) (hw : wedge F₂ D = 0) :
    D = r0 ∨ D = r1 ∨ D = rInf := by
  have hno_0Inf : ∀ {G : BoolANF (Fin 8)}, G ∈ T4 → G ∉ R4 → wedge G (r0 + rInf) ≠ 0 := by
    intro G hGT hGnot hGw
    rcases mem_T4_iff.mp hGT with ⟨c, rfl⟩
    let d : Fin 7 → ZMod 2 := ![1, 0, 0, 0, 0, 0, 1]
    have hd_eq : r0 + rInf = targetForm d := by
      rw [r0_eq_targetForm, rInf_eq_targetForm, ← targetForm_add]
      congr 1; funext s; fin_cases s <;> decide
    rw [hd_eq] at hGw
    have hcoeff : ∀ (i j k l : Fin 4), i ≠ j → k ≠ l →
        c ⟨i.1 + k.1, by omega⟩ * d ⟨j.1 + l.1, by omega⟩ +
        c ⟨j.1 + l.1, by omega⟩ * d ⟨i.1 + k.1, by omega⟩ +
        c ⟨i.1 + l.1, by omega⟩ * d ⟨j.1 + k.1, by omega⟩ +
        c ⟨j.1 + k.1, by omega⟩ * d ⟨i.1 + l.1, by omega⟩ = 0 := by
      intro i j k l hij hkl
      have := congr_arg
        (fun f : BoolANF (Fin 8) ↦
          f.coeff ({⟨i.1, by omega⟩, ⟨j.1, by omega⟩, ⟨4 + k.1, by omega⟩, ⟨4 + l.1, by omega⟩} :
            Finset (Fin 8))) hGw
      rwa [wedge_targetForm_coeff_aabb c d hij hkl, zero_coeff] at this
    have hc2 : c 2 = 0 := by simpa [d] using hcoeff 0 1 0 1 (by decide) (by decide)
    have hc3 : c 3 = 0 := by simpa [d] using hcoeff 0 1 0 2 (by decide) (by decide)
    have hc4 : c 4 = 0 := by simpa [d] using hcoeff 0 2 0 2 (by decide) (by decide)
    have hc5 : c 5 = 0 := by simpa [d] using hcoeff 0 2 0 3 (by decide) (by decide)
    have hc1 : c 1 = 0 := by simpa [d] using hcoeff 1 3 0 3 (by decide) (by decide)
    apply hGnot
    have hform : targetForm c = c 0 • r0 + c 6 • rInf := by
      rw [targetForm_eq_sum, Fin.sum_univ_seven, r0_eq_E4_zero, rInf_eq_E4_six]
      simp [hc1, hc2, hc3, hc4, hc5]
    rw [hform]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ r0_mem_R4)
      (Submodule.smul_mem _ _ rInf_mem_R4)
  have hno_all : ∀ {G : BoolANF (Fin 8)}, G ∈ T4 → G ∉ R4 → wedge G (r0 + r1 + rInf) ≠ 0 := by
    intro G hGT hGnot hGw
    rcases mem_T4_iff.mp hGT with ⟨c, rfl⟩
    let d : Fin 7 → ZMod 2 := ![0, 1, 1, 1, 1, 1, 0]
    have hd_eq : r0 + r1 + rInf = targetForm d := by
      rw [r0_eq_targetForm, r1_eq_targetForm, rInf_eq_targetForm, ← targetForm_add,
        ← targetForm_add]
      congr 1; funext s; fin_cases s <;> decide
    rw [hd_eq] at hGw
    have hcoeff : ∀ (i j k l : Fin 4), i ≠ j → k ≠ l →
        c ⟨i.1 + k.1, by omega⟩ * d ⟨j.1 + l.1, by omega⟩ +
        c ⟨j.1 + l.1, by omega⟩ * d ⟨i.1 + k.1, by omega⟩ +
        c ⟨i.1 + l.1, by omega⟩ * d ⟨j.1 + k.1, by omega⟩ +
        c ⟨j.1 + k.1, by omega⟩ * d ⟨i.1 + l.1, by omega⟩ = 0 := by
      intro i j k l hij hkl
      have := congr_arg
        (fun f : BoolANF (Fin 8) ↦
          f.coeff ({⟨i.1, by omega⟩, ⟨j.1, by omega⟩, ⟨4 + k.1, by omega⟩, ⟨4 + l.1, by omega⟩} :
            Finset (Fin 8))) hGw
      rwa [wedge_targetForm_coeff_aabb c d hij hkl, zero_coeff] at this
    have hzadd : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    have hc0 : c 0 = 0 := by
      have h := hcoeff 0 1 0 1 (by decide) (by decide)
      have h2 : c 1 + c 1 = 0 := by
        rcases zmod2_eq_zero_or_one (c 1) with h' | h' <;> rw [h'] <;> decide
      have h' : c 0 + (c 1 + c 1) = 0 := by simpa [d, add_assoc] using h
      simpa [h2] using h'
    have hc6 : c 6 = 0 := by
      have h := hcoeff 2 3 2 3 (by decide) (by decide)
      have h2 : c 5 + c 5 = 0 := by
        rcases zmod2_eq_zero_or_one (c 5) with h' | h' <;> rw [h'] <;> decide
      have h' : c 6 + (c 5 + c 5) = 0 := by
        simpa [d, add_assoc, add_comm, add_left_comm] using h
      simpa [h2] using h'
    have hc12 : c 1 = c 2 := by
      have h := hcoeff 0 1 0 2 (by decide) (by decide)
      have h' : c 1 + c 2 = 0 := by simpa [d, hc0, add_comm] using h
      exact hzadd _ _ h'
    have hc13 : c 1 = c 3 := by
      have h := hcoeff 0 1 0 3 (by decide) (by decide)
      have h' : c 1 + c 3 = 0 := by simpa [d, hc0, add_comm] using h
      exact hzadd _ _ h'
    have hc35 : c 3 = c 5 := by
      have h := hcoeff 0 3 2 3 (by decide) (by decide)
      have h' : c 3 + c 5 = 0 := by simpa [d, hc6, add_comm] using h
      exact hzadd _ _ h'
    have hc45 : c 4 = c 5 := by
      have h := hcoeff 1 3 2 3 (by decide) (by decide)
      have h' : c 4 + c 5 = 0 := by simpa [d, hc6, add_comm] using h
      exact hzadd _ _ h'
    have hc15 : c 1 = c 5 := hc13.trans hc35
    apply hGnot
    have hform : targetForm c = c 1 • (r0 + r1 + rInf) := by
      rw [hd_eq, ← targetForm_smul]
      congr 1; funext s; fin_cases s <;> simp [d, hc0, hc6, ← hc12, ← hc13, ← hc15, hc45]
    rw [hform]
    exact Submodule.smul_mem _ _
      (Submodule.add_mem _ (Submodule.add_mem _ r0_mem_R4 r1_mem_R4) rInf_mem_R4)
  rcases mem_R4_iff.mp hD with ⟨a0, a1, ai, rfl⟩
  rcases zmod2_eq_zero_or_one a0 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one a1 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one ai with rfl | rfl
  · exact absurd (by simp) hD0
  · exact Or.inr (Or.inr (by simp))
  · exact Or.inr (Or.inl (by simp))
  · exfalso
    have hw' : wedge (swap01Aut F₂) (r0 + rInf) = 0 := by
      have hR : swap01Aut ((0 : ZMod 2) • r0 + (1 : ZMod 2) • r1 + (1 : ZMod 2) • rInf) =
          r0 + rInf := by
        simp [swap01Aut_r1, swap01Aut_rInf]
      rw [← hR]
      exact (swap01Aut_wedge_T4_eq_zero_iff hT (R4_le_T4 hD)).mpr hw
    have hnotR' : swap01Aut F₂ ∉ R4 := fun h ↦
      hnotR (by simpa [swap01Aut_invol] using swap01Aut_mem_R4 h)
    exact hno_0Inf (swap01Aut_mem_T4 hT) hnotR' hw'
  · exact Or.inl (by simp)
  · exfalso
    have hD' : (1 : ZMod 2) • r0 + (0 : ZMod 2) • r1 + (1 : ZMod 2) • rInf = r0 + rInf := by simp
    rw [hD'] at hw
    exact hno_0Inf hT hnotR hw
  · exfalso
    have hw' : wedge (swap1InfAut F₂) (r0 + rInf) = 0 := by
      have hR : swap1InfAut ((1 : ZMod 2) • r0 + (1 : ZMod 2) • r1 + (0 : ZMod 2) • rInf) =
          r0 + rInf := by
        simp [swap1InfAut_r0, swap1InfAut_r1]
      rw [← hR]
      exact (swap1InfAut_wedge_T4_eq_zero_iff hT (R4_le_T4 hD)).mpr hw
    have hnotR' : swap1InfAut F₂ ∉ R4 := fun h ↦
      hnotR (by simpa [swap1InfAut_invol] using swap1InfAut_mem_R4 h)
    exact hno_0Inf (swap1InfAut_mem_T4 hT) hnotR' hw'
  · exfalso
    have hD' : (1 : ZMod 2) • r0 + (1 : ZMod 2) • r1 + (1 : ZMod 2) • rInf = r0 + r1 + rInf := by
      simp
    rw [hD'] at hw
    exact hno_all hT hnotR hw

/-- The top 6-form `r_0 ∧ r_1 ∧ r_∞` is nonzero (coefficient of `{0, 4, 1, 5, 3, 7}` is `1`). -/
theorem wedge_r0_r1_rInf_ne_zero : wedge (wedge r0 r1) rInf ≠ 0 := by
  intro h0
  have hS := congr_arg (fun f : BoolANF (Fin 8) ↦ f.coeff ({0, 4, 1, 5, 3, 7} : Finset (Fin 8))) h0
  rw [zero_coeff, wedge_coeff] at hS
  have hcoeff_rInf : ∀ T : Finset (Fin 8), rInf.coeff T = if T = {3, 7} then 1 else 0 := fun T ↦ by
    rw [rInf_eq_mul, a4_eq_var, b4_eq_var, ← monomial_pair_eq_var_mul_var]
    exact monomial_coeff _ _
  have hcoeff_r0 : ∀ T : Finset (Fin 8), r0.coeff T = if T = {0, 4} then 1 else 0 := fun T ↦ by
    rw [r0_eq_mul, a4_eq_var, b4_eq_var, ← monomial_pair_eq_var_mul_var]
    exact monomial_coeff _ _
  rw [Finset.sum_eq_single ({0, 4, 1, 5} : Finset (Fin 8))] at hS
  · have hsdiff : ({0, 4, 1, 5, 3, 7} : Finset (Fin 8)) \ {0, 4, 1, 5} = {3, 7} := by decide
    rw [hsdiff, hcoeff_rInf, ite_eq_left rfl, mul_one, wedge_coeff,
      Finset.sum_eq_single ({0, 4} : Finset (Fin 8))] at hS
    · have hsdiff2 : ({0, 4, 1, 5} : Finset (Fin 8)) \ {0, 4} = {1, 5} := by decide
      rw [hsdiff2, hcoeff_r0, ite_eq_left rfl, one_mul, r1_eq_targetForm] at hS
      have h15 : (targetForm r1Vec).coeff ({1, 5} : Finset (Fin 8)) = 1 :=
        targetForm_coeff_ab r1Vec 1 1
      rw [h15] at hS
      exact absurd hS (by decide)
    · intro T _ hT; rw [hcoeff_r0, ite_eq_right hT, zero_mul]
    · intro hnot; exact absurd (by decide : ({0, 4} : Finset (Fin 8)) ∈
        ({0, 4, 1, 5} : Finset (Fin 8)).powerset) hnot
  · intro T hTpow hTne
    have hne37 : ({0, 4, 1, 5, 3, 7} : Finset (Fin 8)) \ T ≠ {3, 7} := by
      intro heq
      apply hTne
      have hTsub : T ⊆ ({0, 4, 1, 5, 3, 7} : Finset (Fin 8)) := Finset.mem_powerset.mp hTpow
      ext x
      have hx_sdiff := Finset.ext_iff.mp heq x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx_sdiff ⊢
      by_cases hxT : x ∈ T
      · have hxS := hTsub hxT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
        have hnot37 : ¬ (x = 3 ∨ x = 7) := fun h37 ↦ (hx_sdiff.mpr h37).2 hxT
        constructor
        · intro _
          rcases hxS with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact absurd (Or.inl rfl) hnot37
          · exact absurd (Or.inr rfl) hnot37
        · intro _; exact hxT
      · constructor
        · intro h; exact absurd h hxT
        · intro h
          have hSmem : x = 0 ∨ x = 4 ∨ x = 1 ∨ x = 5 ∨ x = 3 ∨ x = 7 := by
            rcases h with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          have h37 : x = 3 ∨ x = 7 := hx_sdiff.mp ⟨hSmem, hxT⟩
          rcases h with rfl | rfl | rfl | rfl <;> rcases h37 with h' | h' <;>
            exact absurd h' (by decide)
    rw [hcoeff_rInf, ite_eq_right hne37, mul_zero]
  · intro hnot; exact absurd (by decide : ({0, 4, 1, 5} : Finset (Fin 8)) ∈
      ({0, 4, 1, 5, 3, 7} : Finset (Fin 8)).powerset) hnot

/-- If `Q, C, D ∈ R4` with `wedge Q C ≠ 0` and `wedge (wedge Q C) D = 0`, then
`D ∈ span {Q, C}`. -/
theorem mem_span_pair_R4_of_wedge_wedge_eq_zero {Q C D : BoolANF (Fin 8)}
    (hQ : Q ∈ R4) (hC : C ∈ R4) (hD : D ∈ R4) (hQC : wedge Q C ≠ 0)
    (hQCD : wedge (wedge Q C) D = 0) :
    D ∈ Submodule.span (ZMod 2) {Q, C} := by
  by_contra hnot
  have hR_le : R4 ≤ Submodule.span (ZMod 2) {Q, C, D} := by
    let S3 := Submodule.span (ZMod 2) ({Q, C, D} : Set (BoolANF (Fin 8)))
    have hS3_le : S3 ≤ R4 := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl) <;> assumption
    have hQ0 : Q ≠ 0 := fun h ↦ hQC (by simp [h])
    have hC_not : C ∉ Submodule.span (ZMod 2) {Q} := by
      intro hc
      rw [Submodule.mem_span_singleton] at hc
      obtain ⟨a, rfl⟩ := hc
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · exact hQC (by simp)
      · exact hQC (by simpa using (wedge_R4_eq_zero_iff hQ hQ).mpr (Or.inr (Or.inr rfl)))
    have hdim2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({Q, C} : Set _)) = 2 := by
      have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({Q} : Set _)) = 1 :=
        finrank_span_singleton hQ0
      have hlt : Submodule.span (ZMod 2) ({Q} : Set _) < Submodule.span (ZMod 2) ({Q, C} : Set _) :=
        lt_of_le_of_ne (Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
          fun heq ↦ hC_not (heq ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      have hgt := Submodule.finrank_lt_finrank_of_lt hlt
      have hle2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({Q, C} : Set _)) ≤ 2 := by
        classical
        calc Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({Q, C} : Set (BoolANF (Fin 8))))
            ≤ ({Q, C} : Finset (BoolANF (Fin 8))).card := by
              simpa [Finset.coe_insert, Finset.coe_singleton] using
                finrank_span_le_card (R := ZMod 2) ({Q, C} : Set (BoolANF (Fin 8)))
          _ ≤ 2 := Finset.card_le_two
      omega
    have hsub23 : ({Q, C} : Set (BoolANF (Fin 8))) ⊆ {Q, C, D} := by
      rintro x (rfl | rfl)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    have hlt3 : Submodule.span (ZMod 2) ({Q, C} : Set _) < S3 :=
      lt_of_le_of_ne (Submodule.span_mono hsub23)
        fun heq ↦ hnot (heq ▸ Submodule.subset_span (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ rfl)))
    have hdim3 : 3 ≤ Module.finrank (ZMod 2) S3 := by
      have := Submodule.finrank_lt_finrank_of_lt hlt3; omega
    have hdimR4 : Module.finrank (ZMod 2) R4 ≤ 3 := by
      classical
      rw [R4_eq_span]
      calc Module.finrank (ZMod 2)
            (Submodule.span (ZMod 2) ({r0, r1, rInf} : Set (BoolANF (Fin 8))))
          ≤ ({r0, r1, rInf} : Finset (BoolANF (Fin 8))).card := by
            simpa [Finset.coe_insert, Finset.coe_singleton] using
              finrank_span_le_card (R := ZMod 2) ({r0, r1, rInf} : Set (BoolANF (Fin 8)))
        _ ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    exact (Submodule.eq_of_le_of_finrank_le hS3_le (by omega)).symm.le
  have hex : ∀ x ∈ R4, ∃ a b c : ZMod 2, x = a • Q + b • C + c • D := fun x hx ↦ by
    have hx' : x ∈ Submodule.span (ZMod 2) ({Q, C, D} : Set _) := hR_le hx
    refine Submodule.span_induction ?_ ⟨0, 0, 0, by simp⟩ ?_ ?_ hx'
    · rintro _ (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
    · rintro _ _ _ _ ⟨a1, b1, c1, rfl⟩ ⟨a2, b2, c2, rfl⟩
      exact ⟨a1 + a2, b1 + b2, c1 + c2, by simp only [add_smul]; abel⟩
    · rintro t _ _ ⟨a1, b1, c1, rfl⟩
      exact ⟨t * a1, t * b1, t * c1, by simp only [smul_add, smul_smul]⟩
  obtain ⟨a0, b0, c0, hr0⟩ := hex r0 r0_mem_R4
  obtain ⟨a1, b1, c1, hr1⟩ := hex r1 r1_mem_R4
  obtain ⟨ai, bi, ci, hri⟩ := hex rInf rInf_mem_R4
  have hQ0' : Q.coeff ∅ = 0 :=
    (mem_homogSpace_iff.mp (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hQ))) ∅ (by decide)
  have hC0' : C.coeff ∅ = 0 :=
    (mem_homogSpace_iff.mp (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hC))) ∅ (by decide)
  have hD0' : D.coeff ∅ = 0 :=
    (mem_homogSpace_iff.mp (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hD))) ∅ (by decide)
  have hQQ : wedge Q Q = 0 := wedge_self_eq_zero hQ0'
  have hCC : wedge C C = 0 := wedge_self_eq_zero hC0'
  have hDD : wedge D D = 0 := wedge_self_eq_zero hD0'
  have htriple_zero : ∀ X Y Z : BoolANF (Fin 8),
      X ∈ ({Q, C, D} : Set _) → Y ∈ ({Q, C, D} : Set _) → Z ∈ ({Q, C, D} : Set _) →
      wedge (wedge X Y) Z = 0 := by
    have hself : ∀ A : BoolANF (Fin 8), A ∈ ({Q, C, D} : Set _) → wedge A A = 0 := by
      intro A hA
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
      rcases hA with rfl | rfl | rfl
      · exact hQQ
      · exact hCC
      · exact hDD
    have h1 : wedge (wedge C Q) D = 0 := by rw [wedge_comm C Q]; exact hQCD
    have h2 : wedge (wedge Q D) C = 0 := by
      rw [wedge_assoc, wedge_comm D C, ← wedge_assoc]; exact hQCD
    have h3 : wedge (wedge D Q) C = 0 := by rw [wedge_comm D Q]; exact h2
    have h4 : wedge (wedge C D) Q = 0 := by
      rw [wedge_assoc, wedge_comm D Q, ← wedge_assoc]; exact h1
    have h5 : wedge (wedge D C) Q = 0 := by rw [wedge_comm D C]; exact h4
    intro X Y Z hX hY hZ
    by_cases hXY : X = Y
    · rw [hXY, hself Y hY, map_zero, LinearMap.zero_apply]
    · by_cases hYZ : Y = Z
      · rw [hYZ, wedge_assoc, hself Z hZ, map_zero]
      · by_cases hXZ : X = Z
        · rw [hXZ, wedge_comm Z Y, wedge_assoc, hself Z hZ, map_zero]
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY hZ
          rcases hX with hX | hX | hX <;> rcases hY with hY | hY | hY <;>
            rcases hZ with hZ | hZ | hZ
          all_goals subst hX; subst hY; subst hZ
          all_goals first
            | contradiction
            | exact hQCD | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
  apply wedge_r0_r1_rInf_ne_zero
  rw [hr0, hr1, hri]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  have h000 : wedge (wedge Q Q) Q = 0 := htriple_zero Q Q Q (by simp) (by simp) (by simp)
  have h001 : wedge (wedge Q Q) C = 0 := htriple_zero Q Q C (by simp) (by simp) (by simp)
  have h002 : wedge (wedge Q Q) D = 0 := htriple_zero Q Q D (by simp) (by simp) (by simp)
  have h010 : wedge (wedge Q C) Q = 0 := htriple_zero Q C Q (by simp) (by simp) (by simp)
  have h011 : wedge (wedge Q C) C = 0 := htriple_zero Q C C (by simp) (by simp) (by simp)
  have h012 : wedge (wedge Q C) D = 0 := htriple_zero Q C D (by simp) (by simp) (by simp)
  have h020 : wedge (wedge Q D) Q = 0 := htriple_zero Q D Q (by simp) (by simp) (by simp)
  have h021 : wedge (wedge Q D) C = 0 := htriple_zero Q D C (by simp) (by simp) (by simp)
  have h022 : wedge (wedge Q D) D = 0 := htriple_zero Q D D (by simp) (by simp) (by simp)
  have h100 : wedge (wedge C Q) Q = 0 := htriple_zero C Q Q (by simp) (by simp) (by simp)
  have h101 : wedge (wedge C Q) C = 0 := htriple_zero C Q C (by simp) (by simp) (by simp)
  have h102 : wedge (wedge C Q) D = 0 := htriple_zero C Q D (by simp) (by simp) (by simp)
  have h110 : wedge (wedge C C) Q = 0 := htriple_zero C C Q (by simp) (by simp) (by simp)
  have h111 : wedge (wedge C C) C = 0 := htriple_zero C C C (by simp) (by simp) (by simp)
  have h112 : wedge (wedge C C) D = 0 := htriple_zero C C D (by simp) (by simp) (by simp)
  have h120 : wedge (wedge C D) Q = 0 := htriple_zero C D Q (by simp) (by simp) (by simp)
  have h121 : wedge (wedge C D) C = 0 := htriple_zero C D C (by simp) (by simp) (by simp)
  have h122 : wedge (wedge C D) D = 0 := htriple_zero C D D (by simp) (by simp) (by simp)
  have h200 : wedge (wedge D Q) Q = 0 := htriple_zero D Q Q (by simp) (by simp) (by simp)
  have h201 : wedge (wedge D Q) C = 0 := htriple_zero D Q C (by simp) (by simp) (by simp)
  have h202 : wedge (wedge D Q) D = 0 := htriple_zero D Q D (by simp) (by simp) (by simp)
  have h210 : wedge (wedge D C) Q = 0 := htriple_zero D C Q (by simp) (by simp) (by simp)
  have h211 : wedge (wedge D C) C = 0 := htriple_zero D C C (by simp) (by simp) (by simp)
  have h212 : wedge (wedge D C) D = 0 := htriple_zero D C D (by simp) (by simp) (by simp)
  have h220 : wedge (wedge D D) Q = 0 := htriple_zero D D Q (by simp) (by simp) (by simp)
  have h221 : wedge (wedge D D) C = 0 := htriple_zero D D C (by simp) (by simp) (by simp)
  have h222 : wedge (wedge D D) D = 0 := htriple_zero D D D (by simp) (by simp) (by simp)
  simp [h000, h001, h002, h010, h011, h012, h020, h021, h022,
    h100, h101, h102, h110, h111, h112, h120, h121, h122,
    h200, h201, h202, h210, h211, h212, h220, h221, h222]

end TargetWedgeAndSymmetry

/-! ## `(a_0, b_0)` slice evaluation formulas and the three-slice reduction lemma -/

section ThreeSliceReduction

/-- Complementary tail vector `Ā_6 = a_1 + a_2 + a_3` on `Fin 6`. -/
@[expose] def Abar6Vec : Fin 6 → ZMod 2 := ![1, 1, 1, 0, 0, 0]

/-- Complementary tail vector `B̄_6 = b_1 + b_2 + b_3` on `Fin 6`. -/
@[expose] def Bbar6Vec : Fin 6 → ZMod 2 := ![0, 0, 0, 1, 1, 1]

theorem Abar6Vec_apply (k : Fin 6) : Abar6Vec k = if k.1 < 3 then 1 else 0 := by
  fin_cases k <;> decide

theorem Bbar6Vec_apply (k : Fin 6) : Bbar6Vec k = if 3 ≤ k.1 then 1 else 0 := by
  fin_cases k <;> decide

/-- Complementary tail linear form `Ā_6 = var 0 + var 1 + var 2` in `BoolANF (Fin 6)`. -/
noncomputable def Abar6 : BoolANF (Fin 6) := linForm Abar6Vec

/-- Complementary tail linear form `B̄_6 = var 3 + var 4 + var 5` in `BoolANF (Fin 6)`. -/
noncomputable def Bbar6 : BoolANF (Fin 6) := linForm Bbar6Vec

/-- Restriction of a linear coefficient vector `v : Fin 8 → ZMod 2` to the 6 complementary
variables `(a_1, a_2, a_3, b_1, b_2, b_3)`. -/
@[expose] def tailVec (v : Fin 8 → ZMod 2) : Fin 6 → ZMod 2 := fun k ↦ v (tailIdx k)

theorem tailVec_apply (v : Fin 8 → ZMod 2) (k : Fin 6) : tailVec v k = v (tailIdx k) := by rfl

theorem Abar6_eq_linForm : Abar6 = linForm Abar6Vec := by rfl

theorem Bbar6_eq_linForm : Bbar6 = linForm Bbar6Vec := by rfl

theorem Abar6_eq : Abar6 = var (0 : Fin 6) + var 1 + var 2 := by
  rw [Abar6, linForm_eq_sum_var, Fin.sum_univ_six]; simp [Abar6Vec]

theorem Bbar6_eq : Bbar6 = var (3 : Fin 6) + var 4 + var 5 := by
  rw [Bbar6, linForm_eq_sum_var, Fin.sum_univ_six]; simp [Bbar6Vec]

/-- Explicit slice evaluation of `r_0 = a_0 b_0`. -/
theorem slice0_r0 (x₀ y₀ : Bool) :
    slice0 x₀ y₀ r0 = (if x₀ && y₀ then 1 else 0) := by
  rw [r0_eq_mul, map_mul, slice0_var_a0, slice0_var_b0]
  cases x₀ <;> cases y₀ <;> simp

/-- Explicit slice evaluation of `r_∞ = a_3 b_3`. -/
theorem slice0_rInf (x₀ y₀ : Bool) :
    slice0 x₀ y₀ rInf = var (2 : Fin 6) * var 5 := by
  rw [rInf_eq_mul, map_mul, a4_eq_var, b4_eq_var]
  have h1 : var (⟨(3 : Fin 4).1, by omega⟩ : Fin 8) = var (tailIdx 2) := rfl
  have h2 : var (⟨4 + (3 : Fin 4).1, by omega⟩ : Fin 8) = var (tailIdx 5) := rfl
  rw [h1, h2, slice0_var_tail, slice0_var_tail]

/-- Explicit slice evaluation of `r_1 = A(1) B(1)`. -/
theorem slice0_r1 (x₀ y₀ : Bool) :
    slice0 x₀ y₀ r1 =
      (if x₀ && y₀ then 1 else 0) + (if x₀ then Bbar6 else 0) +
      (if y₀ then Abar6 else 0) + Abar6 * Bbar6 := by
  have hA : linForm A1Vec = a4 0 + var (tailIdx 0) + var (tailIdx 1) + var (tailIdx 2) := by
    simp [linForm_A1Vec, a4_eq_var, tailIdx_apply]
  have hB : linForm B1Vec = b4 0 + var (tailIdx 3) + var (tailIdx 4) + var (tailIdx 5) := by
    simp [linForm_B1Vec, b4_eq_var, tailIdx_apply]
  rw [r1_eq_mul, hA, hB, map_mul, map_add, map_add, map_add, map_add, map_add, map_add,
    slice0_var_a0, slice0_var_b0, slice0_var_tail, slice0_var_tail, slice0_var_tail,
    slice0_var_tail, slice0_var_tail, slice0_var_tail, Abar6_eq, Bbar6_eq]
  cases x₀ <;> cases y₀ <;> first | (simp; done) | (simp; ring)

/-- Explicit slice evaluation of `E_1 = a_0 b_1 + a_1 b_0`. -/
theorem slice0_E4_1 (x₀ y₀ : Bool) :
    slice0 x₀ y₀ (E4 1) = (if x₀ then var (3 : Fin 6) else 0) + (if y₀ then var 0 else 0) := by
  have hE1 : E4 1 = a4 0 * var (tailIdx 3) + var (tailIdx 0) * b4 0 := by
    simp [E4_eq_sum, Fin.sum_univ_four, a4_eq_var, b4_eq_var, tailIdx_apply,
      monomial_pair_eq_var_mul_var]
  rw [hE1, map_add, map_mul, map_mul, slice0_var_a0, slice0_var_b0, slice0_var_tail,
    slice0_var_tail]
  cases x₀ <;> cases y₀ <;> simp

/-- Explicit slice evaluation of any linear form `linForm v`. -/
theorem slice0_linForm (x₀ y₀ : Bool) (v : Fin 8 → ZMod 2) :
    slice0 x₀ y₀ (linForm v) =
      (if x₀ then v 0 • (1 : BoolANF (Fin 6)) else 0) +
      (if y₀ then v 4 • (1 : BoolANF (Fin 6)) else 0) + linForm (tailVec v) := by
  rw [linForm_eq_sum_var, Fin.sum_univ_eight, map_add, map_add, map_add, map_add, map_add,
    map_add, map_add]
  simp only [map_smul]
  have h0 : var (0 : Fin 8) = a4 0 := by simp [a4_eq_var]
  have h4 : var (4 : Fin 8) = b4 0 := by simp [b4_eq_var]
  have ht0 : var (1 : Fin 8) = var (tailIdx 0) := rfl
  have ht1 : var (2 : Fin 8) = var (tailIdx 1) := rfl
  have ht2 : var (3 : Fin 8) = var (tailIdx 2) := rfl
  have ht3 : var (5 : Fin 8) = var (tailIdx 3) := rfl
  have ht4 : var (6 : Fin 8) = var (tailIdx 4) := rfl
  have ht5 : var (7 : Fin 8) = var (tailIdx 5) := rfl
  rw [h0, h4, ht0, ht1, ht2, ht3, ht4, ht5, slice0_var_a0, slice0_var_b0,
    slice0_var_tail, slice0_var_tail, slice0_var_tail, slice0_var_tail, slice0_var_tail,
    slice0_var_tail, linForm_eq_sum_var, Fin.sum_univ_six]
  simp only [tailVec, tailIdx_apply]
  cases x₀ <;> cases y₀ <;> first | (simp; done) | (simp; abel)

/-- Explicit slice evaluation of any affine function `a ∈ affSpace (Fin 8)`. -/
theorem slice0_mem_affSpace (x₀ y₀ : Bool) {a : BoolANF (Fin 8)} (ha : a ∈ affSpace (Fin 8)) :
    slice0 x₀ y₀ a =
      (a.coeff ∅ + (if x₀ then a.linVec 0 else 0) + (if y₀ then a.linVec 4 else 0)) •
        (1 : BoolANF (Fin 6)) + linForm (tailVec a.linVec) := by
  conv_lhs => rw [eq_const_add_linForm_of_mem_affSpace ha]
  rw [map_add, map_smul, map_one, slice0_linForm]
  cases x₀ <;> cases y₀ <;> simp [add_smul, add_assoc]

/-- For `F ∈ degLe (Fin 8) 2`, `c = c₀ • 1 + linForm L + r_0`, and any 3-element set
`S = {p, q, r}` not containing `{0, 4}`, `(F * c).coeff {p, q, r}` equals the wedge formula
`F.coeff {q, r} * L p + F.coeff {p, r} * L q + F.coeff {p, q} * L r`. -/
private theorem mul_coeff_triple_of_avoid_r0 {F : BoolANF (Fin 8)} (hF : F ∈ degLe (Fin 8) 2)
    (c₀ : ZMod 2) (L : Fin 8 → ZMod 2) {p q r : Fin 8} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (havoid : ¬ ({0, 4} : Finset (Fin 8)) ⊆ {p, q, r}) :
    (F * (c₀ • (1 : BoolANF (Fin 8)) + linForm L + r0)).coeff {p, q, r} =
      F.coeff {q, r} * L p + F.coeff {p, r} * L q + F.coeff {p, q} * L r := by
  let S : Finset (Fin 8) := {p, q, r}
  have hc_coeff : ∀ U : Finset (Fin 8), U ⊆ S →
      (c₀ • (1 : BoolANF (Fin 8)) + linForm L + r0).coeff U =
        (if U = ∅ then c₀ else 0) + (linForm L).coeff U := by
    intro U hU
    rw [add_coeff, add_coeff, smul_coeff, one_coeff]
    have hr0U : r0.coeff U = 0 := by
      rw [r0_eq_mul, a4_eq_var, b4_eq_var, ← monomial_pair_eq_var_mul_var, monomial_coeff]
      have hne : U ≠ {0, 4} := fun h ↦ havoid (h ▸ hU)
      simp [hne]
    rw [hr0U, add_zero]
    split_ifs <;> simp
  rw [mul_coeff]
  let P : Finset (Finset (Fin 8)) := {{q, r}, {p, r}, {p, q}}
  have hPsub : P ⊆ S.powerset := by
    intro T hT
    rw [Finset.mem_powerset]
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl <;>
      intro x hx <;> simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢ <;> tauto
  rw [← Finset.sum_subset hPsub]
  · have h12 : ({q, r} : Finset (Fin 8)) ≠ {p, r} := fun h ↦ by
      have : q ∈ ({p, r} : Finset (Fin 8)) := h ▸ Finset.mem_insert_self _ _
      simp [hpq.symm, hqr] at this
    have h13 : ({q, r} : Finset (Fin 8)) ≠ {p, q} := fun h ↦ by
      have : r ∈ ({p, q} : Finset (Fin 8)) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp [hpr.symm, hqr.symm] at this
    have h23 : ({p, r} : Finset (Fin 8)) ≠ {p, q} := fun h ↦ by
      have : r ∈ ({p, q} : Finset (Fin 8)) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp [hpr.symm, hqr.symm] at this
    have hinner : ∀ (a b x : Fin 8), a ≠ b → a ≠ x → b ≠ x →
        ({a, b} : Finset (Fin 8)) ⊆ S → S \ {a, b} = {x} →
        ∑ W ∈ ({a, b} : Finset (Fin 8)).powerset,
          (c₀ • (1 : BoolANF (Fin 8)) + linForm L + r0).coeff ((S \ {a, b}) ∪ W) = L x := by
      intro a b x hab hax hbx hsubab hsdiff
      rw [hsdiff, Finset.sum_eq_single ∅]
      · have hsub : ({x} : Finset (Fin 8)) ⊆ S := hsdiff ▸ Finset.sdiff_subset
        rw [Finset.union_empty, hc_coeff {x} hsub, ite_eq_right (Finset.singleton_ne_empty x),
          zero_add, linForm_coeff_singleton]
      · intro W hWpow hWne
        have hWsub : W ⊆ {a, b} := Finset.mem_powerset.mp hWpow
        have hsubS : {x} ∪ W ⊆ S :=
          Finset.union_subset (hsdiff ▸ Finset.sdiff_subset) (hWsub.trans hsubab)
        have hcard_ge2 : 2 ≤ ({x} ∪ W).card := by
          obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hWne
          have hwx : w ≠ x := by
            have hwa := hWsub hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwa
            rcases hwa with rfl | rfl <;> assumption
          have hsub2 : ({x, w} : Finset (Fin 8)) ⊆ {x} ∪ W := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢
            rcases hz with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr hw
          calc 2 = ({x, w} : Finset (Fin 8)).card := (Finset.card_pair hwx.symm).symm
            _ ≤ ({x} ∪ W).card := Finset.card_le_card hsub2
        have hne0 : ({x} ∪ W : Finset (Fin 8)) ≠ ∅ := fun h ↦ by simp [h] at hcard_ge2
        rw [hc_coeff _ hsubS, ite_eq_right hne0, zero_add,
          linForm_coeff_of_card_ne_one _ (by omega)]
      · intro hnot; exact absurd (Finset.empty_mem_powerset _) hnot
    have hs1 : S \ {q, r} = {p} := by
      ext x; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hnot⟩ <;> simp_all
      · rintro rfl; exact ⟨Or.inl rfl, by simp [hpq, hpr]⟩
    have hs2 : S \ {p, r} = {q} := by
      ext x; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hnot⟩ <;> simp_all
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), by simp [hpq.symm, hqr]⟩
    have hs3 : S \ {p, q} = {r} := by
      ext x; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hnot⟩ <;> simp_all
      · rintro rfl; exact ⟨Or.inr (Or.inr rfl), by simp [hpr.symm, hqr.symm]⟩
    have hsub1 : ({q, r} : Finset (Fin 8)) ⊆ S := Finset.mem_powerset.mp (hPsub (by simp [P]))
    have hsub2 : ({p, r} : Finset (Fin 8)) ⊆ S := Finset.mem_powerset.mp (hPsub (by simp [P]))
    have hsub3 : ({p, q} : Finset (Fin 8)) ⊆ S := Finset.mem_powerset.mp (hPsub (by simp [P]))
    simp only [P, Finset.sum_insert (by simp [h12, h13] :
        ({q, r} : Finset _) ∉ ({{p, r}, {p, q}} : Finset _)),
      Finset.sum_insert (by simp [h23] : ({p, r} : Finset _) ∉ ({{p, q}} : Finset _)),
      Finset.sum_singleton]
    rw [hinner q r p hqr hpq.symm hpr.symm hsub1 hs1,
      hinner p r q hpr hpq hqr.symm hsub2 hs2,
      hinner p q r hpq hpr hqr hsub3 hs3]
    abel
  · intro T hTpow hTnot
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hTpow
    have hScard : S.card = 3 := by
      simp [S, Finset.card_insert_of_notMem, hpq, hpr, hqr]
    by_cases hgt : 2 < T.card
    · rw [(mem_degLe_iff.mp hF) T hgt, zero_mul]
    · have hlt2 : T.card < 2 := by
        by_contra hge2
        have h2 : T.card = 2 := by omega
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
        have ha := hTsub (Finset.mem_insert_self _ _)
        have hb := hTsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
        apply hTnot
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · simp [P]
        · simp [P]
        · rw [Finset.pair_comm]; simp [P]
        · exact absurd rfl hab
        · simp [P]
        · rw [Finset.pair_comm]; simp [P]
        · rw [Finset.pair_comm]; simp [P]
        · exact absurd rfl hab
      have hsum0 : ∑ W ∈ T.powerset,
          (c₀ • (1 : BoolANF (Fin 8)) + linForm L + r0).coeff ((S \ T) ∪ W) = 0 := by
        apply Finset.sum_eq_zero; intro W hWpow
        have hUsub : (S \ T) ∪ W ⊆ S :=
          Finset.union_subset Finset.sdiff_subset ((Finset.mem_powerset.mp hWpow).trans hTsub)
        have hcard_ge2 : 2 ≤ ((S \ T) ∪ W).card := by
          have hsdiff_card : 2 ≤ (S \ T).card := by
            have := Finset.card_sdiff_add_card_eq_card hTsub; omega
          exact hsdiff_card.trans (Finset.card_le_card Finset.subset_union_left)
        have hne0 : ((S \ T) ∪ W : Finset (Fin 8)) ≠ ∅ := fun h ↦ by simp [h] at hcard_ge2
        rw [hc_coeff _ hUsub, ite_eq_right hne0, zero_add,
          linForm_coeff_of_card_ne_one _ (by omega)]
      rw [hsum0, mul_zero]

/-- **Three-slice reduction lemma** (shared between Section 6 and Section 7):
if `F ∈ Aff + T4` has `quadPart F = E_1 + ε • E_0`, `c ∈ Aff + R4` has `quadPart c = r_0`, and
`F * c = F`, then `c = δ + ρ a_0 + σ b_0 + a_0 b_0` and there is a unique bad corner
`(x_bad, y_bad) : Bool × Bool` such that `slice0 x₀ y₀ c = 1` on all three remaining corners. -/
theorem three_slice_c_form {F c : BoolANF (Fin 8)} {ε : ZMod 2}
    (hF : F ∈ affSpace (Fin 8) ⊔ T4) (hF2 : quadPart F = E4 1 + ε • E4 0)
    (hc : c ∈ affSpace (Fin 8) ⊔ R4) (hc2 : quadPart c = r0) (hFc : F * c = F) :
    ∃ x_bad y_bad : Bool,
      ∀ x₀ y₀ : Bool, (x₀, y₀) ≠ (x_bad, y_bad) → slice0 x₀ y₀ c = 1 := by
  have hF_deg2 : F ∈ degLe (Fin 8) 2 :=
    (sup_le (degLe_mono (by omega))
      ((mulTargetSpace_le_homogSpace 4).trans (homogSpace_le_degLe 2))) hF
  rcases Submodule.mem_sup.mp hc with ⟨ac, hac, rc, hrc, rfl⟩
  have hq_aff : ∀ f ∈ affSpace (Fin 8), quadPart f = 0 := fun f hf ↦ by
    ext S; simp only [homogPart_coeff, zero_coeff, ite_eq_right_iff]
    intro h2; exact (mem_degLe_iff.mp hf) S (by omega)
  have hrc_eq : rc = r0 := by
    rw [map_add, hq_aff ac hac, zero_add,
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hrc))] at hc2
    exact hc2
  subst hrc_eq
  let c₀ : ZMod 2 := ac.coeff ∅
  let L : Fin 8 → ZMod 2 := ac.linVec
  have hc_eq : ac + r0 = c₀ • (1 : BoolANF (Fin 8)) + linForm L + r0 := by
    rw [← eq_const_add_linForm_of_mem_affSpace hac]
  have hF_pair : ∀ a b : Fin 8, a ≠ b →
      F.coeff {a, b} =
        (if ({a, b} : Finset (Fin 8)) = {0, 5} ∨ ({a, b} : Finset (Fin 8)) = {1, 4} then 1
         else if ({a, b} : Finset (Fin 8)) = {0, 4} then ε else 0) := by
    intro a b hab
    have hq := congr_arg (fun f : BoolANF (Fin 8) ↦ f.coeff {a, b}) hF2
    rw [homogPart_coeff, ite_eq_left (Finset.card_pair hab), add_coeff, smul_coeff] at hq
    rw [hq]
    have hE1 : E4 1 = monomial ({0, 5} : Finset (Fin 8)) + monomial ({1, 4} : Finset (Fin 8)) := by
      simp [E4_eq_sum, Fin.sum_univ_four]
    have hE0 : E4 0 = monomial ({0, 4} : Finset (Fin 8)) := by
      simp [E4_eq_sum, Fin.sum_univ_four]
    rw [hE1, hE0, add_coeff, monomial_coeff, monomial_coeff, monomial_coeff]
    have h0514 : ({0, 5} : Finset (Fin 8)) ≠ {1, 4} := by decide
    have h0504 : ({0, 5} : Finset (Fin 8)) ≠ {0, 4} := by decide
    have h1404 : ({1, 4} : Finset (Fin 8)) ≠ {0, 4} := by decide
    by_cases h05 : ({a, b} : Finset (Fin 8)) = {0, 5}
    · simp [h05, h0514, h0504]
    · by_cases h14 : ({a, b} : Finset (Fin 8)) = {1, 4}
      · simp [h14, h0514.symm, h1404]
      · by_cases h04 : ({a, b} : Finset (Fin 8)) = {0, 4}
        · simp [h04, h0504.symm, h1404.symm]
        · simp [h05, h14, h04]
  have hL_vanish : ∀ k : Fin 8, k ≠ 0 → k ≠ 4 → L k = 0 := by
    intro k hk0 hk4
    by_cases hk1 : k = 1
    · subst hk1
      have h3 := congr_arg (fun f : BoolANF (Fin 8) ↦ f.coeff ({0, 5, 1} : Finset (Fin 8))) hFc
      rw [hc_eq, mul_coeff_triple_of_avoid_r0 hF_deg2 c₀ L (by decide) (by decide) (by decide)
        (by decide), (mem_degLe_iff.mp hF_deg2) {0, 5, 1} (by decide)] at h3
      rw [hF_pair 5 1 (by decide), hF_pair 0 1 (by decide), hF_pair 0 5 (by decide)] at h3
      have h1 : ({5, 1} : Finset (Fin 8)) ≠ {0, 5} := by decide
      have h2 : ({5, 1} : Finset (Fin 8)) ≠ {1, 4} := by decide
      have h3' : ({5, 1} : Finset (Fin 8)) ≠ {0, 4} := by decide
      have h4 : ({0, 1} : Finset (Fin 8)) ≠ {0, 5} := by decide
      have h5 : ({0, 1} : Finset (Fin 8)) ≠ {1, 4} := by decide
      have h6 : ({0, 1} : Finset (Fin 8)) ≠ {0, 4} := by decide
      simpa [h1, h2, h3', h4, h5, h6] using h3
    · have h3 := congr_arg (fun f : BoolANF (Fin 8) ↦ f.coeff ({1, 4, k} : Finset (Fin 8))) hFc
      have havoid : ¬ ({0, 4} : Finset (Fin 8)) ⊆ {1, 4, k} := by
        intro hsub
        have h0mem := hsub (Finset.mem_insert_self 0 {4})
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0mem
        rcases h0mem with h | h | h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact hk0 h.symm
      rw [hc_eq, mul_coeff_triple_of_avoid_r0 hF_deg2 c₀ L (by decide) (Ne.symm hk1) (Ne.symm hk4)
        havoid] at h3
      have hcard3 : ({1, 4, k} : Finset (Fin 8)).card = 3 := by
        simp [Finset.card_insert_of_notMem, Ne.symm hk1, Ne.symm hk4]
      rw [(mem_degLe_iff.mp hF_deg2) {1, 4, k} (by omega)] at h3
      have h4k_ne05 : ({4, k} : Finset (Fin 8)) ≠ {0, 5} := fun h ↦ by
        have : (4 : Fin 8) ∈ ({0, 5} : Finset (Fin 8)) := h ▸ Finset.mem_insert_self _ _
        exact absurd this (by decide)
      have h4k_ne14 : ({4, k} : Finset (Fin 8)) ≠ {1, 4} := fun h ↦ by
        have : k ∈ ({1, 4} : Finset (Fin 8)) :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp [hk1, hk4] at this
      have h4k_ne04 : ({4, k} : Finset (Fin 8)) ≠ {0, 4} := fun h ↦ by
        have : k ∈ ({0, 4} : Finset (Fin 8)) :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp [hk0, hk4] at this
      have h1k_ne05 : ({1, k} : Finset (Fin 8)) ≠ {0, 5} := fun h ↦ by
        have : (1 : Fin 8) ∈ ({0, 5} : Finset (Fin 8)) := h ▸ Finset.mem_insert_self _ _
        exact absurd this (by decide)
      have h1k_ne14 : ({1, k} : Finset (Fin 8)) ≠ {1, 4} := fun h ↦ by
        have : k ∈ ({1, 4} : Finset (Fin 8)) :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp [hk1, hk4] at this
      have h1k_ne04 : ({1, k} : Finset (Fin 8)) ≠ {0, 4} := fun h ↦ by
        have : (1 : Fin 8) ∈ ({0, 4} : Finset (Fin 8)) := h ▸ Finset.mem_insert_self _ _
        exact absurd this (by decide)
      rw [hF_pair 4 k (Ne.symm hk4), hF_pair 1 k (Ne.symm hk1), hF_pair 1 4 (by decide)] at h3
      simpa [h4k_ne05, h4k_ne14, h4k_ne04, h1k_ne05, h1k_ne14, h1k_ne04] using h3
  let sc : Bool → Bool → ZMod 2 := fun x₀ y₀ ↦
    c₀ + (if x₀ then L 0 else 0) + (if y₀ then L 4 else 0) + (if x₀ && y₀ then 1 else 0)
  have hslice_c : ∀ x₀ y₀ : Bool, slice0 x₀ y₀ (ac + r0) = sc x₀ y₀ • (1 : BoolANF (Fin 6)) := by
    intro x₀ y₀
    rw [hc_eq, map_add, map_add, map_smul, map_one, slice0_linForm, slice0_r0]
    have htail0 : tailVec L = 0 := by
      funext k; dsimp only [tailVec, Pi.zero_apply]
      apply hL_vanish (tailIdx k)
      · fin_cases k <;> decide
      · fin_cases k <;> decide
    rw [htail0, linForm_zero, add_zero]
    dsimp only [sc]
    cases x₀ <;> cases y₀ <;> simp [add_smul, add_assoc]
  have hpar : sc false false + sc true false + sc false true + sc true true = 1 := by
    dsimp only [sc]
    have h2 : (2 : ZMod 2) = 0 := by decide
    have h4 : (4 : ZMod 2) = 0 := by decide
    simp only [Bool.false_and, Bool.true_and, Bool.and_false, ↓reduceIte, Bool.false_eq_true,
      add_zero]
    ring_nf; simp [h2, h4]
  have hex_bad : ∃ x_bad y_bad : Bool, sc x_bad y_bad = 0 := by
    by_contra hall
    push Not at hall
    have hall1 : ∀ x y : Bool, sc x y = 1 := fun x y ↦ by
      rcases zmod2_eq_zero_or_one (sc x y) with h0 | h1
      · exact absurd h0 (hall x y)
      · exact h1
    rw [hall1 false false, hall1 true false, hall1 false true, hall1 true true] at hpar
    exact absurd hpar (by decide)
  obtain ⟨x_bad, y_bad, hbad⟩ := hex_bad
  rcases Submodule.mem_sup.mp hF with ⟨aF, haF, tF, htF, hF_eq⟩
  have htF_eq : tF = E4 1 + ε • E4 0 := by
    rw [← hF_eq, map_add, hq_aff aF haF, zero_add,
      homogPart_eq_self_of_mem (mulTargetSpace_le_homogSpace 4 htF)] at hF2
    exact hF2
  have hslice_F : ∀ x₀ y₀ : Bool,
      (slice0 x₀ y₀ F).coeff {0} = aF.linVec 1 + (if y₀ then 1 else 0) ∧
      (slice0 x₀ y₀ F).coeff {3} = aF.linVec 5 + (if x₀ then 1 else 0) := by
    intro x₀ y₀
    rw [← hF_eq, htF_eq, map_add, map_add, map_smul, slice0_mem_affSpace x₀ y₀ haF,
      slice0_E4_1, ← r0_eq_E4_zero, slice0_r0]
    constructor <;> cases x₀ <;> cases y₀ <;>
      simp [add_coeff, smul_coeff, one_coeff, linForm_coeff_singleton, tailVec, tailIdx_apply,
        var_coeff]
  refine ⟨x_bad, y_bad, fun x₀ y₀ hne ↦ ?_⟩
  rcases zmod2_eq_zero_or_one (sc x₀ y₀) with h0 | h1
  · exfalso
    have hF_zero : ∀ x y : Bool, sc x y = 0 → slice0 x y F = 0 := fun x y hsc ↦ by
      have := congr_arg (slice0 x y) hFc
      rw [map_mul, hslice_c x y, hsc, zero_smul, mul_zero] at this
      exact this.symm
    have h1z := hslice_F x₀ y₀
    have h2z := hslice_F x_bad y_bad
    rw [hF_zero x₀ y₀ h0, zero_coeff, zero_coeff] at h1z
    rw [hF_zero x_bad y_bad hbad, zero_coeff, zero_coeff] at h2z
    have hy : y₀ = y_bad := by
      have heq_y : (if y₀ then (1 : ZMod 2) else 0) = if y_bad then 1 else 0 := by
        have hz : ∀ a b c : ZMod 2, a + b = 0 → a + c = 0 → b = c := by decide
        exact hz _ _ _ h1z.1.symm h2z.1.symm
      cases y₀ <;> cases y_bad <;> first | rfl | exact absurd heq_y (by decide)
    have hx : x₀ = x_bad := by
      have heq_x : (if x₀ then (1 : ZMod 2) else 0) = if x_bad then 1 else 0 := by
        have hz : ∀ a b c : ZMod 2, a + b = 0 → a + c = 0 → b = c := by decide
        exact hz _ _ _ h1z.2.symm h2z.2.symm
      cases x₀ <;> cases x_bad <;> first | rfl | exact absurd heq_x (by decide)
    exact hne (Prod.ext hx hy)
  · rw [hslice_c x₀ y₀, h1, one_smul]

end ThreeSliceReduction

/-! ## Rational-place absorption, plane disjointness, and `GL₂(𝔽₂)` factor alignment -/

section RationalPlaceTools

/-- Multiplying `r_0` by a vector in `P_0` yields a scalar multiple of `r_0` (hence in `R4`). -/
theorem linForm_mul_r0_of_mem_P0 {v : Fin 8 → ZMod 2} (hv : v ∈ P0) :
    linForm v * r0 ∈ R4 := by
  rw [P0_eq_span, Submodule.mem_span_pair] at hv
  obtain ⟨c, d, rfl⟩ := hv
  have heq : linForm (c • aVec 0 + d • bVec 0) * r0 = (c + d) • r0 := by
    rw [linForm_add, linForm_smul, linForm_smul, linForm_aVec, linForm_bVec, r0_eq_mul]
    simp only [add_mul, smul_mul_assoc, add_smul]
    have ha : a4 0 * (a4 0 * b4 0) = a4 0 * b4 0 := by rw [← mul_assoc, mul_self]
    have hb : b4 0 * (a4 0 * b4 0) = a4 0 * b4 0 := by rw [mul_left_comm, mul_self]
    rw [ha, hb]
  rw [heq]; exact Submodule.smul_mem _ _ r0_mem_R4

/-- Multiplying `r_1` by a vector in `P_1` yields a scalar multiple of `r_1` (hence in `R4`). -/
theorem linForm_mul_r1_of_mem_P1 {v : Fin 8 → ZMod 2} (hv : v ∈ P1) :
    linForm v * r1 ∈ R4 := by
  rw [P1_eq_span, Submodule.mem_span_pair] at hv
  obtain ⟨c, d, rfl⟩ := hv
  have heq : linForm (c • A1Vec + d • B1Vec) * r1 = (c + d) • r1 := by
    rw [linForm_add, linForm_smul, linForm_smul, r1_eq_mul]
    simp only [add_mul, smul_mul_assoc, add_smul]
    have ha : linForm A1Vec * (linForm A1Vec * linForm B1Vec) = linForm A1Vec * linForm B1Vec := by
      rw [← mul_assoc, mul_self]
    have hb : linForm B1Vec * (linForm A1Vec * linForm B1Vec) = linForm A1Vec * linForm B1Vec := by
      rw [mul_left_comm, mul_self]
    rw [ha, hb]
  rw [heq]; exact Submodule.smul_mem _ _ r1_mem_R4

/-- Multiplying `r_∞` by a vector in `P_∞` yields a scalar multiple of `r_∞` (hence in `R4`). -/
theorem linForm_mul_rInf_of_mem_PInf {v : Fin 8 → ZMod 2} (hv : v ∈ PInf) :
    linForm v * rInf ∈ R4 := by
  rw [PInf_eq_span, Submodule.mem_span_pair] at hv
  obtain ⟨c, d, rfl⟩ := hv
  have heq : linForm (c • aVec 3 + d • bVec 3) * rInf = (c + d) • rInf := by
    rw [linForm_add, linForm_smul, linForm_smul, linForm_aVec, linForm_bVec, rInf_eq_mul]
    simp only [add_mul, smul_mul_assoc, add_smul]
    have ha : a4 3 * (a4 3 * b4 3) = a4 3 * b4 3 := by rw [← mul_assoc, mul_self]
    have hb : b4 3 * (a4 3 * b4 3) = a4 3 * b4 3 := by rw [mul_left_comm, mul_self]
    rw [ha, hb]
  rw [heq]; exact Submodule.smul_mem _ _ rInf_mem_R4

/-- `P_0`, `P_1`, `P_∞` are in direct sum: `x ∈ P_∞`, `y ∈ P_1`, `x + y ∈ P_0` implies
`x = 0 ∧ y = 0`. -/
theorem P0_P1_PInf_disjoint {x y : Fin 8 → ZMod 2}
    (hx : x ∈ PInf) (hy : y ∈ P1) (hxy : x + y ∈ P0) : x = 0 ∧ y = 0 := by
  rw [PInf_eq_span, Submodule.mem_span_pair] at hx
  rw [P1_eq_span, Submodule.mem_span_pair] at hy
  rw [P0_eq_span, Submodule.mem_span_pair] at hxy
  obtain ⟨a3, b3, rfl⟩ := hx
  obtain ⟨a1, b1, rfl⟩ := hy
  obtain ⟨a0, b0, hEq⟩ := hxy
  have h1 := congr_fun hEq 1
  have h3 := congr_fun hEq 3
  have h5 := congr_fun hEq 5
  have h7 := congr_fun hEq 7
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aVec_apply, bVec_apply, A1Vec_apply,
    B1Vec_apply] at h1 h3 h5 h7
  have ha1 : a1 = 0 := by simpa using h1.symm
  have hb1 : b1 = 0 := by simpa using h5.symm
  subst ha1; subst hb1
  have ha3 : a3 = 0 := by simpa using h3.symm
  have hb3 : b3 = 0 := by simpa using h7.symm
  subst ha3; subst hb3
  simp

/-- `GL₂(𝔽₂)` basis alignment: if `quadPart u', quadPart v'` span the same 2-plane in `R4` as
independent `Q, C ∈ R4`, there exist `u'', v'' ∈ Aff + R4` with `quadPart u'' = Q`,
`quadPart v'' = C`, and `u'' * v'' + u' * v' ∈ Aff + R4`. -/
theorem align_factors_GL2 {Q C u' v' : BoolANF (Fin 8)}
    (hQ : Q ∈ R4) (hC : C ∈ R4) (_hQC : wedge Q C ≠ 0)
    (hu' : u' ∈ affSpace (Fin 8) ⊔ R4) (hv' : v' ∈ affSpace (Fin 8) ⊔ R4)
    (hspan_u : quadPart u' ∈ Submodule.span (ZMod 2) {Q, C})
    (hspan_v : quadPart v' ∈ Submodule.span (ZMod 2) {Q, C})
    (hneq : wedge (quadPart u') (quadPart v') ≠ 0) :
    ∃ u'' v'' : BoolANF (Fin 8),
      u'' ∈ affSpace (Fin 8) ⊔ R4 ∧ v'' ∈ affSpace (Fin 8) ⊔ R4 ∧
      quadPart u'' = Q ∧ quadPart v'' = C ∧
      u'' * v'' + u' * v' ∈ affSpace (Fin 8) ⊔ R4 := by
  rw [Submodule.mem_span_pair] at hspan_u hspan_v
  obtain ⟨a, b, ha⟩ := hspan_u
  obtain ⟨c, d, hc⟩ := hspan_v
  have hq_add : quadPart (u' + v') = quadPart u' + quadPart v' := map_add _ _ _
  have hQ0 : Q.coeff ∅ = 0 :=
    (mem_homogSpace_iff.mp (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hQ))) ∅ (by decide)
  have hC0 : C.coeff ∅ = 0 :=
    (mem_homogSpace_iff.mp (mulTargetSpace_le_homogSpace 4 (R4_le_T4 hC))) ∅ (by decide)
  have hQQ : wedge Q Q = 0 := wedge_self_eq_zero hQ0
  have hCC : wedge C C = 0 := wedge_self_eq_zero hC0
  have hdet : a * d + b * c = 1 := by
    by_contra h0
    have h0' : a * d + b * c = 0 := by
      rcases zmod2_eq_zero_or_one (a * d + b * c) with h | h
      · exact h
      · exact absurd h h0
    apply hneq
    rw [← ha, ← hc]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hQQ, hCC,
      smul_zero, add_zero, zero_add, smul_smul]
    rw [wedge_comm C Q, mul_comm c b, ← add_smul, mul_comm d a, add_comm (b * c) (a * d),
      h0', zero_smul]
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one d with rfl | rfl
  all_goals try exact absurd hdet (by decide)
  · refine ⟨v', u', hv', hu', by simpa using hc.symm, by simpa using ha.symm, ?_⟩
    rw [mul_comm v' u', add_self]; exact Submodule.zero_mem _
  · refine ⟨u' + v', u', Submodule.add_mem _ hu' hv', hu', ?_, by simpa using ha.symm, ?_⟩
    · rw [hq_add, ← ha, ← hc]; simp only [zero_smul, one_smul, zero_add]
      rw [add_comm C (Q + C), add_assoc, add_self, add_zero]
    · have : (u' + v') * u' + u' * v' = u' := by
        rw [add_mul, mul_self, mul_comm v' u', add_assoc, add_self, add_zero]
      rw [this]; exact hu'
  · refine ⟨u', v', hu', hv', by simpa using ha.symm, by simpa using hc.symm, ?_⟩
    rw [add_self]; exact Submodule.zero_mem _
  · refine ⟨u', u' + v', hu', Submodule.add_mem _ hu' hv', by simpa using ha.symm, ?_, ?_⟩
    · rw [hq_add, ← ha, ← hc]; simp only [zero_smul, one_smul, add_zero]
      rw [← add_assoc, add_self, zero_add]
    · have : u' * (u' + v') + u' * v' = u' := by
        rw [mul_add, mul_self, add_assoc, add_self, add_zero]
      rw [this]; exact hu'
  · refine ⟨u' + v', v', Submodule.add_mem _ hu' hv', hv', ?_, by simpa using hc.symm, ?_⟩
    · rw [hq_add, ← ha, ← hc]; simp only [zero_smul, one_smul, zero_add]
      rw [add_assoc, add_self, add_zero]
    · have : (u' + v') * v' + u' * v' = v' := by
        rw [add_mul, mul_self, add_comm (u' * v') v', add_assoc, add_self, add_zero]
      rw [this]; exact hv'
  · refine ⟨v', u' + v', hv', Submodule.add_mem _ hu' hv', by simpa using hc.symm, ?_, ?_⟩
    · rw [hq_add, ← ha, ← hc]; simp only [zero_smul, one_smul, add_zero]
      rw [add_comm (Q + C) Q, ← add_assoc, add_self, zero_add]
    · have : v' * (u' + v') + u' * v' = v' := by
        rw [mul_add, mul_self, mul_comm v' u', add_comm (u' * v') v', add_assoc, add_self, add_zero]
      rw [this]; exact hv'

end RationalPlaceTools

end Papers.arxiv_2608_30238
