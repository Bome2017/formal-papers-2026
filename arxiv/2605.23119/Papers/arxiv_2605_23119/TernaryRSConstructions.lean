module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanmin Guo and Ruihu Li, "Construction of EAQECCs with imperfect ebits", arXiv:2605.23119 (v1,
2026-05-22), https://arxiv.org/abs/2605.23119. Original paper copyright (c) 2026 Guanmin Guo and
Ruihu Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2605_23119.TernaryAlgebraicCodes

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Ternary `RS₁₀` Constructions for Corollary 4.4 (`arXiv:2605.23119v1`)

Algebraic constructions over `GF9` (`𝔽_9 / 𝔽_3`) built from the `[10, 5, 6]_9` extended
Reed–Solomon code `RS₁₀` for Codes 1 and 4 in Corollary 4.4 of Guanmin Guo and Ruihu Li,
*Construction of EAQECCs with imperfect ebits* (`arXiv:2605.23119v1`).

## Main definitions

- `Papers.arxiv_2605_23119.rs10Row`: generator rows of the `[10, 5, 6]_9` extended
  Reed–Solomon code `RS₁₀`.
- `Papers.arxiv_2605_23119.e1One`: single-qudit generator vector `![ω_9]` for `E_1`.

## Main results

- `Papers.arxiv_2605_23119.rs10_mds`: MDS minimum distance `6` of `RS₁₀`.
- `Papers.arxiv_2605_23119.rs10_gram`: exact Hermitian Gram matrix of `rs10Row`.
- `Papers.arxiv_2605_23119.exists_cor44_11_data`: additive data `(C, C', E)` for
  Corollary 4.4 Code 1 (`[[11, 1, 7; 2]]_3`).
- `Papers.arxiv_2605_23119.exists_cor44_14_data`: additive data `(C, C', E)` for
  Corollary 4.4 Code 4 (`[[14, 2, 9; 6]]_3`).

## References

- Guanmin Guo and Ruihu Li, *Construction of EAQECCs with imperfect ebits*, `arXiv:2605.23119v1`
  (May 2026), Section 4.3, Corollary 4.4 (Codes 1 and 4).
-/

public section

namespace Papers.arxiv_2605_23119

/-! ### 1. Local Hermitian and Hamming-Norm Helpers -/

section Helpers

private lemma hermitianInner_smul_left' {J : Type*} [Fintype J] (c : GF9) (u v : J → GF9) :
    hermitianInner (ZMod 3) GF9 (c • u) v = c * hermitianInner (ZMod 3) GF9 u v := by
  simp only [hermitianInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma hermitianInner_smul_right' {J : Type*} [Fintype J] (c : GF9) (u v : J → GF9) :
    hermitianInner (ZMod 3) GF9 u (c • v) =
      quadConj (ZMod 3) GF9 c * hermitianInner (ZMod 3) GF9 u v := by
  simp only [hermitianInner_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hermitianInner_sum_left' {ι J : Type*} [Fintype J]
    (s : Finset ι) (a : ι → GF9) (f : ι → J → GF9) (v : J → GF9) :
    hermitianInner (ZMod 3) GF9 (∑ i ∈ s, a i • f i) v =
      ∑ i ∈ s, a i * hermitianInner (ZMod 3) GF9 (f i) v := by
  simp only [hermitianInner_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

private lemma hermitianInner_symm' {J : Type*} [Fintype J] (u v : J → GF9) :
    hermitianInner (ZMod 3) GF9 v u = quadConj (ZMod 3) GF9 (hermitianInner (ZMod 3) GF9 u v) := by
  simp only [hermitianInner_def, map_sum, map_mul, quadConj_quadConj (ZMod 3) GF9 finrank_gf9]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma sum_fin_two_mul {α : Type*} [AddCommMonoid α] (m : ℕ) (f : Fin (2 * m) → α) :
    ∑ k : Fin (2 * m), f k =
      ∑ i : Fin m, (f ⟨2 * i.1, by omega⟩ + f ⟨2 * i.1 + 1, by omega⟩) := by
  let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
    { toFun := fun ⟨i, b⟩ ↦ ⟨2 * i.1 + b.1, by omega⟩
      invFun := fun k ↦ (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨i, b⟩ ↦ Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
  rw [← Fintype.sum_equiv e _ f fun _ ↦ rfl, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.sum_univ_two]; congr 1

private lemma hammingNorm_add_card_zero {α : Type*} [Fintype α] (w : α → GF9) :
    (Finset.univ.filter fun j : α ↦ w j = 0).card + hammingNorm w = Fintype.card α := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j : α ↦ w j = 0)
  rw [Finset.card_univ] at h; simpa [hammingNorm] using h

private lemma hammingNorm_sum_elim {α β : Type*} [Fintype α] [Fintype β]
    (u : α → GF9) (v : β → GF9) :
    hammingNorm (Sum.elim u v) = hammingNorm u + hammingNorm v := by
  classical
  simp only [hammingNorm]
  have heq : (Finset.univ.filter fun z : α ⊕ β ↦ Sum.elim u v z ≠ 0) =
      (Finset.univ.filter fun i : α ↦ u i ≠ 0).disjSum
        (Finset.univ.filter fun j : β ↦ v j ≠ 0) := by
    ext z; rcases z with i | j <;> simp
  rw [heq, Finset.card_disjSum]

end Helpers

/-! ### 2. `RS₁₀` Constructions for Corollary 4.4 #1 and #4 -/

section RS10Constructions

/-- Generator rows of the `[10, 5, 6]_9` extended Reed–Solomon code `RS₁₀`. -/
noncomputable def rs10Row (r : Fin 5) : Fin 10 → GF9 := fun j ↦
  if h : j.1 < 9 then (gf9Enum ⟨j.1, h⟩) ^ r.1 else if r.1 = 4 then 1 else 0

/-- Definitional expansion of `Papers.arxiv_2605_23119.rs10Row`. -/
theorem rs10Row_def (r : Fin 5) :
    rs10Row r = fun j ↦
      if h : j.1 < 9 then (gf9Enum ⟨j.1, h⟩) ^ r.1 else if r.1 = 4 then 1 else 0 := by rfl

/-- Single-qudit generator vector `![ω_9]` for `E_1` in Corollary 4.4, Code 1. -/
noncomputable def e1One : Fin 1 → GF9 := ![ω9]

/-- Definitional expansion of `Papers.arxiv_2605_23119.e1One`. -/
theorem e1One_def : e1One = ![ω9] := by rfl

/-- Minimum distance `6` of the `[10, 5, 6]_9` extended Reed–Solomon code `RS₁₀`. -/
theorem rs10_mds (c : Fin 5 → GF9) (hc : c ≠ 0) :
    6 ≤ hammingNorm (∑ r : Fin 5, c r • rs10Row r) := by
  classical
  let w := ∑ r : Fin 5, c r • rs10Row r
  let p : Polynomial GF9 := ∑ r : Fin 5, Polynomial.C (c r) * Polynomial.X ^ r.1
  have hcoeff : ∀ r : Fin 5, p.coeff r.1 = c r := fun r ↦ by
    dsimp only [p]; rw [← Polynomial.lcoeff_apply, map_sum]; simp only [Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single r (fun _ _ h ↦ by simp [Fin.val_ne_of_ne h.symm])
      fun h ↦ (h (Finset.mem_univ _)).elim]; simp
  have hp_ne : p ≠ 0 := fun h0 ↦ hc (funext fun r ↦ by simpa [h0] using (hcoeff r).symm)
  have heval : ∀ i : Fin 9, p.eval (gf9Enum i) = w ⟨i.1, by omega⟩ := fun i ↦ by
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      rs10Row, i.2, ↓reduceDIte]
  have hw9 : w 9 = c 4 := by simp [w, rs10Row, Fin.sum_univ_five]
  let Z := Finset.univ.filter fun j : Fin 10 ↦ w j = 0
  let Z9 := Z.filter fun j : Fin 10 ↦ j.1 < 9
  have hZ9_le : Z9.card ≤ p.natDegree := by
    let emb : Fin 10 → GF9 := fun j ↦ if h : j.1 < 9 then gf9Enum ⟨j.1, h⟩ else 0
    have hsub : Z9.image emb ⊆ p.roots.toFinset := fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hj9 := (Finset.mem_filter.mp hj).2
      simp only [emb, hj9, ↓reduceDIte, Multiset.mem_toFinset, Polynomial.mem_roots', ne_eq,
        hp_ne, not_false_eq_true, Polynomial.IsRoot.def, true_and]
      exact (heval ⟨j.1, hj9⟩).trans (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have hinj : Set.InjOn emb Z9 := fun a ha b hb hab ↦ by
      have ha9 := (Finset.mem_filter.mp ha).2; have hb9 := (Finset.mem_filter.mp hb).2
      simp only [emb, ha9, hb9, ↓reduceDIte] at hab
      exact Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) (gf9Enum.injective hab))
    exact ((Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hsub)).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p))
  have hZ_le : Z.card ≤ 4 := by
    by_cases hc4 : c 4 = 0
    · have hp_deg3 : p.natDegree ≤ 3 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ ↦
        if hr4 : r = 4 then by subst hr4; simp [hc4] else
          (Polynomial.natDegree_C_mul_X_pow_le (c r) r.1).trans (by omega)
      have hZ_sub : Z ⊆ insert (9 : Fin 10) Z9 := fun j hj ↦ if hj9 : j.1 < 9 then
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hj, hj9⟩) else
        (show j = 9 from Fin.ext (by omega)) ▸ Finset.mem_insert_self 9 Z9
      exact (Finset.card_le_card hZ_sub).trans ((Finset.card_insert_le _ _).trans (by omega))
    · have hp_deg4 : p.natDegree ≤ 4 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ ↦
        (Polynomial.natDegree_C_mul_X_pow_le (c r) r.1).trans (by omega)
      have hZ_eq : Z = Z9 := Finset.ext fun j ↦ by
        simp only [Z9, Finset.mem_filter, iff_self_and]; intro hj; by_contra hge
        exact hc4 (hw9 ▸ (Fin.ext (by omega) : j = 9) ▸ (Finset.mem_filter.mp hj).2)
      rw [hZ_eq]; omega
  have hsum := hammingNorm_add_card_zero w
  rw [Fintype.card_fin] at hsum; change Z.card + hammingNorm w = 10 at hsum
  change 6 ≤ hammingNorm w; omega

private lemma rs10_linearIndependent : LinearIndependent GF9 rs10Row :=
  Fintype.linearIndependent_iff.mpr fun c hc ↦ by_contra fun hne ↦ by
    have h6 := rs10_mds c (fun h0 ↦ hne fun i ↦ congrFun h0 i)
    rw [hc, hammingNorm_zero] at h6; omega

/-- Exact Hermitian Gram matrix of `rs10Row`: `⟨rs10Row i, rs10Row j⟩_h = 2` iff `i = 2 ∧ j = 2`. -/
theorem rs10_gram (i j : Fin 5) :
    hermitianInner (ZMod 3) GF9 (rs10Row i) (rs10Row j) = if i = 2 ∧ j = 2 then 2 else 0 := by
  rw [hermitianInner_def, Fin.sum_univ_castSucc]
  have hfirst : (∑ k : Fin 9, rs10Row i k.castSucc *
      quadConj (ZMod 3) GF9 (rs10Row j k.castSucc)) =
      ∑ k : Fin 9, (gf9Enum k) ^ (i.1 + 3 * j.1) :=
    Finset.sum_congr rfl fun k _ ↦ by
      simp only [rs10Row, Fin.val_castSucc, k.2, ↓reduceDIte, map_pow, quadConj_apply,
        Nat.card_zmod]
      rw [← pow_mul, ← pow_add, mul_comm 3 j.1]
  have hlast : rs10Row i (Fin.last 9) * quadConj (ZMod 3) GF9 (rs10Row j (Fin.last 9)) =
      if i = 4 ∧ j = 4 then 1 else 0 := by
    simp only [rs10Row, Fin.val_last, (by decide : ¬ 9 < 9), ↓reduceDIte]
    by_cases hi : i.1 = 4 <;> by_cases hj : j.1 = 4 <;> simp [hi, hj, Fin.ext_iff]
  rw [hfirst, hlast, sum_gf9_pow]
  have hcond : (0 < i.1 + 3 * j.1 ∧ 8 ∣ i.1 + 3 * j.1) ↔ (i = 2 ∧ j = 2) ∨ (i = 4 ∧ j = 4) :=
    ⟨fun ⟨hpos, k, hk⟩ ↦ by rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;>
        [left; right] <;> constructor <;> ext <;> omega,
     fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        refine ⟨by omega, ?_⟩ <;> [exact ⟨1, by decide⟩; exact ⟨2, by decide⟩]⟩
  simp only [hcond]; by_cases h22 : i = 2 ∧ j = 2
  · simp [h22]
  · by_cases h44 : i = 4 ∧ j = 4 <;> simp [h22, h44]
    linear_combination three_eq_zero_gf9

private lemma rs10_u6_ne_zero : (2 : GF9) • rs10Row 1 + rs10Row 2 + rs10Row 3 ≠ 0 := fun h0 ↦ by
  have h1 : (2 : GF9) * 1 + 1 ^ 2 + 1 ^ 3 = 0 := by
    simpa [rs10Row, gf9Enum_apply] using congrFun h0 1
  exact one_ne_zero (by linear_combination h1 - three_eq_zero_gf9)

private lemma rs10_u6_wt : hammingNorm ((2 : GF9) • rs10Row 1 + rs10Row 2 + rs10Row 3) = 6 := by
  classical
  let u₆ : Fin 10 → GF9 := (2 : GF9) • rs10Row 1 + rs10Row 2 + rs10Row 3
  have hge : 6 ≤ hammingNorm u₆ := by
    rw [show u₆ = ∑ r : Fin 5, (![0, 2, 1, 1, 0] : Fin 5 → GF9) r • rs10Row r by
      rw [Fin.sum_univ_five]; ext j; simp [u₆]]
    exact rs10_mds _ fun h0 ↦ one_ne_zero (α := GF9) (by simpa using (congrFun h0 2).symm)
  have hz_lt : ∀ k : Fin 9, u₆ ⟨k.1, by omega⟩ =
      2 * gf9Enum k + (gf9Enum k) ^ 2 + (gf9Enum k) ^ 3 := fun k ↦ by simp [u₆, rs10Row, k.2]
  have hg3 : gf9Enum 3 = ω9 := by simp [gf9Enum_apply]
  have hg8 : gf9Enum 8 = ω9 ^ 3 := by
    simp only [gf9Enum_apply, (by decide : (8 : Fin 9).1 % 3 = 2),
      (by decide : (8 : Fin 9).1 / 3 = 2), Nat.cast_ofNat, map_ofNat]
    linear_combination -ω9_cube
  have hz0 : u₆ 0 = 0 := by simpa [show gf9Enum 0 = 0 by simp [gf9Enum_apply]] using hz_lt 0
  have hz3 : u₆ 3 = 0 := by
    rw [show (3 : Fin 10) = ⟨(3 : Fin 9).1, by omega⟩ from rfl, hz_lt, hg3]
    linear_combination ω9_cube + ω9_sq + (2 * ω9 + 1) * three_eq_zero_gf9
  have hz8 : u₆ 8 = 0 := by
    rw [show (8 : Fin 10) = ⟨(8 : Fin 9).1, by omega⟩ from rfl, hz_lt, hg8, ← pow_mul, ← pow_mul,
      show ω9 ^ (3 * 2) = -ω9 ^ 2 from by
        rw [show 3 * 2 = 4 + 2 by rfl, pow_add, ω9_pow_four]; ring,
      show ω9 ^ (3 * 3) = ω9 from by
        rw [show 3 * 3 = 4 * 2 + 1 by rfl, pow_add, pow_mul, ω9_pow_four]; simp]
    linear_combination 2 * ω9_cube - ω9_sq + (ω9 + 1) * three_eq_zero_gf9
  have hz9 : u₆ 9 = 0 := by simp [u₆, rs10Row]
  refine le_antisymm (by
    rw [hammingNorm]; refine (Finset.card_le_card (t := Finset.univ \ ({0, 3, 8, 9} :
      Finset (Fin 10))) fun j hj ↦ ?_).trans (by decide)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, not_or] at hj ⊢
    exact ⟨fun h ↦ hj (h ▸ hz0), fun h ↦ hj (h ▸ hz3), fun h ↦ hj (h ▸ hz8),
      fun h ↦ hj (h ▸ hz9)⟩) hge

private noncomputable def expandZMod3 {m : ℕ} {J : Type*} (v : Fin m → J → GF9) :
    Fin (2 * m) → J → GF9 := fun i ↦
  if i.1 % 2 = 0 then v ⟨i.1 / 2, by omega⟩ else ω9 • v ⟨i.1 / 2, by omega⟩

private lemma expandZMod3_even {m : ℕ} {J : Type*} (v : Fin m → J → GF9) (r : Fin m) :
    expandZMod3 v ⟨2 * r.1, by omega⟩ = v r := by
  simp only [expandZMod3, show (⟨2 * r.1, by omega⟩ : Fin (2 * m)).1 % 2 = 0 by simp, ↓reduceIte]
  exact congrArg v (Fin.ext (by simp))

private lemma expandZMod3_odd {m : ℕ} {J : Type*} (v : Fin m → J → GF9) (r : Fin m) :
    expandZMod3 v ⟨2 * r.1 + 1, by omega⟩ = ω9 • v r := by
  simp only [expandZMod3, show (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * m)).1 % 2 ≠ 0 by simp,
    ↓reduceIte]; exact congrArg (ω9 • v ·) (Fin.ext (by dsimp; omega))

private lemma expandZMod3_li {m : ℕ} {J : Type*} {v : Fin m → J → GF9}
    (hv : LinearIndependent GF9 v) : LinearIndependent (ZMod 3) (expandZMod3 v) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : ∑ r : Fin m, (algebraMap (ZMod 3) GF9 (c ⟨2 * r.1, by omega⟩) +
      algebraMap (ZMod 3) GF9 (c ⟨2 * r.1 + 1, by omega⟩) * ω9) • v r = 0 := by
    rw [← hc, sum_fin_two_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [expandZMod3_even, expandZMod3_odd, add_smul, mul_smul]; ext j; simp [Algebra.smul_def]
  have hd0 := Fintype.linearIndependent_iff.mp hv _ hsum
  intro i; let r : Fin m := ⟨i.1 / 2, by omega⟩
  rcases (by omega : i.1 % 2 = 0 ∨ i.1 % 2 = 1) with hm | hm
  · exact (congrArg c (Fin.ext (by simp [r]; omega))).symm.trans
      (gf9_one_ω9_linearIndependent _ _ (hd0 r)).1
  · exact (congrArg c (Fin.ext (by simp [r]; omega))).symm.trans
      (gf9_one_ω9_linearIndependent _ _ (hd0 r)).2

private lemma span_expandZMod3 {m : ℕ} {J : Type*} (v : Fin m → J → GF9) :
    Submodule.span (ZMod 3) (Set.range (expandZMod3 v)) =
      (Submodule.span GF9 (Set.range v)).restrictScalars (ZMod 3) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
  · rintro _ ⟨i, rfl⟩; dsimp [expandZMod3]; split_ifs <;> [exact Submodule.subset_span ⟨_, rfl⟩;
      exact Submodule.smul_mem _ ω9 (Submodule.subset_span ⟨_, rfl⟩)]
  · rw [Submodule.restrictScalars_mem, Submodule.mem_span_range_iff_exists_fun GF9] at hx
    obtain ⟨d, rfl⟩ := hx; refine Submodule.sum_mem _ fun r _ ↦ ?_
    obtain ⟨k, hk⟩ := gf9Enum.surjective (d r)
    have hsm : ∀ (a : ZMod 3) (u : J → GF9), algebraMap (ZMod 3) GF9 a • u = a • u :=
      fun a u ↦ by ext j; simp [Algebra.smul_def]
    rw [hk.symm.trans (gf9Enum_apply k), add_smul, mul_smul, hsm, hsm]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (expandZMod3_even v r ▸
      Submodule.subset_span ⟨⟨2 * r.1, by omega⟩, rfl⟩)) (Submodule.smul_mem _ _
      (expandZMod3_odd v r ▸ Submodule.subset_span ⟨⟨2 * r.1 + 1, by omega⟩, rfl⟩))

private lemma γ9_inv_eq : (ω9 ^ 2 - (quadConj (ZMod 3) GF9 ω9) ^ 2)⁻¹ = ω9 ^ 2 := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [quadConj_ω9, ← pow_mul]; linear_combination (2 - ω9 ^ 4) * ω9_pow_four - three_eq_zero_gf9

private lemma trace_γ9_one :
    Algebra.trace (ZMod 3) GF9 (ω9 ^ 2 - (quadConj (ZMod 3) GF9 ω9) ^ 2)⁻¹ = 0 := by
  apply (algebraMap (ZMod 3) GF9).injective
  rw [map_zero, algebraMap_trace_eq_add_quadConj (ZMod 3) GF9 finrank_gf9, γ9_inv_eq,
    map_pow, quadConj_ω9, ← pow_mul]; linear_combination ω9 ^ 2 * ω9_pow_four

private lemma trace_γ9_ω9 :
    Algebra.trace (ZMod 3) GF9 ((ω9 ^ 2 - (quadConj (ZMod 3) GF9 ω9) ^ 2)⁻¹ * ω9) = 2 := by
  apply (algebraMap (ZMod 3) GF9).injective
  rw [map_ofNat, algebraMap_trace_eq_add_quadConj (ZMod 3) GF9 finrank_gf9, γ9_inv_eq,
    show ω9 ^ 2 * ω9 = ω9 ^ 3 by ring, map_pow, quadConj_ω9, ← pow_mul, ω9_cube,
    show ω9 ^ (3 * 2 + 3) = ω9 ^ (4 * 2) * ω9 by ring, pow_mul, ω9_pow_four]
  linear_combination ω9 * three_eq_zero_gf9

private lemma trace_γ9_ω9_cube :
    Algebra.trace (ZMod 3) GF9 ((ω9 ^ 2 - (quadConj (ZMod 3) GF9 ω9) ^ 2)⁻¹ * ω9 ^ 3) = 1 := by
  apply (algebraMap (ZMod 3) GF9).injective
  rw [map_one, algebraMap_trace_eq_add_quadConj (ZMod 3) GF9 finrank_gf9, γ9_inv_eq,
    show ω9 ^ 2 * ω9 ^ 3 = ω9 ^ 4 * ω9 by ring, ω9_pow_four, neg_mul, one_mul, map_neg,
    quadConj_ω9, ω9_cube]; linear_combination -ω9 * three_eq_zero_gf9 - three_eq_zero_gf9

private lemma traceAlt_symm {J : Type*} [Fintype J] (u v : J → GF9) :
    traceAlternatingInner (ZMod 3) GF9 ω9 v u = -traceAlternatingInner (ZMod 3) GF9 ω9 u v := by
  let e := phiLinearEquiv (ZMod 3) GF9 finrank_gf9 ω9_sq_sub_quadConj_sq_ne_zero J
  obtain ⟨x, rfl⟩ := e.surjective u; obtain ⟨y, rfl⟩ := e.surjective v
  rw [phiLinearEquiv_apply, phiLinearEquiv_apply,
    traceAlternatingInner_phiMap (ZMod 3) GF9 finrank_gf9 ω9_sq_sub_quadConj_sq_ne_zero,
    traceAlternatingInner_phiMap (ZMod 3) GF9 finrank_gf9 ω9_sq_sub_quadConj_sq_ne_zero,
    symplecticInner_neg_swap]

private lemma traceAlt_self {J : Type*} [Fintype J] (u : J → GF9) :
    traceAlternatingInner (ZMod 3) GF9 ω9 u u = 0 := by
  let e := phiLinearEquiv (ZMod 3) GF9 finrank_gf9 ω9_sq_sub_quadConj_sq_ne_zero J
  obtain ⟨x, rfl⟩ := e.surjective u
  rw [phiLinearEquiv_apply,
    traceAlternatingInner_phiMap (ZMod 3) GF9 finrank_gf9 ω9_sq_sub_quadConj_sq_ne_zero,
    symplecticInner_self]

private lemma traceAlt_sum_elim {m n : ℕ} (u₁ v₁ : Fin m → GF9) (u₂ v₂ : Fin n → GF9) :
    traceAlternatingInner (ZMod 3) GF9 ω9 (Sum.elim u₁ u₂) (Sum.elim v₁ v₂) =
      Algebra.trace (ZMod 3) GF9 ((ω9 ^ 2 - (quadConj (ZMod 3) GF9 ω9) ^ 2)⁻¹ *
        hermitianInner (ZMod 3) GF9 u₁ v₁) +
      Algebra.trace (ZMod 3) GF9 ((ω9 ^ 2 - (quadConj (ZMod 3) GF9 ω9) ^ 2)⁻¹ *
        hermitianInner (ZMod 3) GF9 u₂ v₂) := by
  simp only [traceAlternatingInner_def, hermitianInner_def, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, mul_add, map_add]

private lemma rs10_split_core {l' k : ℕ} (idxC : Fin l' → Fin 5) (idxC' : Fin k → Fin 5)
    (hC_inj : Function.Injective idxC) (hC'_inj : Function.Injective idxC')
    (hdisj_idx : ∀ i j, idxC i ≠ idxC' j) (hne2 : ∀ i, idxC i ≠ 2)
    (hcover : ∀ r : Fin 5, (∃ i, idxC i = r) ∨ (∃ j, idxC' j = r)) :
    let G := expandZMod3 (fun r ↦ rs10Row (idxC r))
    let G' := expandZMod3 (fun r ↦ rs10Row (idxC' r))
    let C := Submodule.span (ZMod 3) (Set.range G); let C' := Submodule.span (ZMod 3) (Set.range G')
    LinearIndependent (ZMod 3) G ∧ LinearIndependent (ZMod 3) G' ∧
    Disjoint C C' ∧ C ⊔ C' ≤ additiveAltDual (ZMod 3) GF9 ω9 C ∧
    C ⊔ C' = (Submodule.span GF9 (Set.range rs10Row)).restrictScalars (ZMod 3) ∧
    Set.hammingMinDist ((C ⊔ C' : Submodule (ZMod 3) (Fin 10 → GF9)) :
      Set (Fin 10 → GF9)) = 6 := by
  let rowsC := fun r ↦ rs10Row (idxC r); let rowsC' := fun r ↦ rs10Row (idxC' r)
  let G := expandZMod3 rowsC; let G' := expandZMod3 rowsC'
  let C := Submodule.span (ZMod 3) (Set.range G); let C' := Submodule.span (ZMod 3) (Set.range G')
  have hG_li : LinearIndependent (ZMod 3) G :=
    expandZMod3_li (rs10_linearIndependent.comp idxC hC_inj)
  have hG'_li : LinearIndependent (ZMod 3) G' :=
    expandZMod3_li (rs10_linearIndependent.comp idxC' hC'_inj)
  have hC_eq : C = (Submodule.span GF9 (Set.range rowsC)).restrictScalars (ZMod 3) :=
    span_expandZMod3 rowsC
  have hC'_eq : C' = (Submodule.span GF9 (Set.range rowsC')).restrictScalars (ZMod 3) :=
    span_expandZMod3 rowsC'
  have hdisj : Disjoint C C' := Submodule.disjoint_def.mpr fun x hx hx' ↦ by
    rw [hC_eq, Submodule.restrictScalars_mem, Submodule.mem_span_range_iff_exists_fun GF9] at hx
    rw [hC'_eq, Submodule.restrictScalars_mem, Submodule.mem_span_range_iff_exists_fun GF9] at hx'
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, hb⟩ := hx'
    classical
    let c : Fin 5 → GF9 := fun r ↦
      (∑ i, if idxC i = r then a i else 0) - ∑ j, if idxC' j = r then b j else 0
    have h0 : ∑ r : Fin 5, c r • rs10Row r = 0 := by
      simp only [c, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact sub_eq_zero.mpr hb.symm
    have hc0 := Fintype.linearIndependent_iff.mp rs10_linearIndependent c h0
    have hb0 : ∀ j, b j = 0 := fun j ↦ by
      have h := hc0 (idxC' j); dsimp only [c] at h
      rw [Finset.sum_eq_zero (fun i _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq (hdisj_idx i j)),
        Finset.sum_eq_single j (fun j' _ hne ↦ ite_eq_right_iff.mpr fun heq ↦
          absurd (hC'_inj heq) hne) fun hm ↦ (hm (Finset.mem_univ _)).elim] at h
      simpa using h
    simp only [hb0, zero_smul, Finset.sum_const_zero] at hb; exact hb.symm
  have hso : C ⊔ C' ≤ additiveAltDual (ZMod 3) GF9 ω9 C := by
    have hD_orth : ∀ u ∈ Submodule.span GF9 (Set.range rs10Row), ∀ v ∈ C,
        traceAlternatingInner (ZMod 3) GF9 ω9 u v = 0 := fun u hu v hv ↦ by
      rw [Submodule.mem_span_range_iff_exists_fun GF9] at hu
      rw [hC_eq, Submodule.restrictScalars_mem, Submodule.mem_span_range_iff_exists_fun GF9] at hv
      obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv
      rw [traceAlternatingInner_def, hermitianInner_sum_left', Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h0 : hermitianInner (ZMod 3) GF9 (∑ j, b j • rowsC j) (rs10Row i) = 0 := by
        rw [hermitianInner_sum_left']
        exact Finset.sum_eq_zero fun j _ ↦ by
          dsimp only [rowsC]
          rw [rs10_gram, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (hne2 j), mul_zero]
      rw [hermitianInner_symm', h0, map_zero, mul_zero, mul_zero, map_zero]
    have hmono : ∀ {m'} (idx : Fin m' → Fin 5),
        (Submodule.span GF9 (Set.range fun r ↦ rs10Row (idx r))).restrictScalars (ZMod 3) ≤
          additiveAltDual (ZMod 3) GF9 ω9 C := fun idx u hu ↦
      (mem_additiveAltDual_iff (ZMod 3) GF9 ω9 C u).mpr fun v hv ↦ by
        rw [Submodule.restrictScalars_mem] at hu
        rw [traceAlt_symm,
          hD_orth u (Submodule.span_mono (by rintro _ ⟨r, rfl⟩; exact ⟨idx r, rfl⟩) hu) v hv,
          neg_zero]
    exact sup_le (fun u hu ↦ hmono idxC (hC_eq ▸ hu)) (fun u hu ↦ hmono idxC' (hC'_eq ▸ hu))
  have hsup_eq : C ⊔ C' = (Submodule.span GF9 (Set.range rs10Row)).restrictScalars (ZMod 3) := by
    refine le_antisymm (sup_le ?_ ?_) fun x hx ↦ ?_
    · rw [hC_eq]; exact Submodule.span_mono (by rintro _ ⟨r, rfl⟩; exact ⟨idxC r, rfl⟩)
    · rw [hC'_eq]; exact Submodule.span_mono (by rintro _ ⟨r, rfl⟩; exact ⟨idxC' r, rfl⟩)
    · rw [Submodule.restrictScalars_mem, Submodule.mem_span_range_iff_exists_fun GF9] at hx
      obtain ⟨c, rfl⟩ := hx; refine Submodule.sum_mem _ fun r _ ↦ ?_
      rcases hcover r with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Submodule.mem_sup_left (by
          rw [hC_eq, Submodule.restrictScalars_mem]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      · exact Submodule.mem_sup_right (by
          rw [hC'_eq, Submodule.restrictScalars_mem]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  let u₆ : Fin 10 → GF9 := (2 : GF9) • rs10Row 1 + rs10Row 2 + rs10Row 3
  have hu₆_mem : u₆ ∈ C ⊔ C' := by
    rw [hsup_eq, Submodule.restrictScalars_mem]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨1, rfl⟩)) (Submodule.subset_span ⟨2, rfl⟩))
      (Submodule.subset_span ⟨3, rfl⟩)
  have hd1 : Set.hammingMinDist ((C ⊔ C' : Submodule (ZMod 3) (Fin 10 → GF9)) :
      Set (Fin 10 → GF9)) = 6 := by
    refine le_antisymm ((Set.hammingMinDist_le_hammingNorm (C ⊔ C').zero_mem hu₆_mem
      rs10_u6_ne_zero).trans rs10_u6_wt.le) ?_
    have hne : (C ⊔ C').toAddSubgroup ≠ ⊥ := fun hbot ↦ rs10_u6_ne_zero (by
      have : C ⊔ C' = ⊥ := Submodule.toAddSubgroup_injective hbot
      rwa [this, Submodule.mem_bot] at hu₆_mem)
    refine (Set.le_hammingMinDist_iff_hammingNorm hne).mpr fun u hu hu_ne ↦ ?_
    change u ∈ C ⊔ C' at hu
    rw [hsup_eq, Submodule.restrictScalars_mem, Submodule.mem_span_range_iff_exists_fun GF9] at hu
    obtain ⟨c, rfl⟩ := hu; exact rs10_mds c fun hc0 ↦ hu_ne (by simp [hc0])
  exact ⟨hG_li, hG'_li, hdisj, hso, hsup_eq, hd1⟩

private lemma rs10_comb_witness {l' k t d2 : ℕ}
    (idxC : Fin l' → Fin 5) (idxC' : Fin k → Fin 5) (EMat : Fin (2 * k) → Fin t → GF9)
    (i1 i3 : Fin l') (hi1 : idxC i1 = 1) (hi3 : idxC i3 = 3) (k0 : Fin k) (hk0 : idxC' k0 = 2)
    (j0 : Fin t) (he0_ne : EMat ⟨2 * k0.1, by omega⟩ j0 ≠ 0)
    (he0_wt : hammingNorm (EMat ⟨2 * k0.1, by omega⟩) = d2) :
    let G := expandZMod3 (fun r ↦ rs10Row (idxC r))
    let G' := expandZMod3 (fun r ↦ rs10Row (idxC' r))
    let M₀ := Submodule.span (ZMod 3)
      (Set.range fun i : Fin (2 * l') ↦ Sum.elim (G i) (0 : Fin t → GF9))
    let Mₑ := Submodule.span (ZMod 3) (Set.range fun i : Fin (2 * k) ↦ Sum.elim (G' i) (EMat i))
    ∃ w ∈ M₀ ⊔ Mₑ, w ∉ M₀ ∧ hammingNorm w = 6 + d2 := by
  intro G G' M₀ Mₑ
  let u₁ : Fin 10 → GF9 := (2 : GF9) • rs10Row 1 + rs10Row 2 + rs10Row 3
  let r0 : Fin (2 * k) := ⟨2 * k0.1, by omega⟩; let w := Sum.elim u₁ (EMat r0)
  have hg1 : G ⟨2 * i1.1, by omega⟩ = rs10Row 1 := by dsimp only [G]; rw [expandZMod3_even, hi1]
  have hg3 : G ⟨2 * i3.1, by omega⟩ = rs10Row 3 := by dsimp only [G]; rw [expandZMod3_even, hi3]
  have hg2 : G' r0 = rs10Row 2 := by dsimp only [G', r0]; rw [expandZMod3_even, hk0]
  have hw_eq : (2 : ZMod 3) • Sum.elim (G ⟨2 * i1.1, by omega⟩) (0 : Fin t → GF9) +
      Sum.elim (G ⟨2 * i3.1, by omega⟩) (0 : Fin t → GF9) + Sum.elim (G' r0) (EMat r0) = w := by
    ext z; rcases z with j | j
    · rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inl, Sum.elim_inl,
        hg1, hg3, hg2]
      simp only [w, u₁, Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Algebra.smul_def, map_ofNat]; ring
    · simp [w]
  refine ⟨w, hw_eq ▸ Submodule.add_mem _ (Submodule.mem_sup_left (M₀.add_mem
    (M₀.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)) (Submodule.subset_span ⟨_, rfl⟩)))
    (Submodule.mem_sup_right (Submodule.subset_span ⟨r0, rfl⟩)), fun hmem ↦ ?_, by
    rw [show w = Sum.elim u₁ (EMat r0) from rfl, hammingNorm_sum_elim, rs10_u6_wt, he0_wt]⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod 3) |>.mp hmem
  exact he0_ne (by simpa [w] using (congrFun ha (Sum.inr j0)).symm)

private lemma isAltComplementaryDual_of_forall {m : ℕ} {J : Type*} [Fintype J]
    (v : Fin m → J → GF9)
    (h : ∀ b : Fin m → ZMod 3,
      (∀ i, ∑ j, b j * traceAlternatingInner (ZMod 3) GF9 ω9 (v i) (v j) = 0) → b = 0) :
    IsAltComplementaryDual (ZMod 3) GF9 ω9 (Submodule.span (ZMod 3) (Set.range v)) := by
  rw [isAltComplementaryDual_def, Submodule.disjoint_def]; intro w hw hwDual
  obtain ⟨b, rfl⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod 3) |>.mp hw
  have hb := h b fun i ↦ by
    have hi : (traceAlternatingBilinForm (ZMod 3) GF9 ω9 J) (v i) (∑ j, b j • v j) = 0 :=
      (mem_additiveAltDual_iff (ZMod 3) GF9 ω9 _ _).mp hwDual (v i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [map_sum] at hi; simp only [map_smul, smul_eq_mul] at hi; exact hi
  simp [hb]

/-- Corollary 4.4, Code 1 data (`[[11, 1, 7; 2]]_3`): additive codes `(C, C', E)` over `GF9`
ready for `theorem_6_combining_additive_codes_eaqeccNe`, with exact distances `d₁ = 6`, `d₂ = 1`,
and an explicit weight-`7` codeword outside `span_𝔽₃(G | 0)`. -/
theorem exists_cor44_11_data :
    ∃ (C C' : Submodule (ZMod 3) (Fin 10 → GF9)) (E : Submodule (ZMod 3) (Fin 1 → GF9))
      (G : Fin 8 → (Fin 10 → GF9)) (G' : Fin 2 → (Fin 10 → GF9)) (EMat : Fin 2 → (Fin 1 → GF9)),
      LinearIndependent (ZMod 3) G ∧ Submodule.span (ZMod 3) (Set.range G) = C ∧
      LinearIndependent (ZMod 3) G' ∧ Submodule.span (ZMod 3) (Set.range G') = C' ∧
      LinearIndependent (ZMod 3) EMat ∧ Submodule.span (ZMod 3) (Set.range EMat) = E ∧
      Disjoint C C' ∧ C ⊔ C' ≤ additiveAltDual (ZMod 3) GF9 ω9 C ∧
      IsAltComplementaryDual (ZMod 3) GF9 ω9
        (Submodule.span (ZMod 3) (Set.range fun i : Fin 2 ↦ Sum.elim (G' i) (EMat i))) ∧
      Set.hammingMinDist ((C ⊔ C' : Submodule (ZMod 3) (Fin 10 → GF9)) : Set (Fin 10 → GF9)) = 6 ∧
      Set.hammingMinDist (E : Set (Fin 1 → GF9)) = 1 ∧
      ∃ w ∈ (Submodule.span (ZMod 3) (Set.range fun i : Fin 8 ↦ Sum.elim (G i) 0) ⊔
        Submodule.span (ZMod 3) (Set.range fun i : Fin 2 ↦ Sum.elim (G' i) (EMat i))),
        w ∉ Submodule.span (ZMod 3) (Set.range fun i : Fin 8 ↦ Sum.elim (G i) 0) ∧
        hammingNorm w = 7 := by
  let idxC : Fin 4 → Fin 5 := ![0, 1, 3, 4]; let idxC' : Fin 1 → Fin 5 := ![2]
  obtain ⟨hG_li, hG'_li, hdisj, hso, _, hd1⟩ :=
    rs10_split_core idxC idxC' (by decide) (by decide) (by decide) (by decide) (by decide)
  let G := expandZMod3 (fun r ↦ rs10Row (idxC r)); let G' := expandZMod3 (fun r ↦ rs10Row (idxC' r))
  let EMat : Fin 2 → (Fin 1 → GF9) := ![e1One, ![1]]
  let C := Submodule.span (ZMod 3) (Set.range G); let C' := Submodule.span (ZMod 3) (Set.range G')
  let E := Submodule.span (ZMod 3) (Set.range EMat)
  have hE_li : LinearIndependent (ZMod 3) EMat := LinearIndependent.pair_iff.mpr fun a b hab ↦ by
    have h0 := congrFun hab 0
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.zero_apply] at h0
    simp only [e1One, Matrix.cons_val_zero, Algebra.smul_def, mul_one] at h0
    have ⟨hb, ha⟩ := gf9_one_ω9_linearIndependent b a (by linear_combination h0); exact ⟨ha, hb⟩
  have hE_eq : E = ⊤ := eq_top_iff.mpr fun u _ ↦ by
    obtain ⟨k, hk⟩ := gf9Enum.surjective (u 0)
    have hu : u = ((k.1 % 3 : ℕ) : ZMod 3) • EMat 1 + ((k.1 / 3 : ℕ) : ZMod 3) • EMat 0 := by
      ext j; simp only [Fin.eq_zero j, Pi.add_apply, Pi.smul_apply]
      rw [← hk, gf9Enum_apply]; simp [EMat, e1One, Algebra.smul_def]
    rw [hu]; exact E.add_mem (E.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
      (E.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
  let rowGE : Fin 2 → Fin 10 ⊕ Fin 1 → GF9 := fun i ↦ Sum.elim (G' i) (EMat i)
  have h01 : traceAlternatingInner (ZMod 3) GF9 ω9 (rowGE 0) (rowGE 1) = 1 := by
    rw [show rowGE 0 = Sum.elim (rs10Row 2) (EMat 0) from
        congrArg (Sum.elim · (EMat 0)) (expandZMod3_even _ 0),
      show rowGE 1 = Sum.elim (ω9 • rs10Row 2) (EMat 1) from
        congrArg (Sum.elim · (EMat 1)) (expandZMod3_odd _ 0),
      traceAlt_sum_elim, hermitianInner_smul_right', rs10_gram]
    have hsm : (ω9 ^ 2 - (quadConj (ZMod 3) GF9 ω9) ^ 2)⁻¹ * (quadConj (ZMod 3) GF9 ω9 * 2) =
        (2 : ZMod 3) • ((ω9 ^ 2 - (quadConj (ZMod 3) GF9 ω9) ^ 2)⁻¹ * ω9 ^ 3) := by
      simp only [quadConj_ω9, Algebra.smul_def, map_ofNat]; ring
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨rfl, rfl⟩).elim, show hermitianInner (ZMod 3) GF9 (EMat 0)
        (EMat 1) = ω9 from by simp [hermitianInner_def, EMat, e1One], hsm, map_smul,
      trace_γ9_ω9_cube, trace_γ9_ω9]; decide
  have hacd := isAltComplementaryDual_of_forall rowGE fun b hb ↦ by
    have h0 := hb 0; have h1 := hb 1
    rw [Fin.sum_univ_two, traceAlt_self, h01, mul_zero, zero_add, mul_one] at h0
    rw [Fin.sum_univ_two, traceAlt_self, traceAlt_symm (rowGE 0), h01, mul_zero, add_zero,
      mul_neg, mul_one, neg_eq_zero] at h1
    ext i; fin_cases i <;> [exact h1; exact h0]
  have hd2 : Set.hammingMinDist (E : Set (Fin 1 → GF9)) = 1 := by
    rw [hE_eq]
    have hne : (⊤ : Submodule (ZMod 3) (Fin 1 → GF9)).toAddSubgroup ≠ ⊥ := fun hbot ↦
      one_ne_zero (α := GF9) (congrFun ((Submodule.eq_bot_iff _).mp
        (Submodule.toAddSubgroup_injective hbot) ![1] trivial) 0)
    refine le_antisymm ((Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _)
      Submodule.mem_top (fun h ↦ one_ne_zero (congrFun h 0) : (![1] : Fin 1 → GF9) ≠ 0)).trans
      (by simp [hammingNorm])) ((Set.le_hammingMinDist_iff_hammingNorm hne).mpr fun u _ hu_ne ↦
      Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, fun h ↦ hu_ne
        (funext fun j ↦ by fin_cases j; exact h)⟩⟩)
  obtain ⟨w, hw_M, hw_not_M₀, hw_wt⟩ := rs10_comb_witness (d2 := 1) idxC idxC' EMat 1 2 rfl rfl 0
    rfl 0 (by simp [EMat, e1One, ω9_ne_zero]) (by
      simp only [hammingNorm, EMat]
      rw [Finset.filter_true_of_mem fun j _ ↦ by fin_cases j; simp [e1One, ω9_ne_zero]]; decide)
  exact ⟨C, C', E, G, G', EMat, hG_li, rfl, hG'_li, rfl, hE_li, rfl, hdisj, hso, hacd, hd1, hd2,
    w, hw_M, hw_not_M₀, hw_wt⟩

private lemma cor44_14_e2_dist :
    LinearIndependent (ZMod 3) (expandZMod3 e4Swapped) ∧
      Set.hammingMinDist
        ((Submodule.span (ZMod 3) (Set.range (expandZMod3 e4Swapped)) :
          Submodule (ZMod 3) (Fin 4 → GF9)) : Set (Fin 4 → GF9)) = 3 := by
  let EMat := expandZMod3 e4Swapped
  let E := Submodule.span (ZMod 3) (Set.range EMat)
  have he4_li : LinearIndependent GF9 e4Swapped := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    have hne' : g 0 ≠ 0 ∨ g 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hne fun i ↦ by fin_cases i <;> [exact h0.1; exact h0.2]
    have hsum : g 0 • e4Swapped 0 + g 1 • e4Swapped 1 = 0 := by
      simpa [Fin.sum_univ_two] using hg
    exact absurd (e4Swapped_minDist (g 0) (g 1) hne') (by rw [hsum, hammingNorm_zero]; omega)
  have hE_li : LinearIndependent (ZMod 3) EMat := expandZMod3_li he4_li
  have hE_eq : E = (Submodule.span GF9 (Set.range e4Swapped)).restrictScalars (ZMod 3) :=
    span_expandZMod3 e4Swapped
  have hd2 : Set.hammingMinDist (E : Set (Fin 4 → GF9)) = 3 := by
    have he0_mem : e4Swapped 0 ∈ E := hE_eq ▸ Submodule.subset_span ⟨0, rfl⟩
    have he0_ne : e4Swapped 0 ≠ 0 :=
      fun h0 ↦ one_ne_zero (α := GF9) (by simpa [e4Swapped_def] using congrFun h0 1)
    refine le_antisymm
      ((Set.hammingMinDist_le_hammingNorm E.zero_mem he0_mem he0_ne).trans e4Swapped0_wt.le)
      ((Set.le_hammingMinDist_iff_hammingNorm fun hbot ↦ he0_ne (by
        have : E = ⊥ := Submodule.toAddSubgroup_injective hbot
        rwa [this, Submodule.mem_bot] at he0_mem)).mpr fun u hu hu_ne ↦ ?_)
    change u ∈ E at hu
    rw [hE_eq, Submodule.restrictScalars_mem, Submodule.mem_span_range_iff_exists_fun GF9] at hu
    obtain ⟨c, rfl⟩ := hu; rw [Fin.sum_univ_two] at hu_ne ⊢
    exact e4Swapped_minDist (c 0) (c 1) (by by_contra! h0; exact hu_ne (by simp [h0.1, h0.2]))
  exact ⟨hE_li, hd2⟩

private lemma cor44_14_hacd :
    IsAltComplementaryDual (ZMod 3) GF9 ω9
      (Submodule.span (ZMod 3) (Set.range fun i : Fin 4 ↦
        Sum.elim (expandZMod3 (fun r ↦ rs10Row ((![2, 4] : Fin 2 → Fin 5) r)) i)
          (expandZMod3 e4Swapped i))) := by
  let G' := expandZMod3 (fun r ↦ rs10Row ((![2, 4] : Fin 2 → Fin 5) r))
  let EMat := expandZMod3 e4Swapped
  let rowGE : Fin 4 → Fin 10 ⊕ Fin 4 → GF9 := fun i ↦ Sum.elim (G' i) (EMat i)
  have hr0 : rowGE 0 = Sum.elim (rs10Row 2) (e4Swapped 0) :=
    congrArg₂ Sum.elim (expandZMod3_even _ 0) (expandZMod3_even _ 0)
  have hr1 : rowGE 1 = Sum.elim (ω9 • rs10Row 2) (ω9 • e4Swapped 0) :=
    congrArg₂ Sum.elim (expandZMod3_odd _ 0) (expandZMod3_odd _ 0)
  have hr2 : rowGE 2 = Sum.elim (rs10Row 4) (e4Swapped 1) :=
    congrArg₂ Sum.elim (expandZMod3_even _ 1) (expandZMod3_even _ 1)
  have hr3 : rowGE 3 = Sum.elim (ω9 • rs10Row 4) (ω9 • e4Swapped 1) :=
    congrArg₂ Sum.elim (expandZMod3_odd _ 1) (expandZMod3_odd _ 1)
  have hrs24 : hermitianInner (ZMod 3) GF9 (rs10Row 2) (rs10Row 4) = 0 :=
    (rs10_gram 2 4).trans (ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by decide))
  have h01 : traceAlternatingInner (ZMod 3) GF9 ω9 (rowGE 0) (rowGE 1) = 0 := by
    rw [hr0, hr1, traceAlt_sum_elim, hermitianInner_smul_right', hermitianInner_smul_right',
      (rs10_gram 2 2).trans (ite_eq_left_iff.mpr fun h ↦ (h ⟨rfl, rfl⟩).elim),
      e4Swapped_gram00, mul_one, ← map_add, ← mul_add,
      show quadConj (ZMod 3) GF9 ω9 * 2 + quadConj (ZMod 3) GF9 ω9 = 0 from by
        linear_combination quadConj (ZMod 3) GF9 ω9 * three_eq_zero_gf9, mul_zero, map_zero]
  have h02 : traceAlternatingInner (ZMod 3) GF9 ω9 (rowGE 0) (rowGE 2) = 2 := by
    rw [hr0, hr2, traceAlt_sum_elim, hrs24, mul_zero, map_zero, zero_add, e4Swapped_gram01,
      mul_add, mul_one, map_add, trace_γ9_ω9, trace_γ9_one, add_zero]
  have h12 : traceAlternatingInner (ZMod 3) GF9 ω9 (rowGE 1) (rowGE 2) = 0 := by
    rw [hr1, hr2, traceAlt_sum_elim, hermitianInner_smul_left', hermitianInner_smul_left', hrs24,
      mul_zero, mul_zero, map_zero, zero_add, e4Swapped_gram01,
      show ω9 * (ω9 + 1) = 1 from by linear_combination ω9_sq_add_ω9_add_two - three_eq_zero_gf9,
      mul_one, trace_γ9_one]
  have h13 : traceAlternatingInner (ZMod 3) GF9 ω9 (rowGE 1) (rowGE 3) = 1 := by
    have hee' : quadConj (ZMod 3) GF9 ω9 * (ω9 * (ω9 + 1)) = -(ω9 + 1) := by
      rw [← mul_assoc, mul_comm (quadConj (ZMod 3) GF9 ω9) ω9, ω9_mul_quadConj_ω9, neg_one_mul]
    rw [hr1, hr3, traceAlt_sum_elim, hermitianInner_smul_right', hermitianInner_smul_right',
      hermitianInner_smul_left', hermitianInner_smul_left', hrs24, mul_zero, mul_zero, mul_zero,
      map_zero, zero_add, e4Swapped_gram01, hee', mul_neg, map_neg, mul_add, mul_one, map_add,
      trace_γ9_ω9, trace_γ9_one, add_zero]; decide
  have h23 : traceAlternatingInner (ZMod 3) GF9 ω9 (rowGE 2) (rowGE 3) = 0 := by
    rw [hr2, hr3, traceAlt_sum_elim, hermitianInner_smul_right', hermitianInner_smul_right',
      (rs10_gram 4 4).trans (ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by decide)),
      e4Swapped_gram11, mul_zero, mul_zero, map_zero, add_zero]
  exact isAltComplementaryDual_of_forall rowGE fun b hb ↦ by
    have h2 := hb 2; rw [Fin.sum_univ_four, traceAlt_symm (rowGE 0), traceAlt_symm (rowGE 1),
      traceAlt_self, h02, h12, h23] at h2
    have hb0 : b 0 = 0 := (mul_eq_zero.mp (by simpa using h2 : b 0 * (-2) = 0)).resolve_right
      (by decide)
    have h3 := hb 3; rw [Fin.sum_univ_four, hb0, zero_mul, zero_add, traceAlt_symm (rowGE 1), h13,
      traceAlt_symm (rowGE 2), h23, traceAlt_self] at h3
    have hb1 : b 1 = 0 := by simpa using h3
    have h1 := hb 1; rw [Fin.sum_univ_four, hb0, hb1, zero_mul, zero_mul, zero_add, zero_add, h12,
      h13, mul_zero, zero_add, mul_one] at h1
    have h0 := hb 0; rw [Fin.sum_univ_four, hb0, hb1, h1, zero_mul, zero_mul, zero_mul, zero_add,
      zero_add, add_zero, h02] at h0
    have hb2 : b 2 = 0 := (mul_eq_zero.mp h0).resolve_right (by decide)
    ext i; fin_cases i <;> assumption

/-- Corollary 4.4, Code 4 data (`[[14, 2, 9; 6]]_3`): additive codes `(C, C', E)` over `GF9`
ready for `theorem_6_combining_additive_codes_eaqeccNe`, with exact distances `d₁ = 6`, `d₂ = 3`,
and an explicit weight-`9` codeword outside `span_𝔽₃(G | 0)`. -/
theorem exists_cor44_14_data :
    ∃ (C C' : Submodule (ZMod 3) (Fin 10 → GF9)) (E : Submodule (ZMod 3) (Fin 4 → GF9))
      (G : Fin 6 → (Fin 10 → GF9)) (G' : Fin 4 → (Fin 10 → GF9)) (EMat : Fin 4 → (Fin 4 → GF9)),
      LinearIndependent (ZMod 3) G ∧ Submodule.span (ZMod 3) (Set.range G) = C ∧
      LinearIndependent (ZMod 3) G' ∧ Submodule.span (ZMod 3) (Set.range G') = C' ∧
      LinearIndependent (ZMod 3) EMat ∧ Submodule.span (ZMod 3) (Set.range EMat) = E ∧
      Disjoint C C' ∧ C ⊔ C' ≤ additiveAltDual (ZMod 3) GF9 ω9 C ∧
      IsAltComplementaryDual (ZMod 3) GF9 ω9
        (Submodule.span (ZMod 3) (Set.range fun i : Fin 4 ↦ Sum.elim (G' i) (EMat i))) ∧
      Set.hammingMinDist ((C ⊔ C' : Submodule (ZMod 3) (Fin 10 → GF9)) : Set (Fin 10 → GF9)) = 6 ∧
      Set.hammingMinDist (E : Set (Fin 4 → GF9)) = 3 ∧
      ∃ w ∈ (Submodule.span (ZMod 3) (Set.range fun i : Fin 6 ↦ Sum.elim (G i) 0) ⊔
        Submodule.span (ZMod 3) (Set.range fun i : Fin 4 ↦ Sum.elim (G' i) (EMat i))),
        w ∉ Submodule.span (ZMod 3) (Set.range fun i : Fin 6 ↦ Sum.elim (G i) 0) ∧
        hammingNorm w = 9 := by
  let idxC : Fin 3 → Fin 5 := ![0, 1, 3]; let idxC' : Fin 2 → Fin 5 := ![2, 4]
  obtain ⟨hG_li, hG'_li, hdisj, hso, _, hd1⟩ :=
    rs10_split_core idxC idxC' (by decide) (by decide) (by decide) (by decide) (by decide)
  let G := expandZMod3 (fun r ↦ rs10Row (idxC r)); let G' := expandZMod3 (fun r ↦ rs10Row (idxC' r))
  let EMat := expandZMod3 e4Swapped
  let C := Submodule.span (ZMod 3) (Set.range G); let C' := Submodule.span (ZMod 3) (Set.range G')
  let E := Submodule.span (ZMod 3) (Set.range EMat)
  obtain ⟨hE_li, hd2⟩ := cor44_14_e2_dist
  have hacd := cor44_14_hacd
  have he0' : EMat ⟨2 * (0 : Fin 2).1, by omega⟩ = e4Swapped 0 := expandZMod3_even _ 0
  have he01 : e4Swapped 0 1 = 1 := by rw [e4Swapped_def]; rfl
  obtain ⟨w, hw_M, hw_not_M₀, hw_wt⟩ := rs10_comb_witness (d2 := 3) idxC idxC' EMat 1 2 rfl rfl 0
    rfl 1 (by rw [he0', he01]; exact one_ne_zero) (by rw [he0']; exact e4Swapped0_wt)
  exact ⟨C, C', E, G, G', EMat, hG_li, rfl, hG'_li, rfl, hE_li, rfl, hdisj, hso, hacd, hd1, hd2,
    w, hw_M, hw_not_M₀, hw_wt⟩

end RS10Constructions

end Papers.arxiv_2605_23119
