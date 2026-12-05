module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2608_18536.SparseMatching

import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic.Positivity

/-!
# Light-Cone Lower Bound for Random Matching Circuits (Proposition A.2)

This module formalizes the light-cone expectation bound and the gate-count and depth lower
bounds of Proposition A.2 (`\label{prop: light-cone}`, lines 193–200 and Appendix A.2,
lines 1130–1165) from Emile Anand, Elia Gorokhovsky, Jennifer Hritz, and Jingtong Sun,
*Good Stabilizer Codes from Shallow Clifford Circuits with Random Matchings*
(`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.expected_stepLightCone_card_le`: one-step bound
  $\mathbb{E}[|\mathrm{stepLightCone}(\sigma, S)|] \le |S|(1 + 2b / (n - 1))$.
* `Papers.arxiv_2608_18536.sparseLightConeDist`,
  `Papers.arxiv_2608_18536.sparseMatchingJointDist`,
  `Papers.arxiv_2608_18536.expected_circuitLightCone_card_le_exp`: marginal light-cone law,
  coupled circuit/light-cone execution law, and $\mathbb{E}[|L_T(i)|] \le \exp(2N / (n - 1))$.
* `Papers.arxiv_2608_18536.lightCone_gate_count_lower_bound`,
  `Papers.arxiv_2608_18536.lightCone_asymptotic_lower_bound`: Proposition A.2 proving
  $N \ge \frac{n - 1}{2}\ln(p(d + 1))$ as well as $N = \Omega(n \log n)$ and
  $T = \Omega(\log n)$.

## Source correspondence

* `arxiv_ver.tex`:
  - Section 1.3, Proposition A.2 (lines 193–200).
  - Appendix A.2, Proposition A.2 (`\label{prop: light-cone}`, lines 1132–1165).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped ENNReal

namespace Papers.arxiv_2608_18536

/-! ### 1. Uniform Permutation Counting and Expected Light-Cone Growth -/

private lemma card_perm_pair_eq {n : ℕ} {a b u v : Fin n} (hab : a ≠ b) (huv : u ≠ v) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ a = u ∧ σ b = v).card =
      (n - 2).factorial := by
  have hn2 : 2 ≤ n := by
    by_contra hlt; have : n < 2 := Nat.lt_of_not_ge hlt
    exact hab (Fin.ext (by omega))
  let S_ab : Finset (Fin n) := {a, b}
  let S_uv : Finset (Fin n) := {u, v}
  have hS_ab : S_ab.card = 2 := Finset.card_pair hab
  have hS_uv : S_uv.card = 2 := Finset.card_pair huv
  have hcompl_card : (Finset.univ \ S_ab).card = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hS_ab]
  have hcompl_uv : (Finset.univ \ S_uv).card = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hS_uv]
  let e_dom : ↥(Finset.univ \ S_ab) ≃ ↥(Finset.univ \ S_uv) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcompl_card])).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcompl_uv])).symm
  let τ : Equiv.Perm (Fin n) :=
    { toFun := fun k ↦
        if hka : k = a then u else if hkb : k = b then v else
          (e_dom ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [S_ab, hka, hkb]⟩⟩).1
      invFun := fun r ↦
        if hru : r = u then a else if hrv : r = v then b else
          (e_dom.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [S_uv, hru, hrv]⟩⟩).1
      left_inv := fun k ↦ by
        by_cases hka : k = a
        · subst hka; simp
        · by_cases hkb : k = b
          · subst hkb; simp [hab.symm, huv.symm]
          · have hmem : k ∈ Finset.univ \ S_ab :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [S_ab, hka, hkb]⟩
            have he_mem := (e_dom ⟨k, hmem⟩).2
            rw [Finset.mem_sdiff] at he_mem
            have hnot_uv : (e_dom ⟨k, hmem⟩).1 ≠ u ∧ (e_dom ⟨k, hmem⟩).1 ≠ v := by
              simpa [S_uv] using he_mem.2
            simp only [hka, hkb, ↓reduceDIte, hnot_uv.1, hnot_uv.2]
            exact congrArg Subtype.val (e_dom.symm_apply_apply ⟨k, hmem⟩)
      right_inv := fun r ↦ by
        by_cases hru : r = u
        · subst hru; simp
        · by_cases hrv : r = v
          · subst hrv; simp [huv.symm, hab.symm]
          · have hmem : r ∈ Finset.univ \ S_uv :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [S_uv, hru, hrv]⟩
            have he_mem := (e_dom.symm ⟨r, hmem⟩).2
            rw [Finset.mem_sdiff] at he_mem
            have hnot_ab : (e_dom.symm ⟨r, hmem⟩).1 ≠ a ∧ (e_dom.symm ⟨r, hmem⟩).1 ≠ b := by
              simpa [S_ab] using he_mem.2
            simp only [hru, hrv, ↓reduceDIte, hnot_ab.1, hnot_ab.2]
            exact congrArg Subtype.val (e_dom.apply_symm_apply ⟨r, hmem⟩) }
  have hτ_a : τ a = u := by simp [τ]
  have hτ_b : τ b = v := by simp [τ, hab.symm]
  have hsame : ∀ u' v' : Fin n, u' ≠ v' →
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ a = u' ∧ σ b = v').card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ a = u ∧ σ b = v).card := by
    intro u' v' huv'
    have hc_uv' : (Finset.univ \ ({u', v'} : Finset (Fin n))).card = n - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair huv']
    let e_uv' : ↥(Finset.univ \ S_uv) ≃ ↥(Finset.univ \ ({u', v'} : Finset (Fin n))) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcompl_uv])).trans
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hc_uv'])).symm
    let τ' : Equiv.Perm (Fin n) :=
      { toFun := fun k ↦
          if hku : k = u then u' else if hkv : k = v then v' else
            (e_uv' ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [S_uv, hku, hkv]⟩⟩).1
        invFun := fun k ↦
          if hku : k = u' then u else if hkv : k = v' then v else
            (e_uv'.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hku, hkv]⟩⟩).1
        left_inv := fun k ↦ by
          by_cases hku : k = u
          · subst hku; simp
          · by_cases hkv : k = v
            · subst hkv; simp [huv.symm, huv'.symm]
            · have hmem : k ∈ Finset.univ \ S_uv :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [S_uv, hku, hkv]⟩
              have he_mem := (e_uv' ⟨k, hmem⟩).2
              rw [Finset.mem_sdiff] at he_mem
              have hnot : (e_uv' ⟨k, hmem⟩).1 ≠ u' ∧ (e_uv' ⟨k, hmem⟩).1 ≠ v' := by
                simpa using he_mem.2
              simp only [hku, hkv, ↓reduceDIte, hnot.1, hnot.2]
              exact congrArg Subtype.val (e_uv'.symm_apply_apply ⟨k, hmem⟩)
        right_inv := fun k ↦ by
          by_cases hku : k = u'
          · subst hku; simp
          · by_cases hkv : k = v'
            · subst hkv; simp [huv'.symm, huv.symm]
            · have hmem : k ∈ Finset.univ \ ({u', v'} : Finset (Fin n)) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hku, hkv]⟩
              have he_mem := (e_uv'.symm ⟨k, hmem⟩).2
              rw [Finset.mem_sdiff] at he_mem
              have hnot : (e_uv'.symm ⟨k, hmem⟩).1 ≠ u ∧ (e_uv'.symm ⟨k, hmem⟩).1 ≠ v := by
                simpa [S_uv] using he_mem.2
              simp only [hku, hkv, ↓reduceDIte, hnot.1, hnot.2]
              exact congrArg Subtype.val (e_uv'.apply_symm_apply ⟨k, hmem⟩) }
    have hτ'u : τ' u = u' := by simp [τ']
    have hτ'v : τ' v = v' := by simp [τ', huv.symm]
    have hτ'symm_u : τ'.symm u' = u := by simpa using congrArg τ'.symm hτ'u.symm
    have hτ'symm_v : τ'.symm v' = v := by simpa using congrArg τ'.symm hτ'v.symm
    refine Finset.card_bij (fun σ _ ↦ τ'.symm * σ) ?_ ?_ ?_
    · intro σ hσ
      have hmem := Finset.mem_filter.mp hσ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp [Equiv.Perm.mul_apply, hmem.2.1, hτ'symm_u]
      · simp [Equiv.Perm.mul_apply, hmem.2.2, hτ'symm_v]
    · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
    · intro σ hσ
      have hmem := Finset.mem_filter.mp hσ
      refine ⟨τ' * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · simp [Equiv.Perm.mul_apply, hmem.2.1, hτ'u]
      · simp [Equiv.Perm.mul_apply, hmem.2.2, hτ'v]
      · exact inv_mul_cancel_left τ' σ
  have hsum :
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ a = p.1 ∧ σ b = p.2).card) =
        n.factorial := by
    have hperm_card : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← hperm_card, ← Finset.card_biUnion]
    · congr 1; ext σ
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨(σ a, σ b), σ.injective.ne hab, rfl, rfl⟩
    · intro p _ q _ hpq
      rw [Function.onFun, Finset.disjoint_left]
      intro σ h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      exact hpq (Prod.ext (h1'.1.symm.trans h2'.1) (h1'.2.symm.trans h2'.2))
  have hconst :
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ a = p.1 ∧ σ b = p.2).card) =
        (n * (n - 1)) *
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ a = u ∧ σ b = v).card := by
    have hcard_pairs : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)).card =
        n * (n - 1) := by
      have hcompl : Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) =
          Finset.univ \ Finset.univ.image (fun x : Fin n ↦ (x, x)) := by
        ext ⟨p₁, p₂⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun h ⟨x, hx1, hx2⟩ ↦ h (hx1.symm.trans hx2), fun h heq ↦ h ⟨p₁, rfl, heq⟩⟩
      rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin,
        Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).1,
        Finset.card_univ, Fintype.card_fin]
      rw [Nat.mul_sub_left_distrib, mul_one]
    have heach : ∀ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ a = p.1 ∧ σ b = p.2).card =
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ a = u ∧ σ b = v).card :=
      fun p hp ↦ hsame p.1 p.2 (Finset.mem_filter.mp hp).2
    rw [Finset.sum_congr rfl heach, Finset.sum_const, hcard_pairs, smul_eq_mul]
  have hfact : n.factorial = n * (n - 1) * (n - 2).factorial := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn2
    rw [add_comm 2 k]
    simp only [Nat.add_sub_cancel_right]
    rw [show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    have hsub : k + 1 + 1 - 1 = k + 1 := by omega
    rw [hsub]
    ring
  have hn1_pos : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  exact mul_left_cancel₀ hn1_pos.ne' (by rw [← hconst, hsum, hfact])

private lemma card_perm_pair_mem_notMem_eq {n : ℕ} {a c : Fin n} (hac : a ≠ c)
    (S : Finset (Fin n)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ a ∈ S ∧ σ c ∉ S).card =
      S.card * (n - S.card) * (n - 2).factorial := by
  let pairs := S ×ˢ (Finset.univ \ S)
  have hunion :
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ a ∈ S ∧ σ c ∉ S) =
        pairs.biUnion fun p ↦ Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          σ a = p.1 ∧ σ c = p.2 := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product, Finset.mem_sdiff, pairs]
    constructor
    · rintro ⟨ha, hc⟩; exact ⟨(σ a, σ c), ⟨ha, hc⟩, rfl, rfl⟩
    · rintro ⟨p, ⟨hp1, hp2⟩, h1, h2⟩; exact ⟨h1 ▸ hp1, h2 ▸ hp2⟩
  rw [hunion, Finset.card_biUnion]
  · have hpair_card (p : Fin n × Fin n) (hp : p ∈ pairs) :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ a = p.1 ∧ σ c = p.2).card =
          (n - 2).factorial := by
      have hp' := Finset.mem_product.mp hp
      have hne : p.1 ≠ p.2 := fun h ↦ (Finset.mem_sdiff.mp hp'.2).2 (h ▸ hp'.1)
      exact card_perm_pair_eq hac hne
    rw [Finset.sum_congr rfl hpair_card, Finset.sum_const, Finset.card_product,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  · intro p _ q _ hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    exact hpq (Prod.ext (h1'.1.symm.trans h2'.1) (h1'.2.symm.trans h2'.2))

/-- **One-step expected light-cone growth bound (Appendix A.2, lines 1140–1150)**:
for any subset $S \subseteq [n]$ and any $b$ with $2b \le n$, under a uniformly random matching
$\sigma \in S_n$,
$\mathbb{E}[|\mathrm{stepLightCone}(\sigma, S)|] \le |S|\bigl(1 + \frac{2b}{n - 1}\bigr)$. -/
theorem expected_stepLightCone_card_le {n b : ℕ} (hb : 2 * b ≤ n) (S : Finset (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n), ((stepLightCone hb σ S).card : ℝ)) / (n.factorial : ℝ) ≤
      (S.card : ℝ) * (1 + 2 * (b : ℝ) / ((n : ℝ) - 1)) := by
  by_cases hb0 : b = 0
  · subst hb0
    have hstep (σ : Equiv.Perm (Fin n)) : stepLightCone hb σ S = S := by
      simp [stepLightCone_def]
    simp_rw [hstep]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [mul_div_cancel_left₀ _ hfac]
    simp
  · have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero hb0
    have hn2 : 2 ≤ n := by omega
    let Tσ (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
      (Finset.univ : Finset (Fin b)).biUnion fun m ↦
        if sparsePairLeft hb σ m ∈ S ∧ sparsePairRight hb σ m ∉ S then
          {sparsePairRight hb σ m}
        else if sparsePairLeft hb σ m ∉ S ∧ sparsePairRight hb σ m ∈ S then
          {sparsePairLeft hb σ m}
        else ∅
    have hsub (σ : Equiv.Perm (Fin n)) : stepLightCone hb σ S ⊆ S ∪ Tσ σ := by
      intro q hq
      rcases Finset.mem_union.mp hq with hS | hU
      · exact Finset.mem_union_left _ hS
      · by_cases hqS : q ∈ S
        · exact Finset.mem_union_left _ hqS
        · refine Finset.mem_union_right _ ?_
          rcases Finset.mem_biUnion.mp hU with ⟨m, _, hm⟩
          refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, ?_⟩
          split_ifs at hm with h1
          · rcases Finset.mem_insert.mp hm with hqu | hqv
            · subst hqu
              have hv : sparsePairRight hb σ m ∈ S := h1.resolve_left hqS
              rw [ite_eq_right (not_and.mpr fun h _ ↦ hqS h), ite_eq_left ⟨hqS, hv⟩]
              exact Finset.mem_singleton_self _
            · have hqv_eq : q = sparsePairRight hb σ m := Finset.mem_singleton.mp hqv
              subst hqv_eq
              have hu : sparsePairLeft hb σ m ∈ S := h1.resolve_right hqS
              rw [ite_eq_left ⟨hu, hqS⟩]
              exact Finset.mem_singleton_self _
          · simp at hm
    have hcard_σ (σ : Equiv.Perm (Fin n)) :
        (stepLightCone hb σ S).card ≤
          S.card + ∑ m : Fin b,
            ((if sparsePairLeft hb σ m ∈ S ∧ sparsePairRight hb σ m ∉ S then 1 else 0) +
             (if sparsePairLeft hb σ m ∉ S ∧ sparsePairRight hb σ m ∈ S then 1 else 0)) := by
      refine (Finset.card_le_card (hsub σ)).trans ((Finset.card_union_le S (Tσ σ)).trans ?_)
      refine Nat.add_le_add_left ?_ _
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun m _ ↦ ?_)
      split_ifs <;> simp
    have hcount_lr (m : Fin b) :
        (∑ σ : Equiv.Perm (Fin n),
            if sparsePairLeft hb σ m ∈ S ∧ sparsePairRight hb σ m ∉ S then 1 else 0) =
          S.card * (n - S.card) * (n - 2).factorial := by
      let a : Fin n := ⟨2 * m.1, by omega⟩
      let c : Fin n := ⟨2 * m.1 + 1, by omega⟩
      have hac : a ≠ c := fun h ↦ by have hv := congrArg Fin.val h; dsimp [a, c] at hv; omega
      rw [← Finset.card_filter]
      exact card_perm_pair_mem_notMem_eq hac S
    have hcount_rl (m : Fin b) :
        (∑ σ : Equiv.Perm (Fin n),
            if sparsePairLeft hb σ m ∉ S ∧ sparsePairRight hb σ m ∈ S then 1 else 0) =
          S.card * (n - S.card) * (n - 2).factorial := by
      let a : Fin n := ⟨2 * m.1, by omega⟩
      let c : Fin n := ⟨2 * m.1 + 1, by omega⟩
      have hca : c ≠ a := fun h ↦ by have hv := congrArg Fin.val h; dsimp [a, c] at hv; omega
      have hfilt :
          (∑ σ : Equiv.Perm (Fin n),
              if sparsePairLeft hb σ m ∉ S ∧ sparsePairRight hb σ m ∈ S then 1 else 0) =
            (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ c ∈ S ∧ σ a ∉ S).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        change (if σ a ∉ S ∧ σ c ∈ S then 1 else 0) = if σ c ∈ S ∧ σ a ∉ S then 1 else 0
        by_cases h1 : σ a ∈ S <;> by_cases h2 : σ c ∈ S <;> simp [h1, h2]
      rw [hfilt]
      exact card_perm_pair_mem_notMem_eq hca S
    have hsum_nat :
        (∑ σ : Equiv.Perm (Fin n), (stepLightCone hb σ S).card) ≤
          n.factorial * S.card + b * (2 * (S.card * (n - S.card) * (n - 2).factorial)) := by
      calc
        ∑ σ : Equiv.Perm (Fin n), (stepLightCone hb σ S).card
            ≤ ∑ σ : Equiv.Perm (Fin n),
                (S.card + ∑ m : Fin b,
                  ((if sparsePairLeft hb σ m ∈ S ∧ sparsePairRight hb σ m ∉ S then 1 else 0) +
                   (if sparsePairLeft hb σ m ∉ S ∧ sparsePairRight hb σ m ∈ S then 1 else 0))) :=
              Finset.sum_le_sum fun σ _ ↦ hcard_σ σ
        _ = n.factorial * S.card +
              ∑ m : Fin b,
                ((∑ σ : Equiv.Perm (Fin n),
                    if sparsePairLeft hb σ m ∈ S ∧ sparsePairRight hb σ m ∉ S then 1 else 0) +
                 (∑ σ : Equiv.Perm (Fin n),
                    if sparsePairLeft hb σ m ∉ S ∧ sparsePairRight hb σ m ∈ S then 1 else 0)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
                Fintype.card_fin, smul_eq_mul, Finset.sum_comm]
              refine congrArg (n.factorial * S.card + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
              rw [Finset.sum_add_distrib]
        _ = n.factorial * S.card + b * (2 * (S.card * (n - S.card) * (n - 2).factorial)) := by
              congr 1
              simp_rw [hcount_lr, hcount_rl]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              ring_nf
    have hsum_real :
        (∑ σ : Equiv.Perm (Fin n), ((stepLightCone hb σ S).card : ℝ)) ≤
          (n.factorial : ℝ) * (S.card : ℝ) +
            (b : ℝ) * (2 * ((S.card : ℝ) * (n : ℝ) * ((n - 2).factorial : ℝ))) := by
      have hcast :
          (∑ σ : Equiv.Perm (Fin n), ((stepLightCone hb σ S).card : ℝ)) ≤
            (n.factorial : ℝ) * (S.card : ℝ) +
              (b : ℝ) * (2 * ((S.card : ℝ) * ((n - S.card : ℕ) : ℝ) *
                ((n - 2).factorial : ℝ))) := by
        exact_mod_cast hsum_nat
      have hnmS : ((n - S.card : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n S.card
      refine hcast.trans (add_le_add_right ?_ _)
      gcongr
    have hfact_r : (n.factorial : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).factorial : ℝ) := by
      have hfact : n.factorial = n * (n - 1) * (n - 2).factorial := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn2
        rw [add_comm 2 k]
        simp only [Nat.add_sub_cancel_right]
        rw [show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        have hsub_k : k + 1 + 1 - 1 = k + 1 := by omega
        rw [hsub_k]
        ring
      have h1_le : 1 ≤ n := by omega
      have hcast_f := congrArg (Nat.cast (R := ℝ)) hfact
      simpa [Nat.cast_sub h1_le] using hcast_f
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hnm2_pos : (0 : ℝ) < ((n - 2).factorial : ℝ) := by positivity
    refine (div_le_div_of_nonneg_right hsum_real hfac_pos.le).trans_eq ?_
    rw [hfact_r]
    field_simp [hnr_pos.ne', hnm1_pos.ne', hnm2_pos.ne']

/-- Marginal distribution of the forward light cone $L_t(i)$ under a depth-$t$ sparse random
matching circuit. -/
def sparseLightConeDist {n : ℕ} (T : ℕ) (B : ℕ → ℕ) (hB : ∀ r < T, 2 * B r ≤ n)
    (i : Fin n) : (t : ℕ) → t ≤ T → PMF (Finset (Fin n))
  | 0, _ => PMF.pure {i}
  | t + 1, ht =>
      (sparseLightConeDist T B hB i t (Nat.le_of_succ_le ht)).bind fun S ↦
        (PMF.uniformFintype (Equiv.Perm (Fin n))).map fun σ ↦ stepLightCone (hB t ht) σ S

/-- Coupled joint distribution over $(U_t, L_t(i))$ executing a depth-$t$ sparse random matching
circuit alongside the forward light cone of qubit $i$. -/
def sparseMatchingJointDist {n : ℕ} (T : ℕ) (B : ℕ → ℕ) (hB : ∀ r < T, 2 * B r ≤ n)
    (gDist : (r : ℕ) → Equiv.Perm (Fin n) →
      PMF (Fin (B r) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ))
    (i : Fin n) :
    (t : ℕ) → t ≤ T → PMF (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ × Finset (Fin n))
  | 0, _ => PMF.pure (1, {i})
  | t + 1, ht =>
      (sparseMatchingJointDist T B hB gDist i t (Nat.le_of_succ_le ht)).bind fun p ↦
        (PMF.uniformFintype (Equiv.Perm (Fin n))).bind fun σ ↦
          (gDist t σ).bind fun G ↦
            PMF.pure (sparseMatchingLayerMatrix (hB t ht) σ G * p.1,
              stepLightCone (hB t ht) σ p.2)

private lemma sparseMatchingJointDist_map_fst {n : ℕ} (T : ℕ) (B : ℕ → ℕ)
    (hB : ∀ r < T, 2 * B r ≤ n)
    (gDist : (r : ℕ) → Equiv.Perm (Fin n) →
      PMF (Fin (B r) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ))
    (i : Fin n) :
    ∀ (t : ℕ) (ht : t ≤ T),
      (sparseMatchingJointDist T B hB gDist i t ht).map Prod.fst =
        sparseMatchingCircuitDist T B hB gDist t ht
  | 0, _ => by simp [sparseMatchingJointDist, sparseMatchingCircuitDist, PMF.pure_map]
  | t + 1, ht => by
      simp only [sparseMatchingJointDist, sparseMatchingCircuitDist, PMF.map_bind, PMF.pure_map]
      rw [← sparseMatchingJointDist_map_fst T B hB gDist i t (Nat.le_of_succ_le ht), PMF.bind_map]
      rfl

private lemma sparseMatchingJointDist_map_snd {n : ℕ} (T : ℕ) (B : ℕ → ℕ)
    (hB : ∀ r < T, 2 * B r ≤ n)
    (gDist : (r : ℕ) → Equiv.Perm (Fin n) →
      PMF (Fin (B r) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ))
    (i : Fin n) :
    ∀ (t : ℕ) (ht : t ≤ T),
      (sparseMatchingJointDist T B hB gDist i t ht).map Prod.snd =
        sparseLightConeDist T B hB i t ht
  | 0, _ => by simp [sparseMatchingJointDist, sparseLightConeDist, PMF.pure_map]
  | t + 1, ht => by
      simp only [sparseMatchingJointDist, sparseLightConeDist, PMF.map_bind, PMF.pure_map]
      rw [← sparseMatchingJointDist_map_snd T B hB gDist i t (Nat.le_of_succ_le ht), PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun p ↦ ?_)
      have hconst (σ : Equiv.Perm (Fin n)) :
          ((gDist t σ).bind fun _ ↦ PMF.pure (stepLightCone (hB t ht) σ p.2)) =
            PMF.pure (stepLightCone (hB t ht) σ p.2) := by
        simp [PMF.bind_const]
      simp_rw [hconst]
      ext L
      dsimp only [Function.comp_apply]
      rw [PMF.bind_apply, PMF.map_apply]
      exact tsum_congr fun σ ↦ by simp [PMF.pure_apply]

private lemma supportedOn_of_mem_sparseMatchingJointDist_support {n : ℕ} (T : ℕ) (B : ℕ → ℕ)
    (hB : ∀ r < T, 2 * B r ≤ n)
    (gDist : (r : ℕ) → Equiv.Perm (Fin n) →
      PMF (Fin (B r) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ))
    (hgDist : ∀ r < T, ∀ σ : Equiv.Perm (Fin n), ∀ G ∈ (gDist r σ).support,
      ∀ m : Fin (B r), G m ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ)
    (i : Fin n) :
    ∀ (t : ℕ) (ht : t ≤ T) (p : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ × Finset (Fin n)),
      p ∈ (sparseMatchingJointDist T B hB gDist i t ht).support →
        SupportedOn p.2 (p.1 * pauliString (Function.update (0 : Fin n → Fin 4) i 1) * p.1ᴴ)
  | 0, _, p, hp => by
      rw [sparseMatchingJointDist, PMF.mem_support_pure_iff] at hp
      subst hp
      simpa using supportedOn_pauliX_singleton i
  | t + 1, ht, p, hp => by
      rw [sparseMatchingJointDist, PMF.mem_support_bind_iff] at hp
      rcases hp with ⟨p₀, hp₀, hp⟩
      rw [PMF.mem_support_bind_iff] at hp
      rcases hp with ⟨σ, _, hp⟩
      rw [PMF.mem_support_bind_iff] at hp
      rcases hp with ⟨G, hG, hp⟩
      rw [PMF.mem_support_pure_iff] at hp
      subst hp
      have ih := supportedOn_of_mem_sparseMatchingJointDist_support T B hB gDist hgDist i t
        (Nat.le_of_succ_le ht) p₀ hp₀
      have hconj :
          (sparseMatchingLayerMatrix (hB t ht) σ G * p₀.1) *
              pauliString (Function.update (0 : Fin n → Fin 4) i 1) *
              (sparseMatchingLayerMatrix (hB t ht) σ G * p₀.1)ᴴ =
            sparseMatchingLayerMatrix (hB t ht) σ G *
              (p₀.1 * pauliString (Function.update (0 : Fin n → Fin 4) i 1) * p₀.1ᴴ) *
              (sparseMatchingLayerMatrix (hB t ht) σ G)ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [hconj]
      exact supportedOn_conj_sparseMatchingLayerMatrix (hB t ht) σ G (hgDist t ht σ G hG) p₀.2 ih

/-- **Expected final light-cone bound (Appendix A.2, lines 1151–1154)**:
$\mathbb{E}[|L_t(i)|] \le \prod_{r < t} \bigl(1 + \frac{2 B_r}{n - 1}\bigr) \le
\exp\bigl(\frac{2}{n - 1} \sum_{r < t} B_r\bigr)$. -/
theorem expected_circuitLightCone_card_le_exp {n : ℕ} (T : ℕ) (B : ℕ → ℕ)
    (hB : ∀ r < T, 2 * B r ≤ n) (i : Fin n) :
    ∀ (t : ℕ) (ht : t ≤ T),
      (∑ S : Finset (Fin n), (sparseLightConeDist T B hB i t ht S).toReal * (S.card : ℝ)) ≤
        Real.exp (2 * (∑ r ∈ Finset.range t, (B r : ℝ)) / ((n : ℝ) - 1))
  | 0, _ => by
      rw [Finset.sum_eq_single {i}]
      · simp [sparseLightConeDist]
      · intro S _ hS; simp [sparseLightConeDist, PMF.pure_apply, hS]
      · intro h; exact (h (Finset.mem_univ _)).elim
  | t + 1, ht => by
      have ih := expected_circuitLightCone_card_le_exp T B hB i t (Nat.le_of_succ_le ht)
      let μ := sparseLightConeDist T B hB i t (Nat.le_of_succ_le ht)
      let f (S : Finset (Fin n)) :=
        (PMF.uniformFintype (Equiv.Perm (Fin n))).map fun σ ↦ stepLightCone (hB t ht) σ S
      have hmap_sum (S : Finset (Fin n)) :
          (∑ L : Finset (Fin n), (f S L).toReal * (L.card : ℝ)) =
            (∑ σ : Equiv.Perm (Fin n), ((stepLightCone (hB t ht) σ S).card : ℝ)) /
              (n.factorial : ℝ) := by
        have hterm (L : Finset (Fin n)) :
            (f S L).toReal =
              (∑ σ : Equiv.Perm (Fin n),
                if L = stepLightCone (hB t ht) σ S then (n.factorial : ℝ)⁻¹ else 0) := by
          dsimp [f]
          rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
          · refine Finset.sum_congr rfl fun σ _ ↦ ?_
            split_ifs
            · simp [PMF.uniformFintype_apply, Fintype.card_perm, Fintype.card_fin]
            · simp
          · intro σ _
            split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]
        simp_rw [hterm, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hinner (σ : Equiv.Perm (Fin n)) :
            (∑ L : Finset (Fin n),
                (if L = stepLightCone (hB t ht) σ S then (n.factorial : ℝ)⁻¹ else 0) *
                  (L.card : ℝ)) =
              ((stepLightCone (hB t ht) σ S).card : ℝ) * (n.factorial : ℝ)⁻¹ := by
          rw [Finset.sum_eq_single (stepLightCone (hB t ht) σ S)]
          · simp [mul_comm]
          · intro L _ hL; simp [hL]
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [hinner, ← Finset.sum_mul, div_eq_mul_inv]
      have hbind_sum :
          (∑ L : Finset (Fin n),
              (sparseLightConeDist T B hB i (t + 1) ht L).toReal * (L.card : ℝ)) =
            ∑ S : Finset (Fin n), (μ S).toReal *
              ((∑ σ : Equiv.Perm (Fin n), ((stepLightCone (hB t ht) σ S).card : ℝ)) /
                (n.factorial : ℝ)) := by
        have htoReal (L : Finset (Fin n)) :
            (sparseLightConeDist T B hB i (t + 1) ht L).toReal =
              ∑ S : Finset (Fin n), (μ S).toReal * (f S L).toReal := by
          change (μ.bind f L).toReal = _
          rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
          · refine Finset.sum_congr rfl fun S _ ↦ ENNReal.toReal_mul
          · intro S _
            exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
        simp_rw [htoReal, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← hmap_sum S, Finset.mul_sum]
        refine Finset.sum_congr rfl fun L _ ↦ by ring
      have hstep_le :
          (∑ L : Finset (Fin n),
              (sparseLightConeDist T B hB i (t + 1) ht L).toReal * (L.card : ℝ)) ≤
            (∑ S : Finset (Fin n), (μ S).toReal * (S.card : ℝ)) *
              (1 + 2 * (B t : ℝ) / ((n : ℝ) - 1)) := by
        rw [hbind_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun S _ ↦ ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (expected_stepLightCone_card_le (hB t ht) S)
          ENNReal.toReal_nonneg
      have h1_le_exp :
          1 + 2 * (B t : ℝ) / ((n : ℝ) - 1) ≤ Real.exp (2 * (B t : ℝ) / ((n : ℝ) - 1)) := by
        simpa [add_comm] using Real.add_one_le_exp (2 * (B t : ℝ) / ((n : ℝ) - 1))
      calc
        ∑ L : Finset (Fin n),
            (sparseLightConeDist T B hB i (t + 1) ht L).toReal * (L.card : ℝ)
            ≤ (∑ S : Finset (Fin n), (μ S).toReal * (S.card : ℝ)) *
                (1 + 2 * (B t : ℝ) / ((n : ℝ) - 1)) := hstep_le
        _ ≤ Real.exp (2 * (∑ r ∈ Finset.range t, (B r : ℝ)) / ((n : ℝ) - 1)) *
              Real.exp (2 * (B t : ℝ) / ((n : ℝ) - 1)) :=
            mul_le_mul ih h1_le_exp (by
              have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
                have : 1 ≤ n := by have := i.2; omega
                exact_mod_cast (by omega : 0 ≤ n - 1)
              positivity) (Real.exp_pos _).le
        _ = Real.exp (2 * (∑ r ∈ Finset.range (t + 1), (B r : ℝ)) / ((n : ℝ) - 1)) := by
            rw [← Real.exp_add, Finset.sum_range_succ]
            congr 1; ring

/-! ### 2. Measurability and Proposition A.2 -/

private lemma measurableSet_isClifford_lightCone {n : ℕ} :
    MeasurableSet {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ | IsClifford U} := by
  have hm (a b : Fin n → Fin 2) :
      Measurable fun U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ ↦ U a b := by
    change Measurable fun U : (Fin n → Fin 2) → (Fin n → Fin 2) → ℂ ↦ U a b
    exact (measurable_pi_apply b).comp (measurable_pi_apply a)
  have hmul_entry (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (x y : Fin n → Fin 2) :
      Measurable fun U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ ↦ (U * M * Uᴴ) x y := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.measurable_sum _ fun z _ ↦
      (Finset.measurable_sum _ fun w _ ↦ (hm x w).mul measurable_const).mul
        (continuous_star.measurable.comp (hm y z))
  have hunit_entry (x y : Fin n → Fin 2) :
      Measurable fun U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ ↦ (U * Uᴴ) x y := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.measurable_sum _ fun z _ ↦ (hm x z).mul (continuous_star.measurable.comp (hm y z))
  have hunit_meas :
      MeasurableSet {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ |
        U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ} := by
    have heq : {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ |
        U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ} =
        ⋂ x : Fin n → Fin 2, ⋂ y : Fin n → Fin 2,
          {U | (U * Uᴴ) x y = (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) x y} := by
      ext U
      simp [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.ext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun y ↦
      measurableSet_eq_fun (hunit_entry x y) measurable_const
  have heq : {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ | IsClifford U} =
      {U | U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ} ∩
        ⋂ ν : Fin n → Fin 4, ⋃ s : Bool, ⋃ μ : Fin n → Fin 4,
          ⋂ x : Fin n → Fin 2, ⋂ y : Fin n → Fin 2,
            {U | (U * pauliString ν * Uᴴ) x y =
              ((if s then (-1 : ℂ) else 1) • pauliString μ) x y} := by
    ext U
    simp only [Set.mem_ofPred_eq, isClifford_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_iUnion]
    exact and_congr_right fun _ ↦ forall_congr' fun ν ↦ exists_congr fun s ↦
      exists_congr fun μ ↦ Matrix.ext_iff.symm
  rw [heq]
  refine hunit_meas.inter (MeasurableSet.iInter fun ν ↦
    MeasurableSet.iUnion fun s ↦ MeasurableSet.iUnion fun μ ↦
      MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun y ↦ ?_)
  exact measurableSet_eq_fun (hmul_entry (pauliString ν) x y) measurable_const

private lemma measurableSet_hasCodeDistanceAtLeast_lightCone {n k d : ℕ} :
    MeasurableSet
      {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ | HasCodeDistanceAtLeast U k d} := by
  have hm (a b : Fin n → Fin 2) :
      Measurable fun U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ ↦ U a b := by
    change Measurable fun U : (Fin n → Fin 2) → (Fin n → Fin 2) → ℂ ↦ U a b
    exact (measurable_pi_apply b).comp (measurable_pi_apply a)
  have helem (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (x y : Fin k → Fin 2) :
      Measurable fun U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ ↦
        encodedMatrixElem U A x y := by
    simp only [encodedMatrixElem_def, encodedKet_apply]
    refine Finset.measurable_sum _ fun z₁ _ ↦ Finset.measurable_sum _ fun z₂ _ ↦ ?_
    exact ((continuous_star.measurable.comp (hm z₁ (logicalAncillaBasis x))).mul
      measurable_const).mul (hm z₂ (logicalAncillaBasis y))
  let x₀ : Fin k → Fin 2 := fun _ ↦ 0
  have heq : {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ | HasCodeDistanceAtLeast U k d} =
      ⋂ μ ∈ Finset.univ.filter (fun μ : Fin n → Fin 4 ↦
          1 ≤ pauliWeight μ ∧ pauliWeight μ ≤ d),
        ({U | (encodedMatrixElem U (pauliString μ) x₀ x₀).im = 0} ∩
          ⋂ x : Fin k → Fin 2, ⋂ y : Fin k → Fin 2,
            {U | encodedMatrixElem U (pauliString μ) x y =
              if x = y then encodedMatrixElem U (pauliString μ) x₀ x₀ else 0}) := by
    ext U
    simp only [Set.mem_ofPred_eq, hasCodeDistanceAtLeast_iff, Set.mem_iInter,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff]
    refine ⟨fun H μ hμ ↦ ?_, fun H μ h1 hd ↦ ?_⟩
    · rcases H μ hμ.1 hμ.2 with ⟨C, hC⟩
      refine ⟨?_, fun x y ↦ ?_⟩
      · have h0 := hC x₀ x₀
        simp only [↓reduceIte] at h0
        simp [h0]
      · have h0 := hC x₀ x₀
        simp only [↓reduceIte] at h0
        rw [hC x y, h0]
    · obtain ⟨him0, hxy⟩ := H μ ⟨h1, hd⟩
      refine ⟨(encodedMatrixElem U (pauliString μ) x₀ x₀).re, fun x y ↦ ?_⟩
      rw [hxy x y]
      have hre : ((encodedMatrixElem U (pauliString μ) x₀ x₀).re : ℂ) =
          encodedMatrixElem U (pauliString μ) x₀ x₀ := Complex.ext rfl him0.symm
      rw [hre]
  rw [heq]
  refine MeasurableSet.biInter (Finset.countable_toSet _) fun μ _ ↦ ?_
  have him_meas :
      MeasurableSet
        {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ |
          (encodedMatrixElem U (pauliString μ) x₀ x₀).im = 0} :=
    (measurableSet_singleton (0 : ℝ)).preimage
      (Complex.continuous_im.measurable.comp (helem (pauliString μ) x₀ x₀))
  refine him_meas.inter (MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun y ↦ ?_)
  refine measurableSet_eq_fun (helem (pauliString μ) x y) ?_
  split_ifs
  · exact helem (pauliString μ) x₀ x₀
  · exact measurable_const

/-- **Proposition A.2 (Light-cone gate-count lower bound,
lines 193–200 and 1132–1165)**: for an ensemble of $T$ independent sparse random-matching layers
placing arbitrary two-qubit unitary gates on $B_r \le n / 2$ uniformly random disjoint pairs in
layer $r$ ($N = \sum_{r=0}^{T-1} B_r$), if with probability at least $p > 0$ the resulting Clifford
encoder defines an $[n, k]$ stabilizer code of distance at least $d + 1$ ($1 \le k \le n$), then
$N \ge \frac{n - 1}{2} \ln(p(d + 1))$. -/
theorem lightCone_gate_count_lower_bound {n k d T : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (B : ℕ → ℕ) (hB : ∀ r < T, 2 * B r ≤ n)
    (gDist : (r : ℕ) → Equiv.Perm (Fin n) →
      PMF (Fin (B r) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ))
    (hgDist : ∀ r < T, ∀ σ : Equiv.Perm (Fin n), ∀ G ∈ (gDist r σ).support,
      ∀ m : Fin (B r), G m ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ)
    {p : ℝ} (hp : 0 < p)
    (hprob : p ≤ (sparseMatchingCircuitDist T B hB gDist T le_rfl).toMeasure.real
      {U | IsClifford U ∧ HasCodeDistanceAtLeast U k d}) :
    ((n : ℝ) - 1) / 2 * Real.log (p * ((d : ℝ) + 1)) ≤ ∑ r ∈ Finset.range T, (B r : ℝ) := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let ν₀ : Fin n → Fin 4 := Function.update (0 : Fin n → Fin 4) i₀ 1
  let J := sparseMatchingJointDist T B hB gDist i₀ T le_rfl
  let E : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
    {U | IsClifford U ∧ HasCodeDistanceAtLeast U k d}
  have hE_meas : MeasurableSet E :=
    measurableSet_isClifford_lightCone.inter measurableSet_hasCodeDistanceAtLeast_lightCone
  have hfst : J.map Prod.fst = sparseMatchingCircuitDist T B hB gDist T le_rfl :=
    sparseMatchingJointDist_map_fst T B hB gDist i₀ T le_rfl
  have hsnd : J.map Prod.snd = sparseLightConeDist T B hB i₀ T le_rfl :=
    sparseMatchingJointDist_map_snd T B hB gDist i₀ T le_rfl
  have hdet (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (L : Finset (Fin n))
      (hsupp : SupportedOn L (U * pauliString ν₀ * Uᴴ))
      (hU : IsClifford U) (hdist : HasCodeDistanceAtLeast U k d) :
      d + 1 ≤ L.card := by
    let s := cliffordConjSign U ν₀
    let μ := cliffordConjIndex U ν₀
    have hconj : U * pauliString ν₀ * Uᴴ = (if s then (-1 : ℂ) else 1) • pauliString μ :=
      hU.conj_pauliString ν₀
    rw [hconj] at hsupp
    have hsub_L : pauliSupport μ ⊆ L := pauliSupport_subset_of_supportedOn hsupp
    have hwt_le : pauliWeight μ ≤ L.card := (Finset.card_le_card hsub_L).trans_eq rfl
    have hν₀_log : IsLogicalAncillaPauli (k := k) ν₀ := by
      refine ⟨⟨i₀, hk1, by simp [ν₀]⟩, fun j hj ↦ ?_⟩
      have hjne : j ≠ i₀ := fun h ↦ by
        have hv : j.1 = 0 := congrArg Fin.val h
        omega
      left; simp [ν₀, hjne]
    have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    have hs_ne : (if s then (-1 : ℂ) else 1) ≠ 0 := by
      by_cases hs_true : s = true
      · rw [ite_eq_left hs_true]; norm_num
      · rw [ite_eq_right hs_true]; norm_num
    have hμ_ne : μ ≠ 0 := by
      intro h0
      have htr := congrArg Matrix.trace hconj
      have htrL : (U * pauliString ν₀ * Uᴴ).trace = (pauliString ν₀).trace := by
        have hU_mul : Uᴴ * U = 1 := by
          simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU.1
        rw [Matrix.trace_mul_comm (U * pauliString ν₀) Uᴴ, ← Matrix.mul_assoc, hU_mul,
          Matrix.one_mul]
      have hν₀_ne : ν₀ ≠ 0 := fun h ↦ by
        have := congrFun h i₀; simp [ν₀] at this
      rw [htrL, trace_pauliString, ite_eq_right hν₀_ne, h0, trace_smul, trace_pauliString,
        ite_eq_left rfl, smul_eq_mul] at htr
      exact mul_ne_zero hs_ne h2n htr.symm
    have hμ_pos : 1 ≤ pauliWeight μ := one_le_pauliWeight_iff.mpr hμ_ne
    have hnot_le : ¬ pauliWeight μ ≤ d := by
      intro hle
      have htr := (hasCodeDistanceAtLeast_iff_trace_eq_zero hkn hU).mp hdist ν₀ hν₀_log μ
        hμ_pos hle
      rw [hconj, Matrix.mul_smul, trace_smul, trace_pauliString_mul_pauliString, ite_eq_left rfl,
        smul_eq_mul] at htr
      exact mul_ne_zero hs_ne h2n htr
    omega
  have hmeas_le :
      (sparseMatchingCircuitDist T B hB gDist T le_rfl).toMeasure E ≤
        ∑ L : Finset (Fin n),
          if d + 1 ≤ L.card then sparseLightConeDist T B hB i₀ T le_rfl L else 0 := by
    rw [PMF.toMeasure_apply _ hE_meas, ← hfst]
    have h1 (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
        (J.map Prod.fst) U = ∑' L : Finset (Fin n), J (U, L) := by
      rw [PMF.map_apply, tsum_prod']
      dsimp only
      rw [tsum_eq_single U]
      · refine tsum_congr fun L ↦ ?_; simp
      · intro U' hU'
        exact tsum_eq_zero_iff.mpr fun L ↦ ite_eq_right (Ne.symm hU')
    have hU_eq (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
        E.indicator (J.map Prod.fst) U =
          ∑' L : Finset (Fin n), if U ∈ E then J (U, L) else 0 := by
      rw [Set.indicator_apply, h1 U]
      by_cases hUE : U ∈ E
      · rw [ite_eq_left hUE]
        exact tsum_congr fun L ↦ (ite_eq_left hUE).symm
      · rw [ite_eq_right hUE]
        exact (tsum_eq_zero_iff.mpr fun L ↦ ite_eq_right hUE).symm
    have hsum_eq :
        (∑' U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ, E.indicator (J.map Prod.fst) U) =
          ∑' p_pair : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ × Finset (Fin n),
            if p_pair.1 ∈ E then J p_pair else 0 := by
      rw [tsum_prod']
      exact tsum_congr hU_eq
    rw [hsum_eq]
    have hpt :
        (∑' p_pair : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ × Finset (Fin n),
            if p_pair.1 ∈ E then J p_pair else 0) ≤
          ∑' p_pair : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ × Finset (Fin n),
            if d + 1 ≤ p_pair.2.card then J p_pair else 0 := by
      refine tsum_le_tsum fun p_pair ↦ ?_
      by_cases hpJ : p_pair ∈ J.support
      · have hsupp := supportedOn_of_mem_sparseMatchingJointDist_support T B hB gDist hgDist i₀ T
          le_rfl p_pair hpJ
        split_ifs with h1 h2
        · exact le_rfl
        · exact (h2 (hdet p_pair.1 p_pair.2 hsupp h1.1 h1.2)).elim
        · exact zero_le
        · exact le_rfl
      · have hJ0 : J p_pair = 0 := by simpa [PMF.mem_support_iff] using hpJ
        simp [hJ0]
    refine hpt.trans_eq ?_
    rw [tsum_prod', tsum_comm, tsum_fintype]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    have hL_eq : sparseLightConeDist T B hB i₀ T le_rfl L =
        ∑' U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ, J (U, L) := by
      rw [← hsnd, PMF.map_apply, tsum_prod']
      dsimp only
      rw [tsum_comm, tsum_eq_single L]
      · refine tsum_congr fun U ↦ ?_; simp
      · intro L' hL'
        exact tsum_eq_zero_iff.mpr fun U ↦ ite_eq_right (Ne.symm hL')
    rw [hL_eq]
    by_cases hL : d + 1 ≤ L.card
    · rw [ite_eq_left hL]
      exact tsum_congr fun U ↦ ite_eq_left hL
    · rw [ite_eq_right hL]
      exact tsum_eq_zero_iff.mpr fun U ↦ ite_eq_right hL
  have hmarkov :
      ((d : ℝ) + 1) * p ≤
        ∑ L : Finset (Fin n),
          (sparseLightConeDist T B hB i₀ T le_rfl L).toReal * (L.card : ℝ) := by
    have hne_top :
        (∑ L : Finset (Fin n),
          if d + 1 ≤ L.card then sparseLightConeDist T B hB i₀ T le_rfl L else 0) ≠ ⊤ := by
      refine ne_of_lt (ENNReal.sum_lt_top.mpr fun L _ ↦ ?_)
      split_ifs <;> [exact (PMF.apply_ne_top _ _).lt_top; exact ENNReal.zero_lt_top]
    have htoReal := ENNReal.toReal_mono hne_top hmeas_le
    rw [ENNReal.toReal_sum (fun L _ ↦ by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])] at htoReal
    have hprob' : p ≤
        ((sparseMatchingCircuitDist T B hB gDist T le_rfl).toMeasure E).toReal := hprob
    have hsum_ind :
        (∑ L : Finset (Fin n),
            (if d + 1 ≤ L.card then sparseLightConeDist T B hB i₀ T le_rfl L else 0).toReal) *
          ((d : ℝ) + 1) ≤
          ∑ L : Finset (Fin n),
            (sparseLightConeDist T B hB i₀ T le_rfl L).toReal * (L.card : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun L _ ↦ ?_
      split_ifs with hL
      · have hLd : (d : ℝ) + 1 ≤ (L.card : ℝ) := by exact_mod_cast hL
        exact mul_le_mul_of_nonneg_left hLd ENNReal.toReal_nonneg
      · simp only [ENNReal.toReal_zero, zero_mul]
        exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    calc
      ((d : ℝ) + 1) * p
          ≤ ((d : ℝ) + 1) *
              ((sparseMatchingCircuitDist T B hB gDist T le_rfl).toMeasure E).toReal :=
            mul_le_mul_of_nonneg_left hprob' (by positivity)
      _ ≤ ((d : ℝ) + 1) *
            ∑ L : Finset (Fin n),
              (if d + 1 ≤ L.card then sparseLightConeDist T B hB i₀ T le_rfl L else 0).toReal :=
            mul_le_mul_of_nonneg_left htoReal (by positivity)
      _ = (∑ L : Finset (Fin n),
            (if d + 1 ≤ L.card then sparseLightConeDist T B hB i₀ T le_rfl L else 0).toReal) *
            ((d : ℝ) + 1) := mul_comm _ _
      _ ≤ ∑ L : Finset (Fin n),
            (sparseLightConeDist T B hB i₀ T le_rfl L).toReal * (L.card : ℝ) := hsum_ind
  have hexp := hmarkov.trans (expected_circuitLightCone_card_le_exp T B hB i₀ T le_rfl)
  have hpos_pd : 0 < p * ((d : ℝ) + 1) := by positivity
  have hlog : Real.log (p * ((d : ℝ) + 1)) ≤
      2 * (∑ r ∈ Finset.range T, (B r : ℝ)) / ((n : ℝ) - 1) := by
    rw [Real.log_le_iff_le_exp hpos_pd]
    linarith [hexp]
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hnm1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast (by omega : 0 ≤ n - 1)
  rcases eq_or_lt_of_le hnm1_nn with hzero | hpos_nm1
  · rw [← hzero]
    simp only [zero_div, zero_mul]
    exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  · have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ ((n : ℝ) - 1) / 2)
    refine hmul.trans_eq ?_
    field_simp [hpos_nm1.ne']

/-- **Proposition A.2 asymptotic corollary (`\label{prop: light-cone}`, lines 198 & 1158–1164)**:
when $p \ge p_0 > 0$ is bounded below by a positive constant and $d \ge \delta n$ for
$\delta > 0$, both $N = \Omega(n \log n)$ and $T = \Omega(\log n)$ hold for all large $n$. -/
theorem lightCone_asymptotic_lower_bound {p₀ δ : ℝ} (hp₀ : 0 < p₀) (hδ : 0 < δ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, ∀ {n k d T : ℕ}, N₀ ≤ n → 1 ≤ k → k ≤ n →
      δ * (n : ℝ) ≤ (d : ℝ) →
      ∀ (B : ℕ → ℕ) (hB : ∀ r < T, 2 * B r ≤ n)
        (gDist : (r : ℕ) → Equiv.Perm (Fin n) →
          PMF (Fin (B r) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)),
        (∀ r < T, ∀ σ : Equiv.Perm (Fin n), ∀ G ∈ (gDist r σ).support,
          ∀ m : Fin (B r), G m ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ) →
        p₀ ≤ (sparseMatchingCircuitDist T B hB gDist T le_rfl).toMeasure.real
          {U | IsClifford U ∧ HasCodeDistanceAtLeast U k d} →
        c₁ * (n : ℝ) * Real.log (n : ℝ) ≤ ∑ r ∈ Finset.range T, (B r : ℝ) ∧
          c₂ * Real.log (n : ℝ) ≤ (T : ℝ) := by
  refine ⟨1 / 8, by norm_num, 1 / 4, by norm_num,
    max 2 (Nat.ceil ((1 / (p₀ * δ)) ^ 2) + 1),
    fun {n k d T} hnN hk1 hkn hd B hB gDist hgDist hprob ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hnN
  have hnr : (0 : ℝ) < n := by positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hN_lb := lightCone_gate_count_lower_bound hk1 hkn B hB gDist hgDist hp₀ hprob
  have hceil : (1 / (p₀ * δ)) ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast (Nat.le_add_right _ 1).trans (le_trans (le_max_right _ _) hnN))
  have hsqrt : 1 / (p₀ * δ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (p₀ * δ))]
    exact Real.sqrt_le_sqrt hceil
  have hsqrt_le_pd : Real.sqrt (n : ℝ) ≤ p₀ * ((d : ℝ) + 1) := by
    have hmul : 1 ≤ (p₀ * δ) * Real.sqrt (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ p₀ * δ)
      rwa [mul_one_div_cancel (by positivity)] at h1
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (n : ℝ))
    rw [one_mul, mul_assoc, Real.mul_self_sqrt hnr.le] at hmul2
    calc
      Real.sqrt (n : ℝ) ≤ p₀ * (δ * (n : ℝ)) := by linarith only [hmul2]
      _ ≤ p₀ * (d : ℝ) := mul_le_mul_of_nonneg_left hd hp₀.le
      _ ≤ p₀ * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hp₀.le
  have hlog_sqrt : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (p₀ * ((d : ℝ) + 1)) := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hnr) hsqrt_le_pd
    rw [Real.log_sqrt hnr.le] at h1
    linarith
  have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hnm1_ge : (n : ℝ) / 4 ≤ ((n : ℝ) - 1) / 2 := by linarith
  have hnm1_nn : 0 ≤ ((n : ℝ) - 1) / 2 := by linarith
  have hN_asymp : (1 / 8 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤
      ∑ r ∈ Finset.range T, (B r : ℝ) := by
    calc
      (1 / 8 : ℝ) * (n : ℝ) * Real.log (n : ℝ)
          = ((n : ℝ) / 4) * ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by ring
      _ ≤ (((n : ℝ) - 1) / 2) * Real.log (p₀ * ((d : ℝ) + 1)) :=
          mul_le_mul hnm1_ge hlog_sqrt (by positivity) hnm1_nn
      _ ≤ ∑ r ∈ Finset.range T, (B r : ℝ) := hN_lb
  refine ⟨hN_asymp, ?_⟩
  have hsum_le_nT : 2 * (∑ r ∈ Finset.range T, (B r : ℝ)) ≤ (n : ℝ) * (T : ℝ) := by
    have hnat : 2 * (∑ r ∈ Finset.range T, B r) ≤ T * n := by
      calc
        2 * (∑ r ∈ Finset.range T, B r) = ∑ r ∈ Finset.range T, 2 * B r := Finset.mul_sum _ _ _
        _ ≤ ∑ _r ∈ Finset.range T, n := Finset.sum_le_sum fun r hr ↦
            hB r (Finset.mem_range.mp hr)
        _ = T * n := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have : 2 * (∑ r ∈ Finset.range T, (B r : ℝ)) ≤ (T : ℝ) * (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hT_mul : (n : ℝ) * ((1 / 4 : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * (T : ℝ) := by
    linarith [hN_asymp, hsum_le_nT]
  exact le_of_mul_le_mul_left hT_mul hnr

end Papers.arxiv_2608_18536
