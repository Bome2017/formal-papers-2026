module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolei Shao, Mengya Yue, "The unique limit
   subvariety of the max-plus variety and finite basis properties", arXiv:2609.25843,
   https://arxiv.org/abs/2609.25843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25843.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exclusion Characterization and Quadratic Representations in `varK`

This module formalizes the exclusion characterization of `TR6` inside `varA`, the equational
identities and local finiteness of `varK`, and the homogeneous quadratic representation theorem
in `varK`, proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25843.exclude_TR6_tfae`,
  `Papers.arxiv_2609_25843.not_mem_TR6_iff_le_eqP`,
  `Papers.arxiv_2609_25843.not_mem_TR6_iff_le_varK`.
- `Papers.arxiv_2609_25843.powSumTerm`,
  `Papers.arxiv_2609_25843.derives_sigmaK_cube_stable`,
  `Papers.arxiv_2609_25843.derives_sigmaK_pow_eq_cube`,
  `Papers.arxiv_2609_25843.powPos_eq_cube_of_mem_varK`,
  `Papers.arxiv_2609_25843.derives_sigmaK_triple_sum`,
  `Papers.arxiv_2609_25843.derives_sigmaK_cube_mul`,
  `Papers.arxiv_2609_25843.derives_sigmaK_cube_add_sq`,
  `Papers.arxiv_2609_25843.derives_sigmaK_long_word`,
  `Papers.arxiv_2609_25843.derives_sigmaK_linSumTerm_pow`,
  `Papers.arxiv_2609_25843.isLocallyFiniteClass_varK`.
- `Papers.arxiv_2609_25843.QuadraticRep`,
  `Papers.arxiv_2609_25843.exists_quadraticRep`.

## Source correspondence

- Source file: `SY.tex` (Section 3 and Section 4.1–4.4,
  lines 133–375).

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language CategoryTheory

namespace Papers.arxiv_2609_25843

/-! ### Semantic Unpacking of `varA` and `varK` -/

section SemanticUnpack

private structure IsModelVarA (S : Type*) [AddIdempSemiring S] [IsCommMul S] : Prop where
  mul_absorb : ∀ x y : S, x * y + x = x * y
  sq_absorb : ∀ x y : S, x * x + y * y + x * y = x * x + y * y

private structure IsModelVarK (S : Type*) [AddIdempSemiring S] [IsCommMul S] : Prop
    extends IsModelVarA S where
  chain_absorb : ∀ x₁ x₂ x₃ x₄ : S,
    x₁ * x₂ + x₂ * x₃ + x₃ * x₄ = x₁ * x₂ + x₂ * x₃ + x₃ * x₄ + x₁ * x₄

private lemma unpack_mem_varA {B : Bundled.{0} addIdempSemiring.Structure} (hB : B ∈ varA) :
    ∃ (inst1 : AddIdempSemiring B),
      @AddIdempSemiring.toStructure B inst1 = B.str ∧
      ∃ (instc : @IsCommMul B inst1.toMul), @IsModelVarA B inst1 instc := by
  rw [AiVariety.mem_iff, varA_def, coe_aiVarietyModels, sigmaA_def] at hB
  have hcomm : B ∈ modelsFinEquations.{0, 0, 0} (commAiAxioms : Set addIdempSemiring.FinEquation) :=
    modelsFinEquations_anti (Finset.coe_subset.mpr
      ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))) hB
  rcases models_commAiAxioms_iff.mp hcomm with ⟨inst1, inst2, hstr, hsemi⟩
  have hmod := mem_modelsFinEquations_iff.mp hB
  have hA0 := hmod eqA (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  have hB0 := hmod eqB (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  rcases B with ⟨β, str⟩
  dsimp only at inst1 inst2 hstr hsemi hA0 hB0
  subst hstr
  let _ := inst1
  let hc : IsCommMul β := isCommMul_of_toSemigroup_eq inst1 inst2 hsemi
  exact ⟨inst1, rfl, hc,
    ⟨(satisfiesEquation_eqA_iff (S := β)).mp hA0,
     (satisfiesEquation_eqB_iff (S := β)).mp hB0⟩⟩

private lemma unpack_mem_varK {B : Bundled.{0} addIdempSemiring.Structure} (hB : B ∈ varK) :
    ∃ (inst1 : AddIdempSemiring B),
      @AddIdempSemiring.toStructure B inst1 = B.str ∧
      ∃ (instc : @IsCommMul B inst1.toMul), @IsModelVarK B inst1 instc := by
  have hBA : B ∈ varA := varK_le_varA hB
  have hBP : SatisfiesEquation B eqP.2.1 eqP.2.2 := by
    rw [AiVariety.mem_iff, varK_def, coe_aiVarietyModels, mem_modelsFinEquations_iff] at hB
    exact hB eqP (Finset.mem_coe.mpr (by simp [sigmaK_def]))
  rcases unpack_mem_varA hBA with ⟨inst1, hstr, hc, hmA⟩
  rcases B with ⟨β, str⟩
  dsimp only at inst1 hstr hc hmA hBP
  subst hstr
  let _ := inst1
  exact ⟨inst1, rfl, hc, ⟨hmA, (satisfiesEquation_eqP_iff (S := β)).mp hBP⟩⟩

private lemma isModelVarK_of_mem_varK {S : Type} [AddIdempSemiring S] [IsCommMul S]
    (hS : AddIdempSemiring.bundled S ∈ varK) : IsModelVarK S := by
  have hmod := mem_modelsFinEquations_iff.mp hS
  have hP := hmod eqP (Finset.mem_coe.mpr (by simp [sigmaK_def]))
  have hA := hmod eqA (Finset.mem_coe.mpr (by simp [sigmaK_def, sigmaA_def]))
  have hB := hmod eqB (Finset.mem_coe.mpr (by simp [sigmaK_def, sigmaA_def]))
  exact ⟨⟨(satisfiesEquation_eqA_iff (S := S)).mp hA,
    (satisfiesEquation_eqB_iff (S := S)).mp hB⟩,
    (satisfiesEquation_eqP_iff (S := S)).mp hP⟩

private lemma bundled_mem_varK_of_model {S : Type} [AddIdempSemiring S] [IsCommMul S]
    (hm : IsModelVarK S) : AddIdempSemiring.bundled S ∈ varK := by
  rw [AiVariety.mem_iff, varK_def, coe_aiVarietyModels, mem_modelsFinEquations_iff]; intro e he
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | heA
  · exact (satisfiesEquation_eqP_iff (S := S)).mpr hm.chain_absorb
  · rcases Finset.mem_insert.mp heA with rfl | heB
    · exact (satisfiesEquation_eqA_iff (S := S)).mpr hm.mul_absorb
    · rcases Finset.mem_insert.mp heB with rfl | heC
      · exact (satisfiesEquation_eqB_iff (S := S)).mpr hm.sq_absorb
      · exact satisfies_commAiAxioms (S := S) e heC

private lemma satisfies_varK_of_eval {α : Type*} {s t : addIdempSemiring.Term α}
    (h : ∀ (S : Type) [AddIdempSemiring S] [IsCommMul S],
      IsModelVarK S → ∀ v : α → S, s.realize v = t.realize v) :
    ∀ B ∈ (varK : AiClass), SatisfiesEquation B s t := by
  intro B hB
  rcases unpack_mem_varK hB with ⟨inst1, hstr, hc, hmK⟩
  rcases B with ⟨β, str⟩
  dsimp only at inst1 hstr hc hmK
  subst hstr
  let _ := inst1
  exact fun v ↦ h β hmK v

private lemma derives_sigmaK_of_eval {α : Type} {s t : addIdempSemiring.Term α}
    (h : ∀ (S : Type) [AddIdempSemiring S] [IsCommMul S],
      IsModelVarK S → ∀ v : α → S, s.realize v = t.realize v) :
    Derives (sigmaK : Set addIdempSemiring.FinEquation) s t := by
  rw [derives_iff_forall_modelsFinEquations.{0, 0, 0, 0}]
  exact satisfies_varK_of_eval h

/-- Every bundled model `B ∈ varK` arises from a commutative additively idempotent semiring
whose bundled structure equals `B.str`. -/
theorem exists_addIdempSemiring_of_mem_varK
    {B : Bundled.{0} addIdempSemiring.Structure} (hB : B ∈ varK) :
    ∃ (inst1 : AddIdempSemiring B),
      @AddIdempSemiring.toStructure B inst1 = B.str ∧
      @IsCommMul B inst1.toMul := by
  rcases unpack_mem_varK hB with ⟨inst1, hstr, instc, _⟩
  exact ⟨inst1, hstr, instc⟩

/-- Semantic completeness principle for `sigmaK`: an identity `s ≈ t` is derivable from `sigmaK`
whenever it holds in every commutative `AddIdempSemiring` belonging to `varK`. -/
theorem derives_sigmaK_of_forall_mem_varK {α : Type} {s t : addIdempSemiring.Term α}
    (h : ∀ (S : Type) [AddIdempSemiring S] [IsCommMul S],
      AddIdempSemiring.bundled S ∈ varK → ∀ v : α → S, s.realize v = t.realize v) :
    Derives (sigmaK : Set addIdempSemiring.FinEquation) s t :=
  derives_sigmaK_of_eval fun S _ _ hm ↦ h S (bundled_mem_varK_of_model hm)

end SemanticUnpack

/-! ### The Exclusion Identity -/

section Exclusion

private lemma natLE_mul_left_of_varA {S : Type*} [AddIdempSemiring S] [IsCommMul S]
    (hm : IsModelVarA S) (x y : S) : AddIdempSemiring.natLE x (x * y) := by
  rw [AddIdempSemiring.natLE_iff, add_comm]
  exact hm.mul_absorb x y

private lemma natLE_mul_right_of_varA {S : Type*} [AddIdempSemiring S] [IsCommMul S]
    (hm : IsModelVarA S) (x y : S) : AddIdempSemiring.natLE y (x * y) := by
  rw [IsCommMul.mul_comm x y]; exact natLE_mul_left_of_varA hm y x

private lemma natLE_sq_add_sq_of_varA {S : Type*} [AddIdempSemiring S] [IsCommMul S]
    (hm : IsModelVarA S) (x y : S) : AddIdempSemiring.natLE (x * y) (x * x + y * y) := by
  rw [AddIdempSemiring.natLE_iff, add_comm]; exact hm.sq_absorb x y

/-- Multiplicative absorption `x ≤ x * y` in every commutative `AddIdempSemiring` in `varK`. -/
theorem natLE_mul_left_of_mem_varK {S : Type} [AddIdempSemiring S] [IsCommMul S]
    (hS : AddIdempSemiring.bundled S ∈ varK) (x y : S) :
    AddIdempSemiring.natLE x (x * y) :=
  natLE_mul_left_of_varA (isModelVarK_of_mem_varK hS).toIsModelVarA x y

/-- Square-sum dominance `x * y ≤ x * x + y * y` in every commutative `AddIdempSemiring`
in `varK`. -/
theorem natLE_sq_add_sq_of_mem_varK {S : Type} [AddIdempSemiring S] [IsCommMul S]
    (hS : AddIdempSemiring.bundled S ∈ varK) (x y : S) :
    AddIdempSemiring.natLE (x * y) (x * x + y * y) :=
  natLE_sq_add_sq_of_varA (isModelVarK_of_mem_varK hS).toIsModelVarA x y

/-- Every commutative word of length `1` is `CommWord.of x` for some variable `x`. -/
theorem eq_of_of_length_eq_one {α : Type*} {w : CommWord α} (h : w.length = 1) :
    ∃ x : α, w = CommWord.of x := by
  obtain ⟨m, hm⟩ := w; change m.card = 1 at h
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hm
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hx
  have hs : s = 0 := Multiset.card_eq_zero.mp (by simp only [Multiset.card_cons] at h; omega)
  subst hs; exact ⟨x, CommWord.ext (by simp)⟩

/-- Every commutative word of length `2` factors as `CommWord.of a * CommWord.of b`. -/
theorem eq_mul_of_length_eq_two {α : Type*} {w : CommWord α} (h : w.length = 2) :
    ∃ a b : α, w = CommWord.of a * CommWord.of b := by
  obtain ⟨m, hm⟩ := w; change m.card = 2 at h
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hm
  obtain ⟨s₁, rfl⟩ := Multiset.exists_cons_of_mem ha
  have hs₁ : s₁ ≠ 0 := Multiset.card_pos.mp (by simp only [Multiset.card_cons] at h; omega)
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hs₁
  obtain ⟨s₂, rfl⟩ := Multiset.exists_cons_of_mem hb
  have hs₂ : s₂ = 0 := Multiset.card_eq_zero.mp (by simp only [Multiset.card_cons] at h; omega)
  subst hs₂; exact ⟨a, b, CommWord.ext (by simp [Multiset.singleton_add])⟩

private lemma eval_factor_natLE {S α : Type*} [AddIdempSemiring S] [IsCommMul S]
    (hm : IsModelVarA S) (v : α → S) {r q : CommWord α} (hfac : r.IsFactorOf q) :
    AddIdempSemiring.natLE (r.eval v) (q.eval v) := by
  rcases CommWord.isFactorOf_iff_eq_or_exists_mul.mp hfac with rfl | ⟨p, rfl⟩
  · exact AddIdempSemiring.natLE_refl _
  · rw [CommWord.eval_mul]; exact natLE_mul_left_of_varA hm _ _

/-- Factor monotonicity `r.eval v ≤ q.eval v` whenever `r.IsFactorOf q` in a model of `varK`. -/
theorem eval_factor_natLE_of_mem_varK {S : Type} {α : Type*} [AddIdempSemiring S] [IsCommMul S]
    (hS : AddIdempSemiring.bundled S ∈ varK) (v : α → S) {r q : CommWord α}
    (hfac : r.IsFactorOf q) : AddIdempSemiring.natLE (r.eval v) (q.eval v) :=
  eval_factor_natLE (isModelVarK_of_mem_varK hS).toIsModelVarA v hfac

private lemma sq_factor_of_sum_count_ge_two {α : Type*} [DecidableEq α]
    {S : Type*} [AddIdempSemiring S] [IsCommMul S] (hm : IsModelVarA S)
    {A : Finset α} {q : CommWord α} (hsum : 2 ≤ ∑ a ∈ A, q.count a)
    (v : α → S) (y : S) (hv : ∀ a ∈ A, v a = y) :
    AddIdempSemiring.natLE (y * y) (q.eval v) := by
  by_cases h2 : ∃ a ∈ A, 2 ≤ q.count a
  · obtain ⟨a, haA, ha2⟩ := h2
    have hfac : (CommWord.of a * CommWord.of a).IsFactorOf q := by
      rw [CommWord.isFactorOf_iff_forall_count_le]; intro z
      by_cases hza : z = a; · subst hza; simp; omega
      · simp [Ne.symm hza]
    simpa [hv a haA] using eval_factor_natLE hm v hfac
  · push Not at h2
    let A₁ := A.filter fun a ↦ 1 ≤ q.count a
    have hcard : 1 < A₁.card := by
      have hle_sum : ∑ a ∈ A, q.count a ≤ A₁.card := calc
        ∑ a ∈ A, q.count a = ∑ a ∈ A₁, q.count a :=
          (Finset.sum_subset (Finset.filter_subset _ _) fun a ha hna ↦ by
            have : ¬ 1 ≤ q.count a := fun h1 ↦ hna (Finset.mem_filter.mpr ⟨ha, h1⟩); omega).symm
        _ ≤ ∑ _a ∈ A₁, 1 := Finset.sum_le_sum fun a ha ↦ by
          have := h2 a (Finset.mem_filter.mp ha).1; omega
        _ = A₁.card := by simp
      omega
    obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp hcard
    have ha₁c := (Finset.mem_filter.mp ha₁).2; have ha₂c := (Finset.mem_filter.mp ha₂).2
    have hfac : (CommWord.of a₁ * CommWord.of a₂).IsFactorOf q := by
      rw [CommWord.isFactorOf_iff_forall_count_le]; intro z
      rcases eq_or_ne z a₁ with rfl | hz1
      · simp only [CommWord.count_mul, CommWord.count_of, ↓reduceIte, hne.symm]; omega
      · rcases eq_or_ne z a₂ with rfl | hz2
        · simp only [CommWord.count_mul, CommWord.count_of, hne, ↓reduceIte]; omega
        · simp [Ne.symm hz1, Ne.symm hz2]
    simpa [hv a₁ (Finset.mem_filter.mp ha₁).1, hv a₂ (Finset.mem_filter.mp ha₂).1] using
      eval_factor_natLE hm v hfac

private lemma absorb_eqP_of_failed_TR6 {n : ℕ} {u : addIdempSemiring.Term (Fin n)}
    {q : CommWord (Fin n)} (hnot : ¬ SatisfiesEquation TR6 u (AddIdempSemiring.addTerm u q.toTerm))
    {S : Type} [AddIdempSemiring S] [IsCommMul S] (hm : IsModelVarA S)
    (huq : SatisfiesEquation S u (AddIdempSemiring.addTerm u q.toTerm)) :
    SatisfiesEquation S eqP.2.1 eqP.2.2 := by
  obtain ⟨ha, hb, ⟨A, B, hdisj, hvar, hpart⟩, hd⟩ := (not_satisfies_absorb_TR6_iff u q).mp hnot
  rw [satisfiesEquation_eqP_iff]; intro x₁ x₂ x₃ x₄
  let p : S := x₁ * x₂ + x₂ * x₃ + x₃ * x₄
  suffices hgoal : AddIdempSemiring.natLE (x₁ * x₄) p by
    rw [AddIdempSemiring.natLE_iff, add_comm] at hgoal; exact hgoal.symm
  have hp12 : AddIdempSemiring.natLE (x₁ * x₂) p := AddIdempSemiring.natLE_trans
    (AddIdempSemiring.natLE_add_left _ _) (AddIdempSemiring.natLE_add_left _ _)
  have hp23 : AddIdempSemiring.natLE (x₂ * x₃) p := AddIdempSemiring.natLE_trans
    (AddIdempSemiring.natLE_add_right _ _) (AddIdempSemiring.natLE_add_left _ _)
  have hp34 : AddIdempSemiring.natLE (x₃ * x₄) p := AddIdempSemiring.natLE_add_right _ _
  have hp1 := AddIdempSemiring.natLE_trans (natLE_mul_left_of_varA hm x₁ x₂) hp12
  have hp2 := AddIdempSemiring.natLE_trans (natLE_mul_right_of_varA hm x₁ x₂) hp12
  have hp3 := AddIdempSemiring.natLE_trans (natLE_mul_right_of_varA hm x₂ x₃) hp23
  have hp4 := AddIdempSemiring.natLE_trans (natLE_mul_right_of_varA hm x₃ x₄) hp34
  have habsorb : ∀ v : Fin n → S,
      (∀ w ∈ commWordSupport u, AddIdempSemiring.natLE (w.eval v) p) →
      AddIdempSemiring.natLE (q.eval v) p := fun v hw ↦ by
    have hqu : AddIdempSemiring.natLE (q.eval v) (u.realize v) := by
      rw [AddIdempSemiring.natLE_iff, add_comm, ← CommWord.realize_toTerm,
        ← AddIdempSemiring.realize_addTerm]; exact (huq v).symm
    exact AddIdempSemiring.natLE_trans hqu
      (by rw [realize_eq_finsetSum_commWordSupport, AddIdempSemiring.finsetSum_natLE_iff]; exact hw)
  by_cases hsub : q.content ⊆ u.varFinset
  · have hq2 : 2 ≤ q.length := by
      by_contra hlt
      obtain ⟨x, hq_of⟩ := eq_of_of_length_eq_one (w := q) (by have := q.one_le_length; omega)
      exact hd ⟨x, hsub (hq_of ▸ by simp), hq_of⟩
    by_cases hsame : 2 ≤ ∑ a ∈ A, q.count a ∨ 2 ≤ ∑ a ∈ B, q.count a
    · have hpart_sq : ∀ (A' B' : Finset (Fin n)), Disjoint A' B' →
          (∀ w ∈ commWordSupport u, w.length = 2 →
            ∃ a ∈ A', ∃ b ∈ B', w = CommWord.of a * CommWord.of b) →
          2 ≤ ∑ a ∈ A', q.count a → ∀ y₁ y₂ : S, AddIdempSemiring.natLE (y₁ * y₂) p →
            AddIdempSemiring.natLE (y₁ * y₁) p := by
        intro A' B' hdisj' hpart' hsum' y₁ y₂ hy12
        have hy1 := AddIdempSemiring.natLE_trans (natLE_mul_left_of_varA hm y₁ y₂) hy12
        have hy2 := AddIdempSemiring.natLE_trans (natLE_mul_right_of_varA hm y₁ y₂) hy12
        let v : Fin n → S := fun a ↦ if a ∈ A' then y₁ else y₂
        refine AddIdempSemiring.natLE_trans
          (sq_factor_of_sum_count_ge_two hm hsum' v y₁ fun a ha ↦ by simp [v, ha])
          (habsorb v fun w hw ↦ ?_)
        have h12 : w.length = 1 ∨ w.length = 2 := by
          have := w.one_le_length; have := (hb w hw).2; omega
        rcases h12 with h1 | h2
        · obtain ⟨a, rfl⟩ := eq_of_of_length_eq_one h1; simp only [CommWord.eval_of, v]
          split_ifs <;> assumption
        · obtain ⟨a, haA', b, hbB', rfl⟩ := hpart' w hw h2
          simpa [v, haA', Finset.disjoint_right.mp hdisj' hbB'] using hy12
      have hp43 : AddIdempSemiring.natLE (x₄ * x₃) p := IsCommMul.mul_comm x₄ x₃ ▸ hp34
      obtain ⟨hx1sq, hx4sq⟩ :
          AddIdempSemiring.natLE (x₁ * x₁) p ∧ AddIdempSemiring.natLE (x₄ * x₄) p := by
        rcases hsame with hA2 | hB2
        · exact ⟨hpart_sq A B hdisj hpart hA2 x₁ x₂ hp12, hpart_sq A B hdisj hpart hA2 x₄ x₃ hp43⟩
        · have hpartB : ∀ w ∈ commWordSupport u, w.length = 2 →
              ∃ b ∈ B, ∃ a ∈ A, w = CommWord.of b * CommWord.of a := fun w hw h2 ↦
            let ⟨a, haA, b, hbB, hw_eq⟩ := hpart w hw h2
            ⟨b, hbB, a, haA, hw_eq.trans (mul_comm _ _)⟩
          exact ⟨hpart_sq B A hdisj.symm hpartB hB2 x₁ x₂ hp12,
            hpart_sq B A hdisj.symm hpartB hB2 x₄ x₃ hp43⟩
      exact AddIdempSemiring.natLE_trans (natLE_sq_add_sq_of_varA hm x₁ x₄)
        (AddIdempSemiring.add_natLE_iff.mpr ⟨hx1sq, hx4sq⟩)
    · push Not at hsame
      have hsum_tot : ∑ a ∈ A, q.count a + ∑ a ∈ B, q.count a = q.length := by
        rw [← Finset.sum_union hdisj, ← hvar, ← q.sum_count_eq_length]
        exact (Finset.sum_subset hsub fun a _ hna ↦ by
          by_contra hc
          exact hna (CommWord.mem_content_iff_count_pos.mpr (Nat.pos_of_ne_zero hc))).symm
      have hsumA1 : ∑ a ∈ A, q.count a = 1 := by omega
      have hsumB1 : ∑ a ∈ B, q.count a = 1 := by omega
      obtain ⟨s, hsA, hsc⟩ : ∃ s ∈ A, 0 < q.count s := by
        by_contra hall; push Not at hall
        have h0 : ∑ a ∈ A, q.count a = 0 := Finset.sum_eq_zero fun a ha ↦
          Nat.le_zero.mp (hall a ha)
        omega
      obtain ⟨t, htB, htc⟩ : ∃ t ∈ B, 0 < q.count t := by
        by_contra hall; push Not at hall
        have h0 : ∑ a ∈ B, q.count a = 0 := Finset.sum_eq_zero fun a ha ↦
          Nat.le_zero.mp (hall a ha)
        omega
      have hst_ne : s ≠ t := fun hEq ↦ Finset.disjoint_left.mp hdisj hsA (hEq ▸ htB)
      have hq_eq : q = CommWord.of s * CommWord.of t := by
        apply CommWord.ext_count; intro z
        rcases eq_or_ne z s with rfl | hzs
        · have := Finset.single_le_sum (f := q.count) (fun _ _ ↦ Nat.zero_le _) hsA
          simp only [CommWord.count_mul, CommWord.count_of, ↓reduceIte, hst_ne.symm]; omega
        · rcases eq_or_ne z t with rfl | hzt
          · have := Finset.single_le_sum (f := q.count) (fun _ _ ↦ Nat.zero_le _) htB
            simp only [CommWord.count_mul, CommWord.count_of, hst_ne, ↓reduceIte]; omega
          · simp only [CommWord.count_mul, CommWord.count_of, Ne.symm hzs, Ne.symm hzt, ↓reduceIte,
              add_zero]
            by_contra hpos
            have hz_var := hsub (CommWord.mem_content_iff_count_pos.mpr (Nat.pos_of_ne_zero hpos))
            rw [hvar, Finset.mem_union] at hz_var; rcases hz_var with hzA | hzB
            · have h2 : q.count s + q.count z ≤ ∑ a ∈ A, q.count a := by
                simpa [Finset.sum_pair (Ne.symm hzs)] using Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.insert_subset_iff.mpr ⟨hsA, Finset.singleton_subset_iff.mpr hzA⟩)
                  (fun _ _ _ ↦ Nat.zero_le _)
              omega
            · have h2 : q.count t + q.count z ≤ ∑ a ∈ B, q.count a := by
                simpa [Finset.sum_pair (Ne.symm hzt)] using Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.insert_subset_iff.mpr ⟨htB, Finset.singleton_subset_iff.mpr hzB⟩)
                  (fun _ _ _ ↦ Nat.zero_le _)
              omega
      let v : Fin n → S := fun a ↦
        if a = s then x₁ else if a = t then x₄ else if a ∈ A then x₃ else x₂
      have hqp : AddIdempSemiring.natLE (q.eval v) p := habsorb v fun w hw ↦ by
        have h12 : w.length = 1 ∨ w.length = 2 := by
          have := w.one_le_length; have := (hb w hw).2; omega
        rcases h12 with h1 | h2
        · obtain ⟨a, rfl⟩ := eq_of_of_length_eq_one h1; simp only [CommWord.eval_of, v]
          split_ifs <;> assumption
        · obtain ⟨a, haA, b, hbB, rfl⟩ := hpart w hw h2
          have hne_st : ¬ (a = s ∧ b = t) := fun ⟨has, hbt⟩ ↦ ha (by rwa [hq_eq, ← has, ← hbt])
          have hat : a ≠ t := fun hEq ↦ Finset.disjoint_left.mp hdisj haA (hEq ▸ htB)
          have hbs : b ≠ s := fun hEq ↦ Finset.disjoint_right.mp hdisj hbB (hEq ▸ hsA)
          have hbA : b ∉ A := Finset.disjoint_right.mp hdisj hbB
          by_cases has : a = s
          · have hbt : b ≠ t := fun hbt ↦ hne_st ⟨has, hbt⟩
            simpa [v, has, hbs, hbt, hbA] using hp12
          · by_cases hbt : b = t
            · subst hbt; simpa [v, has, hat, haA, hst_ne.symm] using hp34
            · rw [CommWord.eval_mul, CommWord.eval_of, CommWord.eval_of]
              simp only [v, has, hat, haA, hbs, hbt, hbA, ↓reduceIte]
              exact IsCommMul.mul_comm x₃ x₂ ▸ hp23
      simpa [hq_eq, v, hst_ne.symm] using hqp
  · rw [Finset.not_subset] at hsub; obtain ⟨t, htq, htu⟩ := hsub
    have htA : t ∉ A := fun h ↦ htu (hvar ▸ Finset.mem_union_left B h)
    have htB : t ∉ B := fun h ↦ htu (hvar ▸ Finset.mem_union_right A h)
    let v : Fin n → S := fun a ↦
      if a ∈ A then x₂ else if a ∈ B then x₃ else if a = t then x₁ * x₄ else x₂
    have hqp : AddIdempSemiring.natLE (q.eval v) p := habsorb v fun w hw ↦ by
      have h12 : w.length = 1 ∨ w.length = 2 := by
        have := w.one_le_length; have := (hb w hw).2; omega
      rcases h12 with h1 | h2
      · obtain ⟨a, hw_eq⟩ := eq_of_of_length_eq_one h1
        have ha_var : a ∈ u.varFinset :=
          (varFinset_eq_biUnion_content u).symm ▸ Finset.mem_biUnion.mpr ⟨w, hw, hw_eq ▸ by simp⟩
        rw [hvar, Finset.mem_union] at ha_var; rw [hw_eq, CommWord.eval_of]
        rcases ha_var with haA | haB
        · simpa [v, haA] using hp2
        · simpa [v, Finset.disjoint_right.mp hdisj haB, haB] using hp3
      · obtain ⟨a, haA, b, hbB, rfl⟩ := hpart w hw h2
        simpa [v, haA, Finset.disjoint_right.mp hdisj hbB, hbB] using hp23
    have hfac : (CommWord.of t).IsFactorOf q := by
      rw [CommWord.isFactorOf_iff_forall_count_le]; intro z
      by_cases hzt : z = t
      · subst hzt; simpa using Nat.succ_le_of_lt (CommWord.mem_content_iff_count_pos.mp htq)
      · simp [Ne.symm hzt]
    simpa [v, htA, htB] using AddIdempSemiring.natLE_trans (eval_factor_natLE hm v hfac) hqp

/-- Exclusion characterization inside `varA`: for `V ≤ varA`, `TR6 ∉ V`,
`V ≤ aiVarietyModels {eqP}`, and `V ≤ varK` are equivalent. -/
theorem exclude_TR6_tfae {V : AiVariety} (hVA : V ≤ varA) :
    List.TFAE [AddIdempSemiring.bundled TR6 ∉ V, V ≤ aiVarietyModels {eqP}, V ≤ varK] := by
  tfae_have 1 → 2 := by
    intro hnot B hBV
    have hVeq := isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp
      V.isEquationalVariety
    have hnot_mod : AddIdempSemiring.bundled TR6 ∉
        modelsFinEquations.{0, 0, 0} (finEquationalTheory (V : AiClass)) := by rwa [← hVeq]
    rw [mem_modelsFinEquations_iff] at hnot_mod; push Not at hnot_mod
    obtain ⟨⟨n, t₁, t₂⟩, heV, hnotTR⟩ := hnot_mod
    change ¬ SatisfiesEquation TR6 t₁ t₂ at hnotTR
    rw [satisfiesEquation_iff_forall_commWordSupport_absorb] at hnotTR
    have hex : ∃ (u : addIdempSemiring.Term (Fin n)) (q : CommWord (Fin n)),
        (∀ M ∈ V, SatisfiesEquation M u (AddIdempSemiring.addTerm u q.toTerm)) ∧
        ¬ SatisfiesEquation TR6 u (AddIdempSemiring.addTerm u q.toTerm) := by
      by_cases h1 : ∀ w ∈ commWordSupport t₂,
          SatisfiesEquation TR6 t₁ (AddIdempSemiring.addTerm t₁ w.toTerm)
      · have h2 : ¬ ∀ w ∈ commWordSupport t₁,
            SatisfiesEquation TR6 t₂ (AddIdempSemiring.addTerm t₂ w.toTerm) :=
          fun h2 ↦ hnotTR ⟨h1, h2⟩
        push Not at h2; obtain ⟨q, hq, hnotq⟩ := h2
        refine ⟨t₂, q, fun M hMV ↦ ?_, hnotq⟩
        rcases unpack_mem_varA (hVA hMV) with ⟨inst1, hstr, hc, _⟩
        rcases M with ⟨μ, str⟩; dsimp only at inst1 hstr hc; subst hstr; let _ := inst1
        exact ((satisfiesEquation_iff_forall_commWordSupport_absorb t₁ t₂).mp (heV _ hMV)).2 q hq
      · push Not at h1; obtain ⟨q, hq, hnotq⟩ := h1
        refine ⟨t₁, q, fun M hMV ↦ ?_, hnotq⟩
        rcases unpack_mem_varA (hVA hMV) with ⟨inst1, hstr, hc, _⟩
        rcases M with ⟨μ, str⟩; dsimp only at inst1 hstr hc; subst hstr; let _ := inst1
        exact ((satisfiesEquation_iff_forall_commWordSupport_absorb t₁ t₂).mp (heV _ hMV)).1 q hq
    obtain ⟨u, q, huqV, hnotq⟩ := hex
    rw [coe_aiVarietyModels, mem_modelsFinEquations_iff]; rintro e rfl
    have hBuq := huqV B hBV
    rcases unpack_mem_varA (hVA hBV) with ⟨inst1, hstr, hc, hmA⟩
    rcases B with ⟨β, str⟩; dsimp only at inst1 hstr hc hmA hBuq; subst hstr; let _ := inst1
    exact absorb_eqP_of_failed_TR6 hnotq hmA hBuq
  tfae_have 2 → 3 := fun hVP ↦ varK_eq_varA_inf ▸ le_inf hVA hVP
  tfae_have 3 → 1 := fun hVK hTR ↦ by
    have hPK : varK ≤ aiVarietyModels {eqP} := varK_eq_varA_inf ▸ inf_le_right
    have hsat := hPK (hVK hTR)
    rw [coe_aiVarietyModels, mem_modelsFinEquations_iff] at hsat
    exact not_satisfies_eqP_TR6 (hsat eqP rfl)
  tfae_finish

/-- For any subvariety `V ≤ varA`, `TR6 ∉ V` iff `V` satisfies `eqP`. -/
theorem not_mem_TR6_iff_le_eqP {V : AiVariety} (hVA : V ≤ varA) :
    AddIdempSemiring.bundled TR6 ∉ V ↔ V ≤ aiVarietyModels {eqP} :=
  (exclude_TR6_tfae hVA).out 1 2

/-- For any subvariety `V ≤ varA`, `TR6 ∉ V` iff `V ≤ varK`. -/
theorem not_mem_TR6_iff_le_varK {V : AiVariety} (hVA : V ≤ varA) :
    AddIdempSemiring.bundled TR6 ∉ V ↔ V ≤ varK :=
  (exclude_TR6_tfae hVA).out 1 3

end Exclusion

/-! ### Equational Laws and Local Finiteness of `varK` -/

section EquationalLawsVarK

private lemma powPos_three_eq {M : Type*} [Mul M] (x : M) : powPos x 3 = x * x * x := rfl
private lemma powPos_four_eq {M : Type*} [Mul M] (x : M) : powPos x 4 = x * x * x * x := rfl

private lemma cube_stable_elem {S : Type*} [AddIdempSemiring S] [IsCommMul S]
    (hm : IsModelVarK S) (x : S) : powPos x 4 = powPos x 3 := by
  have hP := hm.chain_absorb (x * x) x x (x * x)
  rw [hm.mul_absorb (x * x) x, (mul_assoc x x x).symm, AddIdempSemiring.add_self,
    (mul_assoc (x * x) x x).symm] at hP
  rw [powPos_four_eq, powPos_three_eq, ← hm.mul_absorb (x * x * x) x, add_comm, ← hP]

private lemma powPos_eq_cube_elem {S : Type*} [AddIdempSemiring S] [IsCommMul S]
    (hm : IsModelVarK S) (x : S) {k : ℕ} (hk : 3 ≤ k) : powPos x k = powPos x 3 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show 3 + (d + 1) = (3 + d) + 1 by omega, powPos_succ x (by omega),
      ih (Nat.le_add_right 3 d), ← powPos_succ x (by decide : 1 ≤ 3), cube_stable_elem hm x]

/-- `sigmaK` derives `x^4 ≈ x^3`. -/
theorem derives_sigmaK_cube_stable :
    Derives (sigmaK : Set addIdempSemiring.FinEquation)
      (powPosTerm (.var (0 : Fin 1)) 4) (powPosTerm (.var 0) 3) :=
  derives_sigmaK_of_eval fun _ _ _ hm v ↦ cube_stable_elem hm (v 0)

/-- `sigmaK` derives `x^k ≈ x^3` for all `3 ≤ k`. -/
theorem derives_sigmaK_pow_eq_cube {k : ℕ} (hk : 3 ≤ k) :
    Derives (sigmaK : Set addIdempSemiring.FinEquation)
      (powPosTerm (.var (0 : Fin 1)) k) (powPosTerm (.var 0) 3) :=
  derives_sigmaK_of_eval fun _ _ _ hm v ↦ by
    rw [realize_powPosTerm, realize_powPosTerm, Term.realize_var]
    exact powPos_eq_cube_elem hm (v 0) hk

/-- Element-level power stabilization `x^k = x^3` (`3 ≤ k`) in every member of `varK`. -/
theorem powPos_eq_cube_of_mem_varK {S : Type} [AddIdempSemiring S]
    (hS : AddIdempSemiring.bundled S ∈ varK) (x : S) {k : ℕ} (hk : 3 ≤ k) :
    powPos x k = powPos x 3 := by
  have hsat : SatisfiesEquation S (powPosTerm (.var (0 : Fin 1)) k) (powPosTerm (.var 0) 3) :=
    (derives_sigmaK_pow_eq_cube hk).sound (mem_modelsFinEquations_iff.mp hS)
  simpa using hsat (![x] : Fin 1 → S)

private lemma triple_sum_elem {S : Type*} [AddIdempSemiring S] [IsCommMul S]
    (hm : IsModelVarK S) (x y z : S) :
    x * y * z = powPos x 3 + powPos y 3 + powPos z 3 := by
  have hsq_tr : ∀ a b c : S, AddIdempSemiring.natLE (a * a * b) (a * b * c) := fun a b c ↦ by
    have hP := hm.chain_absorb (a * b) c b a
    have h1 : a * b * c + b * c = a * b * c := by
      rw [mul_assoc, IsCommMul.mul_comm a (b * c), hm.mul_absorb (b * c) a]
    have h3 : a * b * a = a * a * b := by rw [mul_assoc, IsCommMul.mul_comm b a, ← mul_assoc]
    rw [IsCommMul.mul_comm c b, IsCommMul.mul_comm b a, h1, hm.mul_absorb (a * b) c, h3] at hP
    rw [AddIdempSemiring.natLE_iff, add_comm]; exact hP.symm
  have hcube_le : ∀ a b c : S, AddIdempSemiring.natLE (powPos a 3) (a * b * c) := fun a b c ↦
    AddIdempSemiring.natLE_trans (hsq_tr a a b) (hsq_tr a b c)
  have hxyz_zxy : z * x * y = x * y * z := by rw [mul_assoc z x y, IsCommMul.mul_comm z (x * y)]
  have hxyz_zyx : y * z * x = x * y * z := by
    rw [mul_assoc y z x, IsCommMul.mul_comm y (z * x), hxyz_zxy]
  refine AddIdempSemiring.natLE_antisymm ?_
    (AddIdempSemiring.add_natLE_iff.mpr ⟨AddIdempSemiring.add_natLE_iff.mpr
      ⟨hcube_le x y z, hxyz_zyx ▸ hcube_le y z x⟩, hxyz_zxy ▸ hcube_le z x y⟩)
  have hx4 : (x * x) * (x * x) = powPos x 3 := by
    rw [← mul_assoc (x * x) x x, ← powPos_four_eq, cube_stable_elem hm x]
  have hy4 : (y * y) * (y * y) = powPos y 3 := by
    rw [← mul_assoc (y * y) y y, ← powPos_four_eq, cube_stable_elem hm y]
  have hxy_sq : (x * y) * (x * y) = (x * x) * (y * y) := by
    rw [mul_assoc x y (x * y), ← mul_assoc y x y, IsCommMul.mul_comm y x,
      mul_assoc x y y, ← mul_assoc x x (y * y)]
  exact AddIdempSemiring.natLE_trans (natLE_sq_add_sq_of_varA hm.toIsModelVarA (x * y) z)
    (AddIdempSemiring.add_natLE_iff.mpr
      ⟨hxy_sq ▸ AddIdempSemiring.natLE_trans
          (natLE_sq_add_sq_of_varA hm.toIsModelVarA (x * x) (y * y))
          (hx4 ▸ hy4 ▸ AddIdempSemiring.natLE_add_left _ _),
       AddIdempSemiring.natLE_trans (natLE_mul_left_of_varA hm.toIsModelVarA (z * z) z)
          (AddIdempSemiring.natLE_add_right _ _)⟩)

/-- `sigmaK` derives `x * y * z ≈ x^3 + y^3 + z^3`. -/
theorem derives_sigmaK_triple_sum :
    Derives (sigmaK : Set addIdempSemiring.FinEquation)
      (AddIdempSemiring.mulTerm
        (AddIdempSemiring.mulTerm (.var (0 : Fin 3)) (.var 1)) (.var 2))
      (AddIdempSemiring.addTerm
        (AddIdempSemiring.addTerm (powPosTerm (.var 0) 3) (powPosTerm (.var 1) 3))
        (powPosTerm (.var 2) 3)) :=
  derives_sigmaK_of_eval fun _ _ _ hm v ↦ triple_sum_elem hm (v 0) (v 1) (v 2)

private lemma cube_mul_elem {S : Type*} [AddIdempSemiring S] [IsCommMul S]
    (hm : IsModelVarK S) (x y : S) : powPos x 3 * y = powPos x 3 + powPos y 3 := by
  have h6 : powPos (x * x) 3 = powPos x 6 := by
    change (x * x) * (x * x) * (x * x) = x * x * x * x * x * x; simp only [← mul_assoc]
  calc
    powPos x 3 * y = (x * x) * x * y := rfl
    _ = powPos (x * x) 3 + powPos x 3 + powPos y 3 := triple_sum_elem hm (x * x) x y
    _ = powPos x 3 + powPos y 3 := by
      rw [h6, powPos_eq_cube_elem hm x (by decide : 3 ≤ 6), AddIdempSemiring.add_self]

/-- `sigmaK` derives `x^3 * y ≈ x^3 + y^3`. -/
theorem derives_sigmaK_cube_mul :
    Derives (sigmaK : Set addIdempSemiring.FinEquation)
      (AddIdempSemiring.mulTerm (powPosTerm (.var (0 : Fin 2)) 3) (.var 1))
      (AddIdempSemiring.addTerm (powPosTerm (.var 0) 3) (powPosTerm (.var 1) 3)) :=
  derives_sigmaK_of_eval fun _ _ _ hm v ↦ cube_mul_elem hm (v 0) (v 1)

private lemma cube_add_sq_elem {S : Type*} [AddIdempSemiring S] [IsCommMul S]
    (hm : IsModelVarK S) (x y : S) : powPos x 3 + powPos y 2 = powPos x 3 + powPos y 3 := by
  refine AddIdempSemiring.natLE_antisymm
    (AddIdempSemiring.add_natLE_add (AddIdempSemiring.natLE_refl _)
      (natLE_mul_left_of_varA hm.toIsModelVarA (y * y) y)) ?_
  have h6 : powPos x 3 * powPos x 3 = powPos x 6 := by
    change (x * x * x) * (x * x * x) = x * x * x * x * x * x; simp only [← mul_assoc]
  have hle := natLE_sq_add_sq_of_varA hm.toIsModelVarA (powPos x 3) y
  rwa [cube_mul_elem hm x y, h6, powPos_eq_cube_elem hm x (by decide : 3 ≤ 6)] at hle

/-- `sigmaK` derives `x^3 + y^2 ≈ x^3 + y^3`. -/
theorem derives_sigmaK_cube_add_sq :
    Derives (sigmaK : Set addIdempSemiring.FinEquation)
      (AddIdempSemiring.addTerm (powPosTerm (.var (0 : Fin 2)) 3) (powPosTerm (.var 1) 2))
      (AddIdempSemiring.addTerm (powPosTerm (.var 0) 3) (powPosTerm (.var 1) 3)) :=
  derives_sigmaK_of_eval fun _ _ _ hm v ↦ cube_add_sq_elem hm (v 0) (v 1)

/-- Element-level identity `x^3 + y^2 = x^3 + y^3` in every commutative `AddIdempSemiring`
in `varK`. -/
theorem powPos_three_add_sq_of_mem_varK {S : Type} [AddIdempSemiring S] [IsCommMul S]
    (hS : AddIdempSemiring.bundled S ∈ varK) (x y : S) :
    powPos x 3 + powPos y 2 = powPos x 3 + powPos y 3 :=
  cube_add_sq_elem (isModelVarK_of_mem_varK hS) x y

/-- Power sum term `∑_{x ∈ D} x^r` for a nonempty finite set `D : Finset α` over
`[LinearOrder α]`. -/
def powSumTerm {α : Type*} [LinearOrder α] (D : Finset α) (hD : D.Nonempty) (r : ℕ) :
    addIdempSemiring.Term α :=
  AddIdempSemiring.termListSum ((D.sort (· ≤ ·)).map fun x ↦ powPosTerm (.var x) r)
    (List.length_pos_iff_ne_nil.mp (by simp [hD.card_pos]))

/-- Definitional equality for `powSumTerm`. -/
theorem powSumTerm_def {α : Type*} [LinearOrder α] (D : Finset α) (hD : D.Nonempty) (r : ℕ) :
    powSumTerm D hD r =
      AddIdempSemiring.termListSum ((D.sort (· ≤ ·)).map fun x ↦ powPosTerm (.var x) r)
        (List.length_pos_iff_ne_nil.mp (by simp [hD.card_pos])) := rfl

/-- Realizing `powSumTerm D hD r` in a compatible `AddIdempSemiring` yields
`finsetSum D hD (fun x ↦ powPos (v x) r)`. -/
@[simp, grind =] theorem realize_powSumTerm {S α : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    [LinearOrder α] (D : Finset α) (hD : D.Nonempty) (r : ℕ) (v : α → S) :
    (powSumTerm D hD r).realize v =
      AddIdempSemiring.finsetSum D hD (fun x ↦ powPos (v x) r) := by
  rw [powSumTerm_def, AddIdempSemiring.realize_termListSum]; simp_rw [List.map_map]
  have hmem : ∀ a : α, a ∈ D ↔ a ∈ D.sort (· ≤ ·) := fun a ↦ (Finset.mem_sort _).symm
  refine AddIdempSemiring.natLE_antisymm
    (AddIdempSemiring.listSum_natLE_of_forall _ fun y hy ↦ ?_)
    ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun a ha ↦ ?_)
  · rcases List.mem_map.mp hy with ⟨a, ha, rfl⟩
    simpa using AddIdempSemiring.natLE_finsetSum hD (fun x ↦ powPos (v x) r) ((hmem a).mpr ha)
  · exact AddIdempSemiring.natLE_listSum_of_mem _ (List.mem_map.mpr ⟨a, (hmem a).mp ha, by simp⟩)

private lemma varFinset_termListSum_eq {α : Type*} [DecidableEq α]
    (l : List (addIdempSemiring.Term α)) (hl : l ≠ []) :
    (AddIdempSemiring.termListSum l hl).varFinset =
      l.foldr (fun t acc ↦ t.varFinset ∪ acc) ∅ := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons t ts ih =>
    cases ts with
    | nil => simp
    | cons t₂ ts' =>
      rw [AddIdempSemiring.termListSum_cons_cons, AddIdempSemiring.varFinset_addTerm,
        ih (List.cons_ne_nil t₂ ts')]; rfl

/-- Variable set of `powSumTerm D hD r` equals `D`. -/
@[simp, grind =] theorem varFinset_powSumTerm {α : Type*} [LinearOrder α]
    (D : Finset α) (hD : D.Nonempty) (r : ℕ) :
    (powSumTerm D hD r).varFinset = D := by
  rw [powSumTerm_def, varFinset_termListSum_eq]; ext z
  have hfold : ∀ l : List α,
      z ∈ (l.map fun x ↦ powPosTerm (Term.var x : addIdempSemiring.Term α) r).foldr
        (fun t acc ↦ t.varFinset ∪ acc) ∅ ↔ z ∈ l := fun l ↦ by
    induction l with | nil => simp | cons _ _ ih => simp [ih]
  rw [hfold, Finset.mem_sort]

private lemma eval_long_word_elem {S α : Type*} [AddIdempSemiring S] [IsCommMul S]
    [DecidableEq α] (hm : IsModelVarK S) (v : α → S) :
    ∀ {w : CommWord α}, 3 ≤ w.length →
      w.eval v =
        AddIdempSemiring.finsetSum w.content w.content_nonempty (fun x ↦ powPos (v x) 3) := by
  intro w hw; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hw
  induction d generalizing w with
  | zero =>
    obtain ⟨m, hm0⟩ := w; have hm3 : m.card = 3 := hd
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hm0
    obtain ⟨s₁, rfl⟩ := Multiset.exists_cons_of_mem ha
    have hs₁_card : s₁.card = 2 := by simp only [Multiset.card_cons] at hm3; omega
    obtain ⟨b, c, hbc⟩ :=
      eq_mul_of_length_eq_two (w := ⟨s₁, Multiset.card_pos.mp (by omega)⟩) hs₁_card
    have hw_eq : (⟨a ::ₘ s₁, hm0⟩ : CommWord α) =
        CommWord.of a * CommWord.of b * CommWord.of c := by
      have hs₁_eq : s₁ = {b} + {c} := congrArg CommWord.multiset hbc
      apply CommWord.ext; change a ::ₘ s₁ = _; rw [hs₁_eq]; simp [Multiset.singleton_add]
    rw [hw_eq, CommWord.eval_mul, CommWord.eval_mul, CommWord.eval_of, CommWord.eval_of,
      CommWord.eval_of, triple_sum_elem hm]
    have hcont : (CommWord.of a * CommWord.of b * CommWord.of c).content = {a, b, c} := by
      ext z; simp
    refine AddIdempSemiring.natLE_antisymm
      (AddIdempSemiring.add_natLE_iff.mpr ⟨AddIdempSemiring.add_natLE_iff.mpr
        ⟨AddIdempSemiring.natLE_finsetSum _ (fun x ↦ powPos (v x) 3) (by simp [hcont]),
         AddIdempSemiring.natLE_finsetSum _ (fun x ↦ powPos (v x) 3) (by simp [hcont])⟩,
       AddIdempSemiring.natLE_finsetSum _ (fun x ↦ powPos (v x) 3) (by simp [hcont])⟩) ?_
    rw [AddIdempSemiring.finsetSum_natLE_iff]; intro z hz; rw [hcont] at hz
    rcases Finset.mem_insert.mp hz with rfl | hz1
    · exact AddIdempSemiring.natLE_trans (AddIdempSemiring.natLE_add_left _ _)
        (AddIdempSemiring.natLE_add_left _ _)
    · rcases Finset.mem_insert.mp hz1 with rfl | hz2
      · exact AddIdempSemiring.natLE_trans (AddIdempSemiring.natLE_add_right _ _)
          (AddIdempSemiring.natLE_add_left _ _)
      · rw [Finset.mem_singleton.mp hz2]; exact AddIdempSemiring.natLE_add_right _ _
  | succ d ih =>
    obtain ⟨m, hm0⟩ := w; have hm4 : m.card = 3 + (d + 1) := hd
    obtain ⟨t, ht⟩ := Multiset.exists_mem_of_ne_zero hm0
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ht
    have hs_card : s.card = 3 + d := by simp only [Multiset.card_cons] at hm4; omega
    let u : CommWord α := ⟨s, Multiset.card_pos.mp (by omega)⟩
    have hw_eq : (⟨t ::ₘ s, hm0⟩ : CommWord α) = u * CommWord.of t :=
      CommWord.ext ((Multiset.singleton_add t s).symm.trans (add_comm _ _))
    have hu_len : u.length = 3 + d := hs_card
    calc
      (⟨t ::ₘ s, hm0⟩ : CommWord α).eval v = u.eval v * v t := by
        rw [hw_eq, CommWord.eval_mul, CommWord.eval_of]
      _ = AddIdempSemiring.finsetSum u.content u.content_nonempty
            (fun x ↦ powPos (v x) 3 + powPos (v t) 3) := by
        rw [ih (w := u) (by omega) hu_len, AddIdempSemiring.finsetSum_mul]
        exact AddIdempSemiring.finsetSum_congr _ _ rfl fun x _ ↦ cube_mul_elem hm (v x) (v t)
      _ = AddIdempSemiring.finsetSum (⟨t ::ₘ s, hm0⟩ : CommWord α).content
            (⟨t ::ₘ s, hm0⟩ : CommWord α).content_nonempty (fun x ↦ powPos (v x) 3) := by
        have hcont : (⟨t ::ₘ s, hm0⟩ : CommWord α).content = insert t u.content := by
          ext z; simp [u]
        refine AddIdempSemiring.natLE_antisymm
          ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun x hx ↦
            AddIdempSemiring.add_natLE_iff.mpr
              ⟨AddIdempSemiring.natLE_finsetSum _ (fun z ↦ powPos (v z) 3) (by simp [hcont, hx]),
               AddIdempSemiring.natLE_finsetSum _ (fun z ↦ powPos (v z) 3) (by simp [hcont])⟩)
          ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun z hz ↦ ?_)
        rw [hcont] at hz; obtain ⟨x₀, hx₀⟩ := u.content_nonempty
        rcases Finset.mem_insert.mp hz with rfl | hzu
        · exact AddIdempSemiring.natLE_trans (AddIdempSemiring.natLE_add_right _ _)
            (AddIdempSemiring.natLE_finsetSum u.content_nonempty
              (fun x ↦ powPos (v x) 3 + powPos (v z) 3) hx₀)
        · exact AddIdempSemiring.natLE_trans (AddIdempSemiring.natLE_add_left _ _)
            (AddIdempSemiring.natLE_finsetSum u.content_nonempty
              (fun x ↦ powPos (v x) 3 + powPos (v t) 3) hzu)

/-- Element-level evaluation of any commutative word `w` of length `≥ 3` as `∑_{x ∈ c(w)} x^3`
in every commutative `AddIdempSemiring` in `varK`. -/
theorem eval_long_word_of_mem_varK {S : Type} {α : Type*} [AddIdempSemiring S] [IsCommMul S]
    [DecidableEq α] (hS : AddIdempSemiring.bundled S ∈ varK) (v : α → S) {w : CommWord α}
    (hw : 3 ≤ w.length) :
    w.eval v =
      AddIdempSemiring.finsetSum w.content w.content_nonempty (fun x ↦ powPos (v x) 3) :=
  eval_long_word_elem (isModelVarK_of_mem_varK hS) v hw

/-- For any commutative word `w` of length `≥ 3`, `sigmaK` derives `w ≈ ∑_{x ∈ c(w)} x^3`. -/
theorem derives_sigmaK_long_word {α : Type} [LinearOrder α] (w : CommWord α)
    (hw : 3 ≤ w.length) :
    Derives (sigmaK : Set addIdempSemiring.FinEquation)
      w.toTerm (powSumTerm w.content w.content_nonempty 3) :=
  derives_sigmaK_of_eval fun _ _ _ hm v ↦ by
    rw [CommWord.realize_toTerm, realize_powSumTerm]; exact eval_long_word_elem hm v hw

private lemma powPos_add_elem {S : Type*} [AddIdempSemiring S] [IsCommMul S]
    (hm : IsModelVarK S) (a b : S) {r : ℕ} (hr : r = 2 ∨ r = 3) :
    powPos (a + b) r = powPos a r + powPos b r := by
  have h2 : (a + b) * (a + b) = a * a + b * b := calc
    (a + b) * (a + b) = a * a + a * b + (b * a + b * b) := by
      rw [right_distrib, left_distrib, left_distrib]
    _ = a * a + b * b + a * b := by
      rw [IsCommMul.mul_comm b a]; simp only [← add_assoc]
      rw [AddIdempSemiring.add_self_right (a * a) (a * b), add_right_comm (a * a) (a * b) (b * b)]
    _ = a * a + b * b := hm.sq_absorb a b
  rcases hr with rfl | rfl
  · exact h2
  · have haab : a * a * b = powPos a 3 + powPos b 3 := by
      rw [triple_sum_elem hm a a b, AddIdempSemiring.add_self]
    have hbba : b * b * a = powPos a 3 + powPos b 3 := by
      rw [triple_sum_elem hm b b a, AddIdempSemiring.add_self, add_comm]
    calc
      powPos (a + b) 3 = (a * a + b * b) * (a + b) := by change ((a + b) * (a + b)) * _ = _; rw [h2]
      _ = powPos a 3 + a * a * b + (b * b * a + powPos b 3) := by
        rw [right_distrib, left_distrib, left_distrib]; rfl
      _ = powPos a 3 + (powPos a 3 + powPos b 3) +
            ((powPos a 3 + powPos b 3) + powPos b 3) := by rw [haab, hbba]
      _ = powPos a 3 + powPos b 3 := by
        simp only [← add_assoc]
        rw [AddIdempSemiring.add_self, add_right_comm (powPos a 3) (powPos b 3) (powPos a 3),
          AddIdempSemiring.add_self, add_assoc, AddIdempSemiring.add_self,
          add_assoc, AddIdempSemiring.add_self]

/-- Element-level power distribution `(∑_{x ∈ D} v x)^r = ∑_{x ∈ D} (v x)^r` for `r ∈ {2, 3}`
in every commutative `AddIdempSemiring` in `varK`. -/
theorem powPos_finsetSum_of_mem_varK {S : Type} {α : Type*} [AddIdempSemiring S] [IsCommMul S]
    (hS : AddIdempSemiring.bundled S ∈ varK) (D : Finset α) (hD : D.Nonempty) (v : α → S)
    {r : ℕ} (hr : r = 2 ∨ r = 3) :
    powPos (AddIdempSemiring.finsetSum D hD v) r =
      AddIdempSemiring.finsetSum D hD (fun x ↦ powPos (v x) r) := by
  classical
  have hm := isModelVarK_of_mem_varK hS
  induction hD using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s _ hs ih =>
    simp_rw [Finset.cons_eq_insert]
    rw [AddIdempSemiring.finsetSum_insert hs, AddIdempSemiring.finsetSum_insert hs,
      powPos_add_elem hm _ _ hr, ih]

/-- For a nonempty finite set `D` and `r ∈ {2, 3}`, `sigmaK` derives
`(∑_{x ∈ D} x)^r ≈ ∑_{x ∈ D} x^r`. -/
theorem derives_sigmaK_linSumTerm_pow {α : Type} [LinearOrder α] (D : Finset α)
    (hD : D.Nonempty) {r : ℕ} (hr : r = 2 ∨ r = 3) :
    Derives (sigmaK : Set addIdempSemiring.FinEquation)
      (powPosTerm (linSumTerm D hD) r) (powSumTerm D hD r) :=
  derives_sigmaK_of_forall_mem_varK fun _ _ _ hS v ↦ by
    rw [realize_powPosTerm, realize_linSumTerm, realize_powSumTerm]
    exact powPos_finsetSum_of_mem_varK hS D hD v hr

/-- The variety `varK` is locally finite. -/
theorem isLocallyFiniteClass_varK : IsLocallyFiniteClass (varK : AiClass) := by
  rw [isLocallyFiniteClass_iff]; intro A hA s hs
  by_cases hne : Nonempty A
  · classical
    rcases unpack_mem_varK hA with ⟨inst1, hstr, hc, hmK⟩
    rcases A with ⟨α, str⟩; dsimp only at inst1 hstr hc hmK s hs hne; subst hstr; let _ := inst1
    let F : Finset α := insert (Classical.arbitrary α) hs.toFinset
    have hs_sub : s ⊆ (F : Set α) := fun x hx ↦
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hs.mem_toFinset.mpr hx))
    let v : F → α := Subtype.val
    let AtomSet : Finset α := (Finset.univ : Finset F).image v ∪
      ((Finset.univ : Finset F) ×ˢ (Finset.univ : Finset F)).image (fun p ↦ v p.1 * v p.2) ∪
      (Finset.univ : Finset F).image (fun x ↦ powPos (v x) 3)
    have hw_in : ∀ w : CommWord F, ∃ U : Finset α, U ⊆ AtomSet ∧ ∃ hU : U.Nonempty,
        w.eval v = AddIdempSemiring.finsetSum U hU id := fun w ↦ by
      by_cases h3 : 3 ≤ w.length
      · let U := w.content.image (fun x ↦ powPos (v x) 3)
        have hU_ne : U.Nonempty := w.content_nonempty.image _
        refine ⟨U, fun z hz ↦ ?_, hU_ne, ?_⟩
        · rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
        · rw [eval_long_word_elem hmK v h3]
          exact AddIdempSemiring.natLE_antisymm
            ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun x hx ↦
              AddIdempSemiring.natLE_finsetSum hU_ne id (Finset.mem_image_of_mem _ hx))
            ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun z hz ↦ by
              rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
              exact AddIdempSemiring.natLE_finsetSum w.content_nonempty (fun y ↦ powPos (v y) 3) hx)
      · have h12 : w.length = 1 ∨ w.length = 2 := by have := w.one_le_length; omega
        rcases h12 with h1 | h2
        · obtain ⟨x, rfl⟩ := eq_of_of_length_eq_one h1
          exact ⟨{v x}, Finset.singleton_subset_iff.mpr (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))),
            Finset.singleton_nonempty _, by simp⟩
        · obtain ⟨x, y, rfl⟩ := eq_mul_of_length_eq_two h2
          exact ⟨{v x * v y}, Finset.singleton_subset_iff.mpr (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩))),
            Finset.singleton_nonempty _, by simp⟩
    have hfinset_in : ∀ (W : Finset (CommWord F)) (hW : W.Nonempty),
        ∃ U : Finset α, U ⊆ AtomSet ∧ ∃ hU : U.Nonempty,
          AddIdempSemiring.finsetSum W hW (CommWord.eval v) =
            AddIdempSemiring.finsetSum U hU id := fun W hW ↦ by
      induction hW using Finset.Nonempty.cons_induction with
      | singleton w => obtain ⟨U, h1, h2, h3⟩ := hw_in w; exact ⟨U, h1, h2, by simpa using h3⟩
      | cons w W' _ hW' ih =>
        obtain ⟨U₁, h1, h1ne, h1eq⟩ := hw_in w; obtain ⟨U₂, h2, h2ne, h2eq⟩ := ih
        refine ⟨U₁ ∪ U₂, Finset.union_subset h1 h2, h1ne.mono Finset.subset_union_left, ?_⟩
        simp_rw [Finset.cons_eq_insert]
        rw [AddIdempSemiring.finsetSum_insert hW', h1eq, h2eq,
          AddIdempSemiring.finsetSum_union h1ne h2ne]
    let P := AtomSet.powerset.filter Finset.Nonempty
    refine (P.attach.image fun U ↦
      AddIdempSemiring.finsetSum U.1 (Finset.mem_filter.mp U.2).2 id).finite_toSet.subset
      (Set.Subset.trans (Substructure.closure_mono hs_sub) ?_)
    rw [← Subtype.range_coe (s := (F : Set α))]; intro x hx
    obtain ⟨t, rfl⟩ := (Substructure.mem_closure_range_iff_exists_term_realize v).mp hx
    rw [realize_eq_finsetSum_commWordSupport]
    obtain ⟨U, hUsub, hUne, hUeq⟩ := hfinset_in (commWordSupport t) (commWordSupport_nonempty t)
    rw [hUeq]
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUsub, hUne⟩⟩,
       Finset.mem_attach _ _, rfl⟩)
  · rw [not_nonempty_iff] at hne; exact Set.toFinite _

end EquationalLawsVarK

/-! ### Quadratic Representations in `varK` -/

section QuadraticRepresentations

/-- Every non-linear commutative word of length `2` is a square `CommWord.of z * CommWord.of z`. -/
theorem eq_sq_of_length_eq_two_of_not_isLinear {α : Type*}
    {w : CommWord α} (h2 : w.length = 2) (hnl : ¬ w.IsLinear) :
    ∃ z : α, w = CommWord.of z * CommWord.of z := by
  classical
  obtain ⟨a, b, rfl⟩ := eq_mul_of_length_eq_two h2
  rcases eq_or_ne a b with rfl | hab; · exact ⟨a, rfl⟩
  refine (hnl (CommWord.isLinear_iff_count_le_one.mpr fun u ↦ ?_)).elim
  rcases eq_or_ne u a with rfl | hua; · simp [hab.symm]
  rcases eq_or_ne u b with rfl | hub; · simp [hab]
  simp [Ne.symm hua, Ne.symm hub]

/-- Any variable in the content of a word in `commWordSupport t` belongs to `t.varFinset`. -/
theorem mem_varFinset_of_mem_commWordSupport {α : Type*} [DecidableEq α]
    {t : addIdempSemiring.Term α} {w : CommWord α} (hw : w ∈ commWordSupport t) {x : α}
    (hx : x ∈ w.content) : x ∈ t.varFinset :=
  (varFinset_eq_biUnion_content t).symm ▸ Finset.mem_biUnion.mpr ⟨w, hw, hx⟩

/-- Every word `w ∈ commWordSupport t` evaluates below `t.realize v` wrt `natLE`. -/
theorem commWord_eval_natLE_realize {S α : Type*} [AddIdempSemiring S] [IsCommMul S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    [DecidableEq α] (t : addIdempSemiring.Term α) (v : α → S) {w : CommWord α}
    (hw : w ∈ commWordSupport t) : AddIdempSemiring.natLE (w.eval v) (t.realize v) := by
  rw [realize_eq_finsetSum_commWordSupport]
  exact AddIdempSemiring.natLE_finsetSum (commWordSupport_nonempty t) (CommWord.eval v) hw

/-- Representation `(C, U_0, V_0, ..., U_{m-1}, V_{m-1})` for a homogeneous quadratic term in
`varK`. -/
structure QuadraticRep (α : Type*) where
  /-- Number of bipartite product blocks. -/ m : ℕ
  /-- Variables occurring in the diagonal square sum `∑_{x ∈ C} x^2`. -/ C : Finset α
  /-- Left factors `U_i` of the bipartite product blocks. -/ U : Fin m → Finset α
  /-- Right factors `V_i` of the bipartite product blocks. -/ V : Fin m → Finset α
  /-- Every `U_i` is nonempty. -/ nonempty_U : ∀ i, (U i).Nonempty
  /-- Every `V_i` is nonempty. -/ nonempty_V : ∀ i, (V i).Nonempty
  /-- Total variable support is nonempty. -/ nonempty_vars : C.Nonempty ∨ 0 < m
  /-- `C` is disjoint from every `U_i`. -/ disj_C_U : ∀ i, Disjoint C (U i)
  /-- `C` is disjoint from every `V_i`. -/ disj_C_V : ∀ i, Disjoint C (V i)
  /-- Every `U_i` is disjoint from every `V_j`. -/ disj_U_V : ∀ i j, Disjoint (U i) (V j)
  /-- Distinct `U_i, U_j` are disjoint. -/ disj_U : Pairwise fun i j ↦ Disjoint (U i) (U j)
  /-- Distinct `V_i, V_j` are disjoint. -/ disj_V : Pairwise fun i j ↦ Disjoint (V i) (V j)

namespace QuadraticRep

/-- Total variable set `C ∪ ⋃_i (U_i ∪ V_i)` of `Q : QuadraticRep α`. -/
def vars {α : Type*} [DecidableEq α] (Q : QuadraticRep α) : Finset α :=
  Q.C ∪ Finset.univ.biUnion fun i ↦ Q.U i ∪ Q.V i

/-- Definitional equality for `QuadraticRep.vars`. -/
theorem vars_def {α : Type*} [DecidableEq α] (Q : QuadraticRep α) :
    Q.vars = Q.C ∪ Finset.univ.biUnion fun i ↦ Q.U i ∪ Q.V i := rfl

/-- List of nonempty summand terms of `Q`. -/
def summands {α : Type*} [LinearOrder α] (Q : QuadraticRep α) : List (addIdempSemiring.Term α) :=
  (if hC : Q.C.Nonempty then [powSumTerm Q.C hC 2] else []) ++
    (List.finRange Q.m).map fun i ↦
      AddIdempSemiring.mulTerm (linSumTerm (Q.U i) (Q.nonempty_U i))
        (linSumTerm (Q.V i) (Q.nonempty_V i))

/-- Definitional equality for `QuadraticRep.summands`. -/
theorem summands_def {α : Type*} [LinearOrder α] (Q : QuadraticRep α) :
    Q.summands =
      (if hC : Q.C.Nonempty then [powSumTerm Q.C hC 2] else []) ++
        (List.finRange Q.m).map fun i ↦
          AddIdempSemiring.mulTerm (linSumTerm (Q.U i) (Q.nonempty_U i))
            (linSumTerm (Q.V i) (Q.nonempty_V i)) := rfl

/-- The summand list `Q.summands` of a `QuadraticRep` is nonempty. -/
lemma summands_ne_nil {α : Type*} [LinearOrder α] (Q : QuadraticRep α) : Q.summands ≠ [] := by
  rw [summands_def]; rcases Q.nonempty_vars with hC | hm; · simp [hC]
  intro h; have hlen := congrArg List.length h; simp at hlen; omega

/-- Syntactic term `∑_{x ∈ C} x^2 + ∑_i ℓ_{U_i} ℓ_{V_i}` represented by `Q`. -/
def toTerm {α : Type*} [LinearOrder α] (Q : QuadraticRep α) : addIdempSemiring.Term α :=
  AddIdempSemiring.termListSum Q.summands Q.summands_ne_nil

/-- Definitional equality for `QuadraticRep.toTerm`. -/
theorem toTerm_def {α : Type*} [LinearOrder α] (Q : QuadraticRep α) :
    Q.toTerm = AddIdempSemiring.termListSum Q.summands Q.summands_ne_nil := rfl

end QuadraticRep

/-- Commutative-word support of a nonempty list sum `termListSum l hl`. -/
theorem commWordSupport_termListSum {α : Type*} [DecidableEq α]
    (l : List (addIdempSemiring.Term α)) (hl : l ≠ []) :
    commWordSupport (AddIdempSemiring.termListSum l hl) =
      l.foldr (fun t acc ↦ commWordSupport t ∪ acc) ∅ := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons t ts ih =>
    cases ts with
    | nil => simp
    | cons t₂ ts' =>
      rw [AddIdempSemiring.termListSum_cons_cons, commWordSupport_addTerm,
        ih (List.cons_ne_nil t₂ ts')]; rfl

/-- Membership in the union fold of `commWordSupport` over a list of terms. -/
theorem mem_foldr_commWordSupport {α : Type*} [DecidableEq α]
    (l : List (addIdempSemiring.Term α)) (w : CommWord α) :
    w ∈ l.foldr (fun t acc ↦ commWordSupport t ∪ acc) ∅ ↔ ∃ t ∈ l, w ∈ commWordSupport t := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

private lemma commWordSupport_powPosTerm_var {α : Type*} [DecidableEq α] (x : α)
    {r : ℕ} (hr : 1 ≤ r) :
    commWordSupport (powPosTerm (Term.var x : addIdempSemiring.Term α) r) =
      {powPos (CommWord.of x) r} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [powPosTerm_succ _ (Nat.succ_pos k), powPos_succ _ (Nat.succ_pos k),
      commWordSupport_mulTerm, ih (Nat.succ_pos k), commWordSupport_var]; ext w; simp

/-- Commutative-word support of `powSumTerm D hD r` (`1 ≤ r`). -/
theorem commWordSupport_powSumTerm {α : Type*} [LinearOrder α]
    (D : Finset α) (hD : D.Nonempty) {r : ℕ} (hr : 1 ≤ r) :
    commWordSupport (powSumTerm D hD r) = D.image (fun x ↦ powPos (CommWord.of x) r) := by
  rw [powSumTerm_def, commWordSupport_termListSum]
  ext w; rw [mem_foldr_commWordSupport]; simp [commWordSupport_powPosTerm_var _ hr, eq_comm]

/-- Commutative-word support of a product `linSumTerm U hU * linSumTerm V hV`. -/
theorem commWordSupport_mulTerm_linSumTerm {α : Type*} [LinearOrder α]
    (U V : Finset α) (hU : U.Nonempty) (hV : V.Nonempty) :
    commWordSupport (AddIdempSemiring.mulTerm (linSumTerm U hU) (linSumTerm V hV)) =
      mulCommFinset (U.image CommWord.of) (V.image CommWord.of) := by
  rw [commWordSupport_mulTerm, commWordSupport_linSumTerm, commWordSupport_linSumTerm,
    mulCommFinset_def]

/-- Commutative-word support of `Q.toTerm` for `Q : QuadraticRep α`. -/
theorem QuadraticRep.commWordSupport_toTerm {α : Type*} [LinearOrder α] (Q : QuadraticRep α) :
    commWordSupport Q.toTerm =
      Q.C.image (fun x ↦ CommWord.of x * CommWord.of x) ∪
        Finset.univ.biUnion fun i ↦
          mulCommFinset ((Q.U i).image CommWord.of) ((Q.V i).image CommWord.of) := by
  rw [QuadraticRep.toTerm_def, commWordSupport_termListSum, QuadraticRep.summands_def]; ext w
  rw [mem_foldr_commWordSupport]
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, Finset.mem_union,
    Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ]
  refine ⟨fun ⟨t, ht, hw⟩ ↦ ht.elim (fun htC ↦ ?_) (fun ⟨i, hi⟩ ↦ ?_), fun h ↦ ?_⟩
  · split_ifs at htC with hC
    · rcases List.mem_singleton.mp htC with rfl
      rw [commWordSupport_powSumTerm Q.C hC (by decide : 1 ≤ 2), Finset.mem_image] at hw
      exact Or.inl hw
    · exact (List.not_mem_nil htC).elim
  · subst hi; rw [commWordSupport_mulTerm_linSumTerm] at hw; exact Or.inr ⟨i, hw⟩
  · rcases h with ⟨x, hxC, rfl⟩ | ⟨i, hw⟩
    · have hC : Q.C.Nonempty := ⟨x, hxC⟩
      exact ⟨powSumTerm Q.C hC 2, Or.inl (by simp [hC]),
        (commWordSupport_powSumTerm Q.C hC (by decide : 1 ≤ 2)).symm ▸
          Finset.mem_image_of_mem _ hxC⟩
    · exact ⟨_, Or.inr ⟨i, rfl⟩, by rwa [commWordSupport_mulTerm_linSumTerm]⟩

private lemma mem_foldr_pair_union {α : Type*} [DecidableEq α]
    (L : List (Finset α × Finset α)) (z : α) :
    z ∈ L.foldr (fun p acc ↦ (p.1 ∪ p.2) ∪ acc) ∅ ↔ ∃ p ∈ L, z ∈ p.1 ∪ p.2 := by
  induction L with
  | nil => simp
  | cons p ts ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨p, Or.inl rfl, h1⟩) (fun ⟨q, hq, h2⟩ ↦ ⟨q, Or.inr hq, h2⟩),
      fun ⟨q, hq, hz⟩ ↦ hq.elim (fun hEq ↦ Or.inl (hEq ▸ hz)) (fun hts ↦ Or.inr ⟨q, hts, hz⟩)⟩

private lemma bipartite_decomp {α : Type*} [DecidableEq α] (R : α → α → Prop)
    (hsym : ∀ x y, R x y → R y x) :
    ∀ D : Finset α,
      (∀ x ∈ D, ¬ R x x) → (∀ x ∈ D, ∃ y ∈ D, R x y) →
      (∀ a b c d, a ∈ D → b ∈ D → c ∈ D → d ∈ D → R a b → R b c → R c d → R a d) →
      ∃ L : List (Finset α × Finset α),
        (∀ p ∈ L, p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2) ∧
        L.Pairwise (fun p q ↦ Disjoint (p.1 ∪ p.2) (q.1 ∪ q.2)) ∧
        L.foldr (fun p acc ↦ (p.1 ∪ p.2) ∪ acc) ∅ = D ∧
        ∀ x ∈ D, ∀ y ∈ D, R x y ↔ ∃ p ∈ L, (x ∈ p.1 ∧ y ∈ p.2) ∨ (y ∈ p.1 ∧ x ∈ p.2) := by
  classical
  intro D; induction D using Finset.strongInduction with
  | H D ih =>
    intro hirr hdeg h4
    by_cases hD : D.Nonempty
    · obtain ⟨a, haD⟩ := hD; obtain ⟨b, hbD, hab⟩ := hdeg a haD
      let U₀ := D.filter fun x ↦ R x b; let V₀ := D.filter fun y ↦ R a y
      have haU : a ∈ U₀ := Finset.mem_filter.mpr ⟨haD, hab⟩
      have hbV : b ∈ V₀ := Finset.mem_filter.mpr ⟨hbD, hab⟩
      have hdisjUV : Disjoint U₀ V₀ := Finset.disjoint_left.mpr fun z hzU hzV ↦
        hirr z (Finset.mem_filter.mp hzU).1 <|
          h4 z b a z (Finset.mem_filter.mp hzU).1 hbD haD (Finset.mem_filter.mp hzU).1
            (Finset.mem_filter.mp hzU).2 (hsym a b hab) (Finset.mem_filter.mp hzV).2
      have hcomp : ∀ x ∈ U₀, ∀ y ∈ V₀, R x y := fun x hxU y hyV ↦
        h4 x b a y (Finset.mem_filter.mp hxU).1 hbD haD (Finset.mem_filter.mp hyV).1
          (Finset.mem_filter.mp hxU).2 (hsym a b hab) (Finset.mem_filter.mp hyV).2
      have hclosedU : ∀ x ∈ U₀, ∀ z ∈ D, R x z → z ∈ V₀ := fun x hxU z hzD hxz ↦
        Finset.mem_filter.mpr ⟨hzD, h4 a b x z haD hbD (Finset.mem_filter.mp hxU).1 hzD hab
          (hsym _ _ (Finset.mem_filter.mp hxU).2) hxz⟩
      have hclosedV : ∀ y ∈ V₀, ∀ z ∈ D, R y z → z ∈ U₀ := fun y hyV z hzD hyz ↦
        Finset.mem_filter.mpr ⟨hzD, h4 z y a b hzD (Finset.mem_filter.mp hyV).1 haD hbD
          (hsym _ _ hyz) (hsym _ _ (Finset.mem_filter.mp hyV).2) hab⟩
      let D' := D \ (U₀ ∪ V₀)
      have hUV_sub : U₀ ∪ V₀ ⊆ D :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hno_cross : ∀ w ∈ U₀ ∪ V₀, ∀ z ∈ D', ¬ R w z := fun w hw z hz hR ↦
        (Finset.mem_union.mp hw).elim
          (fun hwU ↦ (Finset.mem_sdiff.mp hz).2
            (Finset.mem_union_right _ (hclosedU w hwU z (Finset.mem_sdiff.mp hz).1 hR)))
          (fun hwV ↦ (Finset.mem_sdiff.mp hz).2
            (Finset.mem_union_left _ (hclosedV w hwV z (Finset.mem_sdiff.mp hz).1 hR)))
      obtain ⟨L', hL'1, hL'2, hL'3, hL'4⟩ :=
        ih D' (Finset.sdiff_ssubset hUV_sub ⟨a, Finset.mem_union_left _ haU⟩)
          (fun x hx ↦ hirr x (Finset.mem_sdiff.mp hx).1)
          (fun x hx ↦ let ⟨y, hyD, hxy⟩ := hdeg x (Finset.mem_sdiff.mp hx).1
            ⟨y, Finset.mem_sdiff.mpr ⟨hyD, fun hyUV ↦ hno_cross y hyUV x hx (hsym _ _ hxy)⟩, hxy⟩)
          (fun x₁ x₂ x₃ x₄ h1 h2 h3 h4' ↦
            h4 x₁ x₂ x₃ x₄ (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).1
              (Finset.mem_sdiff.mp h3).1 (Finset.mem_sdiff.mp h4').1)
      have hp_in_D' : ∀ p ∈ L', p.1 ∪ p.2 ⊆ D' := fun p hp z hz ↦ by
        rw [← hL'3, mem_foldr_pair_union]; exact ⟨p, hp, hz⟩
      refine ⟨(U₀, V₀) :: L', fun p hp ↦ (List.mem_cons.mp hp).elim
          (fun hEq ↦ hEq ▸ ⟨⟨a, haU⟩, ⟨b, hbV⟩, hdisjUV⟩) (hL'1 p),
        List.pairwise_cons.mpr ⟨fun q hq ↦ Finset.disjoint_left.mpr fun z hzUV hzq ↦
          (Finset.mem_sdiff.mp (hp_in_D' q hq hzq)).2 hzUV, hL'2⟩,
        by simp only [List.foldr_cons, hL'3]; exact Finset.union_sdiff_of_subset hUV_sub, ?_⟩
      intro x hxD y hyD
      have htail_mem : ∀ {p}, p ∈ L' → (x ∈ p.1 ∧ y ∈ p.2) ∨ (y ∈ p.1 ∧ x ∈ p.2) →
          x ∉ U₀ ∪ V₀ ∧ y ∉ U₀ ∪ V₀ := fun hp hxy ↦
        ⟨(Finset.mem_sdiff.mp (hp_in_D' _ hp (hxy.elim (fun h ↦ Finset.mem_union_left _ h.1)
            (fun h ↦ Finset.mem_union_right _ h.2)))).2,
         (Finset.mem_sdiff.mp (hp_in_D' _ hp (hxy.elim (fun h ↦ Finset.mem_union_right _ h.2)
            (fun h ↦ Finset.mem_union_left _ h.1)))).2⟩
      by_cases hxUV : x ∈ U₀ ∪ V₀ <;> by_cases hyUV : y ∈ U₀ ∪ V₀
      · refine ⟨fun hxy ↦ ⟨(U₀, V₀), List.mem_cons_self,
          (Finset.mem_union.mp hxUV).imp (fun hxU ↦ ⟨hxU, hclosedU x hxU y hyD hxy⟩)
            (fun hxV ↦ ⟨hclosedV x hxV y hyD hxy, hxV⟩)⟩, fun ⟨p, hp, hxy⟩ ↦ ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hxy.elim (fun h ↦ hcomp x h.1 y h.2) (fun h ↦ hsym _ _ (hcomp y h.1 x h.2))
        · exact ((htail_mem hp' hxy).1 hxUV).elim
      · refine ⟨fun hxy ↦ (hno_cross x hxUV y (Finset.mem_sdiff.mpr ⟨hyD, hyUV⟩) hxy).elim,
          fun ⟨p, hp, hxy⟩ ↦ ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact (hyUV (hxy.elim (fun h ↦ Finset.mem_union_right _ h.2)
            (fun h ↦ Finset.mem_union_left _ h.1))).elim
        · exact ((htail_mem hp' hxy).1 hxUV).elim
      · refine ⟨fun hxy ↦ (hno_cross y hyUV x (Finset.mem_sdiff.mpr ⟨hxD, hxUV⟩)
          (hsym _ _ hxy)).elim, fun ⟨p, hp, hxy⟩ ↦ ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact (hxUV (hxy.elim (fun h ↦ Finset.mem_union_left _ h.1)
            (fun h ↦ Finset.mem_union_right _ h.2))).elim
        · exact ((htail_mem hp' hxy).2 hyUV).elim
      · rw [hL'4 x (Finset.mem_sdiff.mpr ⟨hxD, hxUV⟩) y (Finset.mem_sdiff.mpr ⟨hyD, hyUV⟩)]
        refine ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, List.mem_cons_of_mem _ hp, h⟩, fun ⟨p, hp, h⟩ ↦ ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact (hxUV (h.elim (fun h' ↦ Finset.mem_union_left _ h'.1)
            (fun h' ↦ Finset.mem_union_right _ h'.2))).elim
        · exact ⟨p, hp', h⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hD; subst hD
      exact ⟨[], by simp, by simp, rfl, by simp⟩

/-- Quadratic representation theorem in `varK`: every term `h` whose additive subterms all have
length `2` is equivalent modulo `sigmaK` to `Q.toTerm` for a `QuadraticRep` partitioning
`h.varFinset`. -/
theorem exists_quadraticRep {α : Type} [LinearOrder α] (h : addIdempSemiring.Term α)
    (hh : ∀ w ∈ commWordSupport h, w.length = 2) :
    ∃ Q : QuadraticRep α,
      Q.vars = h.varFinset ∧
      Derives (sigmaK : Set addIdempSemiring.FinEquation) h Q.toTerm ∧
      (∀ x : α, CommWord.of x * CommWord.of x ∈ commWordSupport h → x ∈ Q.C) ∧
      (∀ x y : α, CommWord.of x * CommWord.of y ∈ commWordSupport h →
        (x ∈ Q.C ∧ y ∈ Q.C) ∨
          ∃ i : Fin Q.m, (x ∈ Q.U i ∧ y ∈ Q.V i) ∨ (y ∈ Q.U i ∧ x ∈ Q.V i)) := by
  classical
  let Y := h.varFinset
  let Srel (a b : α) : Prop := a ∈ Y ∧ b ∈ Y ∧
    Derives (sigmaK : Set addIdempSemiring.FinEquation) h
      (AddIdempSemiring.addTerm h (CommWord.of a * CommWord.of b).toTerm)
  have hsym : ∀ a b, Srel a b → Srel b a := fun a b ⟨ha, hb, hd⟩ ↦
    ⟨hb, ha, by rwa [mul_comm (CommWord.of b) (CommWord.of a)]⟩
  have hmem_Srel : ∀ a b, CommWord.of a * CommWord.of b ∈ commWordSupport h → Srel a b := by
    intro a b hw
    refine ⟨mem_varFinset_of_mem_commWordSupport hw (by simp),
      mem_varFinset_of_mem_commWordSupport hw (by simp),
      derives_sigmaK_of_eval fun S _ _ _ v ↦ ?_⟩
    rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
      ← AddIdempSemiring.natLE_iff]
    exact commWord_eval_natLE_realize h v hw
  have hSrel_eval : ∀ {a b}, Srel a b → ∀ (S : Type) [AddIdempSemiring S] [IsCommMul S],
      IsModelVarK S → ∀ v : α → S, AddIdempSemiring.natLE (v a * v b) (h.realize v) := by
    intro a b ⟨_, _, hd⟩ S _ _ hm v
    have hsat : SatisfiesEquation S h
        (AddIdempSemiring.addTerm h (CommWord.of a * CommWord.of b).toTerm) :=
      hd.sound (mem_modelsFinEquations_iff.mp (bundled_mem_varK_of_model hm))
    have hv := hsat v
    rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, CommWord.eval_mul,
      CommWord.eval_of, CommWord.eval_of] at hv
    rw [AddIdempSemiring.natLE_iff, add_comm]; exact hv.symm
  have hchain : ∀ a b c d, Srel a b → Srel b c → Srel c d → Srel a d := fun a b c d hab hbc hcd ↦ by
    refine ⟨hab.1, hcd.2.1, derives_sigmaK_of_eval fun S _ _ hm v ↦ ?_⟩
    rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, CommWord.eval_mul,
      CommWord.eval_of, CommWord.eval_of, eq_comm, add_comm, ← AddIdempSemiring.natLE_iff]
    have hle : AddIdempSemiring.natLE (v a * v d) (v a * v b + v b * v c + v c * v d) := by
      rw [AddIdempSemiring.natLE_iff, add_comm]
      exact (hm.chain_absorb (v a) (v b) (v c) (v d)).symm
    exact AddIdempSemiring.natLE_trans hle (AddIdempSemiring.add_natLE_iff.mpr
      ⟨AddIdempSemiring.add_natLE_iff.mpr
        ⟨hSrel_eval hab S hm v, hSrel_eval hbc S hm v⟩, hSrel_eval hcd S hm v⟩)
  let C := Y.filter fun a ↦ Srel a a; let D := Y \ C
  have hno_CD : ∀ x ∈ C, ∀ y ∈ D, ¬ Srel x y := fun x hxC y hyD hxy ↦
    (Finset.mem_sdiff.mp hyD).2 <| Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hyD).1,
       hchain y x x y (hsym x y hxy) (Finset.mem_filter.mp hxC).2 hxy⟩
  have hdeg_D : ∀ x ∈ D, ∃ y ∈ D, Srel x y := fun x hxD ↦ by
    have hxY : x ∈ h.varFinset := (Finset.mem_sdiff.mp hxD).1
    rw [varFinset_eq_biUnion_content, Finset.mem_biUnion] at hxY
    obtain ⟨w, hw, hxw⟩ := hxY; obtain ⟨a, b, rfl⟩ := eq_mul_of_length_eq_two (hh w hw)
    obtain ⟨y, hyY, hxy⟩ : ∃ y ∈ Y, Srel x y := by
      rcases (by simpa using hxw : x = a ∨ x = b) with rfl | rfl
      · exact ⟨b, (hmem_Srel x b hw).2.1, hmem_Srel x b hw⟩
      · exact ⟨a, (hmem_Srel a x hw).1, hsym a x (hmem_Srel a x hw)⟩
    exact ⟨y, Finset.mem_sdiff.mpr ⟨hyY, fun hyC ↦ hno_CD y hyC x hxD (hsym x y hxy)⟩, hxy⟩
  obtain ⟨L, hL1, hL2, hL3, hL4⟩ := bipartite_decomp Srel hsym D
    (fun x hxD hxx ↦ (Finset.mem_sdiff.mp hxD).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxD).1, hxx⟩))
    hdeg_D (fun a b c d _ _ _ _ ↦ hchain a b c d)
  let m := L.length; let U : Fin m → Finset α := fun i ↦ (L[i.1]).1
  let V : Fin m → Finset α := fun i ↦ (L[i.1]).2
  have hmemL : ∀ i : Fin m, L[i.1] ∈ L := fun i ↦ List.getElem_mem i.2
  have hUV_in_D : ∀ i : Fin m, U i ∪ V i ⊆ D := fun i z hz ↦ by
    rw [← hL3, mem_foldr_pair_union]; exact ⟨L[i.1], hmemL i, hz⟩
  have hne_vars : C.Nonempty ∨ 0 < m := by
    by_cases hC : C.Nonempty; · exact Or.inl hC
    right; rw [Finset.not_nonempty_iff_eq_empty] at hC
    obtain ⟨z, hzD⟩ : D.Nonempty := by simpa [D, hC] using AddIdempSemiring.varFinset_nonempty h
    rw [← hL3, mem_foldr_pair_union] at hzD
    obtain ⟨p, hp, _⟩ := hzD; exact List.length_pos_of_mem hp
  have hp_disj : Pairwise fun i j : Fin m ↦ Disjoint (U i ∪ V i) (U j ∪ V j) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hL2 i.1 j.1 i.2 j.2 hlt
    · exact (List.pairwise_iff_getElem.mp hL2 j.1 i.1 j.2 i.2 hgt).symm
  let Q : QuadraticRep α :=
    { m := m, C := C, U := U, V := V
      nonempty_U := fun i ↦ (hL1 _ (hmemL i)).1, nonempty_V := fun i ↦ (hL1 _ (hmemL i)).2.1
      nonempty_vars := hne_vars
      disj_C_U := fun i ↦ Finset.disjoint_left.mpr fun z hzC hzU ↦
        (Finset.mem_sdiff.mp (hUV_in_D i (Finset.mem_union_left _ hzU))).2 hzC
      disj_C_V := fun i ↦ Finset.disjoint_left.mpr fun z hzC hzV ↦
        (Finset.mem_sdiff.mp (hUV_in_D i (Finset.mem_union_right _ hzV))).2 hzC
      disj_U_V := fun i j ↦ by
        rcases eq_or_ne i j with rfl | hij; · exact (hL1 _ (hmemL i)).2.2
        exact ((hp_disj hij).mono_left Finset.subset_union_left).mono_right
          Finset.subset_union_right
      disj_U := fun i j hij ↦
        ((hp_disj hij).mono_left Finset.subset_union_left).mono_right Finset.subset_union_left
      disj_V := fun i j hij ↦
        ((hp_disj hij).mono_left Finset.subset_union_right).mono_right Finset.subset_union_right }
  have hQ_vars : Q.vars = Y := by
    ext z; simp only [QuadraticRep.vars_def, Q, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    have hbi : (∃ i : Fin m, z ∈ U i ∨ z ∈ V i) ↔ z ∈ D := by
      rw [← hL3, mem_foldr_pair_union]
      refine ⟨fun ⟨i, h⟩ ↦ ⟨L[i.1], hmemL i, Finset.mem_union.mpr h⟩, fun ⟨p, hp, hz⟩ ↦ ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp; exact ⟨⟨k, hk⟩, Finset.mem_union.mp hz⟩
    rw [hbi]
    by_cases hzC : z ∈ C
    · exact ⟨fun _ ↦ (Finset.mem_filter.mp hzC).1, fun _ ↦ Or.inl hzC⟩
    · simp [D, hzC]
  have hclass : ∀ x y : α, Srel x y →
      (x ∈ Q.C ∧ y ∈ Q.C) ∨
        ∃ i : Fin Q.m, (x ∈ Q.U i ∧ y ∈ Q.V i) ∨ (y ∈ Q.U i ∧ x ∈ Q.V i) := fun x y hxy ↦ by
    by_cases hxC : x ∈ C
    · exact Or.inl ⟨hxC, by
        by_contra hyC; exact hno_CD x hxC y (Finset.mem_sdiff.mpr ⟨hxy.2.1, hyC⟩) hxy⟩
    · have hxD : x ∈ D := Finset.mem_sdiff.mpr ⟨hxy.1, hxC⟩
      have hyD : y ∈ D := Finset.mem_sdiff.mpr ⟨hxy.2.1,
        fun hyC ↦ hno_CD y hyC x hxD (hsym x y hxy)⟩
      obtain ⟨p, hp, hp_xy⟩ := (hL4 x hxD y hyD).mp hxy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp; exact Or.inr ⟨⟨k, hk⟩, hp_xy⟩
  refine ⟨Q, hQ_vars, derives_sigmaK_of_eval fun S _ _ hm v ↦ ?_,
    fun x hxx ↦ Finset.mem_filter.mpr ⟨(hmem_Srel x x hxx).1, hmem_Srel x x hxx⟩,
    fun x y hxy ↦ hclass x y (hmem_Srel x y hxy)⟩
  refine AddIdempSemiring.natLE_antisymm ?_ ?_
  · rw [realize_eq_finsetSum_commWordSupport h, AddIdempSemiring.finsetSum_natLE_iff]
    intro w hw; obtain ⟨a, b, rfl⟩ := eq_mul_of_length_eq_two (hh w hw)
    rcases hclass a b (hmem_Srel a b hw) with ⟨haC, hbC⟩ | ⟨i, ⟨haU, hbV⟩ | ⟨hbU, haV⟩⟩
    · rw [CommWord.eval_mul, CommWord.eval_of, CommWord.eval_of]
      exact AddIdempSemiring.natLE_trans
        (natLE_sq_add_sq_of_varA hm.toIsModelVarA (v a) (v b))
        (AddIdempSemiring.add_natLE_iff.mpr
          ⟨by simpa using commWord_eval_natLE_realize Q.toTerm v
                (w := CommWord.of a * CommWord.of a)
                (by rw [QuadraticRep.commWordSupport_toTerm, Finset.mem_union]
                    exact Or.inl (Finset.mem_image_of_mem _ haC)),
           by simpa using commWord_eval_natLE_realize Q.toTerm v
                (w := CommWord.of b * CommWord.of b)
                (by rw [QuadraticRep.commWordSupport_toTerm, Finset.mem_union]
                    exact Or.inl (Finset.mem_image_of_mem _ hbC))⟩)
    · exact commWord_eval_natLE_realize Q.toTerm v
        (by rw [QuadraticRep.commWordSupport_toTerm, Finset.mem_union]
            exact Or.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              mem_mulCommFinset.mpr ⟨_, Finset.mem_image_of_mem _ haU,
                _, Finset.mem_image_of_mem _ hbV, rfl⟩⟩))
    · rw [mul_comm (CommWord.of a) (CommWord.of b)]
      exact commWord_eval_natLE_realize Q.toTerm v
        (by rw [QuadraticRep.commWordSupport_toTerm, Finset.mem_union]
            exact Or.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              mem_mulCommFinset.mpr ⟨_, Finset.mem_image_of_mem _ hbU,
                _, Finset.mem_image_of_mem _ haV, rfl⟩⟩))
  · rw [realize_eq_finsetSum_commWordSupport Q.toTerm, AddIdempSemiring.finsetSum_natLE_iff]
    intro w hw; rw [QuadraticRep.commWordSupport_toTerm, Finset.mem_union] at hw
    rcases hw with hwC | hwUV
    · obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hwC
      simpa using hSrel_eval (Finset.mem_filter.mp hxC).2 S hm v
    · obtain ⟨i, _, hw_i⟩ := Finset.mem_biUnion.mp hwUV
      obtain ⟨_, huU, _, hvV, rfl⟩ := mem_mulCommFinset.mp hw_i
      obtain ⟨a, haU, rfl⟩ := Finset.mem_image.mp huU
      obtain ⟨b, hbV, rfl⟩ := Finset.mem_image.mp hvV
      simpa using hSrel_eval
        ((hL4 a (hUV_in_D i (Finset.mem_union_left _ haU))
          b (hUV_in_D i (Finset.mem_union_right _ hbV))).mpr ⟨L[i.1], hmemL i, Or.inl ⟨haU, hbV⟩⟩)
        S hm v

end QuadraticRepresentations

end Papers.arxiv_2609_25843
