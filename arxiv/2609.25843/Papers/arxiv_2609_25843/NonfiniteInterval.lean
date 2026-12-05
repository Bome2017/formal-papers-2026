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

public import Papers.arxiv_2609_25843.AeiIndependence
import Mathlib.Tactic.IntervalCases

/-!
# The Nonfinitely Based Interval `[varD, varM]` and Strict Inclusions `varW 2 < varD < varW 3`

This module proves that adjoining the greatest-element identities `greatestPowEq 3`
(`x^3 + z ≈ x^3`) and `prodSquaresGreatestEq` (`x^2 y^2 + z ≈ x^2 y^2`) to any set of max-plus
identities yields no new derivations of `aeiEq n hn`, deduces that every variety `V` in the
interval `varD ≤ V ≤ varM` is nonfinitely based, and establishes the strict inclusions
`varW 2 < varD < varW 3` via finite separating ai-semirings, all proved in Lean with
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25843.derives_aeiEq_of_derives_varD_axioms`: elimination of
  `greatestPowEq 3` and `prodSquaresGreatestEq` from derivations of `aeiEq n hn` over max-plus
  axiom sets.
- `Papers.arxiv_2609_25843.not_isFinitelyBasedClass_of_varD_le_of_le_varM`: nonfinite basedness
  of every variety `V` satisfying `varD ≤ V ≤ varM`.
- `Papers.arxiv_2609_25843.varW_le_varD`, `Papers.arxiv_2609_25843.varD_le_varW_three`,
  `Papers.arxiv_2609_25843.varW_two_lt_varD`, `Papers.arxiv_2609_25843.varD_lt_varW_three`:
  inclusions and strict separations along `varW 2 < varD < varW 3`.

## Source correspondence

- Source file: `SY.tex`, Section 8 (,
  lines 762–810):
  - Lemma 8.1 (, lines 762–778): `derives_aeiEq_of_derives_varD_axioms`.
  - Theorem 8.2 (, lines 780–790):
    `not_isFinitelyBasedClass_of_varD_le_of_le_varM`.
  - Proposition 8.3 (, lines 792–809): `varW_le_varD`, `varD_le_varW_three`,
    `varW_two_lt_varD`, `varD_lt_varW_three`.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language CategoryTheory

namespace Papers.arxiv_2609_25843

/-! ### Elimination of `varD` Defining Axioms and Nonfinite Basedness of `[varD, varM]` -/

section NonfiniteInterval

private lemma one_le_count_head_varD {n : ℕ} (w : FreeSemigroup (Fin n)) :
    1 ≤ (wordToCommWord w).count w.head := by
  simp only [CommWord.count_def, wordToCommWord_def, FreeSemigroup.toList_def, Multiset.coe_count,
    List.count_cons_self]
  omega

/-- Adjoining `greatestPowEq 3` (`x^3 + z ≈ x^3`) and `prodSquaresGreatestEq`
(`x^2 y^2 + z ≈ x^2 y^2`) to a set `Sigma` of equations valid in `MaxPlusNat` derives no new
identity `aeiEq n hn` (`n ≥ 3`). -/
theorem derives_aeiEq_of_derives_varD_axioms
    (Sigma : Set addIdempSemiring.FinEquation)
    (hSigma : ∀ e ∈ Sigma, SatisfiesEquation MaxPlusNat e.2.1 e.2.2)
    (n : ℕ) (hn : 3 ≤ n)
    (hder : Derives ((AddIdempSemiring.aiAxioms : Set addIdempSemiring.FinEquation) ∪
        (Sigma ∪ {greatestPowEq 3, prodSquaresGreatestEq}))
      (aeiEq n hn).2.1 (aeiEq n hn).2.2) :
    Derives ((AddIdempSemiring.aiAxioms : Set addIdempSemiring.FinEquation) ∪ Sigma)
      (aeiEq n hn).2.1 (aeiEq n hn).2.2 := by
  classical
  have hder_swap : Derives
      ((AddIdempSemiring.aiAxioms : Set addIdempSemiring.FinEquation) ∪
        (Sigma ∪ {greatestPowEq 3, prodSquaresGreatestEq}))
      (AddIdempSemiring.addTerm (aeiPWord n hn).toTerm (aeiVTerm n hn))
      (aeiVTerm n hn) := by
    rw [aeiEq_def, aeiPTerm_def] at hder
    have h2 : Derives
        ((AddIdempSemiring.aiAxioms : Set addIdempSemiring.FinEquation) ∪
          (Sigma ∪ {greatestPowEq 3, prodSquaresGreatestEq}))
        (AddIdempSemiring.addTerm (aeiPWord n hn).toTerm (aeiVTerm n hn))
        (AddIdempSemiring.addTerm (aeiVTerm n hn) (aeiPWord n hn).toTerm) :=
      Derives.mono Set.subset_union_left (AddIdempSemiring.derives_aiAxioms_of_wordSupport_eq
        (by rw [Term.wordSupport_addTerm, Term.wordSupport_addTerm, Finset.union_comm]))
    exact h2.trans hder.symm
  have hmem := (AddIdempSemiring.derives_absorb_iff
    (Sigma ∪ {greatestPowEq 3, prodSquaresGreatestEq})
    (aeiPWord n hn) (aeiVTerm n hn)).mp hder_swap
  let K : Set (FreeSemigroup (Fin n)) := {u | InConvex hn (wordToCommWord u).count}
  have hno_cube : ∀ (σ : Fin 2 → AddIdempSemiring.NonemptyFinLang (Fin n))
      (l r : List (Fin n)),
      (∀ u ∈ ((greatestPowEq 3).2.2.realize σ).1, FreeSemigroup.wrapList l u r ∈ K) →
      False := by
    intro σ l r hu
    obtain ⟨y, hy⟩ := (σ 0).2
    let u0 := (y * y) * y
    have hu0 : u0 ∈ ((greatestPowEq 3).2.2.realize σ).1 := by
      change u0 ∈ (((AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var 0) (.var 0))
        (.var 0)).realize σ).1)
      exact AddIdempSemiring.mem_mulFinset.mpr
        ⟨y * y, AddIdempSemiring.mem_mulFinset.mpr ⟨y, hy, y, hy, rfl⟩, y, hy, rfl⟩
    have hbd := (inConvex_count_le_two_and_unique_two hn (hu u0 hu0)).1 y.head
    have hy1 := one_le_count_head_varD y
    have hc3 : 3 ≤ (wordToCommWord (FreeSemigroup.wrapList l u0 r)).count y.head := by
      rw [count_wrapList]
      simp only [u0, wordToCommWord_mul, CommWord.count_mul]
      omega
    omega
  have hno_sq : ∀ (σ : Fin 3 → AddIdempSemiring.NonemptyFinLang (Fin n))
      (l r : List (Fin n)),
      (∀ u ∈ (prodSquaresGreatestEq.2.2.realize σ).1, FreeSemigroup.wrapList l u r ∈ K) →
      False := by
    intro σ l r hu
    obtain ⟨y₀, hy₀⟩ := (σ 0).2
    obtain ⟨y₁, hy₁⟩ := (σ 1).2
    let u0 := (y₀ * y₀) * (y₁ * y₁)
    have hu0 : u0 ∈ (prodSquaresGreatestEq.2.2.realize σ).1 := by
      change u0 ∈ (((AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var 0) (.var 0))
        (AddIdempSemiring.mulTerm (.var 1) (.var 1))).realize σ).1)
      exact AddIdempSemiring.mem_mulFinset.mpr
        ⟨y₀ * y₀, AddIdempSemiring.mem_mulFinset.mpr ⟨y₀, hy₀, y₀, hy₀, rfl⟩,
          y₁ * y₁, AddIdempSemiring.mem_mulFinset.mpr ⟨y₁, hy₁, y₁, hy₁, rfl⟩, rfl⟩
    have hbd := inConvex_count_le_two_and_unique_two hn (hu u0 hu0)
    have h0 := one_le_count_head_varD y₀
    have h1 := one_le_count_head_varD y₁
    by_cases hhd : y₀.head = y₁.head
    · have hbd0 := hbd.1 y₀.head
      have hc4 : 4 ≤ (wordToCommWord (FreeSemigroup.wrapList l u0 r)).count y₀.head := by
        rw [count_wrapList]
        simp only [u0, wordToCommWord_mul, CommWord.count_mul]
        rw [← hhd] at h1
        omega
      omega
    · have hc0 : 2 ≤ (wordToCommWord (FreeSemigroup.wrapList l u0 r)).count y₀.head := by
        rw [count_wrapList]
        simp only [u0, wordToCommWord_mul, CommWord.count_mul]
        omega
      have hc1 : 2 ≤ (wordToCommWord (FreeSemigroup.wrapList l u0 r)).count y₁.head := by
        rw [count_wrapList]
        simp only [u0, wordToCommWord_mul, CommWord.count_mul]
        omega
      exact hbd.2 y₀.head y₁.head hhd ⟨hc0, hc1⟩
  have hmem_sigma : aeiPWord n hn ∈
      AddIdempSemiring.wordAbsorbCl Sigma
        ((aeiVTerm n hn).wordSupport : Set (FreeSemigroup (Fin n))) := by
    have hsub : ∀ u ∈ AddIdempSemiring.wordAbsorbCl
        (Sigma ∪ {greatestPowEq 3, prodSquaresGreatestEq})
        ((aeiVTerm n hn).wordSupport : Set (FreeSemigroup (Fin n))),
        u ∈ K ∧ u ∈ AddIdempSemiring.wordAbsorbCl Sigma
          ((aeiVTerm n hn).wordSupport : Set (FreeSemigroup (Fin n))) := by
      intro u hu
      induction hu with
      | base h =>
        refine ⟨?_, AddIdempSemiring.WordAbsorbCl.base h⟩
        rw [Finset.mem_coe, wordSupport_aeiVTerm, Finset.mem_image] at h
        rcases h with ⟨i, _, rfl⟩
        exact inConvex_aeiVWord n hn i
      | @step_left e he σ l r _ _ hw ih =>
        rcases he with heS | heD
        · refine ⟨inConvex_of_wrapList_absorb hn (hSigma e heS) σ l r
              (fun u hu ↦ (ih u hu).1) hw,
            AddIdempSemiring.WordAbsorbCl.step_left heS σ l r (fun u hu ↦ (ih u hu).2) hw⟩
        · exfalso
          rcases heD with rfl | rfl
          · exact hno_cube σ l r (fun u hu ↦ (ih u hu).1)
          · exact hno_sq σ l r (fun u hu ↦ (ih u hu).1)
      | @step_right e he σ l r _ _ hw ih =>
        rcases he with heS | heD
        · refine ⟨inConvex_of_wrapList_absorb hn (hSigma e heS).symm σ l r
              (fun u hu ↦ (ih u hu).1) hw,
            AddIdempSemiring.WordAbsorbCl.step_right heS σ l r (fun u hu ↦ (ih u hu).2) hw⟩
        · exfalso
          rcases heD with rfl | rfl
          · exact hno_cube σ l r fun u hu ↦ (ih u (by
              change u ∈ (((greatestPowEq 3).2.2.realize σ).1 ∪ (σ (1 : Fin 2)).1)
              exact Finset.mem_union_left _ hu)).1
          · exact hno_sq σ l r fun u hu ↦ (ih u (by
              change u ∈ ((prodSquaresGreatestEq.2.2.realize σ).1 ∪ (σ (2 : Fin 3)).1)
              exact Finset.mem_union_left _ hu)).1
    exact (hsub _ hmem).2
  have hder_swap' :=
    (AddIdempSemiring.derives_absorb_iff Sigma (aeiPWord n hn) (aeiVTerm n hn)).mpr hmem_sigma
  rw [aeiEq_def, aeiPTerm_def]
  exact hder_swap'.symm.trans (Derives.mono Set.subset_union_left
    (AddIdempSemiring.derives_aiAxioms_of_wordSupport_eq
      (by rw [Term.wordSupport_addTerm, Term.wordSupport_addTerm, Finset.union_comm])))

/-- Every variety `V` satisfying `varD ≤ V` and `V ≤ varM` is nonfinitely based. -/
theorem not_isFinitelyBasedClass_of_varD_le_of_le_varM {V : AiVariety}
    (hDV : varD ≤ V) (hVM : V ≤ varM) : ¬ IsFinitelyBasedClass (V : AiClass) := by
  rintro ⟨Delta, hDelta_fin, hVDelta⟩
  have hDelta_D : ∀ e ∈ Delta, e ∈ finEquationalTheory (varD : AiClass) := fun e he ↦ by
    have hsub : (varD : AiClass) ⊆ (V : AiClass) := AiVariety.le_iff.mp hDV
    rw [hVDelta] at hsub
    exact fun A hA ↦ (mem_modelsFinEquations_iff.mp (hsub hA)) e he
  have hder_D : ∀ e ∈ Delta,
      Derives (finEqTheory addIdempSemiring MaxPlusNat ∪
          {greatestPowEq 3, prodSquaresGreatestEq})
        e.2.1 e.2.2 := fun e he ↦ by
    rw [derives_fin_iff_forall_modelsFinEquations_zero.{0}]
    intro A hA
    have hAM : A ∈ (varM : AiClass) := by
      rw [varM_def, coe_aiVarietyOf, AddIdempSemiring.mem_variety_iff]
      intro e' he'
      exact (mem_modelsFinEquations_iff.mp hA) e' (Set.mem_union_left _ he')
    have hAD : A ∈ (varD : AiClass) := by
      rw [varD_def, AiVariety.coe_inf, coe_aiVarietyModels]
      exact ⟨hAM, modelsFinEquations_anti Set.subset_union_right hA⟩
    exact hDelta_D e he A hAD
  choose F hF_sub hF_der using fun e : hDelta_fin.toFinset ↦
    (hder_D e.1 (hDelta_fin.mem_toFinset.mp e.2)).exists_finset_subset
  let G : Finset addIdempSemiring.FinEquation := hDelta_fin.toFinset.attach.biUnion F
  classical
  let Sigma : Finset addIdempSemiring.FinEquation :=
    G.filter (fun e ↦ e ∈ finEqTheory addIdempSemiring MaxPlusNat)
  have hSigma_max : ∀ e ∈ Sigma, SatisfiesEquation MaxPlusNat e.2.1 e.2.2 := fun e he ↦
    (Finset.mem_filter.mp he).2
  obtain ⟨n, hn, hnot⟩ := not_forall_derives_aeiEq_of_finite_maxPlusNat Sigma hSigma_max
  have hV_aei : ∀ A ∈ (V : AiClass), SatisfiesEquation A (aeiEq n hn).2.1 (aeiEq n hn).2.2 :=
    fun A hA ↦ by
      have hAM : A ∈ (varM : AiClass) := AiVariety.le_iff.mp hVM hA
      rw [varM_def, coe_aiVarietyOf, AddIdempSemiring.mem_variety_iff] at hAM
      exact hAM (aeiEq n hn) (satisfies_aeiEq_maxPlusNat n hn)
  have hDelta_aei : Derives Delta (aeiEq n hn).2.1 (aeiEq n hn).2.2 := by
    rw [derives_fin_iff_forall_modelsFinEquations_zero.{0}, ← hVDelta]
    exact hV_aei
  have hD_aei : Derives ((AddIdempSemiring.aiAxioms : Set addIdempSemiring.FinEquation) ∪
      ((Sigma : Set addIdempSemiring.FinEquation) ∪ {greatestPowEq 3, prodSquaresGreatestEq}))
      (aeiEq n hn).2.1 (aeiEq n hn).2.2 := by
    refine hDelta_aei.cut fun e he ↦ ?_
    have he' : e ∈ hDelta_fin.toFinset := hDelta_fin.mem_toFinset.mpr he
    refine (hF_der ⟨e, he'⟩).mono fun f hf ↦ ?_
    have hfG : f ∈ G := Finset.mem_biUnion.mpr ⟨⟨e, he'⟩, Finset.mem_attach _ _, hf⟩
    rcases hF_sub ⟨e, he'⟩ hf with hfM | hfD
    · exact Or.inr (Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hfG, hfM⟩)))
    · exact Or.inr (Or.inr hfD)
  exact hnot (derives_aeiEq_of_derives_varD_axioms (Sigma : Set addIdempSemiring.FinEquation)
    (fun e he ↦ hSigma_max e (Finset.mem_coe.mp he)) n hn hD_aei)

end NonfiniteInterval

/-! ### Strict Inclusions `varW 2 < varD < varW 3` -/

section StrictInclusions

/-- Variety inclusion `varW 2 ≤ varD`. -/
theorem varW_le_varD : varW 2 ≤ varD := by
  rw [AiVariety.le_iff]
  intro B hB
  rw [varW_def, AiVariety.coe_inf, coe_aiVarietyModels] at hB
  rcases hB with ⟨hBM, hB2⟩
  rw [mem_modelsFinEquations_iff] at hB2
  have hBA : B ∈ varA := varM_le_varA hBM
  rw [varA_def, AiVariety.mem_iff, coe_aiVarietyModels] at hBA
  have hcomm : B ∈ modelsFinEquations.{0, 0, 0}
      (commAiAxioms : Set addIdempSemiring.FinEquation) :=
    modelsFinEquations_anti (by
      rw [sigmaA_def]
      exact Finset.coe_subset.mpr (Finset.subset_insert _ _ |>.trans (Finset.subset_insert _ _)))
      hBA
  have hEqA : SatisfiesEquation B eqA.2.1 eqA.2.2 :=
    (mem_modelsFinEquations_iff.mp hBA) eqA (Finset.mem_coe.mpr (by simp [sigmaA_def]))
  have h2 : SatisfiesEquation B (greatestPowEq 2).2.1 (greatestPowEq 2).2.2 :=
    hB2 (greatestPowEq 2) rfl
  rcases models_commAiAxioms_iff.mp hcomm with ⟨inst1, inst2, hstr, hsemi⟩
  rw [varD_def, AiVariety.coe_inf, coe_aiVarietyModels]
  refine ⟨hBM, mem_modelsFinEquations_iff.mpr ?_⟩
  rcases B with ⟨β, str⟩
  dsimp only at inst1 inst2 hstr hsemi h2 hEqA ⊢
  subst hstr
  let _ := inst1
  let _ := isCommMul_of_toSemigroup_eq inst1 inst2 hsemi
  let _ := AddIdempSemiring.toStructure (S := β)
  let _ := AddIdempSemiring.instCompatibleToStructure (S := β)
  have hA : ∀ x y : β, x * y + x = x * y := satisfiesEquation_eqA_iff.mp hEqA
  have h2' : ∀ x z : β, powPos x 2 + z = powPos x 2 :=
    (satisfiesEquation_greatestPowEq_iff 2).mp h2
  have hmul_le : ∀ x y : β, AddIdempSemiring.natLE x (x * y) := fun x y ↦ by
    rw [AddIdempSemiring.natLE_iff, add_comm, hA x y]
  have hle2 : ∀ x z : β, AddIdempSemiring.natLE z (x * x) := fun x z ↦ by
    rw [AddIdempSemiring.natLE_iff, add_comm, ← powPos_two]
    exact h2' x z
  rintro e (rfl | rfl)
  · rw [satisfiesEquation_greatestPowEq_iff]
    intro x z
    rw [powPos_succ x (by decide : 1 ≤ 2), powPos_two, add_comm, ← AddIdempSemiring.natLE_iff]
    exact AddIdempSemiring.natLE_trans (hle2 x z) (hmul_le (x * x) x)
  · rw [satisfiesEquation_prodSquaresGreatestEq_iff]
    intro x y z
    rw [add_comm, ← AddIdempSemiring.natLE_iff]
    exact AddIdempSemiring.natLE_trans (hle2 x z) (hmul_le (x * x) (y * y))

/-- Variety inclusion `varD ≤ varW 3`. -/
theorem varD_le_varW_three : varD ≤ varW 3 := by
  rw [AiVariety.le_iff]
  intro B hB
  rw [varD_def, AiVariety.coe_inf, coe_aiVarietyModels] at hB
  rw [varW_def, AiVariety.coe_inf, coe_aiVarietyModels]
  refine ⟨hB.1, mem_modelsFinEquations_iff.mpr fun e he ↦ ?_⟩
  exact (mem_modelsFinEquations_iff.mp hB.2) e (by simp_all)

private inductive TruncPos3 : Type
  | one | two | three
  deriving DecidableEq

private instance instAddIdempSemiringTruncPos3 : AddIdempSemiring TruncPos3 where
  add
    | .three, _ | _, .three => .three
    | .two, _ | _, .two => .two
    | .one, .one => .one
  mul
    | .one, .one => .two
    | _, _ => .three
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  add_self a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

private instance instCommSemigroupTruncPos3 : CommSemigroup TruncPos3 where
  toSemigroup := instAddIdempSemiringTruncPos3.toSemigroup
  mul_comm a b := by cases a <;> cases b <;> rfl

private def truncPos3Emb : TruncPos3 ↪[addIdempSemiring] Truncation 3 where
  toFun
    | .one => ⟨1⟩
    | .two => ⟨2⟩
    | .three => ⟨3⟩
  inj' a b h := by cases a <;> cases b <;> simp_all
  map_fun' f x := by
    cases f
    · simp only [AddIdempSemiring.CompatibleAddIdempSemiring.funMap_add]
      have h0 : x 0 = .one ∨ x 0 = .two ∨ x 0 = .three := by cases x 0 <;> simp
      have h1 : x 1 = .one ∨ x 1 = .two ∨ x 1 = .three := by cases x 1 <;> simp
      rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
        simp [h0, h1] <;> rfl
    · simp only [AddIdempSemiring.CompatibleAddIdempSemiring.funMap_mul]
      have h0 : x 0 = .one ∨ x 0 = .two ∨ x 0 = .three := by cases x 0 <;> simp
      have h1 : x 1 = .one ∨ x 1 = .two ∨ x 1 = .three := by cases x 1 <;> simp
      rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
        simp [h0, h1] <;> rfl
  map_rel' r := r.elim

private lemma bundled_truncPos3_mem_varD : AddIdempSemiring.bundled TruncPos3 ∈ varD := by
  have hM : AddIdempSemiring.bundled TruncPos3 ∈ varM := by
    have hs := (isEquationalVariety_iff_closed.mp varM.isEquationalVariety).2.1
    exact hs ⟨AddIdempSemiring.bundled (Truncation 3), bundled_truncation_mem_varM 3,
      ⟨truncPos3Emb⟩⟩
  rw [varD_def, AiVariety.mem_iff, AiVariety.coe_inf, coe_aiVarietyModels]
  refine ⟨hM, mem_modelsFinEquations_iff.mpr ?_⟩
  rintro e (rfl | rfl)
  · change SatisfiesEquation TruncPos3 (greatestPowEq 3).2.1 (greatestPowEq 3).2.2
    rw [satisfiesEquation_greatestPowEq_iff]
    intro x z
    simp only [powPos_succ x (by decide : 1 ≤ 2), powPos_two]
    cases x <;> cases z <;> rfl
  · change SatisfiesEquation TruncPos3 prodSquaresGreatestEq.2.1 prodSquaresGreatestEq.2.2
    rw [satisfiesEquation_prodSquaresGreatestEq_iff]
    intro x y z
    cases x <;> cases y <;> cases z <;> rfl

/-- Strict variety inclusion `varW 2 < varD`, witnessed by the positive subsemiring `{1, 2, 3}` of
`Truncation 3`. -/
theorem varW_two_lt_varD : varW 2 < varD := by
  rw [lt_iff_le_and_ne]
  refine ⟨varW_le_varD, fun h ↦ ?_⟩
  have hW : AddIdempSemiring.bundled TruncPos3 ∈ (varW 2 : AiClass) := by
    rw [congrArg (fun V : AiVariety ↦ (V : AiClass)) h]
    exact bundled_truncPos3_mem_varD
  rw [varW_def, AiVariety.coe_inf, coe_aiVarietyModels] at hW
  have hsat : SatisfiesEquation TruncPos3 (greatestPowEq 2).2.1 (greatestPowEq 2).2.2 :=
    (mem_modelsFinEquations_iff.mp hW.2) (greatestPowEq 2) rfl
  have hbad := (satisfiesEquation_greatestPowEq_iff 2).mp hsat .one .three
  exact (by decide : powPos TruncPos3.one 2 + TruncPos3.three ≠ powPos TruncPos3.one 2) hbad

private inductive PairTrunc : Type
  | p10 | p01 | p20 | p11 | p02 | p21 | p12 | p22 | inf
  deriving DecidableEq

private def pairTruncToCoord : PairTrunc → ℕ × ℕ
  | .p10 => (1, 0) | .p01 => (0, 1) | .p20 => (2, 0) | .p11 => (1, 1)
  | .p02 => (0, 2) | .p21 => (2, 1) | .p12 => (1, 2) | .p22 => (2, 2) | .inf => (3, 3)

private def pairTruncOfCoord (a b : ℕ) : PairTrunc :=
  if a ≤ 2 ∧ b ≤ 2 then
    match a, b with
    | 1, 0 => .p10 | 0, 1 => .p01 | 2, 0 => .p20 | 1, 1 => .p11
    | 0, 2 => .p02 | 2, 1 => .p21 | 1, 2 => .p12 | 2, 2 => .p22
    | _, _ => .inf
  else .inf

private def pairTruncAdd (x y : PairTrunc) : PairTrunc :=
  match x, y with
  | .inf, _ | _, .inf => .inf
  | a, b => pairTruncOfCoord (max (pairTruncToCoord a).1 (pairTruncToCoord b).1)
    (max (pairTruncToCoord a).2 (pairTruncToCoord b).2)

private def pairTruncMul (x y : PairTrunc) : PairTrunc :=
  match x, y with
  | .inf, _ | _, .inf => .inf
  | a, b => pairTruncOfCoord ((pairTruncToCoord a).1 + (pairTruncToCoord b).1)
    ((pairTruncToCoord a).2 + (pairTruncToCoord b).2)

private instance instAddIdempSemiringPairTrunc : AddIdempSemiring PairTrunc where
  add := pairTruncAdd
  mul := pairTruncMul
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  add_self a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

private instance instCommSemigroupPairTrunc : CommSemigroup PairTrunc where
  toSemigroup := instAddIdempSemiringPairTrunc.toSemigroup
  mul_comm a b := by cases a <;> cases b <;> rfl

@[ext]
private structure MaxPlusPairPos : Type where
  fst : MaxPlusNat
  snd : MaxPlusNat
  nonzero : ¬ (fst.val = 0 ∧ snd.val = 0)

private instance instAddIdempSemiringMaxPlusPairPos : AddIdempSemiring MaxPlusPairPos where
  add p q := ⟨p.fst + q.fst, p.snd + q.snd, by
    rintro ⟨h1, h2⟩
    have h1' : max p.fst.val q.fst.val = 0 := h1
    have h2' : max p.snd.val q.snd.val = 0 := h2
    exact p.nonzero ⟨by omega, by omega⟩⟩
  mul p q := ⟨p.fst * q.fst, p.snd * q.snd, by
    rintro ⟨h1, h2⟩
    have h1' : p.fst.val + q.fst.val = 0 := h1
    have h2' : p.snd.val + q.snd.val = 0 := h2
    exact p.nonzero ⟨by omega, by omega⟩⟩
  add_assoc a b c := MaxPlusPairPos.ext (add_assoc _ _ _) (add_assoc _ _ _)
  add_comm a b := MaxPlusPairPos.ext (add_comm _ _) (add_comm _ _)
  add_self a := MaxPlusPairPos.ext (AddIdempSemiring.add_self _) (AddIdempSemiring.add_self _)
  mul_assoc a b c := MaxPlusPairPos.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  left_distrib a b c := MaxPlusPairPos.ext
    (AddIdempSemiring.left_distrib _ _ _) (AddIdempSemiring.left_distrib _ _ _)
  right_distrib a b c := MaxPlusPairPos.ext
    (AddIdempSemiring.right_distrib _ _ _) (AddIdempSemiring.right_distrib _ _ _)

private lemma realize_maxPlusPairPos_fst {α : Type*} (t : addIdempSemiring.Term α)
    (v : α → MaxPlusPairPos) :
    (t.realize v).fst = t.realize (fun a ↦ (v a).fst) := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => rfl
  | add _ _ ih₁ ih₂ =>
    rw [AddIdempSemiring.realize_addTerm, AddIdempSemiring.realize_addTerm, ← ih₁, ← ih₂]; rfl
  | mul _ _ ih₁ ih₂ =>
    rw [AddIdempSemiring.realize_mulTerm, AddIdempSemiring.realize_mulTerm, ← ih₁, ← ih₂]; rfl

private lemma realize_maxPlusPairPos_snd {α : Type*} (t : addIdempSemiring.Term α)
    (v : α → MaxPlusPairPos) :
    (t.realize v).snd = t.realize (fun a ↦ (v a).snd) := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => rfl
  | add _ _ ih₁ ih₂ =>
    rw [AddIdempSemiring.realize_addTerm, AddIdempSemiring.realize_addTerm, ← ih₁, ← ih₂]; rfl
  | mul _ _ ih₁ ih₂ =>
    rw [AddIdempSemiring.realize_mulTerm, AddIdempSemiring.realize_mulTerm, ← ih₁, ← ih₂]; rfl

private def pairTruncHom : MaxPlusPairPos →[addIdempSemiring] PairTrunc where
  toFun p := pairTruncOfCoord p.fst.val p.snd.val
  map_fun' f x := by
    cases f
    · simp only [AddIdempSemiring.CompatibleAddIdempSemiring.funMap_add, Function.comp_apply]
      obtain ⟨a₁, a₂, ha⟩ := x 0
      obtain ⟨b₁, b₂, hb⟩ := x 1
      change pairTruncOfCoord (max a₁.val b₁.val) (max a₂.val b₂.val) =
        pairTruncAdd (pairTruncOfCoord a₁.val a₂.val) (pairTruncOfCoord b₁.val b₂.val)
      have ha_cases : (a₁.val ≤ 2 ∧ a₂.val ≤ 2) ∨ (3 ≤ a₁.val ∨ 3 ≤ a₂.val) := by omega
      have hb_cases : (b₁.val ≤ 2 ∧ b₂.val ≤ 2) ∨ (3 ≤ b₁.val ∨ 3 ≤ b₂.val) := by omega
      rcases ha_cases with ⟨ha1, ha2⟩ | ha3 <;> rcases hb_cases with ⟨hb1, hb2⟩ | hb3
      · interval_cases ha1v : a₁.val <;> interval_cases ha2v : a₂.val <;>
          interval_cases hb1v : b₁.val <;> interval_cases hb2v : b₂.val <;>
          simp_all [pairTruncOfCoord, pairTruncAdd, pairTruncToCoord]
      · have hmax : ¬ (max a₁.val b₁.val ≤ 2 ∧ max a₂.val b₂.val ≤ 2) := by omega
        have hb0 : ¬ (b₁.val ≤ 2 ∧ b₂.val ≤ 2) := by omega
        have hb_inf : pairTruncOfCoord b₁.val b₂.val = .inf := by
          dsimp [pairTruncOfCoord]; simp only [hb0, ↓reduceIte]
        have hinf : ∀ u : PairTrunc, pairTruncAdd u .inf = .inf := fun u ↦ by cases u <;> rfl
        rw [hb_inf, hinf]
        dsimp [pairTruncOfCoord]; simp only [hmax, ↓reduceIte]
      · have hmax : ¬ (max a₁.val b₁.val ≤ 2 ∧ max a₂.val b₂.val ≤ 2) := by omega
        have ha0 : ¬ (a₁.val ≤ 2 ∧ a₂.val ≤ 2) := by omega
        have ha_inf : pairTruncOfCoord a₁.val a₂.val = .inf := by
          dsimp [pairTruncOfCoord]; simp only [ha0, ↓reduceIte]
        rw [ha_inf]
        dsimp [pairTruncOfCoord]; simp only [hmax, ↓reduceIte]; rfl
      · have hmax : ¬ (max a₁.val b₁.val ≤ 2 ∧ max a₂.val b₂.val ≤ 2) := by omega
        have ha0 : ¬ (a₁.val ≤ 2 ∧ a₂.val ≤ 2) := by omega
        have hb0 : ¬ (b₁.val ≤ 2 ∧ b₂.val ≤ 2) := by omega
        have ha_inf : pairTruncOfCoord a₁.val a₂.val = .inf := by
          dsimp [pairTruncOfCoord]; simp only [ha0, ↓reduceIte]
        have hb_inf : pairTruncOfCoord b₁.val b₂.val = .inf := by
          dsimp [pairTruncOfCoord]; simp only [hb0, ↓reduceIte]
        rw [ha_inf, hb_inf]
        dsimp [pairTruncOfCoord]; simp only [hmax, ↓reduceIte]; rfl
    · simp only [AddIdempSemiring.CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply]
      obtain ⟨a₁, a₂, ha⟩ := x 0
      obtain ⟨b₁, b₂, hb⟩ := x 1
      change pairTruncOfCoord (a₁.val + b₁.val) (a₂.val + b₂.val) =
        pairTruncMul (pairTruncOfCoord a₁.val a₂.val) (pairTruncOfCoord b₁.val b₂.val)
      have ha_cases : (a₁.val ≤ 2 ∧ a₂.val ≤ 2) ∨ (3 ≤ a₁.val ∨ 3 ≤ a₂.val) := by omega
      have hb_cases : (b₁.val ≤ 2 ∧ b₂.val ≤ 2) ∨ (3 ≤ b₁.val ∨ 3 ≤ b₂.val) := by omega
      rcases ha_cases with ⟨ha1, ha2⟩ | ha3 <;> rcases hb_cases with ⟨hb1, hb2⟩ | hb3
      · interval_cases ha1v : a₁.val <;> interval_cases ha2v : a₂.val <;>
          interval_cases hb1v : b₁.val <;> interval_cases hb2v : b₂.val <;>
          simp_all [pairTruncOfCoord, pairTruncMul, pairTruncToCoord]
      · have hadd : ¬ (a₁.val + b₁.val ≤ 2 ∧ a₂.val + b₂.val ≤ 2) := by omega
        have hb0 : ¬ (b₁.val ≤ 2 ∧ b₂.val ≤ 2) := by omega
        have hb_inf : pairTruncOfCoord b₁.val b₂.val = .inf := by
          dsimp [pairTruncOfCoord]; simp only [hb0, ↓reduceIte]
        have hinf : ∀ u : PairTrunc, pairTruncMul u .inf = .inf := fun u ↦ by cases u <;> rfl
        rw [hb_inf, hinf]
        dsimp [pairTruncOfCoord]; simp only [hadd, ↓reduceIte]
      · have hadd : ¬ (a₁.val + b₁.val ≤ 2 ∧ a₂.val + b₂.val ≤ 2) := by omega
        have ha0 : ¬ (a₁.val ≤ 2 ∧ a₂.val ≤ 2) := by omega
        have ha_inf : pairTruncOfCoord a₁.val a₂.val = .inf := by
          dsimp [pairTruncOfCoord]; simp only [ha0, ↓reduceIte]
        rw [ha_inf]
        dsimp [pairTruncOfCoord]; simp only [hadd, ↓reduceIte]; rfl
      · have hadd : ¬ (a₁.val + b₁.val ≤ 2 ∧ a₂.val + b₂.val ≤ 2) := by omega
        have ha0 : ¬ (a₁.val ≤ 2 ∧ a₂.val ≤ 2) := by omega
        have hb0 : ¬ (b₁.val ≤ 2 ∧ b₂.val ≤ 2) := by omega
        have ha_inf : pairTruncOfCoord a₁.val a₂.val = .inf := by
          dsimp [pairTruncOfCoord]; simp only [ha0, ↓reduceIte]
        have hb_inf : pairTruncOfCoord b₁.val b₂.val = .inf := by
          dsimp [pairTruncOfCoord]; simp only [hb0, ↓reduceIte]
        rw [ha_inf, hb_inf]
        dsimp [pairTruncOfCoord]; simp only [hadd, ↓reduceIte]; rfl
  map_rel' r := r.elim

private lemma pairTruncHom_surjective : Function.Surjective pairTruncHom := fun y ↦ by
  cases y
  · exact ⟨⟨⟨1⟩, ⟨0⟩, by decide⟩, rfl⟩
  · exact ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩, rfl⟩
  · exact ⟨⟨⟨2⟩, ⟨0⟩, by decide⟩, rfl⟩
  · exact ⟨⟨⟨1⟩, ⟨1⟩, by decide⟩, rfl⟩
  · exact ⟨⟨⟨0⟩, ⟨2⟩, by decide⟩, rfl⟩
  · exact ⟨⟨⟨2⟩, ⟨1⟩, by decide⟩, rfl⟩
  · exact ⟨⟨⟨1⟩, ⟨2⟩, by decide⟩, rfl⟩
  · exact ⟨⟨⟨2⟩, ⟨2⟩, by decide⟩, rfl⟩
  · exact ⟨⟨⟨3⟩, ⟨3⟩, by decide⟩, rfl⟩

private lemma bundled_pairTrunc_mem_varW_three : AddIdempSemiring.bundled PairTrunc ∈ varW 3 := by
  have hM : AddIdempSemiring.bundled PairTrunc ∈ varM := by
    rw [varM_def, AiVariety.mem_iff, coe_aiVarietyOf, AddIdempSemiring.mem_variety_iff]
    intro e he
    have hsub : SatisfiesEquation MaxPlusPairPos e.2.1 e.2.2 := fun v ↦
      MaxPlusPairPos.ext
        ((realize_maxPlusPairPos_fst e.2.1 v).trans
          ((he fun a ↦ (v a).fst).trans (realize_maxPlusPairPos_fst e.2.2 v).symm))
        ((realize_maxPlusPairPos_snd e.2.1 v).trans
          ((he fun a ↦ (v a).snd).trans (realize_maxPlusPairPos_snd e.2.2 v).symm))
    exact SatisfiesEquation.of_surjective pairTruncHom pairTruncHom_surjective hsub
  rw [varW_def, AiVariety.mem_iff, AiVariety.coe_inf, coe_aiVarietyModels]
  refine ⟨hM, mem_modelsFinEquations_iff.mpr ?_⟩
  rintro e rfl
  change SatisfiesEquation PairTrunc (greatestPowEq 3).2.1 (greatestPowEq 3).2.2
  rw [satisfiesEquation_greatestPowEq_iff]
  intro x z
  simp only [powPos_succ x (by decide : 1 ≤ 2), powPos_two]
  cases x <;> cases z <;> rfl

/-- Strict variety inclusion `varD < varW 3`, witnessed by the nine-element quotient of
`MaxPlusNat × MaxPlusNat \ {(0, 0)}` collapsing coordinates at least `3` to an absorbing top. -/
theorem varD_lt_varW_three : varD < varW 3 := by
  rw [lt_iff_le_and_ne]
  refine ⟨varD_le_varW_three, fun h ↦ ?_⟩
  have hD : AddIdempSemiring.bundled PairTrunc ∈ (varD : AiClass) := by
    rw [congrArg (fun V : AiVariety ↦ (V : AiClass)) h]
    exact bundled_pairTrunc_mem_varW_three
  rw [varD_def, AiVariety.coe_inf, coe_aiVarietyModels] at hD
  have hsat : SatisfiesEquation PairTrunc prodSquaresGreatestEq.2.1 prodSquaresGreatestEq.2.2 :=
    (mem_modelsFinEquations_iff.mp hD.2) prodSquaresGreatestEq (by simp)
  have hbad := satisfiesEquation_prodSquaresGreatestEq_iff.mp hsat .p10 .p01 .inf
  exact (by decide : (PairTrunc.p10 * .p10) * (.p01 * .p01) + .inf ≠
    (.p10 * .p10) * (.p01 * .p01)) hbad

end StrictInclusions

end Papers.arxiv_2609_25843
