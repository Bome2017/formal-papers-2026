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

public import Papers.arxiv_2609_25843.OneGreatestBasis

import Papers.arxiv_2609_25843.NonfiniteInterval
import Papers.arxiv_2609_25843.OddCycleSemiring

/-!
# Classification of Finite Basedness for `varVOmega` and `varW k`

This module establishes the three-way equivalence characterizing finite basedness of
`varVOmega Ω = varM ⊓ [w + z_w ≈ w : w ∈ Ω]` via multiplicity bounds on some `w ∈ Ω` and avoidance
of `varD`, together with the inclusion `varW k ≤ varW (k + 1)` (`k ≥ 1`), the explicit finite basis
`sigmaW2` for `varW 2`, the failure of hereditary finite basedness of `varW 2` witnessed by
`TR6 ∈ varW 2`, and nonfinite basedness of `varW k` for every `k ≥ 3`, all proved in Lean with
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25843.isFinitelyBasedClass_varVOmega_tfae`:
  characterization of finite basedness of `varVOmega Ω`.
- `Papers.arxiv_2609_25843.varW_le_varW_succ`:
  inclusion `varW k ≤ varW (k + 1)` for `1 ≤ k`.
- `Papers.arxiv_2609_25843.sigmaW2`, `Papers.arxiv_2609_25843.varW_two_eq_aiVarietyModels`,
  `Papers.arxiv_2609_25843.isFinitelyBasedClass_varW_two`,
  `Papers.arxiv_2609_25843.not_isHereditarilyFinitelyBased_varW_two`,
  `Papers.arxiv_2609_25843.not_isFinitelyBasedClass_varW_of_three_le`:
  finite basis and hereditary/nonfinite basedness properties of `varW k`.

## Source correspondence

- Source file: `SY.tex`, Section 9 (, lines
  845–866):
  - Theorem 9.2 (, lines 845–859):
    `isFinitelyBasedClass_varVOmega_tfae`.
  - Corollary 9.3 (, lines 861–866): `sigmaW2`,
    `varW_two_eq_aiVarietyModels`, `isFinitelyBasedClass_varW_two`,
    `not_isHereditarilyFinitelyBased_varW_two`, `not_isFinitelyBasedClass_varW_of_three_le`.
  - Proposition 9.4 first sentence (, line 877): `varW_le_varW_succ`.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language CategoryTheory

namespace Papers.arxiv_2609_25843

/-! ### Finite Basedness of `varVOmega` -/

section OmegaClassification

private lemma relabel_foldl_mulTerm {α β : Type*} (t : addIdempSemiring.Term α) (l : List α)
    (f : α → β) :
    (l.foldl (fun acc a ↦ AddIdempSemiring.mulTerm acc (.var a)) t).relabel f =
      (l.map f).foldl (fun acc b ↦ AddIdempSemiring.mulTerm acc (.var b)) (t.relabel f) := by
  induction l generalizing t with
  | nil => rfl
  | cons a s ih =>
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, ih]
    congr 1
    change (Term.func addIdempMulFunc ![t, .var a]).relabel f =
      Term.func addIdempMulFunc ![t.relabel f, .var (f a)]
    change Term.func addIdempMulFunc (Term.relabel f ∘ ![t, .var a]) =
      Term.func addIdempMulFunc ![t.relabel f, .var (f a)]
    congr 1; funext i; fin_cases i <;> rfl

private lemma relabel_toTerm_freeSemigroup {α β : Type*} (u : FreeSemigroup α) (f : α → β) :
    u.toTerm.relabel f = (FreeSemigroup.ofList (u.toList.map f) (by simp)).toTerm := by
  rw [FreeSemigroup.toTerm_def, FreeSemigroup.toTerm_def, relabel_foldl_mulTerm]
  rfl

private lemma finite_greatestWordEq_length_lt {α : Type*} [LinearOrder α] (r : ℕ) :
    (greatestWordEq '' {w : CommWord α | w.length < r}).Finite := by
  classical
  let Code := Σ (k : Fin r) (m : Fin r), {phi : Fin m.1 → Fin (k.1 + 1) // 1 ≤ m.1}
  let encode : Code → addIdempSemiring.FinEquation := fun ⟨k, m, phi, hm⟩ ↦
    let t := (FreeSemigroup.ofList (List.ofFn phi)
      (List.length_pos_iff_ne_nil.mp (by simp; omega))).toTerm
    ⟨k.1 + 1, AddIdempSemiring.addTerm t (.var (Fin.last k.1)), t⟩
  refine (Set.finite_range encode).subset ?_
  rintro e ⟨w, hw, rfl⟩
  have hlen_lt : w.length < r := hw
  have hk_lt : w.content.card < r := (Multiset.toFinset_card_le w.multiset).trans_lt hlen_lt
  let l := w.multiset.sort (· ≤ ·)
  have hl_len : l.length = w.length := Multiset.length_sort (· ≤ ·)
  have hm1 : 1 ≤ w.length := w.one_le_length
  let phi : Fin w.length → Fin (w.content.card + 1) :=
    fun i ↦ greatestWordVarIdx w (l[i.1]'(by omega))
  refine ⟨⟨⟨w.content.card, hk_lt⟩, ⟨w.length, hlen_lt⟩, phi, hm1⟩, ?_⟩
  have ht_eq : w.toTerm.relabel (greatestWordVarIdx w) =
      (FreeSemigroup.ofList (List.ofFn phi)
        (List.length_pos_iff_ne_nil.mp (by simp; omega))).toTerm := by
    rw [CommWord.toTerm_def, relabel_toTerm_freeSemigroup]
    congr 1
    apply FreeSemigroup.toList_injective
    rw [FreeSemigroup.toList_ofList, FreeSemigroup.toList_ofList, CommWord.toTerm_word_def,
      FreeSemigroup.toList_ofList]
    exact List.ext_getElem
      (by change (List.map (greatestWordVarIdx w) l).length = (List.ofFn phi).length
          rw [List.length_map, List.length_ofFn, hl_len])
      fun i hi₁ hi₂ ↦ by simp [phi, l]
  rw [greatestWordEq_def w]
  dsimp only [encode]
  rw [ht_eq]

private lemma equiv_linearGreatestWord_of_isLinear {S α : Type*} [Add S] [Semigroup S]
    [IsCommMul S] [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    [LinearOrder α] {w : CommWord α} (hw : w.IsLinear) :
    SatisfiesEquation S (greatestWordEq w).2.1 (greatestWordEq w).2.2 ↔
      SatisfiesEquation S (linearGreatestEq w.length w.one_le_length).2.1
        (linearGreatestEq w.length w.one_le_length).2.2 := by
  classical
  let r := w.length
  have hcard : w.content.card = r := (length_eq_card_content_of_isLinear hw).symm
  let e : Fin r ≃ w.content :=
    (Equiv.cast (congrArg Fin hcard.symm)).trans w.content.equivFin.symm
  let f : Fin r → α := fun i ↦ (e i).1
  have hf_inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have hfw : mapCommWord f (linearGreatestWord r w.one_le_length) = w := by
    apply CommWord.ext_count
    intro a
    rw [CommWord.count_def, multiset_mapCommWord]
    by_cases ha : a ∈ w.content
    · let i : Fin r := e.symm ⟨a, ha⟩
      have hfi : f i = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)
      rw [← hfi, Multiset.count_map_eq_count' f _ hf_inj, ← CommWord.count_def,
        count_linearGreatestWord, hfi]
      have hle1 : w.count a ≤ 1 := CommWord.isLinear_iff_count_le_one.mp hw a
      have hge1 : 1 ≤ w.count a := CommWord.mem_content_iff_count_pos.mp ha
      omega
    · have hnot : a ∉ Multiset.map f (linearGreatestWord r w.one_le_length).multiset := by
        rw [Multiset.mem_map]
        rintro ⟨i, _, rfl⟩
        exact ha (e i).2
      rw [Multiset.count_eq_zero.mpr hnot]
      by_contra hc
      exact ha (CommWord.mem_content_iff_count_pos.mpr (Nat.pos_of_ne_zero (Ne.symm hc)))
  let g : α → Fin r := fun a ↦
    if ha : a ∈ w.content then e.symm ⟨a, ha⟩ else ⟨0, w.one_le_length⟩
  have hgf : ∀ i : Fin r, g (f i) = i := fun i ↦ by
    dsimp only [g]
    rw [dite_eq_left (e i).2]
    exact e.symm_apply_apply i
  have hgw : mapCommWord g w = linearGreatestWord r w.one_le_length := by
    conv_lhs => rw [← hfw]
    apply CommWord.ext
    simp [Multiset.map_map, hgf]
  rw [satisfiesEquation_greatestWordEq_iff, linearGreatestEq_def,
    satisfiesEquation_greatestWordEq_iff]
  refine ⟨fun h v z ↦ ?_, fun h v z ↦ ?_⟩
  · have h' := h (v ∘ g) z
    rwa [← eval_mapCommWord, hgw] at h'
  · have h' := h (v ∘ f) z
    rwa [← eval_mapCommWord, hfw] at h'

private lemma equiv_singleSquareWord_of_unique_double {S α : Type*} [Add S] [Semigroup S]
    [IsCommMul S] [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    [LinearOrder α] {w : CommWord α}
    (huniq : ∀ x y : α, 2 ≤ w.count x → 2 ≤ w.count y → x = y)
    {x₀ : α} (hx₀ : w.count x₀ = 2) :
    SatisfiesEquation S (greatestWordEq w).2.1 (greatestWordEq w).2.2 ↔
      SatisfiesEquation S (singleSquareGreatestEq (w.content.card - 1)).2.1
        (singleSquareGreatestEq (w.content.card - 1)).2.2 := by
  classical
  have hx₀_mem : x₀ ∈ w.content := CommWord.mem_content_iff_count_pos.mpr (by omega)
  let R : Finset α := w.content.erase x₀
  let m : ℕ := w.content.card - 1
  have hR_card : R.card = m := Finset.card_erase_of_mem hx₀_mem
  let eR : Fin m ≃ R := (R.equivFin.trans (Equiv.cast (congrArg Fin hR_card))).symm
  let f : Fin (m + 1) → α := fun i ↦ Fin.cases x₀ (fun j ↦ (eR j).1) i
  have hf_inj : Function.Injective f := by
    intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => rfl
      | succ j =>
        exfalso
        have hEq : x₀ = (eR j).1 := hab
        exact (Finset.mem_erase.mp (hEq ▸ (eR j).2)).1 rfl
    | succ i =>
      induction b using Fin.cases with
      | zero =>
        exfalso
        have hEq : (eR i).1 = x₀ := hab
        exact (Finset.mem_erase.mp (hEq ▸ (eR i).2)).1 rfl
      | succ j =>
        congr 1
        exact eR.injective (Subtype.ext hab)
  have hfw : mapCommWord f (singleSquareWord m) = w := by
    apply CommWord.ext_count
    intro a
    rw [CommWord.count_def, multiset_mapCommWord]
    by_cases ha : ∃ i : Fin (m + 1), f i = a
    · obtain ⟨i, rfl⟩ := ha
      rw [Multiset.count_map_eq_count' f _ hf_inj, ← CommWord.count_def]
      induction i using Fin.cases with
      | zero =>
        change (singleSquareWord m).count 0 = w.count x₀
        simp [count_singleSquareWord, hx₀]
      | succ j =>
        change (singleSquareWord m).count j.succ = w.count (eR j).1
        rw [count_singleSquareWord]
        have hjne : j.succ ≠ 0 := Fin.succ_ne_zero j
        simp only [hjne, ↓reduceIte]
        have hjmem := Finset.mem_erase.mp (eR j).2
        have hle1 : w.count (eR j).1 ≤ 1 := by
          by_contra h2
          exact hjmem.1 (huniq _ _ (by omega) (by omega))
        have hpos := CommWord.mem_content_iff_count_pos.mp hjmem.2
        omega
    · have hnot : a ∉ Multiset.map f (singleSquareWord m).multiset := by
        rw [Multiset.mem_map]
        rintro ⟨i, _, rfl⟩
        exact ha ⟨i, rfl⟩
      rw [Multiset.count_eq_zero.mpr hnot]
      have ha_notin : a ∉ w.content := fun hac ↦ by
        by_cases hax₀ : a = x₀
        · subst hax₀; exact ha ⟨0, rfl⟩
        · have haR : a ∈ R := Finset.mem_erase.mpr ⟨hax₀, hac⟩
          exact ha ⟨(eR.symm ⟨a, haR⟩).succ, by simp [f]⟩
      by_contra hc
      exact ha_notin (CommWord.mem_content_iff_count_pos.mpr (Nat.pos_of_ne_zero (Ne.symm hc)))
  let g : α → Fin (m + 1) := fun a ↦
    if a = x₀ then 0 else if ha : a ∈ R then (eR.symm ⟨a, ha⟩).succ else 0
  have hgf : ∀ i : Fin (m + 1), g (f i) = i := fun i ↦ by
    induction i using Fin.cases with
    | zero => simp [g, f]
    | succ j =>
      have hj : (eR j).1 ≠ x₀ := (Finset.mem_erase.mp (eR j).2).1
      have hmem : (eR j).1 ∈ R := (eR j).2
      dsimp only [g, f]
      simp only [Fin.cases_succ, hj, ↓reduceIte, hmem, dite_true, Subtype.coe_eta,
        eR.symm_apply_apply]
  have hgw : mapCommWord g w = singleSquareWord m := by
    rw [← hfw]
    apply CommWord.ext
    simp [Multiset.map_map, hgf]
  rw [satisfiesEquation_greatestWordEq_iff, singleSquareGreatestEq_def,
    satisfiesEquation_greatestWordEq_iff]
  refine ⟨fun h v z ↦ ?_, fun h v z ↦ ?_⟩
  · have h' := h (v ∘ g) z
    rwa [← eval_mapCommWord, hgw] at h'
  · have h' := h (v ∘ f) z
    rwa [← eval_mapCommWord, hfw] at h'

private lemma varD_le_varVOmega_of_not_good {α : Type*} [LinearOrder α] (Ω : Set (CommWord α))
    (hbad : ¬ ∃ w ∈ Ω, (∀ x : α, w.count x ≤ 2) ∧
      (∀ x y : α, 2 ≤ w.count x → 2 ≤ w.count y → x = y)) :
    varD ≤ varVOmega Ω := by
  rw [AiVariety.le_iff]
  intro B hB
  rw [varD_def, AiVariety.coe_inf, coe_aiVarietyModels] at hB
  rcases hB with ⟨hBM, hBD⟩
  rw [← AiVariety.mem_iff, mem_varVOmega_iff]
  refine ⟨hBM, fun w hwΩ ↦ ?_⟩
  rcases exists_addIdempSemiring_of_mem_varM hBM with ⟨inst1, instc, hstr, hA_sat⟩
  have h3_sat : SatisfiesEquation B (greatestPowEq 3).2.1 (greatestPowEq 3).2.2 :=
    (mem_modelsFinEquations_iff.mp hBD) (greatestPowEq 3) (by simp)
  have h22_sat : SatisfiesEquation B prodSquaresGreatestEq.2.1 prodSquaresGreatestEq.2.2 :=
    (mem_modelsFinEquations_iff.mp hBD) prodSquaresGreatestEq (by simp)
  rcases B with ⟨β, str⟩; dsimp only at inst1 instc hstr hA_sat h3_sat h22_sat ⊢; subst hstr
  let _ := inst1; let _ := instc
  have hA' : ∀ x y : β, x * y + x = x * y := satisfiesEquation_eqA_iff.mp hA_sat
  have h3' : ∀ x z : β, powPos x 3 + z = powPos x 3 :=
    (satisfiesEquation_greatestPowEq_iff 3).mp h3_sat
  have h22' : ∀ x y z : β, (x * x) * (y * y) + z = (x * x) * (y * y) :=
    satisfiesEquation_prodSquaresGreatestEq_iff.mp h22_sat
  rw [satisfiesEquation_greatestWordEq_iff]
  intro v z
  have hw_bad :
      (∃ x : α, 3 ≤ w.count x) ∨ (∃ x y : α, x ≠ y ∧ 2 ≤ w.count x ∧ 2 ≤ w.count y) := by
    by_contra hok
    push Not at hok
    exact hbad ⟨w, hwΩ, fun x ↦ Nat.lt_succ_iff.mp (hok.1 x), fun x y hx hy ↦ by
      by_contra hxy; have := hok.2 x y hxy hx; omega⟩
  rw [add_comm, ← AddIdempSemiring.natLE_iff]
  rcases hw_bad with ⟨x, hx3⟩ | ⟨x, y, hxy, hx2, hy2⟩
  · have hfac : (CommWord.of x * CommWord.of x * CommWord.of x).IsFactorOf w := by
      rw [CommWord.isFactorOf_iff_forall_count_le]; intro a; by_cases ha : a = x
      · subst ha; simp; omega
      · simp [Ne.symm ha]
    have hz_le : AddIdempSemiring.natLE z
        ((CommWord.of x * CommWord.of x * CommWord.of x).eval v) := by
      rw [CommWord.eval_mul, CommWord.eval_mul, CommWord.eval_of, AddIdempSemiring.natLE_iff,
        add_comm]
      exact h3' (v x) z
    exact AddIdempSemiring.natLE_trans hz_le (factor_eval_natLE hA' hfac v)
  · have hfac :
        ((CommWord.of x * CommWord.of x) * (CommWord.of y * CommWord.of y)).IsFactorOf w := by
      rw [CommWord.isFactorOf_iff_forall_count_le]; intro a
      by_cases hax : a = x <;> by_cases hay : a = y
      · exact (hxy (hax.symm.trans hay)).elim
      · subst hax; simp [Ne.symm hay]; omega
      · subst hay; simp [Ne.symm hax]; omega
      · simp [Ne.symm hax, Ne.symm hay]
    have hz_le : AddIdempSemiring.natLE z
        (((CommWord.of x * CommWord.of x) * (CommWord.of y * CommWord.of y)).eval v) := by
      simp only [CommWord.eval_mul, CommWord.eval_of, AddIdempSemiring.natLE_iff]
      rw [add_comm]
      exact h22' (v x) (v y) z
    exact AddIdempSemiring.natLE_trans hz_le (factor_eval_natLE hA' hfac v)

/-- For any `Ω : Set (CommWord α)`, the following conditions are equivalent:
1. `varVOmega Ω` is finitely based;
2. some `w ∈ Ω` has every variable occurring at most twice and at most one variable occurring
   twice;
3. `¬ (varD ≤ varVOmega Ω)`. -/
theorem isFinitelyBasedClass_varVOmega_tfae {α : Type*} [LinearOrder α] (Ω : Set (CommWord α)) :
    List.TFAE
      [IsFinitelyBasedClass (varVOmega Ω : AiClass),
       ∃ w ∈ Ω, (∀ x : α, w.count x ≤ 2) ∧ (∀ x y : α, 2 ≤ w.count x → 2 ≤ w.count y → x = y),
       ¬ (varD ≤ varVOmega Ω)] := by
  classical
  tfae_have 2 → 1 := by
    rintro ⟨w₀, hw₀Ω, hle2, huniq⟩
    by_cases hlin : w₀.IsLinear
    · let r := w₀.length
      have hr : 1 ≤ r := w₀.one_le_length
      have hfin : (greatestWordEq '' {w ∈ Ω | w.length < r}).Finite :=
        (finite_greatestWordEq_length_lt (α := α) r).subset (Set.image_mono fun _ h ↦ h.2)
      have hEq : (varVOmega Ω : AiClass) =
          ((varM ⊓ aiVarietyModels {linearGreatestEq r hr} : AiVariety) : AiClass) ∩
            (aiVarietyModels (greatestWordEq '' {w ∈ Ω | w.length < r}) : AiClass) := by
        ext B
        simp only [Set.mem_inter_iff, ← AiVariety.mem_iff, mem_varVOmega_iff, AiVariety.coe_inf,
          coe_aiVarietyModels, mem_modelsFinEquations_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hBM, hΩ⟩ ↦ ⟨⟨hBM, fun e he ↦ ?_⟩, fun _ ⟨w, hw, he⟩ ↦ he ▸ hΩ w hw.1⟩, ?_⟩
        · subst he
          rcases exists_addIdempSemiring_of_mem_varM hBM with ⟨inst1, instc, hstr, _⟩
          have hw₀ := hΩ w₀ hw₀Ω
          rcases B with ⟨β, str⟩; dsimp only at inst1 instc hstr hw₀ ⊢; subst hstr
          let _ := inst1; let _ := instc
          exact (equiv_linearGreatestWord_of_isLinear (S := β) hlin).mp hw₀
        · rintro ⟨⟨hBM, hlin_sat⟩, hshort⟩
          refine ⟨hBM, fun w hwΩ ↦ ?_⟩
          by_cases hw_lt : w.length < r
          · exact hshort _ ⟨w, ⟨hwΩ, hw_lt⟩, rfl⟩
          · rcases exists_addIdempSemiring_of_mem_varM hBM with ⟨inst1, instc, hstr, hA_sat⟩
            have hl_sat := hlin_sat (linearGreatestEq r hr) rfl
            rcases B with ⟨β, str⟩; dsimp only at inst1 instc hstr hA_sat hl_sat ⊢; subst hstr
            let _ := inst1; let _ := instc
            have hA' : ∀ x y : β, x * y + x = x * y := satisfiesEquation_eqA_iff.mp hA_sat
            exact satisfiesEquation_linearGreatestEq_imp_of_le_length hA' hr hl_sat (by omega)
      rw [hEq]
      exact isFinitelyBasedClass_inter (isFinitelyBasedClass_varM_inf_linearGreatestEq hr)
        (isFinitelyBasedClass_modelsFinEquations_of_finite hfin)
    · have hex2 : ∃ x₀ : α, w₀.count x₀ = 2 := by
        rw [CommWord.isLinear_iff_count_le_one] at hlin
        push Not at hlin
        obtain ⟨x₀, hx₀⟩ := hlin
        exact ⟨x₀, le_antisymm (hle2 x₀) hx₀⟩
      obtain ⟨x₀, hx₀⟩ := hex2
      let m : ℕ := w₀.content.card - 1
      let Sshort : Set addIdempSemiring.FinEquation :=
        greatestWordEq '' {w ∈ Ω | ¬ w.IsLinear ∧ w.length < m + 2}
      have hfin_short : Sshort.Finite :=
        (finite_greatestWordEq_length_lt (α := α) (m + 2)).subset (Set.image_mono fun _ h ↦ h.2.2)
      let Sextra : Set addIdempSemiring.FinEquation :=
        if hL : ∃ w ∈ Ω, w.IsLinear then
          insert (greatestWordEq (Nat.find_spec (p := fun k ↦ ∃ w ∈ Ω, w.IsLinear ∧ w.length = k)
            (let ⟨w, hw, hl⟩ := hL; ⟨w.length, w, hw, hl, rfl⟩)).choose) Sshort
        else Sshort
      have hfin_extra : Sextra.Finite := by
        dsimp only [Sextra]
        split_ifs
        · exact hfin_short.insert _
        · exact hfin_short
      have hEq : (varVOmega Ω : AiClass) =
          ((varM ⊓ aiVarietyModels {singleSquareGreatestEq m} : AiVariety) : AiClass) ∩
            (aiVarietyModels Sextra : AiClass) := by
        ext B
        simp only [Set.mem_inter_iff, ← AiVariety.mem_iff, mem_varVOmega_iff, AiVariety.coe_inf,
          coe_aiVarietyModels, mem_modelsFinEquations_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hBM, hΩ⟩ ↦ ⟨⟨hBM, fun e he ↦ ?_⟩, fun e he ↦ ?_⟩, ?_⟩
        · subst he
          rcases exists_addIdempSemiring_of_mem_varM hBM with ⟨inst1, instc, hstr, _⟩
          have hw₀ := hΩ w₀ hw₀Ω
          rcases B with ⟨β, str⟩; dsimp only at inst1 instc hstr hw₀ ⊢; subst hstr
          let _ := inst1; let _ := instc
          exact (equiv_singleSquareWord_of_unique_double (S := β) huniq hx₀).mp hw₀
        · dsimp only [Sextra] at he
          split_ifs at he with hL
          · rcases Set.mem_insert_iff.mp he with rfl | hsh
            · have hex : ∃ k, ∃ w ∈ Ω, w.IsLinear ∧ w.length = k :=
                let ⟨w, hw, hl⟩ := hL; ⟨w.length, w, hw, hl, rfl⟩
              exact hΩ _ (Nat.find_spec hex).choose_spec.1
            · rcases hsh with ⟨w, hw, rfl⟩
              exact hΩ w hw.1
          · rcases he with ⟨w, hw, rfl⟩
            exact hΩ w hw.1
        · rintro ⟨⟨hBM, hsq_sat⟩, hext⟩
          refine ⟨hBM, fun w hwΩ ↦ ?_⟩
          by_cases hwlin : w.IsLinear
          · have hL : ∃ w' ∈ Ω, w'.IsLinear := ⟨w, hwΩ, hwlin⟩
            have hex : ∃ k, ∃ w' ∈ Ω, w'.IsLinear ∧ w'.length = k :=
              ⟨w.length, w, hwΩ, hwlin, rfl⟩
            let u₀ := (Nat.find_spec hex).choose
            have hu₀_spec := (Nat.find_spec hex).choose_spec
            have hu₀_min : u₀.length ≤ w.length := by
              rw [hu₀_spec.2.2]
              exact Nat.find_min' hex ⟨w, hwΩ, hwlin, rfl⟩
            have hu₀_mem : greatestWordEq u₀ ∈ Sextra := by
              dsimp only [Sextra]
              rw [dite_eq_left hL]
              exact Set.mem_insert _ _
            have hu₀_sat := hext _ hu₀_mem
            rcases exists_addIdempSemiring_of_mem_varM hBM with ⟨inst1, instc, hstr, hA_sat⟩
            rcases B with ⟨β, str⟩; dsimp only at inst1 instc hstr hA_sat hu₀_sat ⊢; subst hstr
            let _ := inst1; let _ := instc
            have hA' : ∀ x y : β, x * y + x = x * y := satisfiesEquation_eqA_iff.mp hA_sat
            have hl_sat := (equiv_linearGreatestWord_of_isLinear (S := β) hu₀_spec.2.1).mp hu₀_sat
            exact satisfiesEquation_linearGreatestEq_imp_of_le_length hA' u₀.one_le_length hl_sat
              hu₀_min
          · by_cases hw_lt : w.length < m + 2
            · refine hext _ ?_
              have hmem : greatestWordEq w ∈ Sshort := ⟨w, ⟨hwΩ, hwlin, hw_lt⟩, rfl⟩
              dsimp only [Sextra]; split_ifs
              · exact Set.mem_insert_of_mem _ hmem
              · exact hmem
            · rcases exists_addIdempSemiring_of_mem_varM hBM with ⟨inst1, instc, hstr, hA_sat⟩
              have hsq' := hsq_sat (singleSquareGreatestEq m) rfl
              rcases B with ⟨β, str⟩; dsimp only at inst1 instc hstr hA_sat hsq' ⊢; subst hstr
              let _ := inst1; let _ := instc
              have hA' : ∀ x y : β, x * y + x = x * y := satisfiesEquation_eqA_iff.mp hA_sat
              exact satisfiesEquation_singleSquareGreatestEq_imp_of_not_isLinear hA' hsq' hwlin
                (by omega)
      rw [hEq]
      exact isFinitelyBasedClass_inter (isFinitelyBasedClass_varM_inf_singleSquareGreatestEq m)
        (isFinitelyBasedClass_modelsFinEquations_of_finite hfin_extra)
  tfae_have 1 → 3 := fun hfb hDV ↦
    not_isFinitelyBasedClass_of_varD_le_of_le_varM hDV (varVOmega_le_varM Ω) hfb
  tfae_have 3 → 2 := fun hnotD ↦ by
    by_contra hbad
    exact hnotD (varD_le_varVOmega_of_not_good Ω hbad)
  tfae_finish

end OmegaClassification

/-! ### Finite Basis Properties of `varW k` -/

section WClassification

/-- Every greatest-power subvariety `varW k` (`1 ≤ k`) is contained in `varW (k + 1)`. -/
theorem varW_le_varW_succ {k : ℕ} (hk : 1 ≤ k) : varW k ≤ varW (k + 1) := by
  rw [AiVariety.le_iff]
  intro B hB
  rw [varW_def, AiVariety.coe_inf, coe_aiVarietyModels] at hB ⊢
  rcases hB with ⟨hBM, hBk⟩
  refine ⟨hBM, mem_modelsFinEquations_iff.mpr fun e he ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp he]
  rcases exists_addIdempSemiring_of_mem_varM hBM with ⟨inst1, _, hstr, hA_sat⟩
  have hk_sat : SatisfiesEquation B (greatestPowEq k).2.1 (greatestPowEq k).2.2 :=
    (mem_modelsFinEquations_iff.mp hBk) (greatestPowEq k) rfl
  rcases B with ⟨β, str⟩; dsimp only at inst1 hstr hA_sat hk_sat ⊢; subst hstr; let _ := inst1
  have hA' : ∀ x y : β, x * y + x = x * y := satisfiesEquation_eqA_iff.mp hA_sat
  have hk' : ∀ x z : β, powPos x k + z = powPos x k :=
    (satisfiesEquation_greatestPowEq_iff k).mp hk_sat
  rw [satisfiesEquation_greatestPowEq_iff]
  intro x z
  rw [powPos_succ x hk, add_comm, ← AddIdempSemiring.natLE_iff]
  have h1 : AddIdempSemiring.natLE z (powPos x k) := by
    rw [AddIdempSemiring.natLE_iff, add_comm]; exact hk' x z
  have h2 : AddIdempSemiring.natLE (powPos x k) (powPos x k * x) := by
    rw [AddIdempSemiring.natLE_iff, add_comm]; exact hA' _ _
  exact AddIdempSemiring.natLE_trans h1 h2

/-- Finite equational basis `sigmaW2` for `varW 2`, consisting of `commAiAxioms`, `eqA`, and
`greatestPowEq 2` (`x^2 + z ≈ x^2`). -/
def sigmaW2 : Finset addIdempSemiring.FinEquation :=
  insert eqA (insert (greatestPowEq 2) commAiAxioms)

/-- Definitional equality for `sigmaW2`. -/
theorem sigmaW2_def : sigmaW2 = insert eqA (insert (greatestPowEq 2) commAiAxioms) := rfl

private lemma singleSquareWord_zero_eq :
    singleSquareWord 0 = CommWord.of (0 : Fin 1) * CommWord.of (0 : Fin 1) := by
  apply CommWord.ext
  rw [singleSquareWord_def, CommWord.multiset_mul, CommWord.multiset_of]
  have hu : (Finset.univ : Finset (Fin 1)).val = {(0 : Fin 1)} :=
    Multiset.ext.mpr fun i ↦ by
      rw [Fin.eq_zero i, Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ _),
        Multiset.count_singleton_self]
  rw [hu]; rfl

private lemma varW_two_eq_inf_singleSquareZero :
    varW 2 = varM ⊓ aiVarietyModels {singleSquareGreatestEq 0} := by
  apply le_antisymm
  · rw [AiVariety.le_iff]
    intro B hB
    rw [varW_def, AiVariety.coe_inf, coe_aiVarietyModels] at hB
    rw [AiVariety.coe_inf, coe_aiVarietyModels]
    rcases hB with ⟨hBM, hB2⟩
    refine ⟨hBM, mem_modelsFinEquations_iff.mpr fun e he ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp he]
    rcases exists_addIdempSemiring_of_mem_varM hBM with ⟨inst1, instc, hstr, _⟩
    have h2 := (mem_modelsFinEquations_iff.mp hB2) (greatestPowEq 2) rfl
    rcases B with ⟨β, str⟩; dsimp only at inst1 instc hstr h2 ⊢; subst hstr
    let _ := inst1; let _ := instc
    rw [singleSquareGreatestEq_def, satisfiesEquation_greatestWordEq_iff]
    have h2' := (satisfiesEquation_greatestPowEq_iff 2).mp h2
    intro v z
    rw [singleSquareWord_zero_eq, CommWord.eval_mul, CommWord.eval_of, ← powPos_two]
    exact h2' (v 0) z
  · rw [AiVariety.le_iff]
    intro B hB
    rw [AiVariety.coe_inf, coe_aiVarietyModels] at hB
    rw [varW_def, AiVariety.coe_inf, coe_aiVarietyModels]
    rcases hB with ⟨hBM, hB0⟩
    refine ⟨hBM, mem_modelsFinEquations_iff.mpr fun e he ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp he]
    rcases exists_addIdempSemiring_of_mem_varM hBM with ⟨inst1, instc, hstr, _⟩
    have h0 := (mem_modelsFinEquations_iff.mp hB0) (singleSquareGreatestEq 0) rfl
    rcases B with ⟨β, str⟩; dsimp only at inst1 instc hstr h0 ⊢; subst hstr
    let _ := inst1; let _ := instc
    rw [singleSquareGreatestEq_def, satisfiesEquation_greatestWordEq_iff] at h0
    rw [satisfiesEquation_greatestPowEq_iff]
    intro x z
    have h0' := h0 (fun _ ↦ x) z
    rwa [singleSquareWord_zero_eq, CommWord.eval_mul, CommWord.eval_of, ← powPos_two] at h0'

/-- The variety `varW 2` is defined by `commAiAxioms`, `eqA`, and `greatestPowEq 2`
(`x^2 + z ≈ x^2`). -/
theorem varW_two_eq_aiVarietyModels :
    varW 2 = aiVarietyModels (sigmaW2 : Set addIdempSemiring.FinEquation) := by
  rw [varW_two_eq_inf_singleSquareZero, varM_inf_singleSquareGreatestEq_zero_eq]
  apply AiVariety.ext
  rw [coe_aiVarietyModels, coe_aiVarietyModels]
  ext B
  rw [mem_modelsFinEquations_iff, mem_modelsFinEquations_iff]
  have hsq_iff : ∀ hcomm : (∀ e ∈ commAiAxioms, SatisfiesEquation B e.2.1 e.2.2),
      SatisfiesEquation B (singleSquareGreatestEq 0).2.1 (singleSquareGreatestEq 0).2.2 ↔
        SatisfiesEquation B (greatestPowEq 2).2.1 (greatestPowEq 2).2.2 := fun hcomm ↦ by
    rcases models_commAiAxioms_iff.mp (mem_modelsFinEquations_iff.mpr hcomm) with
      ⟨inst1, inst2, hstr, hsemi⟩
    rcases B with ⟨β, str⟩; dsimp only at inst1 inst2 hstr hsemi ⊢; subst hstr; let _ := inst1
    let _ := isCommMul_of_toSemigroup_eq inst1 inst2 hsemi
    let _ := AddIdempSemiring.toStructure (S := β)
    let _ := AddIdempSemiring.instCompatibleToStructure (S := β)
    rw [singleSquareGreatestEq_def, satisfiesEquation_greatestWordEq_iff,
      satisfiesEquation_greatestPowEq_iff]
    have hv0 : ∀ x : β, (singleSquareWord 0).eval (fun _ : Fin 1 ↦ x) = powPos x 2 := fun x ↦ by
      rw [singleSquareWord_zero_eq, CommWord.eval_mul, CommWord.eval_of, powPos_two]
    refine ⟨fun h x z ↦ by simpa [hv0] using h (fun _ ↦ x) z, fun h v z ↦ ?_⟩
    have hv_eq : v = fun _ : Fin 1 ↦ v 0 := funext fun i ↦ by rw [Fin.eq_zero i]
    rw [hv_eq, hv0]
    exact h (v 0) z
  constructor
  · intro h e he
    rw [Finset.mem_coe, sigmaW2_def] at he
    have hcomm : ∀ e' ∈ commAiAxioms, SatisfiesEquation B e'.2.1 e'.2.2 := fun e' he' ↦
      h e' (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he')))
    rcases Finset.mem_insert.mp he with rfl | he
    · exact h eqA (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    · rcases Finset.mem_insert.mp he with rfl | he
      · exact (hsq_iff hcomm).mp (h (singleSquareGreatestEq 0) (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      · exact hcomm e he
  · intro h e he
    rw [Finset.mem_coe] at he
    have hcomm : ∀ e' ∈ commAiAxioms, SatisfiesEquation B e'.2.1 e'.2.2 := fun e' he' ↦
      h e' (Finset.mem_coe.mpr (by
        rw [sigmaW2_def]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he')))
    rcases Finset.mem_insert.mp he with rfl | he
    · exact h eqA (Finset.mem_coe.mpr (by simp [sigmaW2_def]))
    · rcases Finset.mem_insert.mp he with rfl | he
      · exact (hsq_iff hcomm).mpr (h (greatestPowEq 2) (Finset.mem_coe.mpr (by simp [sigmaW2_def])))
      · exact hcomm e he

/-- `varW 2` is finitely based. -/
theorem isFinitelyBasedClass_varW_two : IsFinitelyBasedClass (varW 2 : AiClass) := by
  rw [varW_two_eq_aiVarietyModels, coe_aiVarietyModels]
  exact isFinitelyBasedClass_modelsFinEquations_of_finite sigmaW2.finite_toSet

/-- `varW 2` is not hereditarily finitely based, since `TR6 ∈ varW 2` generates the nonfinitely
based variety `aiVarietyOf TR6`. -/
theorem not_isHereditarilyFinitelyBased_varW_two :
    ¬ IsHereditarilyFinitelyBased (varW 2 : AiClass) := by
  intro hHFB
  have hle : (aiVarietyOf TR6 : AiClass) ⊆ (varW 2 : AiClass) := by
    rw [coe_aiVarietyOf, AddIdempSemiring.variety_def]
    have hcl := isEquationalVariety_iff_closed.mp (varW 2).isEquationalVariety
    exact (classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2).mpr
      (Set.singleton_subset_iff.mpr bundled_TR6_mem_varW_two)
  exact not_isFinitelyBasedClass_aiVarietyOf_TR6
    (hHFB.2 (aiVarietyOf TR6 : AiClass) (aiVarietyOf TR6).isEquationalVariety hle)

private lemma varW_three_le_varW_of_three_le {k : ℕ} (hk : 3 ≤ k) : varW 3 ≤ varW k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [show 3 + (d + 1) = (3 + d) + 1 by omega]
    exact (ih (by omega)).trans (varW_le_varW_succ (by omega))

/-- For every `k ≥ 3`, `varW k` is nonfinitely based. -/
theorem not_isFinitelyBasedClass_varW_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    ¬ IsFinitelyBasedClass (varW k : AiClass) :=
  not_isFinitelyBasedClass_of_varD_le_of_le_varM
    (varD_le_varW_three.trans (varW_three_le_varW_of_three_le hk))
    (varW_def k ▸ inf_le_left)

end WClassification

end Papers.arxiv_2609_25843
