module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Kovalyov, "A natural
   axiomatization of Büchi Arithmetic", arXiv:2605.28408, https://arxiv.org/abs/2605.28408v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28408.BuchiTheorem
public import Papers.arxiv_2605_28408.DeltaZero
public import Mathlib.ModelTheory.Definability

import PaperLib.ModelTheory.Buchi.Definability

/-!
# Büchi–Bruyère Bridge, Completeness of $\mathsf{T}_k$ (`main_theorem`), and Induction Equivalence

This module completes the formalization of Kovalyov's `arXiv:2605.28408`:
1. Unrolled `gGraph` corollary of `theorem_Buchi_formalized` (`theorem_Buchi_formalized_gGraph`)
   together with the `L_BA` Büchi–Bruyère equivalence (`theorem_Buchi_Bruyere_L_BA`);
2. `main_theorem`: $\mathsf{T}_k$ is a complete $\Pi_1$-axiomatization of base-$k$ Büchi
   arithmetic $\mathsf{BA}_k$ (`T_k_axiomatizes_BA_k`, `T_k_isComplete`, `main_theorem`);
3. `remark_on_induction`: $\mathsf{T}_{k,\mathrm{ind}}$ equally axiomatizes $\mathsf{BA}_k$ and is
   deductively equivalent to $\mathsf{T}_k$ (`T_k_ind_axiomatizes_BA_k`, `T_k_equiv_T_k_ind`,
   `remark_on_induction`), together with concrete unbounded-quantifier witnesses.

## Main declarations

- Büchi–Bruyère bridge: `theorem_Buchi_formalized_gGraph`, `isKRecognizable_realize`,
  `theorem_Buchi_Bruyere_L_BA`.
- Completeness & induction equivalence: `T_k_axiomatizes_BA_k`, `T_k_models_iff_mem_BA_k`,
  `T_k_isComplete`, `T_k_deductiveClosure_eq_BA_k`, `main_theorem`,
  `T_k_ind_axiomatizes_BA_k`, `T_k_ind_models_iff_mem_BA_k`, `T_k_ind_isComplete`,
  `T_k_ind_deductiveClosure_eq_BA_k`, `T_k_equiv_T_k_ind`, `hilbertProves_compSchema_of_T_k_ind`,
  `remark_on_induction`.
- Concrete witnesses: `completeness_witness_ex_vp_two_four`,
  `completeness_witness_not_ex_vp_double`.

## Source correspondence

- `paper__1_.tex`: Section 1 (`theorem_Buchi_Bruyere`), Section 3
  (`main_theorem`, `theorem_Buchi_formalized`, `remark_on_induction`).

## Formalization Notes

- Minor proof-text phrasing in `main_theorem` (`paper__1_.tex`, line 826): writes
  "$\mathsf{T}_k \vDash \varphi \leftrightarrow \theta$" where $\theta$ is a $\Delta_0$-sentence
  (bridged by Gödel completeness `hilbertProves_iff_models`).
-/

@[expose] public section

namespace Papers.arxiv_2605_28408

open FirstOrder FirstOrder.Language Structure BoundedFormula

/-! ### 1. Unrolled `gGraph` Form and `L_BA` Büchi–Bruyère Bridge -/

section BuchiBruyereBridge

/-- Unrolled `gGraph` form of `theorem_Buchi_formalized`: for every `φ(x̄)`, there is a DFA `A`
such that `T_k k ⊢ ∀ x̄ d, (g_m(x̄) = d → (φ(x̄) ↔ ⋁_{q ∈ F} W_{A, q}(x̄, d)))`. -/
theorem theorem_Buchi_formalized_gGraph {k m : ℕ} (hk : 2 ≤ k)
    (φ : L_BA.BoundedFormula Empty m) :
    ∃ (Q : Type) (_ : Fintype Q) (A : DFA (Fin m → Fin k) Q),
      (T_k k).HilbertProves
        (gGraph k (fun i : Fin m ↦ &(Fin.castSucc i)) &(Fin.last m) ⟹
          (φ.weakenLast ⇔ BoundedFormula.iSup fun q : {q : Q // q ∈ A.accept} ↦
            wFormula k m (DFA.toFA A) q.1)).alls := by
  obtain ⟨Q, hF, A, _, hprov, _⟩ := theorem_Buchi_formalized_ind hk φ
  refine ⟨Q, hF, A, hilbertProves_T_k_of_T_k_ind hk ?_⟩
  refine Theory.hilbertProves_iff_models.mpr ?_
  rw [Theory.models_sentence_iff]
  intro M
  rw [Sentence.realize_alls]
  intro v
  rw [realize_imp, realize_gGraph, realize_iff, realize_weakenLast, realize_iSup]
  simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr, realize_wFormula_vec,
    Subtype.exists, exists_prop]
  have hv_init : (fun i : Fin m ↦ v i.castSucc) = Fin.init v := rfl
  have hv_comp : v ∘ Fin.castSucc = Fin.init v := rfl
  intro hgd
  have hreal := Theory.models_sentence_iff.mp (Theory.hilbertProves_iff_models.mp hprov) M
  rw [Sentence.realize_alls] at hreal
  have hφ := (realize_iff.mp (hreal (Fin.init v))).trans
    (realize_wGGraphFormula_iff_of_mGGraph hk M.Carrier A (Fin.init v) (hv_init ▸ hgd))
  rwa [hv_comp]

/-- Every `L_BA`-definable set in `(ℕ, natStructure k)` is `k`-recognizable (`2 ≤ k`). -/
theorem isKRecognizable_realize {k m : ℕ} (hk : 2 ≤ k) (φ : L_BA.BoundedFormula Empty m) :
    isKRecognizable k m {v : Fin m → ℕ |
      @BoundedFormula.Realize L_BA ℕ (natStructure k) Empty m φ Empty.elim v} := by
  obtain ⟨Q, _, A, _, _, hacc⟩ := theorem_Buchi_formalized hk φ
  rw [isKRecognizable_def, isLangRecognizable_def, buchiLang_eq_buchiLanguage, ← hacc,
    ← dfa_toFA_accepts A]
  exact ⟨Q, inferInstance, DFA.toFA A, rfl⟩

private lemma realize_subst_numeral_elim {k m : ℕ} (S : Set ℕ) (φ : L_BA.Formula (S ⊕ Fin m))
    (v : Fin m → ℕ) :
    @BoundedFormula.Realize L_BA ℕ (natStructure k) (Fin m) 0
        (φ.subst (Sum.elim (fun a : S ↦ (numeral a.1 : L_BA.Term (Fin m))) Term.var)) v default ↔
      @Formula.Realize L_BA ℕ (natStructure k) (S ⊕ Fin m) φ (Sum.elim Subtype.val v) := by
  let _ : L_BA.Structure ℕ := natStructure k
  rw [Formula.Realize, BoundedFormula.realize_subst]
  have hfun : (fun x : S ⊕ Fin m ↦ Term.realize v
      (Sum.elim (fun a : S ↦ (numeral a.1 : L_BA.Term (Fin m))) Term.var x)) =
      Sum.elim Subtype.val v := by
    ext x
    cases x with
    | inl a => simp
    | inr i => simp [Term.realize_var]
  rw [hfun]
  exact iff_of_eq (congrArg _ (@Subsingleton.elim (Fin 0 → ℕ) _ _ _))

/-- **Büchi–Bruyère theorem** (`theorem_Buchi_Bruyere`, Section 1) for the ordered language
`L_BA`: a subset `A ⊆ (Fin m → ℕ)` is definable (with arbitrary parameters `S : Set ℕ`) in
`(ℕ, natStructure k)` if and only if `A` is `k`-recognizable (`2 ≤ k`). -/
theorem theorem_Buchi_Bruyere_L_BA (S : Set ℕ) {k m : ℕ} (hk : 2 ≤ k) (A : Set (Fin m → ℕ)) :
    @Set.Definable ℕ S L_BA (natStructure k) (Fin m) A ↔ isKRecognizable k m A := by
  constructor
  · intro hS
    let _ : L_BA.Structure ℕ := natStructure k
    rw [Set.definable_iff_exists_formula_sum] at hS
    obtain ⟨φ, rfl⟩ := hS
    let φ₀ : L_BA.Formula (Fin m) :=
      φ.subst (Sum.elim (fun a : S ↦ (numeral a.1 : L_BA.Term (Fin m))) Term.var)
    let ψ : L_BA.BoundedFormula Empty m := BoundedFormula.relabel Sum.inr φ₀
    have hset : {v : Fin m → ℕ | @Formula.Realize L_BA ℕ (natStructure k) (S ⊕ Fin m) φ
        (Sum.elim Subtype.val v)} =
        {v : Fin m → ℕ |
          @BoundedFormula.Realize L_BA ℕ (natStructure k) Empty m ψ Empty.elim v} := by
      ext v
      simp only [Set.mem_ofPred_eq, ψ, BoundedFormula.realize_relabel]
      have h1 : (Sum.elim Empty.elim (v ∘ Fin.castAdd 0) ∘ Sum.inr : Fin m → ℕ) = v := by
        funext i; simp
      have h2 : (v ∘ Fin.natAdd m : Fin 0 → ℕ) = default := Subsingleton.elim _ _
      rw [h1, h2]
      exact (realize_subst_numeral_elim S φ v).symm
    change isKRecognizable k m {v : Fin m → ℕ |
      @Formula.Realize L_BA ℕ (natStructure k) (S ⊕ Fin m) φ (Sum.elim Subtype.val v)}
    rw [hset]
    exact isKRecognizable_realize hk ψ
  · intro hrec
    rw [isKRecognizable_iff_isPRecognizable] at hrec
    have hbuchi : @Set.Definable ℕ S Language.buchi (FirstOrder.Buchi.buchiStructureNat k)
        (Fin m) A :=
      (FirstOrder.Buchi.definable_buchi_iff_isPRecognizable S hk A).mpr hrec
    let _ : Language.buchi.Structure ℕ := FirstOrder.Buchi.buchiStructureNat k
    let _ : L_BA.Structure ℕ := natStructure k
    let _ := buchiToLBALHom_isExpansionOn_nat k
    exact Set.Definable.map_expansion (L := Language.buchi) (L' := L_BA)
      hbuchi buchiToLBALHom

end BuchiBruyereBridge

/-! ### 2. Completeness of $\mathsf{T}_k$ (`main_theorem`) and Induction Equivalence -/

section Completeness

private lemma hilbertProves_of_iff_of_hilbertProves {T : L_BA.Theory} {σ θ : L_BA.Sentence}
    (heqv : T.HilbertProves (σ ⇔ θ)) (hθ : T.HilbertProves θ) : T.HilbertProves σ :=
  heqv.iff_mpr.mp hθ

/-- **Soundness and completeness (`main_theorem`)**: for `2 ≤ k`, `T_k k` proves a sentence `σ`
if and only if `σ ∈ BA_k k`. -/
theorem T_k_axiomatizes_BA_k {k : ℕ} (hk : 2 ≤ k) (σ : L_BA.Sentence) :
    (T_k k).HilbertProves σ ↔ σ ∈ BA_k k := by
  let _ : L_BA.Structure ℕ := natStructure k
  have _ : ℕ ⊨ T_k k := nat_models_T_k hk
  constructor
  · intro hprov
    rw [mem_BA_k_iff, Sentence.Realize, Formula.Realize]
    convert @Theory.HilbertProves.sound L_BA (T_k k) 0 σ hprov ℕ (natStructure k)
      inferInstance (nat_models_T_k hk) default
  · intro hmem
    obtain ⟨Q, _, A, _, heqv, _⟩ := theorem_Buchi_formalized hk σ
    let θ : L_BA.Sentence := wGGraphFormula k 0 A
    have heqv0 : (T_k k).HilbertProves (σ ⇔ θ) := heqv
    have hnat_eqv : ℕ ⊨ (σ ⇔ θ) := by
      rw [Sentence.Realize, Formula.Realize]
      convert @Theory.HilbertProves.sound L_BA (T_k k) 0 (σ ⇔ θ) heqv0 ℕ (natStructure k)
        inferInstance (nat_models_T_k hk) default
    have hnat_θ : @Sentence.Realize L_BA ℕ (natStructure k) θ := by
      rw [Sentence.Realize, Formula.Realize, realize_iff] at hnat_eqv
      exact hnat_eqv.mp ((mem_BA_k_iff k σ).mp hmem)
    have hprov_θ : (T_k k).HilbertProves θ :=
      prop_Delta_0_completeness hk (isDelta0_wGGraphFormula k 0 A) hnat_θ
    exact hilbertProves_of_iff_of_hilbertProves heqv0 hprov_θ

/-- Semantic entailment version of `T_k_axiomatizes_BA_k`. -/
theorem T_k_models_iff_mem_BA_k {k : ℕ} (hk : 2 ≤ k) (σ : L_BA.Sentence) :
    (T_k k ⊨ᵇ σ) ↔ σ ∈ BA_k k :=
  (Theory.hilbertProves_iff_models (T := T_k k) (σ := σ)).symm.trans (T_k_axiomatizes_BA_k hk σ)

/-- The theory `T_k k` is complete for every `k ≥ 2`. -/
theorem T_k_isComplete {k : ℕ} (hk : 2 ≤ k) : (T_k k).IsComplete := by
  let _ : L_BA.Structure ℕ := natStructure k
  refine ⟨⟨@Theory.ModelType.mk L_BA (T_k k) ℕ _ (nat_models_T_k hk) inferInstance⟩, fun σ ↦ ?_⟩
  by_cases h : @Sentence.Realize L_BA ℕ (natStructure k) σ
  · exact Or.inl ((T_k_models_iff_mem_BA_k hk σ).mpr ((mem_BA_k_iff k σ).mpr h))
  · exact Or.inr ((T_k_models_iff_mem_BA_k hk ∼σ).mpr ((mem_BA_k_iff k ∼σ).mpr h))

/-- The deductive closure of `T_k k` coincides with `BA_k k`. -/
theorem T_k_deductiveClosure_eq_BA_k {k : ℕ} (hk : 2 ≤ k) :
    {σ : L_BA.Sentence | (T_k k).HilbertProves σ} = BA_k k :=
  Set.ext (T_k_axiomatizes_BA_k hk)

/-- **`main_theorem`** (`paper__1_.tex`, Section 3): for every `k ≥ 2`, `T_k k` is a $\Pi_1$
theory that axiomatizes `BA_k k`. -/
theorem main_theorem {k : ℕ} (hk : 2 ≤ k) :
    (∀ σ ∈ T_k k, IsPi1 σ) ∧ ∀ σ : L_BA.Sentence, (T_k k).HilbertProves σ ↔ σ ∈ BA_k k :=
  ⟨T_k_subset_Pi1 k, T_k_axiomatizes_BA_k hk⟩

/-- Soundness and completeness of `T_k_ind k` (`2 ≤ k`) for `BA_k k`
(`remark_on_induction`). -/
theorem T_k_ind_axiomatizes_BA_k {k : ℕ} (hk : 2 ≤ k) (σ : L_BA.Sentence) :
    (T_k_ind k).HilbertProves σ ↔ σ ∈ BA_k k := by
  let _ : L_BA.Structure ℕ := natStructure k
  have _ : ℕ ⊨ T_k_ind k := nat_models_T_k_ind hk
  constructor
  · intro hprov
    rw [mem_BA_k_iff, Sentence.Realize, Formula.Realize]
    convert @Theory.HilbertProves.sound L_BA (T_k_ind k) 0 σ hprov ℕ (natStructure k)
      inferInstance (nat_models_T_k_ind hk) default
  · intro hmem
    obtain ⟨Q, _, A, _, heqv, _⟩ := theorem_Buchi_formalized_ind hk σ
    let θ : L_BA.Sentence := wGGraphFormula k 0 A
    have heqv0 : (T_k_ind k).HilbertProves (σ ⇔ θ) := heqv
    have hnat_eqv : ℕ ⊨ (σ ⇔ θ) := by
      rw [Sentence.Realize, Formula.Realize]
      convert @Theory.HilbertProves.sound L_BA (T_k_ind k) 0 (σ ⇔ θ) heqv0 ℕ (natStructure k)
        inferInstance (nat_models_T_k_ind hk) default
    have hnat_θ : @Sentence.Realize L_BA ℕ (natStructure k) θ := by
      rw [Sentence.Realize, Formula.Realize, realize_iff] at hnat_eqv
      exact hnat_eqv.mp ((mem_BA_k_iff k σ).mp hmem)
    have hprov_θ : (T_k_ind k).HilbertProves θ :=
      prop_Delta_0_completeness_ind hk (isDelta0_wGGraphFormula k 0 A) hnat_θ
    exact hilbertProves_of_iff_of_hilbertProves heqv0 hprov_θ

/-- Semantic entailment version of `T_k_ind_axiomatizes_BA_k`. -/
theorem T_k_ind_models_iff_mem_BA_k {k : ℕ} (hk : 2 ≤ k) (σ : L_BA.Sentence) :
    (T_k_ind k ⊨ᵇ σ) ↔ σ ∈ BA_k k :=
  (Theory.hilbertProves_iff_models (T := T_k_ind k) (σ := σ)).symm.trans
    (T_k_ind_axiomatizes_BA_k hk σ)

/-- The induction axiomatization `T_k_ind k` is complete for every `k ≥ 2`. -/
theorem T_k_ind_isComplete {k : ℕ} (hk : 2 ≤ k) : (T_k_ind k).IsComplete := by
  let _ : L_BA.Structure ℕ := natStructure k
  refine ⟨⟨@Theory.ModelType.mk L_BA (T_k_ind k) ℕ _ (nat_models_T_k_ind hk) inferInstance⟩,
    fun σ ↦ ?_⟩
  by_cases h : @Sentence.Realize L_BA ℕ (natStructure k) σ
  · exact Or.inl ((T_k_ind_models_iff_mem_BA_k hk σ).mpr ((mem_BA_k_iff k σ).mpr h))
  · exact Or.inr ((T_k_ind_models_iff_mem_BA_k hk ∼σ).mpr ((mem_BA_k_iff k ∼σ).mpr h))

/-- The deductive closure of `T_k_ind k` coincides with `BA_k k`. -/
theorem T_k_ind_deductiveClosure_eq_BA_k {k : ℕ} (hk : 2 ≤ k) :
    {σ : L_BA.Sentence | (T_k_ind k).HilbertProves σ} = BA_k k :=
  Set.ext (T_k_ind_axiomatizes_BA_k hk)

/-- `T_k k` and `T_k_ind k` prove the exact same sentences for `2 ≤ k`. -/
theorem T_k_equiv_T_k_ind {k : ℕ} (hk : 2 ≤ k) (σ : L_BA.Sentence) :
    (T_k k).HilbertProves σ ↔ (T_k_ind k).HilbertProves σ :=
  (T_k_axiomatizes_BA_k hk σ).trans (T_k_ind_axiomatizes_BA_k hk σ).symm

/-- Every comprehension instance in `CompSchema` is derivable in `T_k_ind k` (`2 ≤ k`). -/
theorem hilbertProves_compSchema_of_T_k_ind {k : ℕ} (hk : 2 ≤ k) {σ : L_BA.Sentence}
    (hσ : σ ∈ CompSchema) : (T_k_ind k).HilbertProves σ :=
  (T_k_equiv_T_k_ind hk σ).mp (Theory.HilbertProves.ax (Or.inr hσ))

/-- **`remark_on_induction`** (`paper__1_.tex`, Section 3): for every `k ≥ 2`, `T_k_ind k`
axiomatizes `BA_k k` and is deductively equivalent to `T_k k`. -/
theorem remark_on_induction {k : ℕ} (hk : 2 ≤ k) :
    (∀ σ : L_BA.Sentence, (T_k_ind k).HilbertProves σ ↔ σ ∈ BA_k k) ∧
      (∀ σ : L_BA.Sentence, (T_k k).HilbertProves σ ↔ (T_k_ind k).HilbertProves σ) :=
  ⟨T_k_ind_axiomatizes_BA_k hk, T_k_equiv_T_k_ind hk⟩

end Completeness

/-! ### 3. Concrete Unbounded-Quantifier Witnesses via `main_theorem` -/

section ConcreteWitnesses

/-- Unbounded-quantifier witness: `T_k 2 ⊢ ∃ x, V_2(x) = \underline{4}`. -/
theorem completeness_witness_ex_vp_two_four :
    (T_k 2).HilbertProves
      (∃' (termVp &(Fin.last 0) =' numeral 4) : L_BA.Sentence) := by
  refine (T_k_axiomatizes_BA_k (by decide) _).mpr ?_
  let _ : L_BA.Structure ℕ := natStructure 2
  rw [mem_BA_k_iff, Sentence.Realize, Formula.Realize, realize_ex]
  refine ⟨4, ?_⟩
  simp only [realize_bdEqual, realize_termVp, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, Fin.snoc_last, mVp_nat, realize_numeral, mNumeral_nat]
  exact Nat.powVal_pow (by decide) 2

/-- Unbounded-quantifier refutation witness: `T_k 2 ⊢ ¬ ∃ x, V_2(x + x) = \underline{1}`. -/
theorem completeness_witness_not_ex_vp_double :
    (T_k 2).HilbertProves
      (∼(∃' (termVp (termAdd &(Fin.last 0) &(Fin.last 0)) =' termOne)) : L_BA.Sentence) := by
  refine (T_k_axiomatizes_BA_k (by decide) _).mpr ?_
  let _ : L_BA.Structure ℕ := natStructure 2
  rw [mem_BA_k_iff, Sentence.Realize, Formula.Realize, realize_not, realize_ex]
  rintro ⟨x, hx⟩
  simp only [realize_bdEqual, realize_termVp, realize_termAdd, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, mAdd_nat, mVp_nat, realize_termOne,
    mOne_nat] at hx
  have hx2 : x + x = 2 * x := by omega
  rw [hx2, Nat.powVal_mul_left (by decide)] at hx
  omega

end ConcreteWitnesses

end Papers.arxiv_2605_28408
