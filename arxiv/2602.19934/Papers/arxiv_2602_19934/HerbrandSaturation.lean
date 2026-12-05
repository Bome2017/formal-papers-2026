module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.ModelWitnessing
import Mathlib.ModelTheory.Substructures
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FinCases

/-!
# Avigad's Herbrand Saturation Theorem

This module proves Avigad's Herbrand saturation theorem (`witnessing.tex:12-17`, repaired with
parameters in `M̂`) directly from first-order compactness and well-founded transfinite recursion
over universal theories, strictly under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_19934

open FirstOrder FirstOrder.Language

universe u v w w₁ w₂

/-! ### Avigad's Herbrand Saturation Theorem (Repaired with Parameters in `M̂`) -/

/-- The universal diagram of an `L`-structure `M`: all universal `L[[M]]`-sentences true in `M`. -/
def universalDiagram (L : Language.{u, v}) (M : Type w) [L.Structure M] : L[[M]].Theory :=
  let _ : (constantsOn M).Structure M := constantsOn.structure id
  { σ : L[[M]].Sentence | σ.IsUniversal ∧ M ⊨ σ }

theorem universalDiagram_isUniversal (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    (universalDiagram L M).IsUniversal :=
  ⟨fun _ h => h.1⟩

theorem universalDiagram_isSatisfiable (L : Language.{u, v}) (M : Type w) [L.Structure M]
    [Nonempty M] : (universalDiagram L M).IsSatisfiable := by
  let _ : (constantsOn M).Structure M := constantsOn.structure id
  have hM : M ⊨ universalDiagram L M := by
    rw [Theory.model_iff]; exact fun _ h => h.2
  exact Theory.Model.isSatisfiable M

/-- Any model `N` of `universalDiagram L M` admits a canonical `∃`-elementary embedding
`M ↪[L] N` sending `m` to the interpretation of constant `L.con m`. -/
theorem existsElementaryEmbedding_of_model_universalDiagram {L : Language.{u, v}}
    {M : Type w₁} [L.Structure M] {N : Type w₂} [L[[M]].Structure N]
    [hN : N ⊨ universalDiagram L M] :
    let _ : L.Structure N := (L.lhomWithConstants M).reduct N
    ∃ f : M ↪[L] N, IsExistsElementaryEmbedding f ∧ ∀ m : M, f m = (L.con m : N) := by
  let _ : (constantsOn M).Structure M := constantsOn.structure id
  let _ : L.Structure N := (L.lhomWithConstants M).reduct N
  have hcon_eq : ∀ (m₁ m₂ : M), (L.con m₁ : N) = (L.con m₂ : N) → m₁ = m₂ := by
    intro m₁ m₂ heq
    by_contra hne
    let σ : L[[M]].Sentence :=
      (Constants.term (L.con m₁)).equal (Constants.term (L.con m₂)) |>.not
    have hσ_mem : σ ∈ universalDiagram L M := by
      refine ⟨(BoundedFormula.IsAtomic.equal _ _).isQF.not.isUniversal, ?_⟩
      rw [Sentence.Realize, Formula.realize_not, Formula.realize_equal,
        Term.realize_constants, Term.realize_constants]
      exact hne
    have hNσ : N ⊨ σ := Theory.realize_sentence_of_mem _ hσ_mem
    rw [Sentence.Realize, Formula.realize_not, Formula.realize_equal,
      Term.realize_constants, Term.realize_constants] at hNσ
    exact hNσ heq
  have hfun : ∀ {n} (g : L.Functions n) (xs : Fin n → M),
      (L.con (Structure.funMap g xs) : N) =
        Structure.funMap (L := L) g (fun i => (L.con (xs i) : N)) := by
    intro n g xs
    let σ : L[[M]].Sentence :=
      (Constants.term (L.con (Structure.funMap g xs))).equal
        (Term.func (Sum.inl g) (fun i => Constants.term (L.con (xs i))))
    have hσ_mem : σ ∈ universalDiagram L M := by
      refine ⟨(BoundedFormula.IsAtomic.equal _ _).isQF.isUniversal, ?_⟩
      simp only [σ, Sentence.Realize, Formula.realize_equal, Term.realize, Term.realize_constants]
      rfl
    have hNσ : N ⊨ σ := Theory.realize_sentence_of_mem _ hσ_mem
    dsimp only [σ] at hNσ
    rw [Sentence.Realize, Formula.realize_equal, Term.realize_constants, Term.realize.eq_def] at hNσ
    simp only [Term.realize_constants] at hNσ
    exact hNσ
  have hrel : ∀ {n} (R : L.Relations n) (xs : Fin n → M),
      Structure.RelMap (L := L) R (fun i => (L.con (xs i) : N)) ↔ Structure.RelMap R xs := by
    intro n R xs
    let σ : L[[M]].Sentence :=
      (L.lhomWithConstants M |>.onRelation R).formula (fun i => Constants.term (L.con (xs i)))
    constructor
    · intro hNR
      by_contra hMR
      have hσ_mem : σ.not ∈ universalDiagram L M := by
        refine ⟨(BoundedFormula.IsAtomic.rel _ _).isQF.not.isUniversal, ?_⟩
        dsimp only [σ, Relations.formula]
        rw [Sentence.Realize, Formula.realize_not, Formula.Realize, BoundedFormula.realize_rel]
        simp only [Term.realize_relabel, Term.realize_constants]
        exact hMR
      have hNσ : N ⊨ σ.not := Theory.realize_sentence_of_mem _ hσ_mem
      dsimp only [σ, Relations.formula] at hNσ
      rw [Sentence.Realize, Formula.realize_not, Formula.Realize, BoundedFormula.realize_rel,
        LHom.map_onRelation] at hNσ
      exact hNσ (by simpa only [Term.realize_relabel, Term.realize_constants] using hNR)
    · intro hMR
      have hσ_mem : σ ∈ universalDiagram L M := by
        refine ⟨(BoundedFormula.IsAtomic.rel _ _).isQF.isUniversal, ?_⟩
        dsimp only [σ, Relations.formula]
        rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel]
        simp only [Term.realize_relabel, Term.realize_constants]
        exact hMR
      have hNσ : N ⊨ σ := Theory.realize_sentence_of_mem _ hσ_mem
      dsimp only [σ, Relations.formula] at hNσ
      rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_rel,
        LHom.map_onRelation] at hNσ
      simpa only [Term.realize_relabel, Term.realize_constants] using hNσ
  let f : M ↪[L] N :=
    { toFun := fun m => (L.con m : N)
      inj' := hcon_eq
      map_fun' := hfun
      map_rel' := hrel }
  refine ⟨f, ?_, fun _ => rfl⟩
  intro m k φ hφ a
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨f ∘ y, (hφ.realize_embedding f).mpr hy⟩
  · intro hN_ex
    by_contra hM_no
    let ψ : L[[M]].BoundedFormula Empty k :=
      ((L.lhomWithConstants M).onBoundedFormula φ).subst
        (fun i : Fin m => Constants.term (L.con (a i)))
    let σ : L[[M]].Sentence := ψ.not.alls
    have hψ_qf : ψ.IsQF := isQF_subst (isQF_onBoundedFormula _ hφ) _
    have hσ_univ : σ.IsUniversal := isUniversal_alls hψ_qf.not.isUniversal
    have hM_σ : M ⊨ σ := by
      dsimp only [σ, ψ]
      rw [Sentence.Realize, BoundedFormula.realize_alls]
      intro y
      rw [BoundedFormula.realize_not, BoundedFormula.realize_subst,
        (L.lhomWithConstants M).realize_onBoundedFormula (M := M)]
      intro hy
      apply hM_no
      refine ⟨y, ?_⟩
      convert hy using 1
      ext i; rw [Term.realize_constants]; rfl
    have hN_σ : N ⊨ σ := Theory.realize_sentence_of_mem (universalDiagram L M) ⟨hσ_univ, hM_σ⟩
    dsimp only [σ, ψ] at hN_σ
    rw [Sentence.Realize, BoundedFormula.realize_alls] at hN_σ
    obtain ⟨y, hy⟩ := hN_ex
    have hNy := hN_σ y
    rw [BoundedFormula.realize_not, BoundedFormula.realize_subst,
      (L.lhomWithConstants M).realize_onBoundedFormula (M := N)] at hNy
    apply hNy
    convert hy using 1
    ext i; rw [Term.realize_constants]; rfl

/-- Helper: adding a fresh tuple of constants `c : Fin m → β` and the single universal sentence
`∀ y, ¬ φ(c, y)` to a satisfiable universal theory `Θ` (not mentioning `c`) over a nonempty
constant set `α` either stays satisfiable, or else `Θ` entails a finite disjunction
`∀ x, ⋁_{t ∈ ts} φ(x, t(x))`. -/
private theorem universal_herbrand_dichotomy {L : Language.{u, v}} {α : Type w} [Nonempty α]
    {β : Type w₁} {Θ : L[[α]].Theory} [Θ.IsUniversal]
    {m : ℕ} (φ : L[[α]].BoundedFormula (Fin m) 1) (hφ : φ.IsQF)
    (c : Fin m → β) (hc_inj : Function.Injective c)
    (e : α ↪ β) (hdisj_range : ∀ i : Fin m, c i ∉ Set.range e) :
    let emb := lhomConstantsMap L e
    let σ : L[[β]].Sentence :=
      ((emb.onBoundedFormula φ).subst (fun i => Constants.term (L.con (c i)))).not.all
    (emb.onTheory Θ ∪ {σ}).IsSatisfiable ∨
      ∃ ts : Finset (L[[α]].Term (Fin m)),
        ∀ (M : Type max u v w) [L[[α]].Structure M] [M ⊨ Θ] [Nonempty M] (v : Fin m → M),
          ∃ t ∈ ts, φ.Realize v ![t.realize v] := by
  classical
  let emb := lhomConstantsMap L e
  let σ : L[[β]].Sentence :=
    ((emb.onBoundedFormula φ).subst (fun i => Constants.term (L.con (c i)))).not.all
  by_cases hsat : (emb.onTheory Θ ∪ {σ}).IsSatisfiable
  · exact Or.inl hsat
  · right
    by_contra hnone
    push Not at hnone
    let a₀ : α := Classical.arbitrary α
    have hsat_with_c :
        ((L[[α]].lhomWithConstants (Fin m)).onTheory Θ ∪
          Set.range (negInstSentence φ)).IsSatisfiable := by
      rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
      intro F hF
      let ts : Finset (L[[α]].Term (Fin m)) :=
        (F.filter fun s => s ∈ Set.range (negInstSentence φ)).image
          (fun s => if hs : s ∈ Set.range (negInstSentence φ) then hs.choose else
            Constants.term (L.con a₀))
      obtain ⟨M, hstr, hmod, hne, v, hv⟩ := hnone ts
      let _ : (constantsOn (Fin m)).Structure M := constantsOn.structure v
      have hM_T : M ⊨ (L[[α]].lhomWithConstants (Fin m)).onTheory Θ :=
        (LHom.onTheory_model _ _).mpr hmod
      have hM_F : M ⊨ (F : L[[α]][[Fin m]].Theory) := by
        rw [Theory.model_iff]
        intro s hsF
        rcases hF hsF with hsΘ | ⟨t, rfl⟩
        · exact Theory.realize_sentence_of_mem _ hsΘ
        · have hmem_filt :
              negInstSentence φ t ∈ F.filter (fun s => s ∈ Set.range (negInstSentence φ)) :=
            Finset.mem_filter.mpr ⟨hsF, ⟨t, rfl⟩⟩
          have hex : negInstSentence φ t ∈ Set.range (negInstSentence φ) := ⟨t, rfl⟩
          set t' := hex.choose
          have hchoose_eq : negInstSentence φ t' = negInstSentence φ t := hex.choose_spec
          have ht'_mem : t' ∈ ts := Finset.mem_image.mpr ⟨negInstSentence φ t, hmem_filt, by
            simp only [hex, ↓reduceDIte, t']⟩
          rw [← hchoose_eq, realize_negInstSentence]
          exact hv t' ht'_mem
      exact Theory.Model.isSatisfiable M
    obtain ⟨N⟩ := hsat_with_c
    let _ : L[[α]].Structure N := (L[[α]].lhomWithConstants (Fin m)).reduct N
    have hNΘ : N ⊨ Θ := (LHom.onTheory_model _ Θ).mp
      (Theory.Model.mono N.is_model Set.subset_union_left)
    let cVal : Fin m → N := fun i => (L[[α]].con i : N)
    let S : L[[α]].Substructure N := Substructure.closure L[[α]] (Set.range cVal)
    have hSne : Nonempty S :=
      ⟨⟨(L.con a₀ : N), Substructure.mem_closure_iff_exists_term.mpr
        ⟨Constants.term (L.con a₀), Term.realize_constants⟩⟩⟩
    have hSΘ : S ⊨ Θ := Substructure.models_of_isUniversal S Θ
    let bVal (b : β) : S :=
      if hb : b ∈ Set.range e then
        ⟨(L.con hb.choose : N), Substructure.mem_closure_iff_exists_term.mpr
          ⟨Constants.term (L.con hb.choose), Term.realize_constants⟩⟩
      else if hc : b ∈ Set.range c then
        ⟨cVal hc.choose, Substructure.subset_closure ⟨hc.choose, rfl⟩⟩
      else Classical.arbitrary S
    let _ : L.Structure S := (L.lhomWithConstants α).reduct S
    let _ : (constantsOn β).Structure S := constantsOn.structure bVal
    have hexp : emb.IsExpansionOn S := by
      refine ⟨fun {n} f xs => ?_, fun {n} r xs => ?_⟩
      · cases f with
        | inl f₀ =>
          simp only [emb, lhomConstantsMap_onFunction_inl]
          rfl
        | inr a =>
          cases n with
          | zero =>
            let a' : α := a
            change Structure.funMap ((lhomConstantsMap L e).onFunction (n := 0) (Sum.inr a')) xs = _
            rw [lhomConstantsMap_onFunction_inr]
            change bVal (e a') = _
            have hmem : e a' ∈ Set.range e := ⟨a', rfl⟩
            simp only [bVal, hmem, ↓reduceDIte]
            have heq : hmem.choose = a' := e.injective hmem.choose_spec
            rw [heq]
            apply Subtype.ext
            exact congrArg (Structure.funMap (L := L[[α]]) (Sum.inr a))
              (funext fun i => Fin.elim0 i)
          | succ k => exact PEmpty.elim a
      · cases r with
        | inl r₀ =>
          simp only [emb, lhomConstantsMap_onRelation_inl]
          rfl
        | inr r₀ => exact Empty.elim r₀
    have hS_embΘ : S ⊨ emb.onTheory Θ := (LHom.onTheory_model emb Θ).mpr hSΘ
    have hS_σ : S ⊨ σ := by
      simp only [σ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_not, BoundedFormula.realize_subst, LHom.realize_onBoundedFormula]
      intro ⟨y, hyS⟩ hy_real
      obtain ⟨t_sub, ht_sub⟩ := Substructure.mem_closure_iff_exists_term.mp hyS
      let t : L[[α]].Term (Fin m) := t_sub.relabel (fun x => x.2.choose)
      have ht_eq : t.realize cVal = y := by
        rw [← ht_sub]
        simp only [t, Term.realize_relabel]
        congr 1; ext x; exact x.2.choose_spec
      have hbc :
          ∀ i : Fin m, (L.con (c i) : S) = ⟨cVal i, Substructure.subset_closure ⟨i, rfl⟩⟩ := by
        intro i
        change bVal (c i) = _
        have hne_e : c i ∉ Set.range e := hdisj_range i
        have hmem_c : c i ∈ Set.range c := ⟨i, rfl⟩
        simp only [bVal, hne_e, hmem_c, ↓reduceDIte]
        have heq : hmem_c.choose = i := hc_inj hmem_c.choose_spec
        rw [heq]
      have hy_N : φ.Realize cVal ![t.realize cVal] := by
        have hsnoc : Fin.snoc (default : Fin 0 → S) ⟨y, hyS⟩ = ![⟨y, hyS⟩] := by
          ext i; fin_cases i; rfl
        rw [hsnoc] at hy_real
        have h1 := (hφ.realize_embedding S.subtype (v := fun i => (L.con (c i) : S))
          (xs := ![⟨y, hyS⟩])).mpr (by simpa [Term.realize_constants] using hy_real)
        have hc1 : (S.subtype ∘ fun i => (L.con (c i) : S)) = cVal := by
          ext i; simp [hbc i]
        have hc2 : (S.subtype ∘ ![⟨y, hyS⟩]) = ![t.realize cVal] := by
          ext i; fin_cases i; simp [ht_eq]
        rwa [hc1, hc2] at h1
      have hN_neg : N ⊨ negInstSentence φ t :=
        Theory.realize_sentence_of_mem
          ((L[[α]].lhomWithConstants (Fin m)).onTheory Θ ∪ Set.range (negInstSentence φ))
          (Set.subset_union_right ⟨t, rfl⟩)
      rw [realize_negInstSentence] at hN_neg
      exact hN_neg hy_N
    apply hsat
    have hS_both : S ⊨ emb.onTheory Θ ∪ {σ} := by
      rw [Theory.model_iff]
      rintro τ (hτ | hτ)
      · exact Theory.realize_sentence_of_mem _ hτ
      · rw [Set.mem_singleton_iff.mp hτ]; exact hS_σ
    exact Theory.Model.isSatisfiable S

/-- One-stage universal-theory saturation step over a nonempty constant set `α` in universe
`max u v w`. -/
private theorem herbrand_stage {L : Language.{u, v}} {α : Type max u v w} [Nonempty α]
    (Θ : L[[α]].Theory) [Θ.IsUniversal] (hΘsat : Θ.IsSatisfiable) :
    ∃ (β : Type max u v w) (e : α ↪ β) (Θ' : L[[β]].Theory),
      Θ'.IsUniversal ∧ Θ'.IsSatisfiable ∧
      (lhomConstantsMap L e).onTheory Θ ⊆ Θ' ∧
      ∀ (m : ℕ) (φ : L[[α]].BoundedFormula (Fin m) 1), φ.IsQF →
        (∃ c : Fin m → β,
          (((lhomConstantsMap L e).onBoundedFormula φ).subst
            (fun i => Constants.term (L.con (c i)))).not.all ∈ Θ') ∨
        ∃ ts : Finset (L[[β]].Term (Fin m)),
          ∀ (M : Type max u v w) [L[[β]].Structure M] [M ⊨ Θ'] [Nonempty M] (v : Fin m → M),
            ∃ t ∈ ts, ((lhomConstantsMap L e).onBoundedFormula φ).Realize v ![t.realize v] := by
  classical
  let Idx : Type max u v w := Σ m : ℕ, { φ : L[[α]].BoundedFormula (Fin m) 1 // φ.IsQF }
  let β : Type max u v w := α ⊕ (Σ i : Idx, Fin i.1)
  let e : α ↪ β := Function.Embedding.inl
  let emb : L[[α]] →ᴸ L[[β]] := lhomConstantsMap L e
  let σ (i : Idx) : L[[β]].Sentence :=
    ((emb.onBoundedFormula i.2.1).subst
      (fun k => Constants.term (L.con (Sum.inr ⟨i, k⟩)))).not.all
  have hσ_univ : ∀ i : Idx, (σ i).IsUniversal := fun i =>
    (isQF_subst (isQF_onBoundedFormula emb i.2.2) _).not.isUniversal.all
  let r : Idx → Idx → Prop := WellOrderingRel
  have hwf : WellFounded r := WellOrderingRel.isWellOrder.wf
  let Δ : Idx → L[[β]].Theory := hwf.fix fun i rec =>
    let Θ_lt : L[[β]].Theory := emb.onTheory Θ ∪ ⋃ (j : Idx) (h : r j i), rec j h
    if (Θ_lt ∪ {σ i}).IsSatisfiable then {σ i} else ∅
  let Θ_lt (i : Idx) : L[[β]].Theory := emb.onTheory Θ ∪ ⋃ (j : Idx) (_ : r j i), Δ j
  have hΔ_eq : ∀ i : Idx, Δ i = if (Θ_lt i ∪ {σ i}).IsSatisfiable then {σ i} else ∅ := by
    intro i
    change hwf.fix _ i = _
    rw [WellFounded.fix_eq]
  have hΔ_sub : ∀ i : Idx, Δ i ⊆ {σ i} := by
    intro i
    rw [hΔ_eq i]
    split_ifs <;> simp
  have hbase_sat : (emb.onTheory Θ).IsSatisfiable :=
    (Theory.isSatisfiable_onTheory_iff (lhomConstantsMap_injective L e.injective)).mpr hΘsat
  have hΘ_le_sat : ∀ i : Idx, (Θ_lt i ∪ Δ i).IsSatisfiable := by
    intro i
    induction i using hwf.induction with
    | h i ih =>
    have hlt_sat : (Θ_lt i).IsSatisfiable := by
      rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
      intro F hF
      let js : Finset Idx :=
        (F.filter fun τ => ∃ j, r j i ∧ τ ∈ Δ j).image
          (fun τ => if h : ∃ j, r j i ∧ τ ∈ Δ j then h.choose else i)
      by_cases hjs : js = ∅
      · refine hbase_sat.mono fun τ hτF => ?_
        rcases hF hτF with hτΘ | hτU
        · exact hτΘ
        · exfalso
          obtain ⟨j, hj, hτΔ⟩ := Set.mem_iUnion₂.mp hτU
          have hmem : τ ∈ F.filter (fun τ => ∃ j, r j i ∧ τ ∈ Δ j) :=
            Finset.mem_filter.mpr ⟨hτF, ⟨j, hj, hτΔ⟩⟩
          have hne : js.Nonempty := Finset.image_nonempty.mpr ⟨τ, hmem⟩
          rw [hjs] at hne
          exact Finset.not_nonempty_empty hne
      · -- Pick the r-maximum element `jmax` in the nonempty finite set `js`.
        have hjs_ne : js.Nonempty := Finset.nonempty_iff_ne_empty.mpr hjs
        have hjs_lt : ∀ j ∈ js, r j i := by
          intro j hj
          obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hj
          have hτex : ∃ j, r j i ∧ τ ∈ Δ j := (Finset.mem_filter.mp hτ).2
          simpa only [hτex, ↓reduceDIte] using hτex.choose_spec.1
        have hex_max : ∀ (s : Finset Idx), s.Nonempty → ∃ m ∈ s, ∀ x ∈ s, x = m ∨ r x m := by
          intro s
          induction s using Finset.induction with
          | empty => intro h; exact (Finset.not_nonempty_empty h).elim
          | @insert a t ha ihs =>
            intro _
            by_cases ht : t.Nonempty
            · obtain ⟨m, hm, hmax⟩ := ihs ht
              rcases trichotomous_of r a m with ham | rfl | hma
              · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx => ?_⟩
                rcases Finset.mem_insert.mp hx with rfl | hxt
                · exact Or.inr ham
                · exact hmax x hxt
              · refine ⟨a, Finset.mem_insert_self _ _, fun x hx => ?_⟩
                rcases Finset.mem_insert.mp hx with rfl | hxt
                · exact Or.inl rfl
                · exact hmax x hxt
              · refine ⟨a, Finset.mem_insert_self _ _, fun x hx => ?_⟩
                rcases Finset.mem_insert.mp hx with rfl | hxt
                · exact Or.inl rfl
                · rcases hmax x hxt with rfl | hxm
                  · exact Or.inr hma
                  · exact Or.inr (trans_of r hxm hma)
            · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
              exact ⟨a, Finset.mem_insert_self _ _, fun x hx =>
                Or.inl (Finset.mem_singleton.mp hx)⟩
        obtain ⟨jmax, hjmax_mem, hjmax_ge⟩ := hex_max js hjs_ne
        have hjmax_lt : r jmax i := hjs_lt jmax hjmax_mem
        refine (ih jmax hjmax_lt).mono fun τ hτF => ?_
        rcases hF hτF with hτΘ | hτU
        · exact Or.inl (Or.inl hτΘ)
        · obtain ⟨j₀, hj₀, hτΔ₀⟩ := Set.mem_iUnion₂.mp hτU
          have hτex : ∃ j, r j i ∧ τ ∈ Δ j := ⟨j₀, hj₀, hτΔ₀⟩
          have hmem : τ ∈ F.filter (fun τ => ∃ j, r j i ∧ τ ∈ Δ j) :=
            Finset.mem_filter.mpr ⟨hτF, hτex⟩
          set j := Exists.choose hτex
          have hj_spec : r j i ∧ τ ∈ Δ j := Exists.choose_spec hτex
          have hj_mem : j ∈ js :=
            Finset.mem_image.mpr ⟨τ, hmem, by simp only [hτex, ↓reduceDIte, j]⟩
          rcases hjmax_ge j hj_mem with rfl | hj_lt
          · exact Or.inr hj_spec.2
          · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj_lt, hj_spec.2⟩))
    rw [hΔ_eq i]
    split_ifs with hsat
    · exact hsat
    · simpa using hlt_sat
  let Θ' : L[[β]].Theory := emb.onTheory Θ ∪ ⋃ i : Idx, Δ i
  have hΘ'_univ : Θ'.IsUniversal := by
    refine ⟨fun τ hτ => ?_⟩
    rcases hτ with hτΘ | hτU
    · exact (isUniversal_onTheory emb (T := Θ)).isUniversal_of_mem hτΘ
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hτU
      have := hΔ_sub i hi
      rw [Set.mem_singleton_iff.mp this]
      exact hσ_univ i
  have hΘ'_sat : Θ'.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro F hF
    let js : Finset Idx :=
      (F.filter fun τ => ∃ j, τ ∈ Δ j).image
        (fun τ => if h : ∃ j, τ ∈ Δ j then h.choose else
          -- unreachable when nonempty
          ⟨0, ⊥, BoundedFormula.isQF_bot⟩)
    by_cases hjs : js = ∅
    · refine hbase_sat.mono fun τ hτF => ?_
      rcases hF hτF with hτΘ | hτU
      · exact hτΘ
      · exfalso
        simp only [Set.mem_iUnion] at hτU
        have hmem : τ ∈ F.filter (fun τ => ∃ j, τ ∈ Δ j) := Finset.mem_filter.mpr ⟨hτF, hτU⟩
        have hne : js.Nonempty := Finset.image_nonempty.mpr ⟨τ, hmem⟩
        rw [hjs] at hne
        exact Finset.not_nonempty_empty hne
    · have hjs_ne : js.Nonempty := Finset.nonempty_iff_ne_empty.mpr hjs
      have hex_max : ∀ (s : Finset Idx), s.Nonempty → ∃ m ∈ s, ∀ x ∈ s, x = m ∨ r x m := by
        intro s
        induction s using Finset.induction with
        | empty => intro h; exact (Finset.not_nonempty_empty h).elim
        | @insert a t ha ihs =>
          intro _
          by_cases ht : t.Nonempty
          · obtain ⟨m, hm, hmax⟩ := ihs ht
            rcases trichotomous_of r a m with ham | rfl | hma
            · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx => ?_⟩
              rcases Finset.mem_insert.mp hx with rfl | hxt
              · exact Or.inr ham
              · exact hmax x hxt
            · refine ⟨a, Finset.mem_insert_self _ _, fun x hx => ?_⟩
              rcases Finset.mem_insert.mp hx with rfl | hxt
              · exact Or.inl rfl
              · exact hmax x hxt
            · refine ⟨a, Finset.mem_insert_self _ _, fun x hx => ?_⟩
              rcases Finset.mem_insert.mp hx with rfl | hxt
              · exact Or.inl rfl
              · rcases hmax x hxt with rfl | hxm
                · exact Or.inr hma
                · exact Or.inr (trans_of r hxm hma)
          · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
            exact ⟨a, Finset.mem_insert_self _ _, fun x hx =>
              Or.inl (Finset.mem_singleton.mp hx)⟩
      obtain ⟨jmax, _, hjmax_ge⟩ := hex_max js hjs_ne
      refine (hΘ_le_sat jmax).mono fun τ hτF => ?_
      rcases hF hτF with hτΘ | hτU
      · exact Or.inl (Or.inl hτΘ)
      · simp only [Set.mem_iUnion] at hτU
        have hmem : τ ∈ F.filter (fun τ => ∃ j, τ ∈ Δ j) := Finset.mem_filter.mpr ⟨hτF, hτU⟩
        set j := Exists.choose hτU
        have hj_spec : τ ∈ Δ j := Exists.choose_spec hτU
        have hj_mem : j ∈ js :=
          Finset.mem_image.mpr ⟨τ, hmem, by simp only [hτU, ↓reduceDIte, j]⟩
        rcases hjmax_ge j hj_mem with rfl | hj_lt
        · exact Or.inr hj_spec
        · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj_lt, hj_spec⟩))
  refine ⟨β, e, Θ', hΘ'_univ, hΘ'_sat, Set.subset_union_left, fun m φ hφ => ?_⟩
  let i : Idx := ⟨m, ⟨φ, hφ⟩⟩
  by_cases hsat_i : (Θ_lt i ∪ {σ i}).IsSatisfiable
  · left
    refine ⟨fun k => Sum.inr ⟨i, k⟩, ?_⟩
    have hmem : σ i ∈ Δ i := by simp only [hΔ_eq i, hsat_i, ↓reduceIte]; exact Set.mem_singleton _
    exact Set.subset_union_right (Set.mem_iUnion.mpr ⟨i, hmem⟩)
  · right
    -- Pull `Θ_lt i` back to `β_lt := α ⊕ Σ (j : {j // r j i}), Fin j.1.1`.
    let β_lt : Type max u v w := α ⊕ (Σ j : { j : Idx // r j i }, Fin j.1.1)
    have _ : Nonempty β_lt := ⟨Sum.inl (Classical.arbitrary α)⟩
    let e_lt : β_lt ↪ β :=
      ⟨Sum.map id (fun ⟨⟨j, _⟩, k⟩ => ⟨j, k⟩), by
        rintro (a | ⟨⟨j₁, h₁⟩, k₁⟩) (b | ⟨⟨j₂, h₂⟩, k₂⟩) h
        · simp only [Sum.map_inl, id_eq] at h
          injection h with h'; exact congrArg Sum.inl h'
        · simp only [Sum.map_inl, Sum.map_inr] at h
          cases h
        · simp only [Sum.map_inl, Sum.map_inr] at h
          cases h
        · simp only [Sum.map_inr] at h
          injection h with h'; cases h'; rfl⟩
    let emb_lt : L[[β_lt]] →ᴸ L[[β]] := lhomConstantsMap L e_lt
    let e_a : α ↪ β_lt := Function.Embedding.inl
    let emb_a : L[[α]] →ᴸ L[[β_lt]] := lhomConstantsMap L e_a
    have hcomp_emb : emb_lt.comp emb_a = emb := by
      rw [show emb_lt = lhomConstantsMap L e_lt from rfl,
        show emb_a = lhomConstantsMap L e_a from rfl, lhomConstantsMap_comp]
      rfl
    have hcomp_onBF : ∀ {γ : Type} {n : ℕ} (ψ : L[[α]].BoundedFormula γ n),
        emb_lt.onBoundedFormula (emb_a.onBoundedFormula ψ) = emb.onBoundedFormula ψ := by
      intro γ n ψ
      have h := congrFun (LHom.comp_onBoundedFormula emb_lt emb_a (α := γ) (n := n)) ψ
      rw [hcomp_emb] at h
      exact h.symm
    let Θ_pre : L[[β_lt]].Theory := emb_lt.onSentence ⁻¹' Θ_lt i
    have hpre_eq : emb_lt.onTheory Θ_pre = Θ_lt i := by
      ext τ
      constructor
      · rintro ⟨τ₀, hτ₀, rfl⟩; exact hτ₀
      · intro hτ
        rcases hτ with ⟨τ₀, hτ₀, rfl⟩ | hτU
        · refine ⟨emb_a.onSentence τ₀, ?_, ?_⟩
          · change emb_lt.onSentence (emb_a.onSentence τ₀) ∈ Θ_lt i
            rw [show emb_lt.onSentence (emb_a.onSentence τ₀) = emb.onSentence τ₀ from
              hcomp_onBF τ₀]
            exact Or.inl ⟨τ₀, hτ₀, rfl⟩
          · exact hcomp_onBF τ₀
        · obtain ⟨j, hj, hτΔ⟩ := Set.mem_iUnion₂.mp hτU
          have hτeq : τ = σ j := Set.mem_singleton_iff.mp (hΔ_sub j hτΔ)
          let σ_pre : L[[β_lt]].Sentence :=
            ((emb_a.onBoundedFormula j.2.1).subst
              (fun k => Constants.term (L.con (Sum.inr ⟨⟨j, hj⟩, k⟩)))).not.all
          have hmap : emb_lt.onSentence σ_pre = σ j := by
            have ht : ∀ {n} (t : L[[α]].Term (Fin j.1 ⊕ Fin n)),
                emb_lt.onTerm ((emb_a.onTerm t).subst (Sum.elim (Term.relabel Sum.inl ∘
                  fun k => Constants.term (α := Empty) (L.con (Sum.inr ⟨⟨j, hj⟩, k⟩)))
                  (Term.var ∘ Sum.inr))) =
                (emb.onTerm t).subst (Sum.elim (Term.relabel Sum.inl ∘
                  fun k => Constants.term (α := Empty) (L.con (Sum.inr ⟨j, k⟩)))
                  (Term.var ∘ Sum.inr)) := by
              intro n t
              induction t with
              | var x =>
                cases x with
                | inl k =>
                  dsimp only [LHom.onTerm, Term.subst, Sum.elim_inl, Function.comp_apply,
                    Term.relabel, Constants.term, Language.con, emb_lt]
                  rw [lhomConstantsMap_onFunction_inr]
                  congr 1; funext i; exact Fin.elim0 i
                | inr k => rfl
              | func f ts ih =>
                simp only [LHom.onTerm, Term.subst]
                have hf : emb_lt.onFunction (emb_a.onFunction f) = emb.onFunction f :=
                  congrFun (congrArg (fun h => @LHom.onFunction _ _ h _) hcomp_emb) f
                rw [hf]
                congr 1; funext k; exact ih k
            have h1 : ∀ {n} (ψ : L[[α]].BoundedFormula (Fin j.1) n),
                emb_lt.onBoundedFormula ((emb_a.onBoundedFormula ψ).subst
                  (fun k => Constants.term (α := Empty) (L.con (Sum.inr ⟨⟨j, hj⟩, k⟩)))) =
                (emb.onBoundedFormula ψ).subst
                  (fun k => Constants.term (α := Empty) (L.con (Sum.inr ⟨j, k⟩))) := by
              intro n ψ
              induction ψ with
              | falsum => rfl
              | equal t₁ t₂ =>
                simp only [LHom.onBoundedFormula, BoundedFormula.subst, BoundedFormula.mapTermRel,
                  Term.bdEqual]
                rw [ht t₁, ht t₂]
              | rel R ts =>
                simp only [LHom.onBoundedFormula, BoundedFormula.subst, BoundedFormula.mapTermRel,
                  Relations.boundedFormula, id_eq]
                have hR : emb_lt.onRelation (emb_a.onRelation R) = emb.onRelation R :=
                  congrFun (congrArg (fun h => @LHom.onRelation _ _ h _) hcomp_emb) R
                rw [hR]
                congr 1; funext k; exact ht (ts k)
              | imp f₁ f₂ ih₁ ih₂ =>
                change emb_lt.onBoundedFormula ((emb_a.onBoundedFormula f₁).subst _) ⟹
                  emb_lt.onBoundedFormula ((emb_a.onBoundedFormula f₂).subst _) =
                  (emb.onBoundedFormula f₁).subst _ ⟹ (emb.onBoundedFormula f₂).subst _
                rw [ih₁, ih₂]
              | all f' ih =>
                change ∀' (emb_lt.onBoundedFormula ((emb_a.onBoundedFormula f').subst _)) =
                  ∀' ((emb.onBoundedFormula f').subst _)
                rw [ih]
            simp only [σ_pre, σ, LHom.onSentence, LHom.onFormula, LHom.onBoundedFormula,
              BoundedFormula.not]
            rw [h1 j.2.1]
            rfl
          refine ⟨σ_pre, ?_, hmap.trans hτeq.symm⟩
          change emb_lt.onSentence σ_pre ∈ Θ_lt i
          rw [hmap, ← hτeq]
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj, hτΔ⟩)
    have hpre_univ : Θ_pre.IsUniversal := by
      refine ⟨fun τ hτ => ?_⟩
      have hτlt : emb_lt.onSentence τ ∈ Θ_lt i := hτ
      have hτ_univ : (emb_lt.onSentence τ).IsUniversal := by
        rcases hτlt with h1 | h2
        · exact (isUniversal_onTheory emb (T := Θ)).isUniversal_of_mem h1
        · obtain ⟨j, _, hj⟩ := Set.mem_iUnion₂.mp h2
          rw [Set.mem_singleton_iff.mp (hΔ_sub j hj)]
          exact hσ_univ j
      -- Reflect `IsUniversal` along `emb_lt.onBoundedFormula`
      have hrefl : ∀ {n} (ψ : L[[β_lt]].BoundedFormula Empty n),
          (emb_lt.onBoundedFormula ψ).IsUniversal → ψ.IsUniversal := by
        intro n ψ h
        induction ψ with
        | falsum => exact BoundedFormula.isQF_bot.isUniversal
        | equal => exact (BoundedFormula.IsAtomic.equal _ _).isUniversal
        | rel => exact (BoundedFormula.IsAtomic.rel _ _).isUniversal
        | imp ψ₁ ψ₂ ih₁ ih₂ =>
          cases h with
          | of_isQF hqf =>
            cases hqf with
            | of_isAtomic hA => cases hA
            | imp h1 h2 =>
              have hqf_refl : ∀ {k} (χ : L[[β_lt]].BoundedFormula Empty k),
                  (emb_lt.onBoundedFormula χ).IsQF → χ.IsQF := by
                intro k χ hχ
                induction χ with
                | falsum => exact BoundedFormula.isQF_bot
                | equal => exact (BoundedFormula.IsAtomic.equal _ _).isQF
                | rel => exact (BoundedFormula.IsAtomic.rel _ _).isQF
                | imp _ _ iha ihb =>
                  cases hχ with
                  | of_isAtomic hA => cases hA
                  | imp ha hb => exact (iha ha).imp (ihb hb)
                | all _ _ =>
                  cases hχ with
                  | of_isAtomic hA => cases hA
              exact ((hqf_refl ψ₁ h1).imp (hqf_refl ψ₂ h2)).isUniversal
        | all ψ' ih =>
          cases h with
          | of_isQF hqf =>
            cases hqf with
            | of_isAtomic hA => cases hA
          | all h' => exact (ih h').all
      exact hrefl τ hτ_univ
    have hdisj_i : ∀ k : Fin m, (Sum.inr ⟨i, k⟩ : β) ∉ Set.range e_lt := by
      rintro k ⟨x, hx⟩
      cases x with
      | inl a =>
        dsimp [e_lt] at hx
        cases hx
      | inr p =>
        dsimp [e_lt] at hx
        injection hx with h'
        have hp : p.1.1 = i := congrArg Sigma.fst h'
        have hri : r p.1.1 i := p.1.2
        rw [hp] at hri
        exact irrefl_of r i hri
    have hcinj : Function.Injective (fun k : Fin m => (Sum.inr ⟨i, k⟩ : β)) := by
      intro k₁ k₂ h
      simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
      exact h
    have hdich := universal_herbrand_dichotomy (Θ := Θ_pre) (emb_a.onBoundedFormula φ)
      (isQF_onBoundedFormula emb_a hφ) (fun k => Sum.inr ⟨i, k⟩) hcinj e_lt hdisj_i
    have hσ_eq :
        ((emb_lt.onBoundedFormula (emb_a.onBoundedFormula φ)).subst
          (fun k => Constants.term (L.con (Sum.inr ⟨i, k⟩)))).not.all = σ i := by
      rw [hcomp_onBF φ]
    rcases hdich with hleft | ⟨ts, hts⟩
    · exfalso
      rw [hpre_eq, hσ_eq] at hleft
      exact hsat_i hleft
    · refine ⟨ts.image emb_lt.onTerm, fun M _ hM _ v => ?_⟩
      let _ : L[[β_lt]].Structure M := emb_lt.reduct M
      have hM_lt : M ⊨ Θ_lt i := Theory.Model.mono hM (fun τ hτ => by
        rcases hτ with h1 | h2
        · exact Or.inl h1
        · obtain ⟨j, _, hj⟩ := Set.mem_iUnion₂.mp h2
          exact Or.inr (Set.mem_iUnion.mpr ⟨j, hj⟩))
      have hM_pre : M ⊨ Θ_pre := (LHom.onTheory_model emb_lt Θ_pre).mp (by rwa [hpre_eq])
      obtain ⟨t, ht_mem, ht_real⟩ := hts M v
      refine ⟨emb_lt.onTerm t, Finset.mem_image_of_mem _ ht_mem, ?_⟩
      change (emb.onBoundedFormula φ).Realize v ![Term.realize v (emb_lt.onTerm t)]
      rw [← hcomp_onBF φ, emb_lt.realize_onBoundedFormula (M := M)]
      simpa [emb_lt.realize_onTerm] using ht_real

/-- Auxiliary bundled stage for iterating `herbrand_stage` over `ℕ`. -/
private structure HerbrandStage (L : Language.{u, v}) : Type (max u v w + 1) where
  α : Type (max u v w)
  nonempty : Nonempty α
  Θ : L[[α]].Theory
  univ : Θ.IsUniversal
  sat : Θ.IsSatisfiable

/-- Collect all constant indices from `γ` occurring in a term `t : L[[γ]].Term α`. -/
private def termConsts {L : Language.{u, v}} {γ α : Type*} [DecidableEq γ] :
    L[[γ]].Term α → Finset γ
  | Term.var _ => ∅
  | @Term.func _ _ l f ts =>
    match l, f with
    | _, Sum.inl _ => Finset.univ.biUnion fun i => termConsts (ts i)
    | 0, Sum.inr c => {c}
    | _ + 1, Sum.inr c => PEmpty.elim c

/-- **Avigad's Herbrand Saturation Theorem (Avigad 2002, Theorems 3.2 and 3.3;
`witnessing.tex:12-17`, repaired with parameters in `M̂`)**:
Let `L` be a language, `T` a universal `L`-theory, and `M` a nonempty model of `T`. Then `M` has
an `∃`-elementary extension `M̂ ⊨ T` such that for every quantifier-free `L`-formula
`φ(x̄, y, z̄)` and every parameter tuple `ā` in `M̂`, if `M̂ ⊨ ∀ x̄, ∃ y, φ(x̄, y, ā)`, then there
exist a parameter tuple `b̄` in `M̂` and a finite nonempty set `ts` of `L`-terms `t(x̄, ū)` such
that `M̂ ⊨ ∀ x̄, ⋁_{t ∈ ts} φ(x̄, t(x̄, b̄), ā)`. -/
theorem exists_herbrandSaturated_extension {L : Language.{u, v}} {T : L.Theory} [hT : T.IsUniversal]
    (M : Type w) [L.Structure M] [Nonempty M] [hMT : M ⊨ T] :
    ∃ (Mhat : Type max u v w) (_ : L.Structure Mhat) (_ : Nonempty Mhat),
      Mhat ⊨ T ∧
      ∃ f : M ↪[L] Mhat, IsExistsElementaryEmbedding f ∧
        ∀ (m p : ℕ) (φ : L.BoundedFormula (Fin m ⊕ Fin p) 1), φ.IsQF →
          ∀ a : Fin p → Mhat,
            (∀ x : Fin m → Mhat, ∃ y : Mhat, φ.Realize (Sum.elim x a) ![y]) →
            ∃ (q : ℕ) (b : Fin q → Mhat) (ts : Finset (L.Term (Fin m ⊕ Fin q))),
              ts.Nonempty ∧
              ∀ x : Fin m → Mhat,
                ∃ t ∈ ts, φ.Realize (Sum.elim x a) ![t.realize (Sum.elim x b)] := by
  classical
  -- Lift `M` to universe `max u v w` so every stage stays in `Type (max u v w)`.
  let M₀ : Type max u v w := ULift.{max u v} M
  let _ : L.Structure M₀ :=
    { funMap := fun f xs => ULift.up (Structure.funMap f (fun i => (xs i).down))
      RelMap := fun R xs => Structure.RelMap R (fun i => (xs i).down) }
  let eM : M ≃[L] M₀ :=
    { toFun := ULift.up
      invFun := ULift.down
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_fun' := fun _ _ => rfl
      map_rel' := fun _ _ => Iff.rfl }
  have _ : Nonempty M₀ := ⟨ULift.up (Classical.arbitrary M)⟩
  have hM₀T : M₀ ⊨ T := hT.models_of_embedding eM.symm.toEmbedding
  -- Build the `ω`-chain of `HerbrandStage`s with injective transition maps.
  let stepFn : (s : HerbrandStage.{u, v, w} L) →
      { p : Σ t : HerbrandStage.{u, v, w} L, (s.α ↪ t.α) //
        (lhomConstantsMap L p.2).onTheory s.Θ ⊆ p.1.Θ ∧
        ∀ (m : ℕ) (φ : L[[s.α]].BoundedFormula (Fin m) 1), φ.IsQF →
          (∃ c : Fin m → p.1.α,
            (((lhomConstantsMap L p.2).onBoundedFormula φ).subst
              (fun i => Constants.term (L.con (c i)))).not.all ∈ p.1.Θ) ∨
          ∃ ts : Finset (L[[p.1.α]].Term (Fin m)),
            ∀ (K : Type max u v w) [L[[p.1.α]].Structure K] [K ⊨ p.1.Θ] [Nonempty K]
              (v : Fin m → K),
              ∃ t ∈ ts, ((lhomConstantsMap L p.2).onBoundedFormula φ).Realize v ![t.realize v] } :=
    fun s =>
      let _ := s.nonempty
      let _ := s.univ
      let h := herbrand_stage s.Θ s.sat
      ⟨⟨⟨h.choose, ⟨h.choose_spec.choose (Classical.arbitrary s.α)⟩,
        h.choose_spec.choose_spec.choose,
        h.choose_spec.choose_spec.choose_spec.1,
        h.choose_spec.choose_spec.choose_spec.2.1⟩, h.choose_spec.choose⟩,
        h.choose_spec.choose_spec.choose_spec.2.2.1,
        h.choose_spec.choose_spec.choose_spec.2.2.2⟩
  let st : ℕ → HerbrandStage.{u, v, w} L :=
    Nat.rec ⟨M₀, inferInstance, universalDiagram L M₀,
      universalDiagram_isUniversal L M₀, universalDiagram_isSatisfiable L M₀⟩
      (fun _ prev => (stepFn prev).1.1)
  let tr (n : ℕ) : (st n).α ↪ (st (n + 1)).α := (stepFn (st n)).1.2
  -- Direct recursion on `k : ℕ` for `trAdd n k : (st n).α ↪ (st (n + k)).α`.
  let trAdd : ∀ (n k : ℕ), (st n).α ↪ (st (n + k)).α := fun n k =>
    Nat.rec (Function.Embedding.refl _) (fun j f => f.trans (tr (n + j))) k
  have trAdd_zero : ∀ n, trAdd n 0 = Function.Embedding.refl _ := fun _ => rfl
  have trAdd_succ : ∀ n k, trAdd n (k + 1) = (trAdd n k).trans (tr (n + k)) := fun _ _ => rfl
  -- Direct limit `Kω` of `(st n).α` along `tr n`.
  let R : (Σ n, (st n).α) → (Σ n, (st n).α) → Prop :=
    fun p q => ∃ k, ∃ (_ : p.1 ≤ k), ∃ (_ : q.1 ≤ k),
      trAdd p.1 (k - p.1) p.2 =
        cast (congrArg (fun t => (st t).α) (by omega : q.1 + (k - q.1) = p.1 + (k - p.1)))
          (trAdd q.1 (k - q.1) q.2)
  have hR_eq : ∀ {n m} (a : (st n).α) (b : (st m).α) (k : ℕ) (hn : n ≤ k) (hm : m ≤ k),
      trAdd n (k - n) a =
        cast (congrArg (fun t => (st t).α) (by omega : m + (k - m) = n + (k - n)))
          (trAdd m (k - m) b) →
      ∀ (k' : ℕ) (hk' : k ≤ k'), trAdd n (k' - n) a =
        cast (congrArg (fun t => (st t).α) (by omega : m + (k' - m) = n + (k' - n)))
          (trAdd m (k' - m) b) := by
    intro n m a b k hn hm hab k' hk'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk'
    induction d with
    | zero => simpa using hab
    | succ d ih =>
      have h1 := ih (by omega)
      have hkn : k + (d + 1) - n = (k + d - n) + 1 := by omega
      have hkm : k + (d + 1) - m = (k + d - m) + 1 := by omega
      have hstep : ∀ {r s : ℕ} (hrs : r = s) (u : (st r).α) (v : (st s).α),
          u = cast (congrArg (fun t => (st t).α) hrs.symm) v →
          tr r u = cast (congrArg (fun t => (st t).α) (congrArg (· + 1) hrs.symm)) (tr s v) := by
        intro r s hrs; subst hrs; intro u v huv; subst huv; rfl
      have h2 := hstep (show n + (k + d - n) = m + (k + d - m) by omega) _ _ h1
      have htr_cast : ∀ {n₀ a₀ b₀ : ℕ} (hab₀ : a₀ = b₀) (x : (st n₀).α),
          trAdd n₀ a₀ x =
            cast (congrArg (fun t => (st t).α) (congrArg (n₀ + ·) hab₀.symm)) (trAdd n₀ b₀ x) := by
        intro n₀ a₀ b₀ hab₀; subst hab₀; intro _; rfl
      have hcastL : trAdd n (k + (d + 1) - n) a =
          cast (congrArg (fun t => (st t).α)
            (show n + ((k + d - n) + 1) = n + (k + (d + 1) - n) by omega))
            (tr (n + (k + d - n)) (trAdd n (k + d - n) a)) := by
        simpa only [trAdd_succ, Function.Embedding.trans_apply] using htr_cast hkn a
      have hcastR : trAdd m (k + (d + 1) - m) b =
          cast (congrArg (fun t => (st t).α)
            (show m + ((k + d - m) + 1) = m + (k + (d + 1) - m) by omega))
            (tr (m + (k + d - m)) (trAdd m (k + d - m) b)) := by
        simpa only [trAdd_succ, Function.Embedding.trans_apply] using htr_cast hkm b
      rw [hcastL, hcastR, h2]
      simp [cast_cast]
  let S_setoid : Setoid (Σ n, (st n).α) :=
    { r := R
      iseqv :=
        { refl := fun p => ⟨p.1, le_rfl, le_rfl, rfl⟩
          symm := fun ⟨k, hp, hq, h⟩ => ⟨k, hq, hp, by
            rw [h, cast_cast]; rfl⟩
          trans := fun {p q r'} ⟨k₁, hp₁, hq₁, h₁⟩ ⟨k₂, hq₂, hr₂, h₂⟩ => by
            let k := max k₁ k₂
            have h1' := hR_eq p.2 q.2 k₁ hp₁ hq₁ h₁ k (le_max_left _ _)
            have h2' := hR_eq q.2 r'.2 k₂ hq₂ hr₂ h₂ k (le_max_right _ _)
            exact ⟨k, hp₁.trans (le_max_left _ _), hr₂.trans (le_max_right _ _), by
              rw [h1', h2', cast_cast]⟩ } }
  let Kω : Type max u v w := Quotient S_setoid
  let inclFun (n : ℕ) (a : (st n).α) : Kω := Quotient.mk S_setoid ⟨n, a⟩
  have hincl_inj : ∀ n, Function.Injective (inclFun n) := by
    intro n a b h
    obtain ⟨k, hn, _, heq⟩ := Quotient.exact h
    exact (trAdd n (k - n)).injective heq
  let incl (n : ℕ) : (st n).α ↪ Kω := ⟨inclFun n, hincl_inj n⟩
  have hincl_tr : ∀ n (a : (st n).α), incl (n + 1) (tr n a) = incl n a := by
    intro n a
    apply Quotient.sound
    refine ⟨n + 1, le_rfl, Nat.le_succ n, ?_⟩
    have htr_cast : ∀ {n₀ a₀ b₀ : ℕ} (hab₀ : a₀ = b₀) (x : (st n₀).α),
        trAdd n₀ a₀ x =
          cast (congrArg (fun t => (st t).α) (congrArg (n₀ + ·) hab₀.symm)) (trAdd n₀ b₀ x) := by
      intro n₀ a₀ b₀ hab₀; subst hab₀; intro _; rfl
    have hL : trAdd (n + 1) (n + 1 - (n + 1)) (tr n a) =
        cast (congrArg (fun t => (st t).α) (by omega : (n + 1) + 0 = (n + 1) + (n + 1 - (n + 1))))
          (tr n a) := by
      simpa only [trAdd_zero, Function.Embedding.refl_apply] using
        htr_cast (n₀ := n + 1) (Nat.sub_self (n + 1)) (tr n a)
    have hR : trAdd n (n + 1 - n) a =
        cast (congrArg (fun t => (st t).α) (by omega : n + 1 = n + (n + 1 - n))) (tr n a) := by
      simpa only [trAdd_succ, trAdd_zero, Function.Embedding.trans_apply,
        Function.Embedding.refl_apply] using htr_cast (n₀ := n) (Nat.add_sub_cancel_left n 1) a
    rw [hL, hR, cast_cast]
  -- Build the directed union theory `Θω` in `L[[Kω]]`.
  let Θω : L[[Kω]].Theory := ⋃ n : ℕ, (lhomConstantsMap L (incl n)).onTheory (st n).Θ
  have hchain_mono : ∀ n,
      (lhomConstantsMap L (incl n)).onTheory (st n).Θ ⊆
        (lhomConstantsMap L (incl (n + 1))).onTheory (st (n + 1)).Θ := by
    intro n τ ⟨τ₀, hτ₀, hτeq⟩
    have hcomp : (lhomConstantsMap L (incl (n + 1))).comp (lhomConstantsMap L (tr n)) =
        lhomConstantsMap L (incl n) := by
      rw [lhomConstantsMap_comp]
      congr 1; funext a; exact hincl_tr n a
    refine ⟨(lhomConstantsMap L (tr n)).onSentence τ₀, (stepFn (st n)).2.1 ⟨τ₀, hτ₀, rfl⟩, ?_⟩
    have h := congrFun (LHom.comp_onBoundedFormula
      (lhomConstantsMap L (incl (n + 1))) (lhomConstantsMap L (tr n)) (α := Empty) (n := 0)) τ₀
    rw [hcomp] at h
    exact h.symm.trans hτeq
  have hchain_le : ∀ {m n : ℕ}, m ≤ n →
      (lhomConstantsMap L (incl m)).onTheory (st m).Θ ⊆
        (lhomConstantsMap L (incl n)).onTheory (st n).Θ := by
    intro m n h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction d with
    | zero => exact Set.Subset.rfl
    | succ d ih => exact ih.trans (hchain_mono (m + d))
  have hΘω_univ : Θω.IsUniversal := by
    refine ⟨fun τ hτ => ?_⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hτ
    let _ := (st n).univ
    exact (isUniversal_onTheory (lhomConstantsMap L (incl n)) (T := (st n).Θ)).isUniversal_of_mem hn
  have hΘω_sat : Θω.IsSatisfiable := by
    rw [Theory.isSatisfiable_directed_union_iff]
    · intro n
      exact (Theory.isSatisfiable_onTheory_iff
        (lhomConstantsMap_injective L (incl n).injective)).mpr (st n).sat
    · intro m n
      exact ⟨max m n, hchain_le (le_max_left _ _), hchain_le (le_max_right _ _)⟩
  -- Take a model `N ⊨ Θω` and its closed-term substructure `Mhat`.
  obtain ⟨N⟩ := hΘω_sat
  let MhatSub : L[[Kω]].Substructure N := Substructure.closure L[[Kω]] ∅
  have _ : Nonempty MhatSub :=
    ⟨⟨(L.con (incl 0 (Classical.arbitrary M₀)) : N),
      Substructure.mem_closure_iff_exists_term.mpr
        ⟨Constants.term (L.con (incl 0 (Classical.arbitrary M₀))), Term.realize_constants⟩⟩⟩
  have hMhat_Θω : MhatSub ⊨ Θω := Substructure.models_of_isUniversal MhatSub Θω
  -- `MhatSub` models `universalDiagram L M₀` via `incl 0`, giving `∃`-elementary `M ↪ MhatSub`.
  let _ : L[[M₀]].Structure MhatSub := (lhomConstantsMap L (incl 0)).reduct MhatSub
  let _ : L.Structure MhatSub := (L.lhomWithConstants M₀).reduct MhatSub
  have hMhat_diag : MhatSub ⊨ universalDiagram L M₀ := by
    have h0 : MhatSub ⊨ (lhomConstantsMap L (incl 0)).onTheory (st 0).Θ :=
      Theory.Model.mono hMhat_Θω
        (Set.subset_iUnion (fun i => (lhomConstantsMap L (incl i)).onTheory (st i).Θ) 0)
    exact (LHom.onTheory_model (lhomConstantsMap L (incl 0)) (st 0).Θ).mp h0
  obtain ⟨f₀, hf₀_ex, _⟩ := existsElementaryEmbedding_of_model_universalDiagram (L := L) (M := M₀)
    (N := MhatSub)
  let f : M ↪[L] MhatSub := f₀.comp eM.toEmbedding
  have hf_ex : IsExistsElementaryEmbedding f := by
    intro m k φ hφ a
    have h1 := hf₀_ex m k φ hφ (eM.toEmbedding ∘ a)
    have h2 : (∃ y : Fin k → M, φ.Realize a y) ↔
        (∃ y : Fin k → M₀, φ.Realize (eM.toEmbedding ∘ a) y) := by
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨eM.toEmbedding ∘ y, (hφ.realize_embedding eM.toEmbedding).mpr hy⟩
      · rintro ⟨y, hy⟩
        refine ⟨eM.symm ∘ y, ?_⟩
        have heq : (eM.toEmbedding ∘ (eM.symm ∘ y)) = y := by
          funext i; exact eM.apply_symm_apply (y i)
        exact (hφ.realize_embedding eM.toEmbedding).mp (by rwa [heq])
    exact h2.trans h1
  have hMhat_T : MhatSub ⊨ T := by
    rw [Theory.model_iff]
    intro τ hτ
    have hM₀τ : M₀ ⊨ τ := Theory.realize_sentence_of_mem T hτ
    have hτ_diag : (L.lhomWithConstants M₀).onSentence τ ∈ universalDiagram L M₀ := by
      let _ : (constantsOn M₀).Structure M₀ := constantsOn.structure id
      refine ⟨isUniversal_onBoundedFormula _ (hT.isUniversal_of_mem hτ), ?_⟩
      exact ((L.lhomWithConstants M₀).realize_onFormula (M := M₀) τ).mpr hM₀τ
    have hreal : MhatSub ⊨ (L.lhomWithConstants M₀).onSentence τ :=
      Theory.realize_sentence_of_mem _ hτ_diag
    exact ((L.lhomWithConstants M₀).realize_onFormula (M := MhatSub) τ).mp hreal
  -- Verify Herbrand saturation on `MhatSub`.
  refine ⟨MhatSub, inferInstance, inferInstance, hMhat_T, f, hf_ex, ?_⟩
  intro m p φ hφ a hall
  -- Every element `a j : MhatSub` is represented by a closed `L[[Kω]]`-term `ta j`.
  have hrepr : ∀ y : MhatSub,
      ∃ t : L[[Kω]].Term Empty, t.realize (M := MhatSub) Empty.elim = y := by
    intro ⟨y, hy⟩
    obtain ⟨t, ht⟩ := Substructure.mem_closure_iff_exists_term.mp hy
    let t₀ : L[[Kω]].Term Empty := t.relabel (fun x => False.elim x.2)
    refine ⟨t₀, Subtype.ext ?_⟩
    have hsub : (MhatSub.subtype (t₀.realize (M := MhatSub) Empty.elim)) =
        t.realize ((↑) : (∅ : Set N) → N) := by
      rw [← HomClass.realize_term (L := L[[Kω]])]
      simp only [t₀, Term.realize_relabel]
      congr 1; funext x; exact False.elim x.2
    exact hsub.trans ht
  let ta (j : Fin p) : L[[Kω]].Term Empty := (hrepr (a j)).choose
  have hta (j : Fin p) : (ta j).realize (M := MhatSub) Empty.elim = a j :=
    (hrepr (a j)).choose_spec
  -- Find a single stage `n : ℕ` containing all constants occurring in `ta 0, …, ta (p - 1)`.
  have hex_stage_elem : ∀ c : Kω, ∃ n : ℕ, c ∈ Set.range (incl n) := fun c =>
    Quotient.inductionOn c fun ⟨n, x⟩ => ⟨n, x, rfl⟩
  have hincl_mono : ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ → Set.range (incl n₁) ⊆ Set.range (incl n₂) := by
    rintro n₁ n₂ h _ ⟨x, rfl⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    refine ⟨trAdd n₁ d x, ?_⟩
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [trAdd_succ, Function.Embedding.trans_apply]
      exact (hincl_tr (n₁ + d) (trAdd n₁ d x)).trans ih
  let allC : Finset Kω := Finset.univ.biUnion fun j : Fin p => termConsts (ta j)
  let n : ℕ := allC.sup fun c => (hex_stage_elem c).choose
  have hallC_mem : ∀ j : Fin p, ∀ c ∈ termConsts (ta j), c ∈ Set.range (incl n) := by
    intro j c hc
    have hcmem : c ∈ allC := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hc⟩
    have hle : (hex_stage_elem c).choose ≤ n :=
      Finset.le_sup (f := fun c => (hex_stage_elem c).choose) hcmem
    exact hincl_mono hle (hex_stage_elem c).choose_spec
  -- Lift each closed term `ta j` back to `L[[(st n).α]].Term Empty`.
  have hliftTerm : ∀ (t : L[[Kω]].Term Empty), (∀ c ∈ termConsts t, c ∈ Set.range (incl n)) →
      ∃ u : L[[(st n).α]].Term Empty, (lhomConstantsMap L (incl n)).onTerm u = t := by
    intro t
    induction t with
    | var x => exact Empty.elim x
    | func g ts ih =>
      cases g with
      | inl g₀ =>
        intro h
        have hsub : ∀ i, ∃ u : L[[(st n).α]].Term Empty,
            (lhomConstantsMap L (incl n)).onTerm u = ts i := fun i =>
          ih i fun c hc => h c (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩)
        refine ⟨Term.func (Sum.inl g₀) (fun i => (hsub i).choose), ?_⟩
        simp only [LHom.onTerm, lhomConstantsMap_onFunction_inl]
        congr 1; funext i; exact (hsub i).choose_spec
      | inr c =>
        cases ‹ℕ› with
        | zero =>
          intro h
          let c' : Kω := c
          have hc : c' ∈ Set.range (incl n) := h c' (Finset.mem_singleton_self c')
          refine ⟨Constants.term (L.con hc.choose), ?_⟩
          have hspec : incl n hc.choose = c' := hc.choose_spec
          change Term.func
            ((lhomConstantsMap L (incl n)).onFunction (n := 0) (Sum.inr hc.choose)) _ = _
          rw [lhomConstantsMap_onFunction_inr, hspec]
          congr 1; funext i; exact Fin.elim0 i
        | succ _ => exact PEmpty.elim c
  let ua (j : Fin p) : L[[(st n).α]].Term Empty := (hliftTerm (ta j) (hallC_mem j)).choose
  have hua (j : Fin p) : (lhomConstantsMap L (incl n)).onTerm (ua j) = ta j :=
    (hliftTerm (ta j) (hallC_mem j)).choose_spec
  -- Substitute `ua` into `φ` to get `φ_n : L[[(st n).α]].BoundedFormula (Fin m) 1`.
  let φ_n : L[[(st n).α]].BoundedFormula (Fin m) 1 :=
    ((L.lhomWithConstants (st n).α).onBoundedFormula φ).subst
      (Sum.elim Term.var fun j => (ua j).relabel Empty.elim)
  have hφ_n_qf : φ_n.IsQF := isQF_subst (isQF_onBoundedFormula _ hφ) _
  -- Show `MhatSub` (with `L[[(st (n+1)).α]]`-reduct) models `(st (n+1)).Θ`.
  let _ : L[[(st (n + 1)).α]].Structure MhatSub :=
    (lhomConstantsMap L (incl (n + 1))).reduct MhatSub
  have hMhat_n1 : MhatSub ⊨ (st (n + 1)).Θ :=
    (LHom.onTheory_model _ _).mp
      (Theory.Model.mono hMhat_Θω
        (Set.subset_iUnion (fun i => (lhomConstantsMap L (incl i)).onTheory (st i).Θ) (n + 1)))
  have hφ_n_real : ∀ (v : Fin m → MhatSub) (y : MhatSub),
      ((lhomConstantsMap L (tr n)).onBoundedFormula φ_n).Realize (M := MhatSub) v ![y] ↔
        φ.Realize (Sum.elim v a) ![y] := by
    intro v y
    have hcomp_ln : (lhomConstantsMap L (incl (n + 1))).comp (lhomConstantsMap L (tr n)) =
        lhomConstantsMap L (incl n) := by
      rw [lhomConstantsMap_comp]
      congr 1; funext z; exact hincl_tr n z
    have hreal1 :
        ((lhomConstantsMap L (tr n)).onBoundedFormula φ_n).Realize (M := MhatSub) v ![y] ↔
          ((lhomConstantsMap L (incl n)).onBoundedFormula φ_n).Realize (M := MhatSub) v ![y] := by
      have h := (lhomConstantsMap L (incl (n + 1))).realize_onBoundedFormula (M := MhatSub)
        ((lhomConstantsMap L (tr n)).onBoundedFormula φ_n) (v := v) (xs := ![y])
      have hc := congrFun (LHom.comp_onBoundedFormula
        (lhomConstantsMap L (incl (n + 1))) (lhomConstantsMap L (tr n)) (α := Fin m) (n := 1)) φ_n
      rw [hcomp_ln] at hc
      dsimp only [Function.comp_apply] at hc
      change ((lhomConstantsMap L (incl (n + 1))).onBoundedFormula
        ((lhomConstantsMap L (tr n)).onBoundedFormula φ_n)).Realize (M := MhatSub) v ![y] ↔ _ at h
      rw [← hc] at h
      exact h.symm
    rw [hreal1]
    let _ : L[[(st n).α]].Structure MhatSub := (lhomConstantsMap L (incl n)).reduct MhatSub
    have _ : (L.lhomWithConstants (st n).α).IsExpansionOn MhatSub :=
      ⟨fun f xs => by
        change Structure.funMap ((lhomConstantsMap L (incl n)).onFunction (Sum.inl f)) xs =
          Structure.funMap ((lhomConstantsMap L (incl 0)).onFunction (Sum.inl f)) xs
        rw [lhomConstantsMap_onFunction_inl, lhomConstantsMap_onFunction_inl],
       fun R xs => by
        change Structure.RelMap ((lhomConstantsMap L (incl n)).onRelation (Sum.inl R)) xs =
          Structure.RelMap ((lhomConstantsMap L (incl 0)).onRelation (Sum.inl R)) xs
        rw [lhomConstantsMap_onRelation_inl, lhomConstantsMap_onRelation_inl]⟩
    rw [(lhomConstantsMap L (incl n)).realize_onBoundedFormula (M := MhatSub)]
    simp only [φ_n, BoundedFormula.realize_subst]
    rw [(L.lhomWithConstants (st n).α).realize_onBoundedFormula (M := MhatSub)]
    have hval : (fun x : Fin m ⊕ Fin p =>
        Term.realize (M := MhatSub) v (Sum.elim Term.var (fun j => (ua j).relabel Empty.elim) x)) =
        Sum.elim v a := by
      funext x
      cases x with
      | inl i => rfl
      | inr j =>
        simp only [Sum.elim_inr, Term.realize_relabel]
        have hcomp0 : v ∘ Empty.elim = Empty.elim := funext fun x => x.elim
        rw [hcomp0]
        have h2 := (lhomConstantsMap L (incl n)).realize_onTerm (M := MhatSub) (ua j) Empty.elim
        rw [hua j] at h2
        exact h2.symm.trans (hta j)
    rw [hval]
  -- Apply `herbrand_stage` property at stage `n`.
  rcases (stepFn (st n)).2.2 m φ_n hφ_n_qf with ⟨c, hc_mem⟩ | ⟨ts, hts⟩
  · exfalso
    have hMhat_c : MhatSub ⊨ (((lhomConstantsMap L (tr n)).onBoundedFormula φ_n).subst
        (fun k => Constants.term (L.con (c k)))).not.all :=
      Theory.realize_sentence_of_mem _ hc_mem
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_not, BoundedFormula.realize_subst] at hMhat_c
    let vc : Fin m → MhatSub := fun k => (L.con (c k) : MhatSub)
    obtain ⟨y, hy⟩ := hall vc
    have hMhat_y := hMhat_c y
    have hsnoc : Fin.snoc (default : Fin 0 → MhatSub) y = ![y] := by ext i; fin_cases i; rfl
    rw [hsnoc] at hMhat_y
    exact hMhat_y (by simpa only [Term.realize_constants] using (hφ_n_real vc y).mpr hy)
  · -- Replace the finitely many constants from `(st (n + 1)).α` in `ts` by a parameter tuple `b`.
    let usedC : Finset (st (n + 1)).α := ts.biUnion termConsts
    let eC : Fin usedC.card ≃ usedC := (Fintype.equivFinOfCardEq (Fintype.card_coe usedC)).symm
    let b : Fin usedC.card → MhatSub := fun k => (L.con (eC k).1 : MhatSub)
    -- Convert any term `t ∈ ts` to an `L`-term in `Fin m ⊕ Fin usedC.card`.
    let toBaseTerm : (t : L[[(st (n + 1)).α]].Term (Fin m)) →
        (∀ c ∈ termConsts t, c ∈ usedC) → L.Term (Fin m ⊕ Fin usedC.card) :=
      fun t => by
        induction t with
        | var i => exact fun _ => Term.var (Sum.inl i)
        | func g args ih =>
          cases g with
          | inl g₀ =>
            exact fun h => Term.func g₀ fun k =>
              ih k fun c hc => h c (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hc⟩)
          | inr c =>
            cases ‹ℕ› with
            | zero =>
              exact fun h => Term.var (Sum.inr (eC.symm ⟨c, h c (Finset.mem_singleton_self c)⟩))
            | succ _ => exact PEmpty.elim c
    have hfun_eq : ∀ {l} (g₀ : L.Functions l) (xs : Fin l → MhatSub),
        Structure.funMap (L := L) g₀ xs =
          Structure.funMap (L := L[[(st (n + 1)).α]]) (Sum.inl g₀) xs := by
      intro l g₀ xs
      change Structure.funMap (L := L[[Kω]])
          ((lhomConstantsMap L (incl 0)).onFunction (Sum.inl g₀)) xs =
        Structure.funMap (L := L[[Kω]])
          ((lhomConstantsMap L (incl (n + 1))).onFunction (Sum.inl g₀)) xs
      rw [lhomConstantsMap_onFunction_inl, lhomConstantsMap_onFunction_inl]
    have htoBase_real : ∀ (t : L[[(st (n + 1)).α]].Term (Fin m))
        (ht : ∀ c ∈ termConsts t, c ∈ usedC) (v : Fin m → MhatSub),
        (toBaseTerm t ht).realize (Sum.elim v b) = t.realize (M := MhatSub) v := by
      intro t ht v
      induction t with
      | var i => rfl
      | func g args ih =>
        cases g with
        | inl g₀ =>
          simp only [toBaseTerm, Term.realize]
          rw [hfun_eq]
          congr 1; funext k; exact ih k _
        | inr c =>
          cases ‹ℕ› with
          | zero =>
            simp only [toBaseTerm, Term.realize, Sum.elim_inr, b, Equiv.apply_symm_apply]
            exact congrArg (Structure.funMap (L := L[[(st (n + 1)).α]]) (Sum.inr c))
              (funext fun i => Fin.elim0 i)
          | succ _ => exact PEmpty.elim c
    let tsBase : Finset (L.Term (Fin m ⊕ Fin usedC.card)) :=
      ts.attach.image fun ⟨t, ht⟩ => toBaseTerm t fun c hc => Finset.mem_biUnion.mpr ⟨t, ht, hc⟩
    have htsBase_sat : ∀ x : Fin m → MhatSub,
        ∃ t ∈ tsBase, φ.Realize (Sum.elim x a) ![t.realize (Sum.elim x b)] := by
      intro x
      obtain ⟨t, ht_mem, ht_real⟩ := hts MhatSub x
      have hht : ∀ c ∈ termConsts t, c ∈ usedC := fun c hc => Finset.mem_biUnion.mpr ⟨t, ht_mem, hc⟩
      refine ⟨toBaseTerm t hht, Finset.mem_image.mpr ⟨⟨t, ht_mem⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
      rw [htoBase_real t hht x]
      exact (hφ_n_real x _).mp ht_real
    have htsBase_ne : tsBase.Nonempty := by
      obtain ⟨t, ht, _⟩ := htsBase_sat (fun _ => Classical.arbitrary MhatSub)
      exact ⟨t, ht⟩
    exact ⟨usedC.card, b, tsBase, htsBase_ne, htsBase_sat⟩


end Papers.arxiv_2602_19934
