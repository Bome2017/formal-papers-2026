module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madhav Dhiman, Rohan Pandey,
   "Non-Definability of Reachability in Büchi Arithmetic for a Family of Generalized Collatz
   Maps", arXiv:2602.06066 (v2), https://arxiv.org/abs/2602.06066. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06066.Defs
public import PaperLib.ModelTheory.Buchi.Definability

import Mathlib.Tactic.FinCases

/-!
# Logical Extraction and Decidability Placement for Generalized Collatz Reachability

Formalizes Section 6 (Logical Extraction: Lemma 6 and the concrete trace examples
`x = 8` and `x = 6` for `T_{3,1}`) and the Decidability Placement remark (Remark 2) from
Section 7 of Madhav Dhiman and Rohan Pandey, *"Non-Definability of Reachability in Büchi
Arithmetic for a Family of Generalized Collatz Maps"* (`arXiv:2602.06066v2`).

All results are proved constructively or under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using `PaperLib.ModelTheory.Buchi.Definability`.

## Main results

* `realize_evenFormula_iff`, `realize_oddFormula_iff`, `realize_substPairFormula_iff`,
  `realize_reachableFloorFormula_iff`, `realize_extractionFormula_iff`: semantic correctness of
  the first-order Büchi extraction formulas in `buchiStructureNat q`.
* `buchiBase_definable_zero`, `buchiBase_definable_le`, `buchiBase_definable_one`,
  `buchiBase_definable_even`: first-order definability of `{0}`, `≤`, `{1}`, and `Even` in the
  minimal Büchi signature `buchiBaseLanguage` (`⟨ℕ, +, V_q⟩`).
* `definable_reachableFloor_of_definable`, `definable_extraction_of_definable`,
  `definable_buchiBase_extraction_of_definable`,
  `isPRecognizable_extractionSet_of_isPRecognizable`: preservation of definability and
  `q`-recognizability under logical extraction (Lemma 6).
* `reachable_three_one_eight_iff`, `extractionPred_three_one_eight`,
  `reachableFloor_three_one_six_three`, `not_extractionPred_three_one_six`: trace examples for
  `T_{3,1}` at `x = 8` and `x = 6`.
* `reachable_eq_exists_bounded_of_iterate_eq_one`, `decideReachableStep`,
  `reachable_iff_exists_decideReachableStep`, `decideReachableOfBound`,
  `decideReachableOfBound_eq_true_iff_reachable`, `decidableReachableOfIterate`: computable
  enumerability of `Reachable q d` and decidability on orbits reaching `1` under `q + d = 2 ^ s`.
-/

public section

namespace Papers.arxiv_2602_06066

open FirstOrder FirstOrder.Language FirstOrder.Buchi

/-! ### 1. Syntactic Büchi Formula Realization -/

/-- Realization of `evenFormula` in `buchiStructureNat q` characterizes `Even (v 0)`. -/
theorem realize_evenFormula_iff (q : ℕ) (v : Fin 1 → ℕ) :
    @FirstOrder.Language.BoundedFormula.Realize FirstOrder.Language.buchi ℕ
      (FirstOrder.Buchi.buchiStructureNat q) Empty 1 evenFormula Empty.elim v ↔ Even (v 0) := by
  let _ := buchiStructureNat q
  rw [evenFormula_def, BoundedFormula.realize_ex, parity_even_iff]
  refine exists_congr fun y ↦ ?_
  simp only [BoundedFormula.realize_bdEqual, realize_add, buchiAdd_buchiStructureNat,
    Function.comp_apply, Term.realize_var, Sum.elim_inr]
  have h0 : (Fin.snoc v y : Fin 2 → ℕ) 0 = v 0 := by
    rw [show (0 : Fin 2) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
  have h1 : (Fin.snoc v y : Fin 2 → ℕ) 1 = y := by
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  rw [h0, h1]

/-- Realization of `oddFormula` in `buchiStructureNat q` characterizes `Odd (v 0)`. -/
theorem realize_oddFormula_iff (q : ℕ) (v : Fin 1 → ℕ) :
    @FirstOrder.Language.BoundedFormula.Realize FirstOrder.Language.buchi ℕ
      (FirstOrder.Buchi.buchiStructureNat q) Empty 1 oddFormula Empty.elim v ↔ Odd (v 0) := by
  let _ := buchiStructureNat q
  rw [oddFormula_def, BoundedFormula.realize_not, realize_evenFormula_iff, parity_odd_iff]

/-- Realization of `substPairFormula φR t₀ t₁` substitutes the values of `t₀` and `t₁` into `φR`.
-/
theorem realize_substPairFormula_iff {n : ℕ} (q : ℕ)
    (φR : FirstOrder.Language.buchi.Formula (Fin 2))
    (t₀ t₁ : FirstOrder.Language.buchi.Term (Empty ⊕ Fin n)) (xs : Fin n → ℕ) :
    @FirstOrder.Language.BoundedFormula.Realize FirstOrder.Language.buchi ℕ
        (FirstOrder.Buchi.buchiStructureNat q) Empty n
        (substPairFormula φR t₀ t₁) Empty.elim xs ↔
      @FirstOrder.Language.Formula.Realize FirstOrder.Language.buchi ℕ
        (FirstOrder.Buchi.buchiStructureNat q) (Fin 2) φR
        ![@FirstOrder.Language.Term.realize FirstOrder.Language.buchi ℕ
            (FirstOrder.Buchi.buchiStructureNat q) (Empty ⊕ Fin n) (Sum.elim Empty.elim xs) t₀,
          @FirstOrder.Language.Term.realize FirstOrder.Language.buchi ℕ
            (FirstOrder.Buchi.buchiStructureNat q) (Empty ⊕ Fin n)
            (Sum.elim Empty.elim xs) t₁] := by
  rw [substPairFormula_def]
  rw [@BoundedFormula.realize_relabel Language.buchi ℕ (buchiStructureNat q)]
  have hcast : (Sum.elim Empty.elim (xs ∘ Fin.castAdd 0) ∘ id : Empty ⊕ Fin n → ℕ) =
      Sum.elim Empty.elim xs := by
    ext a
    cases a <;> simp
  rw [hcast]
  rw [@BoundedFormula.realize_subst Language.buchi ℕ (buchiStructureNat q)]
  dsimp only [Formula.Realize]
  have hfun : (fun a : Fin 2 ↦
      @Term.realize Language.buchi ℕ (buchiStructureNat q) _ (Sum.elim Empty.elim xs)
        (![t₀, t₁] a)) =
      ![@Term.realize Language.buchi ℕ (buchiStructureNat q) _ (Sum.elim Empty.elim xs) t₀,
        @Term.realize Language.buchi ℕ (buchiStructureNat q) _ (Sum.elim Empty.elim xs) t₁] := by
    ext a
    fin_cases a <;> rfl
  rw [hfun]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

/-- Realization of `reachableFloorFormula φR` characterizes `ReachableFloor R (xs 0) (xs 1)`
whenever `φR` defines `R` in `buchiStructureNat q`. -/
theorem realize_reachableFloorFormula_iff (q : ℕ)
    (φR : FirstOrder.Language.buchi.Formula (Fin 2)) (R : ℕ → ℕ → Prop)
    (hφR : ∀ x y : ℕ,
      @FirstOrder.Language.Formula.Realize FirstOrder.Language.buchi ℕ
        (FirstOrder.Buchi.buchiStructureNat q) (Fin 2) φR ![x, y] ↔ R x y)
    (xs : Fin 2 → ℕ) :
    @FirstOrder.Language.BoundedFormula.Realize FirstOrder.Language.buchi ℕ
      (FirstOrder.Buchi.buchiStructureNat q) Empty 2
      (reachableFloorFormula φR) Empty.elim xs ↔ ReachableFloor R (xs 0) (xs 1) := by
  let _ := buchiStructureNat q
  rw [reachableFloorFormula_def, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    realize_substPairFormula_iff, reachableFloor_iff]
  simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr]
  refine and_congr (hφR (xs 0) (xs 1)) (forall_congr' fun z ↦ ?_)
  rw [BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_substPairFormula_iff, realize_substPairFormula_iff,
    realize_leFormula_buchiStructureNat]
  simp only [Term.realize_var, Sum.elim_inr]
  have hs0 : (Fin.snoc xs z : Fin 3 → ℕ) 0 = xs 0 := by
    rw [show (0 : Fin 3) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
  have hs1 : (Fin.snoc xs z : Fin 3 → ℕ) 1 = xs 1 := by
    rw [show (1 : Fin 3) = Fin.castSucc 1 from rfl, Fin.snoc_castSucc]
  have hs2 : (Fin.snoc xs z : Fin 3 → ℕ) 2 = z := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  rw [hs0, hs1, hs2, hφR (xs 0) z, hφR z (xs 1)]
  exact and_imp

/-- Realization of `extractionFormula φR` characterizes `extractionPred R (xs 0)` whenever `φR`
defines `R` in `buchiStructureNat q`. -/
theorem realize_extractionFormula_iff (q : ℕ)
    (φR : FirstOrder.Language.buchi.Formula (Fin 2)) (R : ℕ → ℕ → Prop)
    (hφR : ∀ x y : ℕ,
      @FirstOrder.Language.Formula.Realize FirstOrder.Language.buchi ℕ
        (FirstOrder.Buchi.buchiStructureNat q) (Fin 2) φR ![x, y] ↔ R x y)
    (xs : Fin 1 → ℕ) :
    @FirstOrder.Language.BoundedFormula.Realize FirstOrder.Language.buchi ℕ
      (FirstOrder.Buchi.buchiStructureNat q) Empty 1
      (extractionFormula φR) Empty.elim xs ↔ extractionPred R (xs 0) := by
  let _ := buchiStructureNat q
  rw [extractionFormula_def, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, extractionPred_iff]
  refine and_congr ?_ (forall_congr' fun u ↦ ?_)
  · simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, Function.comp_apply,
      Term.realize_var, Sum.elim_inr, realize_one, buchiSucc_buchiStructureNat,
      buchiZero_buchiStructureNat, zero_add]
    simp only [realize_reachableFloorFormula_iff q φR R hφR]
    have hs0 (y : ℕ) : (Fin.snoc xs y : Fin 2 → ℕ) 0 = xs 0 := by
      rw [show (0 : Fin 2) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
    have hs1 (y : ℕ) : (Fin.snoc xs y : Fin 2 → ℕ) 1 = y := by
      rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
    simp only [hs0, hs1]
    exact ⟨fun ⟨y, hy, hD⟩ ↦ hy ▸ hD, fun hD ↦ ⟨1, rfl, hD⟩⟩
  · simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Function.comp_apply,
      Term.realize_var, Sum.elim_inr, realize_one, buchiSucc_buchiStructureNat,
      buchiZero_buchiStructureNat, zero_add]
    rw [realize_reachableFloorFormula_iff q φR R hφR]
    rw [BoundedFormula.realize_liftAt_one (by decide : 0 ≤ 1)]
    have hs0 : (Fin.snoc xs u : Fin 2 → ℕ) 0 = xs 0 := by
      rw [show (0 : Fin 2) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
    have hs1 : (Fin.snoc xs u : Fin 2 → ℕ) 1 = u := by
      rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
    have hcomp : ((Fin.snoc xs u : Fin 2 → ℕ) ∘ fun i : Fin 1 ↦
        if (i : ℕ) < 0 then Fin.castSucc i else i.succ) = fun _ : Fin 1 ↦ u := by
      ext i
      fin_cases i
      simp [hs1]
    rw [hs0, hs1, hcomp, realize_evenFormula_iff]
    exact ⟨fun h hD hne ↦ h ⟨hD, hne⟩, fun h ⟨hD, hne⟩ ↦ h hD hne⟩

/-! ### 2. Definability Closure (Lemma 6) in `buchiBaseLanguage` and `Language.buchi` -/

private abbrev buchiBaseAddTerm {α : Type*} (t₁ t₂ : buchiBaseLanguage.Term α) :
    buchiBaseLanguage.Term α :=
  FirstOrder.Language.Functions.apply₂ (L := buchiBaseLanguage)
    (BuchiBaseFunc.add : buchiBaseLanguage.Functions 2) t₁ t₂

private lemma realize_buchiBaseAddTerm {α : Type*} (q : ℕ) (v : α → ℕ)
    (t₁ t₂ : buchiBaseLanguage.Term α) :
    @Term.realize buchiBaseLanguage ℕ (buchiBaseStructureNat q) α v (buchiBaseAddTerm t₁ t₂) =
      @Term.realize buchiBaseLanguage ℕ (buchiBaseStructureNat q) α v t₁ +
        @Term.realize buchiBaseLanguage ℕ (buchiBaseStructureNat q) α v t₂ := by
  let _ := buchiBaseStructureNat q
  exact (Term.realize_functions_apply₂ (L := buchiBaseLanguage) (M := ℕ)
    (f := (BuchiBaseFunc.add : buchiBaseLanguage.Functions 2)) (v := v)
    (t₁ := t₁) (t₂ := t₂)).trans (buchiBaseAdd_buchiBaseStructureNat q _)

/-- `{0}` is definable in `⟨ℕ, +, V_q⟩` over any parameter set `A`. -/
theorem buchiBase_definable_zero (q : ℕ) (A : Set ℕ) :
    @Set.Definable₁ ℕ A buchiBaseLanguage (buchiBaseStructureNat q) {0} := by
  let _ := buchiBaseStructureNat q
  refine Set.Definable.mono ?_ (Set.empty_subset A)
  rw [Set.empty_definable_iff]
  refine ⟨(buchiBaseAddTerm (Term.var 0) (Term.var 0)).equal (Term.var 0), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Formula.realize_equal,
    realize_buchiBaseAddTerm, Term.realize_var]
  omega

/-- The standard order `≤` on `ℕ` is definable in `⟨ℕ, +, V_q⟩` over any parameter set `A`. -/
theorem buchiBase_definable_le (q : ℕ) (A : Set ℕ) :
    @Set.Definable ℕ A buchiBaseLanguage (buchiBaseStructureNat q) (Fin 2) {v | v 0 ≤ v 1} := by
  let _ := buchiBaseStructureNat q
  refine Set.Definable.mono ?_ (Set.empty_subset A)
  rw [Set.empty_definable_iff]
  refine ⟨∃' ((buchiBaseAddTerm (Term.var (Sum.inl 0)) (&0)) =' (Term.var (Sum.inl 1))), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, realize_buchiBaseAddTerm, Function.comp_apply,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, le_iff_exists_add]
  exact exists_congr fun _ ↦ eq_comm

/-- `{1}` is definable in `⟨ℕ, +, V_q⟩` over any parameter set `A`. -/
theorem buchiBase_definable_one (q : ℕ) (A : Set ℕ) :
    @Set.Definable₁ ℕ A buchiBaseLanguage (buchiBaseStructureNat q) {1} := by
  let _ := buchiBaseStructureNat q
  have h0 : @Set.Definable ℕ A buchiBaseLanguage (buchiBaseStructureNat q) (Fin 1)
      {v | v 0 = 0} := buchiBase_definable_zero q A
  have hu0 : @Set.Definable ℕ A buchiBaseLanguage (buchiBaseStructureNat q) (Fin 1 ⊕ Fin 1)
      {w | w (Sum.inr 0) = 0} := by
    simpa [Set.preimage] using h0.preimage_comp (fun _ : Fin 1 ↦ Sum.inr (0 : Fin 1))
  have hle : @Set.Definable ℕ A buchiBaseLanguage (buchiBaseStructureNat q) (Fin 1 ⊕ Fin 1)
      {w | w (Sum.inl 0) ≤ w (Sum.inr 0)} := by
    have hpre := (buchiBase_definable_le q A).preimage_comp ![Sum.inl (0 : Fin 1),
      Sum.inr (0 : Fin 1)]
    have heq : (fun w : (Fin 1 ⊕ Fin 1) → ℕ ↦ w ∘ ![Sum.inl 0, Sum.inr 0]) ⁻¹'
        {v : Fin 2 → ℕ | v 0 ≤ v 1} = {w | w (Sum.inl 0) ≤ w (Sum.inr 0)} := by
      ext w
      simp
    rwa [heq] at hpre
  have huniv := (hu0.union hle).forall_of_finite
  have heq : ({v : Fin 1 → ℕ | v 0 ∈ ({1} : Set ℕ)} : Set (Fin 1 → ℕ)) =
      {v : Fin 1 → ℕ | v 0 = 0}ᶜ ∩
        {v : Fin 1 → ℕ | ∀ u : Fin 1 → ℕ, Sum.elim v u ∈
          ({w | w (Sum.inr 0) = 0} ∪ {w | w (Sum.inl 0) ≤ w (Sum.inr 0)})} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_union, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro h1
      refine ⟨by omega, fun u ↦ ?_⟩
      by_cases hu : u 0 = 0
      · exact Or.inl hu
      · exact Or.inr (by omega)
    · rintro ⟨hne, hall⟩
      rcases hall (fun _ ↦ 1) with h10 | hle1
      · exact absurd h10 one_ne_zero
      · omega
  dsimp only [Set.Definable₁]
  rw [heq]
  exact h0.compl.inter huniv

/-- The set of even naturals is definable in `⟨ℕ, +, V_q⟩` over any parameter set `A`. -/
theorem buchiBase_definable_even (q : ℕ) (A : Set ℕ) :
    @Set.Definable₁ ℕ A buchiBaseLanguage (buchiBaseStructureNat q) {n | Even n} := by
  let _ := buchiBaseStructureNat q
  refine Set.Definable.mono ?_ (Set.empty_subset A)
  rw [Set.empty_definable_iff]
  refine ⟨∃' ((Term.var (Sum.inl 0)) =' (buchiBaseAddTerm (&0) (&0))), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, realize_buchiBaseAddTerm, Function.comp_apply,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, parity_even_iff]
  exact exists_congr fun _ ↦ Iff.rfl

private lemma definable_reachableFloor_of_definable_aux
    {L : Language} [L.Structure ℕ] {A : Set ℕ} {R : ℕ → ℕ → Prop}
    (hR : @Set.Definable ℕ A L _ (Fin 2) {v | R (v 0) (v 1)})
    (hle : @Set.Definable ℕ A L _ (Fin 2) {v | v 0 ≤ v 1}) :
    @Set.Definable ℕ A L _ (Fin 2) {v | ReachableFloor R (v 0) (v 1)} := by
  have h1 : @Set.Definable ℕ A L _ (Fin 2 ⊕ Fin 1)
      {w | R (w (Sum.inl 0)) (w (Sum.inr 0))} := by
    have hpre := hR.preimage_comp ![Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 1)]
    have heq : (fun w : (Fin 2 ⊕ Fin 1) → ℕ ↦ w ∘ ![Sum.inl 0, Sum.inr 0]) ⁻¹'
        {v : Fin 2 → ℕ | R (v 0) (v 1)} = {w | R (w (Sum.inl 0)) (w (Sum.inr 0))} := by
      ext w
      simp
    rwa [heq] at hpre
  have h2 : @Set.Definable ℕ A L _ (Fin 2 ⊕ Fin 1)
      {w | R (w (Sum.inr 0)) (w (Sum.inl 1))} := by
    have hpre := hR.preimage_comp ![Sum.inr (0 : Fin 1), Sum.inl (1 : Fin 2)]
    have heq : (fun w : (Fin 2 ⊕ Fin 1) → ℕ ↦ w ∘ ![Sum.inr 0, Sum.inl 1]) ⁻¹'
        {v : Fin 2 → ℕ | R (v 0) (v 1)} = {w | R (w (Sum.inr 0)) (w (Sum.inl 1))} := by
      ext w
      simp
    rwa [heq] at hpre
  have h3 : @Set.Definable ℕ A L _ (Fin 2 ⊕ Fin 1)
      {w | w (Sum.inl 1) ≤ w (Sum.inr 0)} := by
    have hpre := hle.preimage_comp ![Sum.inl (1 : Fin 2), Sum.inr (0 : Fin 1)]
    have heq : (fun w : (Fin 2 ⊕ Fin 1) → ℕ ↦ w ∘ ![Sum.inl 1, Sum.inr 0]) ⁻¹'
        {v : Fin 2 → ℕ | v 0 ≤ v 1} = {w | w (Sum.inl 1) ≤ w (Sum.inr 0)} := by
      ext w
      simp
    rwa [heq] at hpre
  have huniv := (h1.compl.union (h2.compl.union h3)).forall_of_finite
  have heq : ({v : Fin 2 → ℕ | ReachableFloor R (v 0) (v 1)} : Set (Fin 2 → ℕ)) =
      {v | R (v 0) (v 1)} ∩
        {v | ∀ u : Fin 1 → ℕ, Sum.elim v u ∈
          ({w | R (w (Sum.inl 0)) (w (Sum.inr 0))}ᶜ ∪
            ({w | R (w (Sum.inr 0)) (w (Sum.inl 1))}ᶜ ∪
              {w | w (Sum.inl 1) ≤ w (Sum.inr 0)}))} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff,
      Sum.elim_inl, Sum.elim_inr, reachableFloor_iff]
    refine and_congr_right fun _ ↦ ⟨fun h u ↦ ?_, fun h z hxz hzy ↦ ?_⟩
    · by_cases h1' : R (v 0) (u 0)
      · by_cases h2' : R (u 0) (v 1)
        · exact Or.inr (Or.inr (h (u 0) h1' h2'))
        · exact Or.inr (Or.inl h2')
      · exact Or.inl h1'
    · rcases h (fun _ ↦ z) with h1' | h2' | h3'
      · exact absurd hxz h1'
      · exact absurd hzy h2'
      · exact h3'
  rw [heq]
  exact hR.inter huniv

private lemma definable_extraction_of_definable_aux
    {L : Language} [L.Structure ℕ] {A : Set ℕ} {R : ℕ → ℕ → Prop}
    (hR : @Set.Definable ℕ A L _ (Fin 2) {v | R (v 0) (v 1)})
    (hle : @Set.Definable ℕ A L _ (Fin 2) {v | v 0 ≤ v 1})
    (hOne : @Set.Definable₁ ℕ A L _ {1})
    (hEven : @Set.Definable₁ ℕ A L _ {n | Even n}) :
    @Set.Definable₁ ℕ A L _ {x | extractionPred R x} := by
  have hD := definable_reachableFloor_of_definable_aux hR hle
  have hDw : @Set.Definable ℕ A L _ (Fin 1 ⊕ Fin 1)
      {w | ReachableFloor R (w (Sum.inl 0)) (w (Sum.inr 0))} := by
    have hpre := hD.preimage_comp ![Sum.inl (0 : Fin 1), Sum.inr (0 : Fin 1)]
    have heq : (fun w : (Fin 1 ⊕ Fin 1) → ℕ ↦ w ∘ ![Sum.inl 0, Sum.inr 0]) ⁻¹'
        {v : Fin 2 → ℕ | ReachableFloor R (v 0) (v 1)} =
        {w | ReachableFloor R (w (Sum.inl 0)) (w (Sum.inr 0))} := by
      ext w
      simp
    rwa [heq] at hpre
  have hOnew : @Set.Definable ℕ A L _ (Fin 1 ⊕ Fin 1) {w | w (Sum.inr 0) = 1} := by
    simpa [Set.preimage, Set.Definable₁] using
      hOne.preimage_comp (fun _ : Fin 1 ↦ Sum.inr (0 : Fin 1))
  have hEvenw : @Set.Definable ℕ A L _ (Fin 1 ⊕ Fin 1) {w | Even (w (Sum.inr 0))} := by
    simpa [Set.preimage, Set.Definable₁] using
      hEven.preimage_comp (fun _ : Fin 1 ↦ Sum.inr (0 : Fin 1))
  have hex := (hOnew.inter hDw).exists_of_finite
  have hall := (hDw.compl.union (hOnew.union hEvenw)).forall_of_finite
  have heq : ({v : Fin 1 → ℕ | v 0 ∈ {x | extractionPred R x}} : Set (Fin 1 → ℕ)) =
      {v | ∃ u : Fin 1 → ℕ, Sum.elim v u ∈
        ({w | w (Sum.inr 0) = 1} ∩
          {w | ReachableFloor R (w (Sum.inl 0)) (w (Sum.inr 0))})} ∩
      {v | ∀ u : Fin 1 → ℕ, Sum.elim v u ∈
        ({w | ReachableFloor R (w (Sum.inl 0)) (w (Sum.inr 0))}ᶜ ∪
          ({w | w (Sum.inr 0) = 1} ∪ {w | Even (w (Sum.inr 0))}))} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff,
      Sum.elim_inl, Sum.elim_inr, extractionPred_iff]
    refine and_congr
      ⟨fun h ↦ ⟨fun _ ↦ 1, rfl, h⟩,
        fun ⟨u, hu, hD'⟩ ↦ Eq.mp (congrArg (ReachableFloor R (v 0)) hu) hD'⟩
      ⟨fun h u ↦ ?_, fun h u hD' hne ↦ ?_⟩
    · by_cases hDu : ReachableFloor R (v 0) (u 0)
      · by_cases hu1 : u 0 = 1
        · exact Or.inr (Or.inl hu1)
        · exact Or.inr (Or.inr (h (u 0) hDu hu1))
      · exact Or.inl hDu
    · rcases h (fun _ ↦ u) with h1 | h2 | h3
      · exact absurd hD' h1
      · exact absurd h2 hne
      · exact h3
  dsimp only [Set.Definable₁]
  rw [heq]
  exact hex.inter hall

/-- `ReachableFloor R` is definable in `buchiStructureNat q` whenever `R` is. -/
theorem definable_reachableFloor_of_definable {q : ℕ} {A : Set ℕ} {R : ℕ → ℕ → Prop}
    (hR : @Set.Definable ℕ A FirstOrder.Language.buchi (FirstOrder.Buchi.buchiStructureNat q)
      (Fin 2) {v | R (v 0) (v 1)}) :
    @Set.Definable ℕ A FirstOrder.Language.buchi (FirstOrder.Buchi.buchiStructureNat q)
      (Fin 2) {v | ReachableFloor R (v 0) (v 1)} := by
  let _ := buchiBaseStructureNat q
  let _ := buchiStructureNat q
  let _ := isExpansionOn_buchiBaseToBuchi q
  have hle : @Set.Definable ℕ A Language.buchi (buchiStructureNat q) (Fin 2) {v | v 0 ≤ v 1} :=
    (buchiBase_definable_le q A).map_expansion buchiBaseToBuchi
  exact definable_reachableFloor_of_definable_aux hR hle

/-- Lemma 6 for `Language.buchi`: if `R` is definable in `buchiStructureNat q`,
then `extractionPred R` is definable in `buchiStructureNat q`. -/
theorem definable_extraction_of_definable {q : ℕ} {A : Set ℕ} {R : ℕ → ℕ → Prop}
    (hR : @Set.Definable ℕ A FirstOrder.Language.buchi (FirstOrder.Buchi.buchiStructureNat q)
      (Fin 2) {v | R (v 0) (v 1)}) :
    @Set.Definable₁ ℕ A FirstOrder.Language.buchi (FirstOrder.Buchi.buchiStructureNat q)
      {x | extractionPred R x} := by
  let _ := buchiBaseStructureNat q
  let _ := buchiStructureNat q
  let _ := isExpansionOn_buchiBaseToBuchi q
  have hle : @Set.Definable ℕ A Language.buchi (buchiStructureNat q) (Fin 2) {v | v 0 ≤ v 1} :=
    (buchiBase_definable_le q A).map_expansion buchiBaseToBuchi
  have hOne : @Set.Definable₁ ℕ A Language.buchi (buchiStructureNat q) {1} :=
    (buchiBase_definable_one q A).map_expansion buchiBaseToBuchi
  have hEven : @Set.Definable₁ ℕ A Language.buchi (buchiStructureNat q) {n | Even n} :=
    (buchiBase_definable_even q A).map_expansion buchiBaseToBuchi
  exact definable_extraction_of_definable_aux hR hle hOne hEven

/-- Lemma 6 for the minimal signature `buchiBaseLanguage` (`⟨ℕ, +, V_q⟩`). -/
theorem definable_buchiBase_extraction_of_definable {q : ℕ} {A : Set ℕ} {R : ℕ → ℕ → Prop}
    (hR : @Set.Definable ℕ A buchiBaseLanguage (buchiBaseStructureNat q)
      (Fin 2) {v | R (v 0) (v 1)}) :
    @Set.Definable₁ ℕ A buchiBaseLanguage (buchiBaseStructureNat q)
      {x | extractionPred R x} := by
  let _ := buchiBaseStructureNat q
  exact definable_extraction_of_definable_aux hR (buchiBase_definable_le q A)
    (buchiBase_definable_one q A) (buchiBase_definable_even q A)

/-- If `reachabilitySet q d` is `q`-recognizable (`2 ≤ q`), then `extractionSet q d` is
`q`-recognizable. -/
theorem isPRecognizable_extractionSet_of_isPRecognizable {q d : ℕ} (hq : 2 ≤ q)
    (hR : Nat.IsPRecognizable q (reachabilitySet q d)) :
    Nat.IsPRecognizable q {v : Fin 1 → ℕ | v 0 ∈ extractionSet q d} := by
  have hdefR : @Set.Definable ℕ ∅ Language.buchi (buchiStructureNat q) (Fin 2)
      {v | Reachable q d (v 0) (v 1)} := by
    have hset : ({v : Fin 2 → ℕ | Reachable q d (v 0) (v 1)} : Set (Fin 2 → ℕ)) =
        reachabilitySet q d := by
      ext v
      exact mem_reachabilitySet_iff.symm
    rw [hset]
    exact (definable_buchi_iff_isPRecognizable ∅ hq (reachabilitySet q d)).mpr hR
  have hdefS : @Set.Definable₁ ℕ ∅ Language.buchi (buchiStructureNat q) (extractionSet q d) := by
    have hext : extractionSet q d = {x : ℕ | extractionPred (Reachable q d) x} := by
      ext x
      exact mem_extractionSet_iff
    rw [hext]
    exact definable_extraction_of_definable hdefR
  exact (definable₁_buchi_iff_isPRecognizable ∅ hq (extractionSet q d)).mp hdefS

/-! ### 3. Trace Examples for `T_{3,1}` (`x = 8` and `x = 6`) -/

private lemma collatzGen_three_one_eight : collatzGen 3 1 8 = 4 := by
  rw [collatzGen_of_even 3 1 (by decide)]

private lemma collatzGen_three_one_four : collatzGen 3 1 4 = 2 := by
  rw [collatzGen_of_even 3 1 (by decide)]

private lemma collatzGen_three_one_two : collatzGen 3 1 2 = 1 := by
  rw [collatzGen_of_even 3 1 (by decide)]

private lemma collatzGen_three_one_one : collatzGen 3 1 1 = 2 := by
  rw [collatzGen_of_odd 3 1 (by decide)]

private lemma collatzGen_three_one_six : collatzGen 3 1 6 = 3 := by
  rw [collatzGen_of_even 3 1 (by decide)]

private lemma iterate_collatzGen_three_one_one_two {y : ℕ} (hy : y = 1 ∨ y = 2) (k : ℕ) :
    (collatzGen 3 1)^[k] y = 1 ∨ (collatzGen 3 1)^[k] y = 2 := by
  induction k with
  | zero => exact hy
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h1 | h2
    · rw [h1, collatzGen_three_one_one]
      exact Or.inr rfl
    · rw [h2, collatzGen_three_one_two]
      exact Or.inl rfl

/-- The orbit of `8` under `T_{3,1}` consists precisely of `{8, 4, 2, 1}`. -/
theorem reachable_three_one_eight_iff (z : ℕ) :
    Reachable 3 1 8 z ↔ z ∈ ({8, 4, 2, 1} : Set ℕ) := by
  rw [reachable_iff]
  constructor
  · rintro ⟨_, _, k, rfl⟩
    rcases k with _ | _ | k
    · simp
    · simp [collatzGen_three_one_eight]
    · rw [show k + 1 + 1 = k + 2 by omega, Function.iterate_add_apply]
      have h2 : (collatzGen 3 1)^[2] 8 = 2 := by
        rw [Function.iterate_succ_apply', Function.iterate_one, collatzGen_three_one_eight,
          collatzGen_three_one_four]
      rw [h2]
      rcases iterate_collatzGen_three_one_one_two (Or.inr rfl) k with h | h <;> simp [h]
  · intro hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, 0, rfl⟩
    · exact ⟨by decide, by decide, 1, collatzGen_three_one_eight⟩
    · exact ⟨by decide, by decide, 2, by
        rw [Function.iterate_succ_apply', Function.iterate_one, collatzGen_three_one_eight,
          collatzGen_three_one_four]⟩
    · exact ⟨by decide, by decide, 3, by
        simp [Function.iterate_succ_apply', collatzGen_three_one_eight,
          collatzGen_three_one_four, collatzGen_three_one_two]⟩

/-- The extracted predicate holds at `x = 8` for `T_{3,1}`. -/
theorem extractionPred_three_one_eight : extractionPred (Reachable 3 1) 8 := by
  rw [extractionPred_iff, reachableFloor_iff]
  refine ⟨⟨(reachable_three_one_eight_iff 1).mpr (by simp), fun z _ hz ↦ ?_⟩, fun u hu hne ↦ ?_⟩
  · rw [reachable_iff] at hz
    omega
  · have hmem := (reachable_three_one_eight_iff u).mp ((reachableFloor_iff _ _ _).mp hu).1
    rcases hmem with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide

/-- In `T_{3,1}`, `3` is a reachable floor from `6`. -/
theorem reachableFloor_three_one_six_three : ReachableFloor (Reachable 3 1) 6 3 := by
  rw [reachableFloor_iff]
  refine ⟨(reachable_iff 3 1 6 3).mpr ⟨by decide, by decide, 1, collatzGen_three_one_six⟩,
    fun z _ hz ↦ ?_⟩
  by_contra hlt
  rw [reachable_iff] at hz
  rcases hz with ⟨hz0, _, k, hk⟩
  have hmem := iterate_collatzGen_three_one_one_two (by omega : z = 1 ∨ z = 2) k
  omega

/-- The extracted predicate rejects `x = 6` for `T_{3,1}` since `3` is an odd reachable floor
other than `1`. -/
theorem not_extractionPred_three_one_six : ¬ extractionPred (Reachable 3 1) 6 := by
  intro h
  rw [extractionPred_iff] at h
  exact absurd (h.2 3 reachableFloor_three_one_six_three (by decide)) (by decide)

/-! ### 4. Decidability Placement of `R` (Section 7, Remark 2) -/

private lemma two_le_of_add_eq_pow {q d s : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d) (hpow : q + d = 2 ^ s) :
    2 ≤ s := by
  by_contra hlt
  have hs : s = 0 ∨ s = 1 := by omega
  rcases hs with rfl | rfl <;> omega

private lemma iterate_collatzGen_one_add_one {q d s : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (hpow : q + d = 2 ^ s) :
    ∀ t : ℕ, t ≤ s - 1 → (collatzGen q d)^[t + 1] 1 = 2 ^ (s - 1 - t) := by
  have hs : 2 ≤ s := two_le_of_add_eq_pow hq hd hpow
  intro t
  induction t with
  | zero =>
    intro _
    rw [Function.iterate_one, collatzGen_of_odd q d (by decide), mul_one, hpow, Nat.sub_zero]
    have hsp : 2 ^ s = 2 ^ (s - 1) * 2 := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
    rw [hsp, Nat.mul_div_cancel _ (by decide)]
  | succ t ih =>
    intro ht
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hev : Even (2 ^ (s - 1 - t)) := by
      rw [show s - 1 - t = (s - 1 - (t + 1)) + 1 by omega, pow_succ']
      exact even_two_mul (2 ^ (s - 1 - (t + 1)))
    rw [collatzGen_of_even q d hev]
    have hsp : 2 ^ (s - 1 - t) = 2 ^ (s - 1 - (t + 1)) * 2 := by
      conv_lhs => rw [show s - 1 - t = (s - 1 - (t + 1)) + 1 by omega, pow_succ]
    rw [hsp, Nat.mul_div_cancel _ (by decide)]

private lemma iterate_collatzGen_one_cycle {q d s : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (hpow : q + d = 2 ^ s) : (collatzGen q d)^[s] 1 = 1 := by
  have hs : 2 ≤ s := two_le_of_add_eq_pow hq hd hpow
  have h := iterate_collatzGen_one_add_one hq hd hpow (s - 1) le_rfl
  rw [show s - 1 + 1 = s by omega, Nat.sub_self, pow_zero] at h
  exact h

private lemma exists_lt_of_iterate_collatzGen_one {q d s : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (hpow : q + d = 2 ^ s) (m : ℕ) :
    ∃ r : ℕ, r < s ∧ (collatzGen q d)^[r] 1 = (collatzGen q d)^[m] 1 := by
  have hs : 0 < s := by have := two_le_of_add_eq_pow hq hd hpow; omega
  have hcyc := iterate_collatzGen_one_cycle hq hd hpow
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < s
    · exact ⟨m, hm, rfl⟩
    · obtain ⟨r, hr, hreq⟩ := ih (m - s) (by omega)
      refine ⟨r, hr, ?_⟩
      conv_rhs => rw [show m = (m - s) + s by omega, Function.iterate_add_apply, hcyc]
      exact hreq

/-- On any input `x > 0` reaching `1` in `K` steps under `T_{q,d}` with `q + d = 2 ^ s`,
reachability `Reachable q d x z` is bounded by `K + s` iterates. -/
theorem reachable_eq_exists_bounded_of_iterate_eq_one {q d s x z K : ℕ}
    (hq : 3 ≤ q) (hd : 1 ≤ d) (hpow : q + d = 2 ^ s)
    (hK : (collatzGen q d)^[K] x = 1) (hx : 0 < x) :
    Reachable q d x z ↔ 0 < z ∧ ∃ i : ℕ, i < K + s ∧ (collatzGen q d)^[i] x = z := by
  rw [reachable_iff]
  constructor
  · rintro ⟨_, hz, k, hk⟩
    refine ⟨hz, ?_⟩
    by_cases hkK : k < K
    · exact ⟨k, by omega, hk⟩
    · obtain ⟨r, hr, hreq⟩ := exists_lt_of_iterate_collatzGen_one hq hd hpow (k - K)
      refine ⟨r + K, by omega, ?_⟩
      calc (collatzGen q d)^[r + K] x
          = (collatzGen q d)^[r] ((collatzGen q d)^[K] x) := Function.iterate_add_apply _ _ _ _
        _ = (collatzGen q d)^[r] 1 := by rw [hK]
        _ = (collatzGen q d)^[k - K] 1 := hreq
        _ = (collatzGen q d)^[k - K] ((collatzGen q d)^[K] x) := by rw [hK]
        _ = (collatzGen q d)^[k - K + K] x := (Function.iterate_add_apply _ _ _ _).symm
        _ = z := by rw [show k - K + K = k by omega, hk]
  · rintro ⟨hz, i, _, hi⟩
    exact ⟨hx, hz, i, hi⟩

/-- Computable single-step semidecision predicate for `Reachable q d x z` at iterate `k`. -/
def decideReachableStep (q d x z k : ℕ) : Bool :=
  decide (0 < x ∧ 0 < z ∧ (collatzGen q d)^[k] x = z)

/-- Definitional unfolding of `decideReachableStep`. -/
theorem decideReachableStep_def (q d x z k : ℕ) :
    decideReachableStep q d x z k = decide (0 < x ∧ 0 < z ∧ (collatzGen q d)^[k] x = z) := by
  rfl

@[simp]
theorem decideReachableStep_eq_true_iff (q d x z k : ℕ) :
    decideReachableStep q d x z k = true ↔ 0 < x ∧ 0 < z ∧ (collatzGen q d)^[k] x = z := by
  rw [decideReachableStep_def, decide_eq_true_eq]

/-- `Reachable q d x z` is computably enumerable via `decideReachableStep`. -/
theorem reachable_iff_exists_decideReachableStep (q d x z : ℕ) :
    Reachable q d x z ↔ ∃ k : ℕ, decideReachableStep q d x z k = true := by
  simp only [reachable_iff, decideReachableStep_eq_true_iff]
  exact ⟨fun ⟨hx, hz, k, hk⟩ ↦ ⟨k, hx, hz, hk⟩, fun ⟨k, hx, hz, hk⟩ ↦ ⟨hx, hz, k, hk⟩⟩

/-- Bounded computable decider checking whether `z` appears in the first `B` iterates of `x`. -/
def decideReachableOfBound (q d x z B : ℕ) : Bool :=
  (List.range B).any fun i ↦ decide ((collatzGen q d)^[i] x = z)

/-- Definitional unfolding of `decideReachableOfBound`. -/
theorem decideReachableOfBound_def (q d x z B : ℕ) :
    decideReachableOfBound q d x z B =
      (List.range B).any fun i ↦ decide ((collatzGen q d)^[i] x = z) := by
  rfl

@[simp]
theorem decideReachableOfBound_eq_true_iff (q d x z B : ℕ) :
    decideReachableOfBound q d x z B = true ↔ ∃ i : ℕ, i < B ∧ (collatzGen q d)^[i] x = z := by
  rw [decideReachableOfBound_def, List.any_eq_true]
  simp only [List.mem_range, decide_eq_true_eq]

/-- When `x > 0` reaches `1` in `K` steps and `q + d = 2 ^ s`,
`decideReachableOfBound q d x z (K + s)` decides `Reachable q d x z` for `z > 0`. -/
theorem decideReachableOfBound_eq_true_iff_reachable {q d s x z K : ℕ}
    (hq : 3 ≤ q) (hd : 1 ≤ d) (hpow : q + d = 2 ^ s)
    (hK : (collatzGen q d)^[K] x = 1) (hx : 0 < x) (hz : 0 < z) :
    decideReachableOfBound q d x z (K + s) = true ↔ Reachable q d x z := by
  rw [decideReachableOfBound_eq_true_iff,
    reachable_eq_exists_bounded_of_iterate_eq_one hq hd hpow hK hx]
  exact ⟨fun h ↦ ⟨hz, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Constructive `Decidable` witness for `Reachable q d x z` on orbits reaching `1` in `K` steps. -/
def decidableReachableOfIterate {q d s x z K : ℕ}
    (hq : 3 ≤ q) (hd : 1 ≤ d) (hpow : q + d = 2 ^ s)
    (hK : (collatzGen q d)^[K] x = 1) (hx : 0 < x) : Decidable (Reachable q d x z) :=
  if hz : 0 < z then
    decidable_of_iff (decideReachableOfBound q d x z (K + s) = true)
      (decideReachableOfBound_eq_true_iff_reachable hq hd hpow hK hx hz)
  else
    isFalse fun h ↦ hz ((reachable_iff q d x z).mp h).2.1

end Papers.arxiv_2602_06066
