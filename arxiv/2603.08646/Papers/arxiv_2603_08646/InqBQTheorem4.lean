module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Kontinen, Ivano Ciardelli, "On the
   Expressive Power of Inquisitive Team Logic and Inquisitive First-Order Logic",
   arXiv:2603.08646, https://arxiv.org/abs/2603.08646, DOI:
   https://doi.org/10.4204/EPTCS.447.31. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08646.InqBQ

/-!
# Proposition 5, Multi-Sorted Ehrenfeucht–Fraïssé Equivalence, and Theorem 4 for `InqBQ`

This module formalizes the second half of Section 4 of Kontinen and
Ciardelli (`arXiv:2603.08646`, lines 451–485):

1. **Proposition 5 (finiteness over full models)**: over the two-constant signature `abLang`,
   the state-induced binary relation `InqBQModel.stateRel`, fullness `InqBQModel.IsFull`, the
   closed `InqBQ` sentence `phiAB`, the four sub-state characterizations, and
   `prop5_fullModel_finiteness` (`InqBQSatisfies M g₀ phiAB ↔ Finite M.D` for full `M`).
2. **Multi-sorted quantifier rank & finite vs infinite full models**: `msQuantifierRank` on
   `MSBoundedFormula`, the full models `modelK k` (`W = Fin k × Fin k`, `D = Fin k`) and
   `modelNat` (`W = ℕ × ℕ`, `D = ℕ`).
3. **Bound counterexample (`k = q^2` at `q = 1`)**: `sigmaEqAB` (`∀ w : world, a*(w) = b*(w)`) has
   quantifier rank `1`, holds in `(modelK 1).carrier`, and fails in `modelNat.carrier`,
   refuting the paper's `k = q^2` bound claim (`erratum_q_one_k_one_counterexample`).
4. **Repaired Ehrenfeucht–Fraïssé lemma and Theorem 4**: for every `q`, any `k ≥ max 1 (2 * q)`
   ensures `(modelK k).carrier` and `modelNat.carrier` agree on all
   `(twoSortedLang abLang).MSSentence`s of quantifier rank `≤ q`, yielding
   `theorem4_inqbq_not_twoSortedFO` under standard Lean axioms.

## Main declarations

- `ABConst`, `abLang`, `InqBQVar`, `InqBQModel.stateRel`, `InqBQModel.IsFull`, `phiAB`,
  `prop5_fullModel_finiteness`.
- `msQuantifierRank`, `modelK`, `modelNat`, `sigmaEqAB`, `erratum_q_one_k_one_counterexample`.
- `ModelKVarsMatch`, `realize_modelK_iff_modelNat`, `modelK_elemEquiv_upTo_rank`,
  `modelK_max_elemEquiv_upTo_rank`, `theorem4_inqbq_not_twoSortedFO`,
  `theorem4_exists_inqbq_sentence_not_twoSortedFO`.

## Source correspondence

Corresponds to `Kontinen_Ciardelli.tex`, Section 4, lines 451–485:
- Proposition 5 (lines 451–468): `ABConst`, `abLang`, `InqBQVar`, `InqBQModel.stateRel`,
  `InqBQModel.IsFull`, `phiAB`, `inqBQSupports_depAB_iff`, `inqBQSupports_depBA_iff`,
  `not_inqBQSupports_exNeA_iff`, `inqBQSupports_exNeB_iff`, `prop5_fullModel_finiteness`.
- Theorem 4 (lines 473–481): `msQuantifierRank`, `modelK`, `modelNat`,
  `modelK_elemEquiv_upTo_rank`, `theorem4_inqbq_not_twoSortedFO`.

## Formalization Notes

- In `Kontinen_Ciardelli.tex`, Section 4 (lines 475–480), the proof of Theorem 4 sets `k = q^2`
  and claims that within `q` moves Spoiler picks elements of `ℕ² ∪ ℕ` corresponding to at most
  `q^2` natural numbers. For `q = 1`, `k = 1^2 = 1` fails: Spoiler can pick one world
  `w = (0, 1) ∈ ℕ²`, using two distinct coordinates `0 ≠ 1`, so the rank-1 sentence
  `∀ w : world, a*(w) = b*(w)` holds in `M_{K_1}^*` and fails in `M_ℕ^*`
  (`erratum_q_one_k_one_counterexample`). At `q = 0`, `k = 0^2 = 0` also violates nonemptiness
  of `W` and `D`. The sharp sufficient bound for all `q : ℕ` is `k ≥ max 1 (2 * q)`
  (`modelK_elemEquiv_upTo_rank`).
-/

@[expose] public section

namespace Papers.arxiv_2603_08646

open FirstOrder FirstOrder.Language FirstOrder.MSLanguage

universe u v w w₁

/-! ### 1. Full Models and Finiteness -/

/-- The two constant symbols `a` and `b` of signature `abLang`. -/
inductive ABConst : Type
  | a
  | b
  deriving DecidableEq

/-- Signature `Σ = {a, b}` with two constant symbols and no relation or positive-arity function
symbols. -/
def abLang : Language.{0, 0} where
  Functions
    | 0 => ABConst
    | _ + 1 => Empty
  Relations _ := Empty

/-- Four-variable index type `{x, y, z, u}` used in the `InqBQ` finiteness formula `phiAB`. -/
inductive InqBQVar : Type
  | x
  | y
  | z
  | u
  deriving DecidableEq

/-- Constant symbol `a` typed at `abLang.Functions 0`. -/
def abFnA : abLang.Functions 0 := ABConst.a

/-- Constant symbol `b` typed at `abLang.Functions 0`. -/
def abFnB : abLang.Functions 0 := ABConst.b

/-- Constant term `a` in `abLang`. -/
def abTermA {V : Type w} : abLang.Term V := .func (l := 0) abFnA Fin.elim0

/-- Constant term `b` in `abLang`. -/
def abTermB {V : Type w} : abLang.Term V := .func (l := 0) abFnB Fin.elim0

/-- World-dependent interpretation of constant `a` at world `w`. -/
def InqBQModel.valA (M : InqBQModel.{0, 0, w₁} abLang) (w : M.W) : M.D :=
  @Structure.funMap abLang M.D (M.interp w) 0 abFnA Fin.elim0

/-- World-dependent interpretation of constant `b` at world `w`. -/
def InqBQModel.valB (M : InqBQModel.{0, 0, w₁} abLang) (w : M.W) : M.D :=
  @Structure.funMap abLang M.D (M.interp w) 0 abFnB Fin.elim0

@[simp, grind =] lemma inqBQTermRealize_abTermA {V : Type w}
    (M : InqBQModel.{0, 0, w₁} abLang) (w : M.W) (g : V → M.D) :
    inqBQTermRealize M w g abTermA = M.valA w := by
  simp only [abTermA, inqBQTermRealize_func, InqBQModel.valA]
  congr 1; funext i; exact i.elim0

@[simp, grind =] lemma inqBQTermRealize_abTermB {V : Type w}
    (M : InqBQModel.{0, 0, w₁} abLang) (w : M.W) (g : V → M.D) :
    inqBQTermRealize M w g abTermB = M.valB w := by
  simp only [abTermB, inqBQTermRealize_func, InqBQModel.valB]
  congr 1; funext i; exact i.elim0

/-- Binary relation `R_s = {(a_w, b_w) | w ∈ s}` on `M.D` associated to a state `s ⊆ M.W`. -/
def InqBQModel.stateRel (M : InqBQModel.{0, 0, w₁} abLang) (s : Set M.W) :
    Set (M.D × M.D) :=
  { p | ∃ w ∈ s, M.valA w = p.1 ∧ M.valB w = p.2 }

@[simp, grind =] lemma InqBQModel.mem_stateRel_iff (M : InqBQModel.{0, 0, w₁} abLang)
    (s : Set M.W) (p : M.D × M.D) :
    p ∈ M.stateRel s ↔ ∃ w ∈ s, M.valA w = p.1 ∧ M.valB w = p.2 := Iff.rfl

/-- An `abLang`-information model `M` is full if `R_W = D × D`, i.e., every pair `(x, y)` is
realized as `(a_w, b_w)` at some world `w : M.W`. -/
def InqBQModel.IsFull (M : InqBQModel.{0, 0, w₁} abLang) : Prop :=
  M.stateRel Set.univ = Set.univ

lemma InqBQModel.isFull_iff (M : InqBQModel.{0, 0, w₁} abLang) :
    M.IsFull ↔ ∀ x y : M.D, ∃ w : M.W, M.valA w = x ∧ M.valB w = y := by
  simp only [IsFull, Set.eq_univ_iff_forall, mem_stateRel_iff, Set.mem_univ, true_and,
    Prod.forall]

/-- The `InqBQ` sentence `φ(a, b) := (=(a, b) ∧ =(b, a) ∧ ∃i z (z ≠ b)) → ∃i u (u ≠ a)`. -/
def phiAB : InqBTFormula abLang InqBQVar :=
  .imp (.and (inqBQDepTerm abTermA abTermB .x)
    (.and (inqBQDepTerm abTermB abTermA .x)
      (.exInq .z (.neg (.atom (.equal (.var .z) abTermB))))))
    (.exInq .u (.neg (.atom (.equal (.var .u) abTermA))))

private lemma freeVars_abTermA : termVars (abTermA (V := InqBQVar)) = ∅ := by
  rw [abTermA, termVars_func]; simp

private lemma freeVars_abTermB : termVars (abTermB (V := InqBQVar)) = ∅ := by
  rw [abTermB, termVars_func]; simp

/-- `phiAB` is a closed sentence (`phiAB.freeVars = ∅`). -/
theorem phiAB_freeVars : phiAB.freeVars = ∅ := by
  have hdepA : (inqBQDepTerm (V := InqBQVar) abTermA abTermB .x).freeVars = ∅ := by
    change (InqBTFormula.imp
      (.allConst InqBQVar.x (.orI (.atom (.equal (.var InqBQVar.x) abTermA))
        (.imp (.atom (.equal (.var InqBQVar.x) abTermA)) .bot)))
      (.allConst InqBQVar.x (.orI (.atom (.equal (.var InqBQVar.x) abTermB))
        (.imp (.atom (.equal (.var InqBQVar.x) abTermB)) .bot)))).freeVars = ∅
    simp [freeVars_abTermA, freeVars_abTermB]
  have hdepB : (inqBQDepTerm (V := InqBQVar) abTermB abTermA .x).freeVars = ∅ := by
    change (InqBTFormula.imp
      (.allConst InqBQVar.x (.orI (.atom (.equal (.var InqBQVar.x) abTermB))
        (.imp (.atom (.equal (.var InqBQVar.x) abTermB)) .bot)))
      (.allConst InqBQVar.x (.orI (.atom (.equal (.var InqBQVar.x) abTermA))
        (.imp (.atom (.equal (.var InqBQVar.x) abTermA)) .bot)))).freeVars = ∅
    simp [freeVars_abTermA, freeVars_abTermB]
  have hExB :
      (InqBTFormula.exInq InqBQVar.z
        (.neg (.atom (.equal (.var InqBQVar.z) abTermB)))).freeVars = ∅ := by
    change (InqBTFormula.exInq InqBQVar.z
      (.imp (.atom (.equal (.var InqBQVar.z) abTermB)) .bot)).freeVars = ∅
    simp [freeVars_abTermB]
  have hExA :
      (InqBTFormula.exInq InqBQVar.u
        (.neg (.atom (.equal (.var InqBQVar.u) abTermA)))).freeVars = ∅ := by
    change (InqBTFormula.exInq InqBQVar.u
      (.imp (.atom (.equal (.var InqBQVar.u) abTermA)) .bot)).freeVars = ∅
    simp [freeVars_abTermA]
  change (InqBTFormula.imp (.and (inqBQDepTerm abTermA abTermB InqBQVar.x)
    (.and (inqBQDepTerm abTermB abTermA InqBQVar.x)
      (.exInq InqBQVar.z (.neg (.atom (.equal (.var InqBQVar.z) abTermB))))))
    (.exInq InqBQVar.u (.neg (.atom (.equal (.var InqBQVar.u) abTermA))))).freeVars = ∅
  simp only [InqBTFormula.freeVars_imp, InqBTFormula.freeVars_and, hdepA, hdepB, hExB, hExA,
    Set.union_self]

/-- Sub-state characterization: `M, s ⊨ =(a, b)` iff `R_s` is functional. -/
theorem inqBQSupports_depAB_iff (M : InqBQModel.{0, 0, w₁} abLang) (s : Set M.W)
    (g : InqBQVar → M.D) :
    InqBQSupports M s g (inqBQDepTerm abTermA abTermB .x) ↔
      ∀ x y₁ y₂ : M.D, (x, y₁) ∈ M.stateRel s → (x, y₂) ∈ M.stateRel s → y₁ = y₂ := by
  have hxA : InqBQVar.x ∉ termVars (abTermA (V := InqBQVar)) := by simp [freeVars_abTermA]
  have hxB : InqBQVar.x ∉ termVars (abTermB (V := InqBQVar)) := by simp [freeVars_abTermB]
  rw [inqBQSupports_depTerm_iff M s g abTermA abTermB hxA hxB]
  simp only [inqBQTermRealize_abTermA, inqBQTermRealize_abTermB, InqBQModel.mem_stateRel_iff]
  constructor
  · rintro h x y₁ y₂ ⟨w₁, hw₁, rfl, rfl⟩ ⟨w₂, hw₂, hwa, rfl⟩
    exact h w₁ hw₁ w₂ hw₂ hwa.symm
  · intro h w₁ hw₁ w₂ hw₂ hwa
    exact h (M.valA w₁) (M.valB w₁) (M.valB w₂) ⟨w₁, hw₁, rfl, rfl⟩ ⟨w₂, hw₂, hwa.symm, rfl⟩

/-- Sub-state characterization: `M, s ⊨ =(b, a)` iff `R_s` is injective. -/
theorem inqBQSupports_depBA_iff (M : InqBQModel.{0, 0, w₁} abLang) (s : Set M.W)
    (g : InqBQVar → M.D) :
    InqBQSupports M s g (inqBQDepTerm abTermB abTermA .x) ↔
      ∀ x₁ x₂ y : M.D, (x₁, y) ∈ M.stateRel s → (x₂, y) ∈ M.stateRel s → x₁ = x₂ := by
  have hxA : InqBQVar.x ∉ termVars (abTermA (V := InqBQVar)) := by simp [freeVars_abTermA]
  have hxB : InqBQVar.x ∉ termVars (abTermB (V := InqBQVar)) := by simp [freeVars_abTermB]
  rw [inqBQSupports_depTerm_iff M s g abTermB abTermA hxB hxA]
  simp only [inqBQTermRealize_abTermA, inqBQTermRealize_abTermB, InqBQModel.mem_stateRel_iff]
  constructor
  · rintro h x₁ x₂ y ⟨w₁, hw₁, rfl, rfl⟩ ⟨w₂, hw₂, rfl, hwb⟩
    exact h w₁ hw₁ w₂ hw₂ hwb.symm
  · intro h w₁ hw₁ w₂ hw₂ hwb
    exact h (M.valA w₁) (M.valA w₂) (M.valB w₁) ⟨w₁, hw₁, rfl, rfl⟩ ⟨w₂, hw₂, rfl, hwb.symm⟩

private lemma inqBQSupports_ne_var_const_iff (M : InqBQModel.{0, 0, w₁} abLang)
    (s : Set M.W) (g : InqBQVar → M.D) (v : InqBQVar) (t : abLang.Term InqBQVar)
    (hv : v ∉ termVars t) :
    InqBQSupports M s g (.exInq v (.neg (.atom (.equal (.var v) t)))) ↔
      ∃ d : M.D, ∀ w ∈ s, d ≠ inqBQTermRealize M w g t := by
  change (∃ d : M.D, InqBQSupports M s (Function.update g v d)
    (.imp (.atom (.equal (.var v) t)) .bot)) ↔ _
  simp only [inqBQSupports_imp, inqBQSupports_atom_equal, inqBQSupports_bot,
    inqBQTermRealize_var, Function.update_self]
  refine exists_congr fun d ↦ ?_
  have hcongr : ∀ w : M.W,
      inqBQTermRealize M w (Function.update g v d) t = inqBQTermRealize M w g t := fun w ↦
    inqBQTermRealize_congr M w t fun y' hy' ↦
      Function.update_of_ne (fun h : y' = v ↦ hv (h ▸ hy')) d g
  simp only [hcongr]
  constructor
  · intro h w hw hdt
    exact Set.singleton_ne_empty w (h {w} (Set.singleton_subset_iff.mpr hw) fun w' hw' ↦
      (Set.mem_singleton_iff.mp hw').symm ▸ hdt)
  · intro h t₀ hts ht₀
    exact Set.eq_empty_of_forall_notMem fun w hw ↦ h w (hts hw) (ht₀ w hw)

/-- Sub-state characterization: `M, s ⊭ ∃i u (u ≠ a)` iff `dom(R_s) = D`. -/
theorem not_inqBQSupports_exNeA_iff (M : InqBQModel.{0, 0, w₁} abLang) (s : Set M.W)
    (g : InqBQVar → M.D) :
    ¬ InqBQSupports M s g (.exInq .u (.neg (.atom (.equal (.var .u) abTermA)))) ↔
      ∀ x : M.D, ∃ y : M.D, (x, y) ∈ M.stateRel s := by
  have hu : InqBQVar.u ∉ termVars (abTermA (V := InqBQVar)) := by simp [freeVars_abTermA]
  rw [inqBQSupports_ne_var_const_iff M s g .u abTermA hu]
  simp only [inqBQTermRealize_abTermA, InqBQModel.mem_stateRel_iff, not_exists, not_forall,
    Classical.not_not]
  exact ⟨fun h x ↦ let ⟨w, hw, hwx⟩ := h x; ⟨M.valB w, w, hw, hwx.symm, rfl⟩,
    fun h x ↦ let ⟨_, w, hw, hwx, _⟩ := h x; ⟨w, hw, hwx.symm⟩⟩

/-- Sub-state characterization: `M, s ⊨ ∃i z (z ≠ b)` iff `ran(R_s) ≠ D`. -/
theorem inqBQSupports_exNeB_iff (M : InqBQModel.{0, 0, w₁} abLang) (s : Set M.W)
    (g : InqBQVar → M.D) :
    InqBQSupports M s g (.exInq .z (.neg (.atom (.equal (.var .z) abTermB)))) ↔
      ∃ y : M.D, ∀ x : M.D, (x, y) ∉ M.stateRel s := by
  have hz : InqBQVar.z ∉ termVars (abTermB (V := InqBQVar)) := by simp [freeVars_abTermB]
  rw [inqBQSupports_ne_var_const_iff M s g .z abTermB hz]
  simp only [inqBQTermRealize_abTermB, InqBQModel.mem_stateRel_iff]
  refine exists_congr fun y ↦ ⟨fun h x ⟨w, hw, _, hwy⟩ ↦ h w hw hwy.symm,
    fun h w hw hyw ↦ h (M.valA w) ⟨w, hw, rfl, hyw.symm⟩⟩

private lemma infinite_iff_exists_inj_not_surj {α : Type w₁} :
    Infinite α ↔ ∃ f : α → α, Function.Injective f ∧ ¬ Function.Surjective f := by
  constructor
  · intro _
    let e : ℕ ↪ α := Infinite.natEmbedding α
    classical
    let f : α → α := fun a ↦ if h : ∃ n, e n = a then e (h.choose + 1) else a
    refine ⟨f, ?_, ?_⟩
    · intro a₁ a₂ hfa
      by_cases h₁ : ∃ n, e n = a₁ <;> by_cases h₂ : ∃ n, e n = a₂
      · dsimp only [f] at hfa
        rw [dite_eq_left_of_eq_true (eq_true h₁), dite_eq_left_of_eq_true (eq_true h₂)] at hfa
        have hn : h₁.choose = h₂.choose := Nat.succ.inj (e.injective hfa)
        rw [← h₁.choose_spec, ← h₂.choose_spec, hn]
      · dsimp only [f] at hfa
        rw [dite_eq_left_of_eq_true (eq_true h₁), dite_eq_right_of_eq_false (eq_false h₂)] at hfa
        exact False.elim (h₂ ⟨h₁.choose + 1, hfa⟩)
      · dsimp only [f] at hfa
        rw [dite_eq_right_of_eq_false (eq_false h₁), dite_eq_left_of_eq_true (eq_true h₂)] at hfa
        exact False.elim (h₁ ⟨h₂.choose + 1, hfa.symm⟩)
      · dsimp only [f] at hfa
        rwa [dite_eq_right_of_eq_false (eq_false h₁),
          dite_eq_right_of_eq_false (eq_false h₂)] at hfa
    · intro hSurj
      rcases hSurj (e 0) with ⟨a, ha⟩
      by_cases h : ∃ n, e n = a
      · dsimp only [f] at ha
        rw [dite_eq_left_of_eq_true (eq_true h)] at ha
        exact Nat.succ_ne_zero h.choose (e.injective ha)
      · dsimp only [f] at ha
        rw [dite_eq_right_of_eq_false (eq_false h)] at ha
        exact h ⟨0, ha.symm⟩
  · rintro ⟨f, hfInj, hfNotSurj⟩
    exact ⟨fun _ ↦ hfNotSurj (Finite.injective_iff_surjective.mp hfInj)⟩

/-- Over full information models `M`, the sentence `phiAB` characterizes finiteness of the
individual domain `M.D`. -/
theorem prop5_fullModel_finiteness {M : InqBQModel.{0, 0, w₁} abLang} (hFull : M.IsFull)
    (g₀ : InqBQVar → M.D) :
    InqBQSatisfies M g₀ phiAB ↔ Finite M.D := by
  classical
  have hnot : ¬ InqBQSatisfies M g₀ phiAB ↔ Infinite M.D := by
    rw [infinite_iff_exists_inj_not_surj]
    change ¬ (∀ s ⊆ Set.univ, InqBQSupports M s g₀ _ → InqBQSupports M s g₀ _) ↔ _
    simp only [Set.subset_univ, true_implies, inqBQSupports_and, not_forall]
    constructor
    · rintro ⟨s, ⟨hAB, hBA, hExB⟩, hNotExA⟩
      rw [inqBQSupports_depAB_iff] at hAB
      rw [inqBQSupports_depBA_iff] at hBA
      rw [inqBQSupports_exNeB_iff] at hExB
      rw [not_inqBQSupports_exNeA_iff] at hNotExA
      let f : M.D → M.D := fun x ↦ (hNotExA x).choose
      have hfRel : ∀ x, (x, f x) ∈ M.stateRel s := fun x ↦ (hNotExA x).choose_spec
      refine ⟨f, fun x₁ x₂ hx ↦ hBA x₁ x₂ (f x₂) (hx ▸ hfRel x₁) (hfRel x₂), fun hSurj ↦ ?_⟩
      rcases hExB with ⟨y, hy⟩; rcases hSurj y with ⟨x, hfx⟩; exact hy x (hfx ▸ hfRel x)
    · rintro ⟨f, hfInj, hfNotSurj⟩
      let s : Set M.W := { w : M.W | f (M.valA w) = M.valB w }
      have hRel : M.stateRel s = { p : M.D × M.D | f p.1 = p.2 } := by
        ext ⟨x, y⟩
        simp only [InqBQModel.mem_stateRel_iff, s, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, hfw, hwa, hwb⟩; exact hwa ▸ hwb ▸ hfw
        · intro hfx
          rcases (M.isFull_iff.mp hFull) x y with ⟨w, hwa, hwb⟩
          exact ⟨w, by simpa [hwa, hwb] using hfx, hwa, hwb⟩
      refine ⟨s, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [inqBQSupports_depAB_iff, hRel]; exact fun _ _ _ h₁ h₂ ↦ h₁.symm.trans h₂
      · rw [inqBQSupports_depBA_iff, hRel]; exact fun _ _ _ h₁ h₂ ↦ hfInj (h₁.trans h₂.symm)
      · rw [inqBQSupports_exNeB_iff, hRel]
        by_contra hAll; push Not at hAll; exact hfNotSurj hAll
      · rw [not_inqBQSupports_exNeA_iff, hRel]; exact fun x ↦ ⟨f x, rfl⟩
  rw [← not_not (a := InqBQSatisfies M g₀ phiAB), ← not_infinite_iff_finite]
  exact not_congr hnot

/-! ### 2. Multi-Sorted Quantifier Rank, `modelK`, `modelNat`, and Counterexample -/

/-- Finitary quantifier rank of a multi-sorted bounded formula: `0` on atoms and `⊥`, `max` on
implications, and `+ 1` under universal quantification. -/
def msQuantifierRank {S : Type u} {L : FirstOrder.MSLanguage.{v, w, u} S} {α : S → Type w₁} :
    ∀ {Γ : List S}, L.MSBoundedFormula α Γ → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ₁ φ₂ => max (msQuantifierRank φ₁) (msQuantifierRank φ₂)
  | _, .all _ φ => msQuantifierRank φ + 1

section QuantifierRankAPI
variable {S : Type u} {L : FirstOrder.MSLanguage.{v, w, u} S} {α : S → Type w₁} {Γ : List S}

@[simp, grind =] lemma msQuantifierRank_falsum :
    msQuantifierRank (.falsum : L.MSBoundedFormula α Γ) = 0 := rfl
@[simp, grind =] lemma msQuantifierRank_bot :
    msQuantifierRank (⊥ : L.MSBoundedFormula α Γ) = 0 := rfl
@[simp, grind =] lemma msQuantifierRank_equal {s : S}
    (t₁ t₂ : L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s) :
    msQuantifierRank (.equal t₁ t₂ : L.MSBoundedFormula α Γ) = 0 := rfl
@[simp, grind =] lemma msQuantifierRank_rel {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
    (ts : ∀ i, L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) (σ i)) :
    msQuantifierRank (.rel R ts : L.MSBoundedFormula α Γ) = 0 := rfl
@[simp, grind =] lemma msQuantifierRank_imp (φ₁ φ₂ : L.MSBoundedFormula α Γ) :
    msQuantifierRank (.imp φ₁ φ₂) = max (msQuantifierRank φ₁) (msQuantifierRank φ₂) := rfl
@[simp, grind =] lemma msQuantifierRank_all (s : S) (φ : L.MSBoundedFormula α (s :: Γ)) :
    msQuantifierRank (φ.all s) = msQuantifierRank φ + 1 := rfl
@[simp, grind =] lemma msQuantifierRank_not (φ : L.MSBoundedFormula α Γ) :
    msQuantifierRank (∼φ) = msQuantifierRank φ := by
  change msQuantifierRank (φ.imp ⊥) = _
  rw [msQuantifierRank_imp, msQuantifierRank_bot, Nat.max_zero]
@[simp, grind =] lemma msQuantifierRank_top :
    msQuantifierRank (⊤ : L.MSBoundedFormula α Γ) = 0 := by
  change msQuantifierRank (∼(⊥ : L.MSBoundedFormula α Γ)) = 0
  rw [msQuantifierRank_not, msQuantifierRank_bot]
@[simp, grind =] lemma msQuantifierRank_inf (φ₁ φ₂ : L.MSBoundedFormula α Γ) :
    msQuantifierRank (φ₁ ⊓ φ₂) = max (msQuantifierRank φ₁) (msQuantifierRank φ₂) := by
  change msQuantifierRank (∼(φ₁.imp (∼φ₂))) = _
  rw [msQuantifierRank_not, msQuantifierRank_imp, msQuantifierRank_not]
@[simp, grind =] lemma msQuantifierRank_sup (φ₁ φ₂ : L.MSBoundedFormula α Γ) :
    msQuantifierRank (φ₁ ⊔ φ₂) = max (msQuantifierRank φ₁) (msQuantifierRank φ₂) := by
  change msQuantifierRank ((∼φ₁).imp φ₂) = _; rw [msQuantifierRank_imp, msQuantifierRank_not]
@[simp, grind =] lemma msQuantifierRank_ex (s : S) (φ : L.MSBoundedFormula α (s :: Γ)) :
    msQuantifierRank (φ.ex s) = msQuantifierRank φ + 1 := by
  change msQuantifierRank (∼((∼φ).all s)) = _
  rw [msQuantifierRank_not, msQuantifierRank_all, msQuantifierRank_not]
end QuantifierRankAPI

/-- Full finite information model `M_K = (K × K, K, I_K)` for `K = Fin k` (`k ≥ 1`). -/
def modelK (k : ℕ) [NeZero k] : InqBQModel.{0, 0, 0} abLang where
  W := Fin k × Fin k
  D := Fin k
  nonemptyW := ⟨(0, 0)⟩
  nonemptyD := ⟨0⟩
  interp w :=
    { funMap := fun {n} f _ ↦
        match n with
        | 0 => match f with | .a => w.1 | .b => w.2
        | _ + 1 => Empty.elim f
      RelMap := fun {_} r _ ↦ Empty.elim r }

/-- Full infinite information model `M_ℕ = (ℕ × ℕ, ℕ, I_ℕ)`. -/
def modelNat : InqBQModel.{0, 0, 0} abLang where
  W := ℕ × ℕ
  D := ℕ
  nonemptyW := ⟨(0, 0)⟩
  nonemptyD := ⟨0⟩
  interp w :=
    { funMap := fun {n} f _ ↦
        match n with
        | 0 => match f with | .a => w.1 | .b => w.2
        | _ + 1 => Empty.elim f
      RelMap := fun {_} r _ ↦ Empty.elim r }

@[simp, grind =] lemma modelK_valA (k : ℕ) [NeZero k] (w : Fin k × Fin k) :
    (modelK k).valA w = w.1 := rfl
@[simp, grind =] lemma modelK_valB (k : ℕ) [NeZero k] (w : Fin k × Fin k) :
    (modelK k).valB w = w.2 := rfl
@[simp, grind =] lemma modelNat_valA (w : ℕ × ℕ) : modelNat.valA w = w.1 := rfl
@[simp, grind =] lemma modelNat_valB (w : ℕ × ℕ) : modelNat.valB w = w.2 := rfl

/-- `modelK k` is a full model for every `k ≥ 1`. -/
theorem modelK_isFull (k : ℕ) [NeZero k] : (modelK k).IsFull := by
  rw [InqBQModel.isFull_iff]; exact fun x y ↦ ⟨(x, y), rfl, rfl⟩

/-- `modelNat` is a full model. -/
theorem modelNat_isFull : modelNat.IsFull := by
  rw [InqBQModel.isFull_iff]; exact fun x y ↦ ⟨(x, y), rfl, rfl⟩

/-- `modelK k` satisfies `phiAB` for every `k ≥ 1`. -/
theorem satisfies_modelK_phiAB (k : ℕ) [NeZero k] (g : InqBQVar → Fin k) :
    InqBQSatisfies (modelK k) g phiAB :=
  (prop5_fullModel_finiteness (modelK_isFull k) g).mpr (inferInstance : Finite (Fin k))

/-- `modelNat` falsifies `phiAB`. -/
theorem not_satisfies_modelNat_phiAB (g : InqBQVar → ℕ) :
    ¬ InqBQSatisfies modelNat g phiAB := by
  rw [prop5_fullModel_finiteness modelNat_isFull g]
  intro hFin
  change Finite ℕ at hFin
  exact not_finite ℕ

/-- The rank-1 two-sorted sentence `∀ w : world, a*(w) = b*(w)`. -/
def sigmaEqAB : (twoSortedLang abLang).MSSentence :=
  MSBoundedFormula.all .world
    (MSBoundedFormula.equal (s := .elem)
      (.func (TwoSortedFunc.lift (L := abLang) (n := 0) ABConst.a) (worldArg1 (.var (.inr .zero))))
      (.func (TwoSortedFunc.lift (L := abLang) (n := 0) ABConst.b)
        (worldArg1 (.var (.inr .zero)))))

/-- `sigmaEqAB` has multi-sorted quantifier rank `1`. -/
theorem msQuantifierRank_sigmaEqAB : msQuantifierRank sigmaEqAB = 1 := rfl

/-- `(modelK 1).carrier` satisfies `sigmaEqAB` because `Fin 1` is a subsingleton. -/
theorem realize_modelK_one_sigmaEqAB : (modelK 1).carrier ⊨ sigmaEqAB := by
  simp only [sigmaEqAB, MSSentence.realize_iff, MSBoundedFormula.realize_all,
    MSBoundedFormula.realize_equal]
  intro w
  exact Subsingleton.elim w.1 w.2

/-- `modelNat.carrier` falsifies `sigmaEqAB` at the world `(0, 1)`. -/
theorem not_realize_modelNat_sigmaEqAB : ¬ (modelNat.carrier ⊨ sigmaEqAB) := by
  simp only [sigmaEqAB, MSSentence.realize_iff, MSBoundedFormula.realize_all,
    MSBoundedFormula.realize_equal]
  intro h
  have h01 := h (0, 1)
  change (0 : ℕ) = 1 at h01
  exact Nat.zero_ne_one h01

/-- Counterexample to the `k = q^2` quantifier-rank bound: at `q = 1`, `k = q^2 = 1` fails to
make `modelK k` and `modelNat` equivalent on rank-1 sentences. -/
theorem erratum_q_one_k_one_counterexample :
    ∃ φ : (twoSortedLang abLang).MSSentence,
      msQuantifierRank φ ≤ 1 ∧ ((modelK (1 ^ 2)).carrier ⊨ φ) ∧ ¬ (modelNat.carrier ⊨ φ) :=
  ⟨sigmaEqAB, le_rfl, realize_modelK_one_sigmaEqAB, not_realize_modelNat_sigmaEqAB⟩

/-! ### 3. Repaired Multi-Sorted Ehrenfeucht–Fraïssé Lemma and Non-Definability -/

/-- Matching invariant relating bound-variable environments in `(modelK k).carrier` and
`modelNat.carrier` via a map `f : ℕ → Fin k` injective on `A : Finset ℕ`. -/
def ModelKVarsMatch {k : ℕ} [NeZero k] (A : Finset ℕ) (f : ℕ → Fin k) {Γ : List InqSort}
    (xsK : ∀ ⦃s⦄, BVar Γ s → (modelK k).carrier s)
    (xsN : ∀ ⦃s⦄, BVar Γ s → modelNat.carrier s) : Prop :=
  (∀ v : BVar Γ .elem, xsN v ∈ A ∧ xsK v = f (xsN v)) ∧
    (∀ w : BVar Γ .world,
      (xsN w).1 ∈ A ∧ (xsN w).2 ∈ A ∧ xsK w = (f (xsN w).1, f (xsN w).2))

private lemma varsMatch_mono {k : ℕ} [NeZero k] {A A' : Finset ℕ} {f f' : ℕ → Fin k}
    (hSub : A ⊆ A') (hExt : ∀ x ∈ A, f' x = f x) {Γ : List InqSort}
    {xsK : ∀ ⦃s⦄, BVar Γ s → (modelK k).carrier s}
    {xsN : ∀ ⦃s⦄, BVar Γ s → modelNat.carrier s}
    (hMatch : ModelKVarsMatch A f xsK xsN) : ModelKVarsMatch A' f' xsK xsN := by
  refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · rcases hMatch.1 v with ⟨hvA, hvf⟩
    exact ⟨hSub hvA, hvf.trans (hExt _ hvA).symm⟩
  · rcases hMatch.2 w with ⟨hw1, hw2, hwf⟩
    exact ⟨hSub hw1, hSub hw2, hwf.trans (Prod.ext (hExt _ hw1).symm (hExt _ hw2).symm)⟩

private lemma varsMatch_cons_elem {k : ℕ} [NeZero k] {A : Finset ℕ} {f : ℕ → Fin k}
    {Γ : List InqSort} {xsK : ∀ ⦃s⦄, BVar Γ s → (modelK k).carrier s}
    {xsN : ∀ ⦃s⦄, BVar Γ s → modelNat.carrier s} (hMatch : ModelKVarsMatch A f xsK xsN)
    {aK : Fin k} {aN : ℕ} (haN : aN ∈ A) (haf : aK = f aN) :
    ModelKVarsMatch A f (BVar.cons (M := (modelK k).carrier) (s₀ := .elem) aK xsK)
      (BVar.cons (M := modelNat.carrier) (s₀ := .elem) aN xsN) :=
  ⟨fun v ↦ match v with | .zero => ⟨haN, haf⟩ | .succ v' => hMatch.1 v',
    fun w ↦ match w with | .succ w' => hMatch.2 w'⟩

private lemma varsMatch_cons_world {k : ℕ} [NeZero k] {A : Finset ℕ} {f : ℕ → Fin k}
    {Γ : List InqSort} {xsK : ∀ ⦃s⦄, BVar Γ s → (modelK k).carrier s}
    {xsN : ∀ ⦃s⦄, BVar Γ s → modelNat.carrier s} (hMatch : ModelKVarsMatch A f xsK xsN)
    {wK : Fin k × Fin k} {wN : ℕ × ℕ} (hw1 : wN.1 ∈ A) (hw2 : wN.2 ∈ A)
    (hwf : wK = (f wN.1, f wN.2)) :
    ModelKVarsMatch A f (BVar.cons (M := (modelK k).carrier) (s₀ := .world) wK xsK)
      (BVar.cons (M := modelNat.carrier) (s₀ := .world) wN xsN) :=
  ⟨fun v ↦ match v with | .succ v' => hMatch.1 v',
    fun w ↦ match w with | .zero => ⟨hw1, hw2, hwf⟩ | .succ w' => hMatch.2 w'⟩

private lemma termRealize_world_match {k : ℕ} [NeZero k] {A : Finset ℕ} {f : ℕ → Fin k}
    {Γ : List InqSort} {xsK : ∀ ⦃s⦄, BVar Γ s → (modelK k).carrier s}
    {xsN : ∀ ⦃s⦄, BVar Γ s → modelNat.carrier s} (hMatch : ModelKVarsMatch A f xsK xsN)
    (t : (twoSortedLang abLang).MSTerm (fun s ↦ (fun _ ↦ Empty) s ⊕ BVar Γ s) .world) :
    let nVal : ℕ × ℕ :=
      t.realize (M := modelNat.carrier) (fun s x ↦ Sum.elim Empty.elim (@xsN s) x)
    nVal.1 ∈ A ∧ nVal.2 ∈ A ∧
      t.realize (M := (modelK k).carrier) (fun s x ↦ Sum.elim Empty.elim (@xsK s) x) =
        (f nVal.1, f nVal.2) := by
  cases t with
  | var x =>
    rcases x with e | v
    · exact Empty.elim e
    · exact hMatch.2 v
  | func fn _ => cases fn

private lemma termRealize_elem_match {k : ℕ} [NeZero k] {A : Finset ℕ} {f : ℕ → Fin k}
    {Γ : List InqSort} {xsK : ∀ ⦃s⦄, BVar Γ s → (modelK k).carrier s}
    {xsN : ∀ ⦃s⦄, BVar Γ s → modelNat.carrier s} (hMatch : ModelKVarsMatch A f xsK xsN)
    (t : (twoSortedLang abLang).MSTerm (fun s ↦ (fun _ ↦ Empty) s ⊕ BVar Γ s) .elem) :
    let nVal : ℕ :=
      t.realize (M := modelNat.carrier) (fun s x ↦ Sum.elim Empty.elim (@xsN s) x)
    nVal ∈ A ∧
      t.realize (M := (modelK k).carrier) (fun s x ↦ Sum.elim Empty.elim (@xsK s) x) = f nVal := by
  cases t with
  | var x =>
    rcases x with e | v
    · exact Empty.elim e
    · exact hMatch.1 v
  | func fn ts =>
    cases fn with
    | lift c =>
      rename_i n'
      cases n' with
      | zero =>
        have hw := termRealize_world_match hMatch (ts 0)
        dsimp only at hw
        cases c with
        | a => exact ⟨hw.1, congrArg Prod.fst hw.2.2⟩
        | b => exact ⟨hw.2.1, congrArg Prod.snd hw.2.2⟩
      | succ _ => exact Empty.elim c

private lemma injOn_update_insert {k : ℕ} {A : Finset ℕ} {f : ℕ → Fin k}
    (hInj : Set.InjOn f (A : Set ℕ)) {xN : ℕ} (hxN : xN ∉ A) {xK : Fin k}
    (hxK : ∀ y ∈ A, f y ≠ xK) :
    Set.InjOn (Function.update f xN xK) ((insert xN A : Finset ℕ) : Set ℕ) := by
  classical
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_insert] at ha hb
  rcases ha with ha' | ha <;> rcases hb with hb' | hb
  · exact ha'.trans hb'.symm
  · have hne : b ≠ xN := fun h ↦ hxN (h ▸ hb)
    rw [ha', Function.update_self, Function.update_of_ne hne] at hab
    exact False.elim (hxK b hb hab.symm)
  · have hne : a ≠ xN := fun h ↦ hxN (h ▸ ha)
    rw [hb', Function.update_self, Function.update_of_ne hne] at hab
    exact False.elim (hxK a ha hab)
  · have ha' : a ≠ xN := fun h ↦ hxN (h ▸ ha)
    have hb' : b ≠ xN := fun h ↦ hxN (h ▸ hb)
    rw [Function.update_of_ne ha', Function.update_of_ne hb'] at hab
    exact hInj ha hb hab

private lemma extendOneForth {k : ℕ} (A : Finset ℕ) (f : ℕ → Fin k)
    (hInj : Set.InjOn f (A : Set ℕ)) (xK : Fin k) :
    ∃ (xN : ℕ) (A' : Finset ℕ) (f' : ℕ → Fin k),
      Set.InjOn f' (A' : Set ℕ) ∧ (∀ y ∈ A, f' y = f y) ∧ A ⊆ A' ∧
        A'.card ≤ A.card + 1 ∧ xN ∈ A' ∧ f' xN = xK := by
  classical
  by_cases hx : ∃ xN ∈ A, f xN = xK
  · rcases hx with ⟨xN, hxA, hfx⟩
    exact ⟨xN, A, f, hInj, fun _ _ ↦ rfl, Finset.Subset.rfl, Nat.le_succ _, hxA, hfx⟩
  · push Not at hx
    obtain ⟨xN, hxN⟩ := Infinite.exists_notMem_finset A
    exact ⟨xN, insert xN A, Function.update f xN xK, injOn_update_insert hInj hxN hx,
      fun y hy ↦ Function.update_of_ne (fun h : y = xN ↦ hxN (h ▸ hy)) xK f,
      Finset.subset_insert xN A, Finset.card_insert_le xN A, Finset.mem_insert_self xN A,
      Function.update_self xN xK f⟩

private lemma extendOneBack {k : ℕ} (A : Finset ℕ) (f : ℕ → Fin k)
    (hInj : Set.InjOn f (A : Set ℕ)) (hk : A.card + 1 ≤ k) (xN : ℕ) :
    ∃ (xK : Fin k) (A' : Finset ℕ) (f' : ℕ → Fin k),
      Set.InjOn f' (A' : Set ℕ) ∧ (∀ y ∈ A, f' y = f y) ∧ A ⊆ A' ∧
        A'.card ≤ A.card + 1 ∧ xN ∈ A' ∧ f' xN = xK := by
  classical
  by_cases hxN : xN ∈ A
  · exact ⟨f xN, A, f, hInj, fun _ _ ↦ rfl, Finset.Subset.rfl, Nat.le_succ _, hxN, rfl⟩
  · have hExK : ∃ xK : Fin k, ∀ y ∈ A, f y ≠ xK := by
      by_contra hAll; push Not at hAll
      have hSub : (Finset.univ : Finset (Fin k)) ⊆ A.image f := fun x _ ↦
        let ⟨y, hy, hfy⟩ := hAll x; hfy ▸ Finset.mem_image_of_mem f hy
      have hCard : k ≤ A.card := (Finset.card_fin k).symm.trans_le
        ((Finset.card_le_card hSub).trans Finset.card_image_le)
      omega
    rcases hExK with ⟨xK, hxK⟩
    exact ⟨xK, insert xN A, Function.update f xN xK, injOn_update_insert hInj hxN hxK,
      fun y hy ↦ Function.update_of_ne (fun h : y = xN ↦ hxN (h ▸ hy)) xK f,
      Finset.subset_insert xN A, Finset.card_insert_le xN A, Finset.mem_insert_self xN A,
      Function.update_self xN xK f⟩

private lemma extendWorldForth {k : ℕ} (A : Finset ℕ) (f : ℕ → Fin k)
    (hInj : Set.InjOn f (A : Set ℕ)) (wK : Fin k × Fin k) :
    ∃ (wN : ℕ × ℕ) (A' : Finset ℕ) (f' : ℕ → Fin k),
      Set.InjOn f' (A' : Set ℕ) ∧ (∀ y ∈ A, f' y = f y) ∧ A ⊆ A' ∧
        A'.card ≤ A.card + 2 ∧ wN.1 ∈ A' ∧ wN.2 ∈ A' ∧ wK = (f' wN.1, f' wN.2) := by
  obtain ⟨x₁, A₁, f₁, hInj₁, hExt₁, hSub₁, _, hx₁A, hfx₁⟩ := extendOneForth A f hInj wK.1
  obtain ⟨x₂, A₂, f₂, hInj₂, hExt₂, hSub₂, _, hx₂A, hfx₂⟩ := extendOneForth A₁ f₁ hInj₁ wK.2
  refine ⟨(x₁, x₂), A₂, f₂, hInj₂, fun y hy ↦ (hExt₂ y (hSub₁ hy)).trans (hExt₁ y hy),
    hSub₁.trans hSub₂, by omega, hSub₂ hx₁A, hx₂A, ?_⟩
  exact Prod.ext (hfx₁.symm.trans (hExt₂ x₁ hx₁A).symm) hfx₂.symm

private lemma extendWorldBack {k : ℕ} (A : Finset ℕ) (f : ℕ → Fin k)
    (hInj : Set.InjOn f (A : Set ℕ)) (hk : A.card + 2 ≤ k) (wN : ℕ × ℕ) :
    ∃ (wK : Fin k × Fin k) (A' : Finset ℕ) (f' : ℕ → Fin k),
      Set.InjOn f' (A' : Set ℕ) ∧ (∀ y ∈ A, f' y = f y) ∧ A ⊆ A' ∧
        A'.card ≤ A.card + 2 ∧ wN.1 ∈ A' ∧ wN.2 ∈ A' ∧ wK = (f' wN.1, f' wN.2) := by
  obtain ⟨k₁, A₁, f₁, hInj₁, hExt₁, hSub₁, _, hw₁A, hfw₁⟩ :=
    extendOneBack A f hInj (by omega) wN.1
  obtain ⟨k₂, A₂, f₂, hInj₂, hExt₂, hSub₂, _, hw₂A, hfw₂⟩ :=
    extendOneBack A₁ f₁ hInj₁ (by omega) wN.2
  refine ⟨(k₁, k₂), A₂, f₂, hInj₂, fun y hy ↦ (hExt₂ y (hSub₁ hy)).trans (hExt₁ y hy),
    hSub₁.trans hSub₂, by omega, hSub₂ hw₁A, hw₂A, ?_⟩
  exact Prod.ext (hfw₁.symm.trans (hExt₂ wN.1 hw₁A).symm) hfw₂.symm

/-- Back-and-forth equivalence lemma: any bounded formula `φ` with
`A.card + 2 * msQuantifierRank φ ≤ k` is preserved and reflected between matched valuations in
`(modelK k).carrier` and `modelNat.carrier`. -/
theorem realize_modelK_iff_modelNat {k : ℕ} [NeZero k] {Γ : List InqSort}
    (φ : (twoSortedLang abLang).MSBoundedFormula (fun _ ↦ Empty) Γ)
    {A : Finset ℕ} {f : ℕ → Fin k}
    (hInj : Set.InjOn f (A : Set ℕ)) (hk : A.card + 2 * msQuantifierRank φ ≤ k)
    {xsK : ∀ ⦃s⦄, BVar Γ s → (modelK k).carrier s}
    {xsN : ∀ ⦃s⦄, BVar Γ s → modelNat.carrier s}
    (hMatch : ModelKVarsMatch A f xsK xsN) :
    φ.Realize (M := (modelK k).carrier) (fun _ ↦ Empty.elim) xsK ↔
      φ.Realize (M := modelNat.carrier) (fun _ ↦ Empty.elim) xsN := by
  induction φ generalizing A f with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    rename_i s₀
    simp only [MSBoundedFormula.realize_equal]
    cases s₀ with
    | world =>
      have h₁ := termRealize_world_match hMatch t₁
      have h₂ := termRealize_world_match hMatch t₂
      dsimp only at h₁ h₂
      have hwK :
          (t₁.realize (M := (modelK k).carrier) (fun s x ↦ Sum.elim Empty.elim (@xsK s) x) =
            t₂.realize (M := (modelK k).carrier) (fun s x ↦ Sum.elim Empty.elim (@xsK s) x)) ↔
          ((f (t₁.realize (M := modelNat.carrier) (fun s x ↦ Sum.elim Empty.elim (@xsN s) x)).1,
            f (t₁.realize (M := modelNat.carrier) (fun s x ↦ Sum.elim Empty.elim (@xsN s) x)).2) =
           (f (t₂.realize (M := modelNat.carrier) (fun s x ↦ Sum.elim Empty.elim (@xsN s) x)).1,
            f (t₂.realize (M := modelNat.carrier)
              (fun s x ↦ Sum.elim Empty.elim (@xsN s) x)).2)) := by
        rw [h₁.2.2, h₂.2.2]
        exact Iff.rfl
      refine hwK.trans ⟨fun h ↦ Prod.ext (hInj h₁.1 h₂.1 (congrArg Prod.fst h))
        (hInj h₁.2.1 h₂.2.1 (congrArg Prod.snd h)), fun h ↦ by rw [h]⟩
    | elem =>
      have h₁ := termRealize_elem_match hMatch t₁
      have h₂ := termRealize_elem_match hMatch t₂
      dsimp only at h₁ h₂
      have heK :
          (t₁.realize (M := (modelK k).carrier) (fun s x ↦ Sum.elim Empty.elim (@xsK s) x) =
            t₂.realize (M := (modelK k).carrier) (fun s x ↦ Sum.elim Empty.elim (@xsK s) x)) ↔
          (f (t₁.realize (M := modelNat.carrier) (fun s x ↦ Sum.elim Empty.elim (@xsN s) x)) =
            f (t₂.realize (M := modelNat.carrier) (fun s x ↦ Sum.elim Empty.elim (@xsN s) x))) := by
        rw [h₁.2, h₂.2]
        exact Iff.rfl
      exact heK.trans ⟨fun h ↦ hInj h₁.1 h₂.1 h, fun h ↦ congrArg f h⟩
  | rel R _ => cases R with | lift R₀ => exact Empty.elim R₀
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [msQuantifierRank_imp] at hk
    simp only [MSBoundedFormula.realize_imp]
    exact imp_congr (ih₁ hInj (by omega) hMatch) (ih₂ hInj (by omega) hMatch)
  | all s₀ ψ ih =>
    simp only [msQuantifierRank_all] at hk
    simp only [MSBoundedFormula.realize_all]
    cases s₀ with
    | elem =>
      constructor
      · intro h aN
        obtain ⟨aK, A', f', hInj', hExt, hSub, _, haN, haf⟩ :=
          extendOneBack A f hInj (by omega) aN
        exact (ih hInj' (by omega) (varsMatch_cons_elem (varsMatch_mono hSub hExt hMatch) haN
          haf.symm)).mp (h aK)
      · intro h aK
        obtain ⟨aN, A', f', hInj', hExt, hSub, _, haN, haf⟩ := extendOneForth A f hInj aK
        exact (ih hInj' (by omega) (varsMatch_cons_elem (varsMatch_mono hSub hExt hMatch) haN
          haf.symm)).mpr (h aN)
    | world =>
      constructor
      · intro h wN
        obtain ⟨wK, A', f', hInj', hExt, hSub, _, hw₁, hw₂, hwf⟩ :=
          extendWorldBack A f hInj (by omega) wN
        exact (ih hInj' (by omega) (varsMatch_cons_world (varsMatch_mono hSub hExt hMatch) hw₁
          hw₂ hwf)).mp (h wK)
      · intro h wK
        obtain ⟨wN, A', f', hInj', hExt, hSub, _, hw₁, hw₂, hwf⟩ := extendWorldForth A f hInj wK
        exact (ih hInj' (by omega) (varsMatch_cons_world (varsMatch_mono hSub hExt hMatch) hw₁
          hw₂ hwf)).mpr (h wN)

/-- Repaired Ehrenfeucht–Fraïssé sentence equivalence: for any `q : ℕ` and any `k ≥ 1` with
`2 * q ≤ k`, `(modelK k).carrier` and `modelNat.carrier` satisfy the same two-sorted sentences of
quantifier rank at most `q`. -/
theorem modelK_elemEquiv_upTo_rank (q k : ℕ) [NeZero k] (hk : 2 * q ≤ k)
    (φ : (twoSortedLang abLang).MSSentence) (hφ : msQuantifierRank φ ≤ q) :
    (modelK k).carrier ⊨ φ ↔ modelNat.carrier ⊨ φ := by
  have hInj : Set.InjOn (fun _ : ℕ ↦ (0 : Fin k)) ((∅ : Finset ℕ) : Set ℕ) := fun _ h ↦ by simp at h
  have hMatch : ModelKVarsMatch (k := k) ∅ (fun _ ↦ 0) BVar.elimNil BVar.elimNil :=
    ⟨(fun v ↦ nomatch v), (fun w ↦ nomatch w)⟩
  exact realize_modelK_iff_modelNat φ hInj (by simp; omega) hMatch

/-- Specialization of `modelK_elemEquiv_upTo_rank` to `k = max 1 (2 * q)`. -/
theorem modelK_max_elemEquiv_upTo_rank (q : ℕ) (φ : (twoSortedLang abLang).MSSentence)
    (hφ : msQuantifierRank φ ≤ q) :
    let inst : NeZero (max 1 (2 * q)) := ⟨by omega⟩
    (@modelK (max 1 (2 * q)) inst).carrier ⊨ φ ↔ modelNat.carrier ⊨ φ := by
  let inst : NeZero (max 1 (2 * q)) := ⟨by omega⟩
  exact @modelK_elemEquiv_upTo_rank q (max 1 (2 * q)) inst (le_max_right 1 (2 * q)) φ hφ

/-- Non-definability of `InqBQ` in two-sorted first-order logic: there is no two-sorted
sentence `φ*` over `twoSortedLang abLang` equivalent to `phiAB` across all information models
`M`. -/
theorem theorem4_inqbq_not_twoSortedFO :
    ¬ ∃ φ : (twoSortedLang abLang).MSSentence,
      ∀ (M : InqBQModel.{0, 0, w₁} abLang) (g : InqBQVar → M.D),
        InqBQSatisfies M g phiAB ↔ M.carrier ⊨ φ := by
  rintro ⟨φ, hEquiv⟩
  let k := 2 * msQuantifierRank φ + 1
  have hK : (modelK k).carrier ⊨ φ := by
    rw [← InqBQModel.ulift_realize_sentence_iff.{0, 0, 0, w₁} (modelK k) φ]
    refine (hEquiv ((modelK k).ulift.{0, 0, 0, w₁}) (fun _ ↦ ULift.up (0 : Fin k))).mp ?_
    have hFinD : Finite ((modelK k).ulift.{0, 0, 0, w₁}).D :=
      (Equiv.finite_iff (Equiv.ulift : ULift.{w₁} (Fin k) ≃ Fin k)).mpr inferInstance
    refine (prop5_fullModel_finiteness ?_ _).mpr hFinD
    rw [InqBQModel.isFull_iff]; rintro ⟨x⟩ ⟨y⟩; exact ⟨ULift.up (x, y), rfl, rfl⟩
  have hN : ¬ (modelNat.carrier ⊨ φ) := by
    rw [← InqBQModel.ulift_realize_sentence_iff.{0, 0, 0, w₁} modelNat φ]
    intro hSat
    have hInq := (hEquiv (modelNat.ulift.{0, 0, 0, w₁}) (fun _ ↦ ULift.up (0 : ℕ))).mpr hSat
    have hFull : (modelNat.ulift.{0, 0, 0, w₁}).IsFull := by
      rw [InqBQModel.isFull_iff]; rintro ⟨x⟩ ⟨y⟩; exact ⟨ULift.up (x, y), rfl, rfl⟩
    have hFin : Finite ((modelNat.ulift.{0, 0, 0, w₁}).D) :=
      (prop5_fullModel_finiteness hFull _).mp hInq
    have hFinNat : Finite ℕ :=
      (Equiv.finite_iff (Equiv.ulift : ULift.{w₁} ℕ ≃ ℕ)).mp hFin
    exact not_finite ℕ
  exact hN ((modelK_elemEquiv_upTo_rank (msQuantifierRank φ) k (by omega) φ le_rfl).mp hK)

/-- Existential form of non-definability: there exist a signature `L` and a closed `InqBQ`
sentence `φ` admitting no equivalent sentence in the two-sorted first-order language
`twoSortedLang L`. -/
theorem theorem4_exists_inqbq_sentence_not_twoSortedFO :
    ∃ (L : Language.{0, 0}) (V : Type) (_ : DecidableEq V) (φ : InqBTFormula L V),
      φ.freeVars = ∅ ∧
      ¬ ∃ φStar : (twoSortedLang L).MSSentence,
        ∀ (M : InqBQModel.{0, 0, w₁} L) (g : V → M.D),
          InqBQSatisfies M g φ ↔ M.carrier ⊨ φStar :=
  ⟨abLang, InqBQVar, inferInstance, phiAB, phiAB_freeVars, theorem4_inqbq_not_twoSortedFO⟩

end Papers.arxiv_2603_08646
