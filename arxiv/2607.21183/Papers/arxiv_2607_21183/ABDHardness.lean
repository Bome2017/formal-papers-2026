module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Schmidt, Mohamed Maizia, Victor
   Lagerkvist, Johannes K. Fichte, "Representative Sets in Propositional Abduction",
   arXiv:2607.21183, https://arxiv.org/abs/2607.21183, DOI: https://doi.org/10.4204/EPTCS.450.1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21183.AbductionDefs
public import Papers.arxiv_2607_21183.CloneDichotomy
public import Papers.arxiv_2607_21183.ParaComplexity
public import CslibFrontier.Computability.Complexity.Classes.DP
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Problems.SATUNSAT
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import CslibFrontier.Computability.Complexity.Classes.PH.Projection
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.CookLevin.Correctness
import CslibFrontier.Computability.Complexity.CookLevin.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Logics.Propositional.CNF.ThreeCNF.PolyTime
import Mathlib.Data.List.GetD

/-!
# Hardness of Positive Propositional Abduction (`ABD(Γ)`)

This module proves directly under standard Lean axioms (with no external megatheorems) the
hardness results for positive propositional abduction `ABD(Γ)` used by Theorems 4.5, 4.9, and 5.5
and Lemma 5.7 of `arXiv:2607.21183`:

1. **Co-clone transfer (`lemma_ABD_baseInd`)**: whenever `Γ' ⊆ ⟨Γ⟩` and `Γ` contains a relation
   with at least two tuples (so `t ∈ ⟨Γ⟩_≠`), `ABD(Γ') ≤^P_m ABD(Γ)` with `|H'| ≤ |H|`.
2. **`IS₁₁² ⊆ ⟨Γ⟩`**: `ABD(Γ)` is `NP`-hard (Nordh & Zanuttini 2008).
3. **`IN ⊆ ⟨Γ⟩`**: `ABD(Γ)` is `coNP`-hard and `p-ABD(Γ, |H|)` is `para-coNP`-hard (with `|H| = 1`).
4. **`IN₂ ⊆ ⟨Γ⟩` or `II₀ ⊆ ⟨Γ⟩`**: `p-ABD(Γ, |H|)` is `para-DP`-hard (with `|H| = 1`) and
   `ABD(Γ)` is `Σ^P_2`-hard (Mahmood, Meier & Schmidt 2021).

## Main results

- `lemma_ABD_baseInd`: parameter-preserving polynomial-time reduction `ABD(Γ') ≤^P_m ABD(Γ)`.
- `ABD_npHard_of_IS11_2`: `NP`-hardness of `ABD(Γ)` for `IS₁₁² ⊆ ⟨Γ⟩`.
- `ABD_coNPHard_of_IN`, `ABD_paraCoNPHard_of_IN`: `coNP`- and `para-coNP`-hardness for `IN ⊆ ⟨Γ⟩`.
- `ABD_paraDPHard_of_IN2_or_II0`, `ABD_sigmaP2Hard_of_IN2_or_II0`: `para-DP`- and `Σ^P_2`-hardness
  for `IN₂ ⊆ ⟨Γ⟩ ∨ II₀ ⊆ ⟨Γ⟩`.
-/

public section

namespace Papers.arxiv_2607_21183

open Cslib.Complexity Cslib.Logic Cslib.Logic.BooleanClone Cslib.Logic.PL
  Turing.MultiTapeTM ComputableInPolyTime

private theorem list_all_congr_mem {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem toFinset_map_eq_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    (l : List α) (g : α → β) : (l.map g).toFinset = l.toFinset.image g := by
  ext y; simp

private theorem relAtom_eval_iff_of_eq {Rel : Type} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool} {Γ : Set BooleanRelation} {V : Type}
    {c : RelAtom Γ V} {s : Rel}
    (hs : c.rel = ⟨arity s, CSP.booleanRelation arity sem s⟩) (v : V → Bool) :
    c.eval v ↔ sem s (List.ofFn fun j : Fin (arity s) =>
      v (c.scope (Fin.cast (congrArg BooleanRelation.arity hs).symm j))) = true := by
  rcases c with ⟨rel, mem, scope⟩
  dsimp only at hs ⊢
  subst hs
  rfl

/-! ### Co-Clone Membership Characterizations for `IN`, `IN₂`, `II₀` -/

private theorem dupRel_not_preserved_by_schaefer :
    andOp ∉ (polClone {dupRel}).operations 2 ∧
    orOp ∉ (polClone {dupRel}).operations 2 ∧
    Cslib.majority 3 ∉ (polClone {dupRel}).operations 3 ∧
    Cslib.parity 3 ∉ (polClone {dupRel}).operations 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hp := h.2 dupRel rfl
    have h1 : (![true, true, false] : Fin 3 → Bool) ∈ dupRel.rel := by rw [mem_dupRel_iff]; decide
    have h2 : (![false, true, true] : Fin 3 → Bool) ∈ dupRel.rel := by rw [mem_dupRel_iff]; decide
    have := hp (fun j i => if j = 0 then ![true, true, false] i else ![false, true, true] i)
      (fun j => by fin_cases j <;> assumption)
    have hbad : (fun i : Fin 3 => andOp fun j : Fin 2 =>
        if j = 0 then ![true, true, false] i else ![false, true, true] i) =
        ![false, true, false] := by ext i; fin_cases i <;> decide
    have this' : (![false, true, false] : Fin 3 → Bool) ∈ dupRel.rel := hbad ▸ this
    rw [mem_dupRel_iff] at this'; revert this'; decide
  · intro h
    have hp := h.2 dupRel rfl
    have h1 : (![true, false, false] : Fin 3 → Bool) ∈ dupRel.rel := by rw [mem_dupRel_iff]; decide
    have h2 : (![false, false, true] : Fin 3 → Bool) ∈ dupRel.rel := by rw [mem_dupRel_iff]; decide
    have := hp (fun j i => if j = 0 then ![true, false, false] i else ![false, false, true] i)
      (fun j => by fin_cases j <;> assumption)
    have hbad : (fun i : Fin 3 => orOp fun j : Fin 2 =>
        if j = 0 then ![true, false, false] i else ![false, false, true] i) =
        ![true, false, true] := by ext i; fin_cases i <;> decide
    have this' : (![true, false, true] : Fin 3 → Bool) ∈ dupRel.rel := hbad ▸ this
    rw [mem_dupRel_iff] at this'; revert this'; decide
  · intro h
    have hp := h.2 dupRel rfl
    have h1 : (![true, false, false] : Fin 3 → Bool) ∈ dupRel.rel := by rw [mem_dupRel_iff]; decide
    have h2 : (![false, false, true] : Fin 3 → Bool) ∈ dupRel.rel := by rw [mem_dupRel_iff]; decide
    have h3 : (![true, true, true] : Fin 3 → Bool) ∈ dupRel.rel := by rw [mem_dupRel_iff]; decide
    have := hp (fun j i =>
        if j = 0 then ![true, false, false] i
        else if j = 1 then ![false, false, true] i
        else ![true, true, true] i)
      (fun j => by fin_cases j <;> assumption)
    have hbad : (fun i : Fin 3 => Cslib.majority 3 fun j : Fin 3 =>
        if j = 0 then ![true, false, false] i
        else if j = 1 then ![false, false, true] i
        else ![true, true, true] i) = ![true, false, true] := by ext i; fin_cases i <;> decide
    have this' : (![true, false, true] : Fin 3 → Bool) ∈ dupRel.rel := hbad ▸ this
    rw [mem_dupRel_iff] at this'; revert this'; decide
  · intro h
    have hp := h.2 dupRel rfl
    have h1 : (![true, false, false] : Fin 3 → Bool) ∈ dupRel.rel := by rw [mem_dupRel_iff]; decide
    have h2 : (![false, false, true] : Fin 3 → Bool) ∈ dupRel.rel := by rw [mem_dupRel_iff]; decide
    have h3 : (![false, false, false] : Fin 3 → Bool) ∈ dupRel.rel := by
      rw [mem_dupRel_iff]; decide
    have := hp (fun j i =>
        if j = 0 then ![true, false, false] i
        else if j = 1 then ![false, false, true] i
        else ![false, false, false] i)
      (fun j => by fin_cases j <;> assumption)
    have hbad : (fun i : Fin 3 => Cslib.parity 3 fun j : Fin 3 =>
        if j = 0 then ![true, false, false] i
        else if j = 1 then ![false, false, true] i
        else ![false, false, false] i) = ![true, false, true] := by ext i; fin_cases i <;> decide
    have this' : (![true, false, true] : Fin 3 → Bool) ∈ dupRel.rel := hbad ▸ this
    rw [mem_dupRel_iff] at this'; revert this'; decide

private theorem naeRel_not_preserved_by_schaefer :
    andOp ∉ (polClone {naeRel}).operations 2 ∧
    orOp ∉ (polClone {naeRel}).operations 2 ∧
    Cslib.majority 3 ∉ (polClone {naeRel}).operations 3 ∧
    Cslib.parity 3 ∉ (polClone {naeRel}).operations 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; have hp := h.2 naeRel rfl
    have h1 : (![true, false, false] : Fin 3 → Bool) ∈ naeRel.rel := by rw [mem_naeRel_iff]; decide
    have h2 : (![false, true, false] : Fin 3 → Bool) ∈ naeRel.rel := by rw [mem_naeRel_iff]; decide
    have := hp (fun j i => if j = 0 then ![true, false, false] i else ![false, true, false] i)
      (fun j => by fin_cases j <;> assumption)
    have hbad : (fun i : Fin 3 => andOp fun j : Fin 2 =>
        if j = 0 then ![true, false, false] i else ![false, true, false] i) =
        ![false, false, false] := by ext i; fin_cases i <;> decide
    have this' : (![false, false, false] : Fin 3 → Bool) ∈ naeRel.rel := hbad ▸ this
    rw [mem_naeRel_iff] at this'; revert this'; decide
  · intro h; have hp := h.2 naeRel rfl
    have h1 : (![true, false, true] : Fin 3 → Bool) ∈ naeRel.rel := by rw [mem_naeRel_iff]; decide
    have h2 : (![false, true, true] : Fin 3 → Bool) ∈ naeRel.rel := by rw [mem_naeRel_iff]; decide
    have := hp (fun j i => if j = 0 then ![true, false, true] i else ![false, true, true] i)
      (fun j => by fin_cases j <;> assumption)
    have hbad : (fun i : Fin 3 => orOp fun j : Fin 2 =>
        if j = 0 then ![true, false, true] i else ![false, true, true] i) =
        ![true, true, true] := by ext i; fin_cases i <;> decide
    have this' : (![true, true, true] : Fin 3 → Bool) ∈ naeRel.rel := hbad ▸ this
    rw [mem_naeRel_iff] at this'; revert this'; decide
  · intro h; have hp := h.2 naeRel rfl
    have h1 : (![true, true, false] : Fin 3 → Bool) ∈ naeRel.rel := by rw [mem_naeRel_iff]; decide
    have h2 : (![true, false, true] : Fin 3 → Bool) ∈ naeRel.rel := by rw [mem_naeRel_iff]; decide
    have h3 : (![false, true, true] : Fin 3 → Bool) ∈ naeRel.rel := by rw [mem_naeRel_iff]; decide
    have := hp (fun j i =>
        if j = 0 then ![true, true, false] i
        else if j = 1 then ![true, false, true] i
        else ![false, true, true] i)
      (fun j => by fin_cases j <;> assumption)
    have hbad : (fun i : Fin 3 => Cslib.majority 3 fun j : Fin 3 =>
        if j = 0 then ![true, true, false] i
        else if j = 1 then ![true, false, true] i
        else ![false, true, true] i) = ![true, true, true] := by ext i; fin_cases i <;> decide
    have this' : (![true, true, true] : Fin 3 → Bool) ∈ naeRel.rel := hbad ▸ this
    rw [mem_naeRel_iff] at this'; revert this'; decide
  · intro h; have hp := h.2 naeRel rfl
    have h1 : (![true, false, false] : Fin 3 → Bool) ∈ naeRel.rel := by rw [mem_naeRel_iff]; decide
    have h2 : (![false, true, false] : Fin 3 → Bool) ∈ naeRel.rel := by rw [mem_naeRel_iff]; decide
    have h3 : (![false, false, true] : Fin 3 → Bool) ∈ naeRel.rel := by rw [mem_naeRel_iff]; decide
    have := hp (fun j i =>
        if j = 0 then ![true, false, false] i
        else if j = 1 then ![false, true, false] i
        else ![false, false, true] i)
      (fun j => by fin_cases j <;> assumption)
    have hbad : (fun i : Fin 3 => Cslib.parity 3 fun j : Fin 3 =>
        if j = 0 then ![true, false, false] i
        else if j = 1 then ![false, true, false] i
        else ![false, false, true] i) = ![true, true, true] := by ext i; fin_cases i <;> decide
    have this' : (![true, true, true] : Fin 3 → Bool) ∈ naeRel.rel := hbad ▸ this
    rw [mem_naeRel_iff] at this'; revert this'; decide

/-- Every 0-valid, 1-valid, complementive Boolean relation belongs to `coClone_IN = ⟨{DUP}⟩`. -/
theorem mem_coClone_IN_of_zero_one_comp {R : BooleanRelation}
    (h0 : (fun _ => false) ∈ R.rel) (h1 : (fun _ => true) ∈ R.rel)
    (hc : ∀ a, a ∈ R.rel → (fun i => !(a i)) ∈ R.rel) : R ∈ coClone_IN := by
  rw [coClone_IN_eq, mem_clos_iff_polymorphisms]
  intro k f hf
  have hk := (polClone {dupRel}).arity_pos hf
  obtain ⟨hand, hor, hmaj, hpar⟩ := dupRel_not_preserved_by_schaefer
  have heu : EssentiallyUnary f := by
    rcases BooleanClone.classification (polClone {dupRel}) with h | h | h | h | h
    · exact h k hk f hf
    · exact (hand h).elim
    · exact (hor h).elim
    · exact (hmaj h).elim
    · exact (hpar h).elim
  obtain ⟨i, u, hu⟩ := heu
  intro M hM
  have heq : (fun r => f (fun j => M j r)) = fun r => u (M i r) :=
    funext fun r => hu (fun j => M j r)
  rw [heq]
  cases hu0 : u false <;> cases hu1 : u true
  · simpa [show ∀ b, u b = false from fun b => by cases b <;> assumption] using h0
  · simpa [show ∀ b, u b = b from fun b => by cases b <;> assumption] using hM i
  · simpa [show ∀ b, u b = !b from fun b => by cases b <;> assumption] using hc _ (hM i)
  · simpa [show ∀ b, u b = true from fun b => by cases b <;> assumption] using h1

/-- Every complementive Boolean relation belongs to `coClone_IN2 = ⟨{NAE}⟩`. -/
theorem mem_coClone_IN2_of_comp {R : BooleanRelation}
    (hc : ∀ a, a ∈ R.rel → (fun i => !(a i)) ∈ R.rel) : R ∈ coClone_IN2 := by
  rw [coClone_IN2_eq, mem_clos_iff_polymorphisms]
  intro k f hf
  have hk := (polClone {naeRel}).arity_pos hf
  obtain ⟨hand, hor, hmaj, hpar⟩ := naeRel_not_preserved_by_schaefer
  have heu : EssentiallyUnary f := by
    rcases BooleanClone.classification (polClone {naeRel}) with h | h | h | h | h
    · exact h k hk f hf
    · exact (hand h).elim
    · exact (hor h).elim
    · exact (hmaj h).elim
    · exact (hpar h).elim
  obtain ⟨i, u, hu⟩ := heu
  intro M hM
  have heq : (fun r => f (fun j => M j r)) = fun r => u (M i r) :=
    funext fun r => hu (fun j => M j r)
  rw [heq]
  have hnae := hf.2 naeRel rfl
  cases hu0 : u false <;> cases hu1 : u true
  · exfalso
    have hconst := hnae (fun _ r => ![true, false, false] r)
      (fun _ => (mem_naeRel_iff ![true, false, false]).mpr (by decide))
    have hbad : (fun r : Fin 3 => f fun _ => ![true, false, false] r) = ![false, false, false] := by
      ext r; rw [hu]; fin_cases r <;> simp [hu0, hu1]
    have h' : (![false, false, false] : Fin 3 → Bool) ∈ naeRel.rel := hbad ▸ hconst
    rw [mem_naeRel_iff] at h'; revert h'; decide
  · simpa [show ∀ b, u b = b from fun b => by cases b <;> assumption] using hM i
  · simpa [show ∀ b, u b = !b from fun b => by cases b <;> assumption] using hc _ (hM i)
  · exfalso
    have hconst := hnae (fun _ r => ![true, false, false] r)
      (fun _ => (mem_naeRel_iff ![true, false, false]).mpr (by decide))
    have hbad : (fun r : Fin 3 => f fun _ => ![true, false, false] r) = ![true, true, true] := by
      ext r; rw [hu]; fin_cases r <;> simp [hu0, hu1]
    have h' : (![true, true, true] : Fin 3 → Bool) ∈ naeRel.rel := hbad ▸ hconst
    rw [mem_naeRel_iff] at h'; revert h'; decide

/-- Every 0-valid Boolean relation belongs to `coClone_II0 = ⟨{DUP, x → y, F}⟩`. -/
theorem mem_coClone_II0_of_zero_valid {R : BooleanRelation}
    (h0 : (fun _ => false) ∈ R.rel) : R ∈ coClone_II0 := by
  rw [coClone_II0_eq, mem_clos_iff_polymorphisms]
  intro k f hf
  have hk := (polClone {dupRel, impRel, falseRel}).arity_pos hf
  have hsub_dup : ({dupRel} : Set BooleanRelation) ⊆ {dupRel, impRel, falseRel} :=
    Set.singleton_subset_iff.mpr (Or.inl rfl)
  have hf_dup : f ∈ (polClone {dupRel}).operations k := ⟨hk, fun R hR => hf.2 R (hsub_dup hR)⟩
  obtain ⟨hand, hor, hmaj, hpar⟩ := dupRel_not_preserved_by_schaefer
  have heu : EssentiallyUnary f := by
    rcases BooleanClone.classification (polClone {dupRel}) with h | h | h | h | h
    · exact h k hk f hf_dup
    · exact (hand h).elim
    · exact (hor h).elim
    · exact (hmaj h).elim
    · exact (hpar h).elim
  obtain ⟨i, u, hu⟩ := heu
  intro M hM
  have heq : (fun r => f (fun j => M j r)) = fun r => u (M i r) :=
    funext fun r => hu (fun j => M j r)
  rw [heq]
  cases hu0 : u false <;> cases hu1 : u true
  · simpa [show ∀ b, u b = false from fun b => by cases b <;> assumption] using h0
  · simpa [show ∀ b, u b = b from fun b => by cases b <;> assumption] using hM i
  · exfalso
    have hf0 := hf.2 falseRel (Or.inr (Or.inr rfl))
    have hconst := hf0 (fun _ _ => false) (fun _ => rfl)
    have hbad : (fun _ : Fin 1 => f fun _ => false) = fun _ => true := by
      ext _; rw [hu]; exact hu0
    have h' : (fun _ : Fin 1 => true) ∈ falseRel.rel := hbad ▸ hconst
    cases h'
  · exfalso
    have hf0 := hf.2 falseRel (Or.inr (Or.inr rfl))
    have hconst := hf0 (fun _ _ => false) (fun _ => rfl)
    have hbad : (fun _ : Fin 1 => f fun _ => false) = fun _ => true := by
      ext _; rw [hu]; exact hu0
    have h' : (fun _ : Fin 1 => true) ∈ falseRel.rel := hbad ▸ hconst
    cases h'

/-! ### Co-Clone Transfer for `ABD`: `lemma_ABD_baseInd` -/

/-- Universal fixed YES-instance of `ABD(Γ)` for any `Rel`: `([], [], [])`, with `|H| = 0`. -/
@[expose] def abdYesInstance (Rel : Type) : AbductionInstance Rel := ⟨[], [], []⟩
/-- Hypotheses list of `abdYesInstance`. -/
theorem abdYesInstance_H (Rel : Type) : (abdYesInstance Rel).H = [] := rfl

/-- Universal fixed NO-instance of `ABD(Γ)` for any `Rel`: `([], [], [0])` (malformed),
`|H| = 0`. -/
@[expose] def abdNoInstance (Rel : Type) : AbductionInstance Rel := ⟨[], [], [0]⟩
/-- Hypotheses list of `abdNoInstance`. -/
theorem abdNoInstance_H (Rel : Type) : (abdNoInstance Rel).H = [] := rfl

theorem abdYesInstance_mem_ABD {Rel : Type} (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    abdYesInstance Rel ∈ ABD arity sem :=
  ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩, ∅,
    Finset.empty_subset _, ⟨fun _ => false, rfl, fun _ h => nomatch h⟩,
    fun _ _ _ _ hm => nomatch hm⟩

theorem abdNoInstance_not_mem_ABD {Rel : Type} (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    abdNoInstance Rel ∉ ABD arity sem := fun h =>
  nomatch h.1.2.2 0 (List.mem_singleton_self 0)

/-- Any `Γ` containing `IS₁₁²`, `IN`, `IN₂`, or `II₀` contains a relation with ≥ 2 tuples. -/
theorem exists_two_tuples_of_coClone {Γ : Set BooleanRelation}
    (h : coClone_IS11_2 ⊆ clos Γ ∨ coClone_IN ⊆ clos Γ ∨ coClone_IN2 ⊆ clos Γ ∨
      coClone_II0 ⊆ clos Γ) :
    ∃ R ∈ Γ, HasAtLeastTwoTuples R := by
  by_contra hno
  push Not at hno
  have hor_pol : orOp ∈ (polClone Γ).operations 2 := by
    refine ⟨by decide, fun R hR M hM => ?_⟩
    have hnot2 := hno R hR
    have heq : M 0 = M 1 := by
      by_contra hne
      exact hnot2 ⟨M 0, M 1, hM 0, hM 1, hne⟩
    have hsame : (fun i => orOp (fun j => M j i)) = M 0 := by
      ext i
      have h1 : M 1 i = M 0 i := congrFun heq.symm i
      simp [orOp, h1]
    rw [hsame]; exact hM 0
  have hor_clos : ∀ R ∈ clos Γ, IsPolymorphism orOp R.rel := fun R hR =>
    mem_clos_iff_polymorphisms.mp hR 2 orOp hor_pol
  rcases h with h | h | h | h
  · have hn := hor_clos nandRel (h (subset_clos _ (Or.inr rfl)))
    have h1 : (![true, false] : Fin 2 → Bool) ∈ nandRel.rel := Or.inr rfl
    have h2 : (![false, true] : Fin 2 → Bool) ∈ nandRel.rel := Or.inl rfl
    have := hn (fun j i => if j = 0 then ![true, false] i else ![false, true] i)
      (fun j => by fin_cases j <;> assumption)
    have hbad : (fun i : Fin 2 => orOp fun j : Fin 2 =>
        if j = 0 then ![true, false] i else ![false, true] i) = ![true, true] := by
      ext i; fin_cases i <;> decide
    have this' : (![true, true] : Fin 2 → Bool) ∈ nandRel.rel := hbad ▸ this
    rw [mem_nandRel_iff] at this'; revert this'; decide
  · exact dupRel_not_preserved_by_schaefer.2.1 ⟨by decide, fun R hR => by
      cases hR; exact hor_clos dupRel (h (subset_clos _ rfl))⟩
  · exact naeRel_not_preserved_by_schaefer.2.1 ⟨by decide, fun R hR => by
      cases hR; exact hor_clos naeRel (h (subset_clos _ rfl))⟩
  · exact dupRel_not_preserved_by_schaefer.2.1 ⟨by decide, fun R hR => by
      cases hR; exact hor_clos dupRel (h (subset_clos _ (Or.inl rfl)))⟩

private def reachStep (V : List ℕ) (edges : List (ℕ × ℕ)) (R : List ℕ) : List ℕ :=
  V.filter fun v => R.contains v || edges.any fun e =>
    (e.1 == v && R.contains e.2) || (e.2 == v && R.contains e.1)

private def repOf (V : List ℕ) (edges : List (ℕ × ℕ)) (u : ℕ) : ℕ :=
  let comp := (List.range V.length).foldl (fun R _ => reachStep V edges R) [u]
  (V.find? fun v => comp.contains v).getD u

private theorem length_encList_sublist {l₁ l₂ : List ℕ} (h : l₁.Sublist l₂) :
    (encList encNat l₁).length ≤ (encList encNat l₂).length := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    rw [encList_cons, List.length_append]
    exact le_trans ih (Nat.le_add_left _ _)
  | cons_cons a _ ih =>
    rw [encList_cons, encList_cons, List.length_append, List.length_append]
    exact Nat.add_le_add_left ih _

private theorem computableInPolyTime_repOf :
    ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => repOf p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat))) encNat) encNat := by
  have hstep_poly : ComputableInPolyTime
      (fun t : ((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => reachStep t.1.1.1 t.1.1.2 t.1.2)
      (encPair (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
        (encList encNat)) encUnary)
      (encList encNat) := by
    unfold reachStep
    let eV := encList encNat
    let eE := encList (encPair encNat encNat)
    let eVE := encPair eV eE
    let eR := encList encNat
    let eT := encPair (encPair eVE eR) encUnary
    have hVt : ComputableInPolyTime
        (fun t : ((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => t.1.1.1) eT eV :=
      (fst eV eE).comp ((fst eVE eR).comp (fst (encPair eVE eR) encUnary))
    have hEt : ComputableInPolyTime
        (fun t : ((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => t.1.1.2) eT eE :=
      (snd eV eE).comp ((fst eVE eR).comp (fst (encPair eVE eR) encUnary))
    have hRt : ComputableInPolyTime
        (fun t : ((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => t.1.2) eT eR :=
      (snd eVE eR).comp (fst (encPair eVE eR) encUnary)
    exact filterWithInput hVt
      (bool_or.comp ((contains (hRt.comp (fst eT encNat)) (snd eT encNat)).prod
        (anyWithInput (hEt.comp (fst eT encNat))
          (bool_or.comp
            ((bool_and.comp ((beq ((fst encNat encNat).comp (snd _ _))
                ((snd eT encNat).comp (fst _ _))).prod
              (contains ((hRt.comp (fst eT encNat)).comp (fst _ _))
                ((snd encNat encNat).comp (snd _ _))))).prod
             (bool_and.comp ((beq ((snd encNat encNat).comp (snd _ _))
                ((snd eT encNat).comp (fst _ _))).prod
              (contains ((hRt.comp (fst eT encNat)).comp (fst _ _))
                ((fst encNat encNat).comp (snd _ _))))))))))
  unfold repOf
  have hcomp : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ =>
        (List.range p.1.1.length).foldl (fun R _ => reachStep p.1.1 p.1.2 R) [p.2])
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat))) encNat)
      (encList encNat) := by
    let eV := encList encNat
    let eE := encList (encPair encNat encNat)
    let eVE := encPair eV eE
    refine (ComputableInPolyTime.foldlWith_spec
      (encP := eVE) (encA := encUnary) (encB := encList encNat)
      (par := fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => p.1)
      (list := fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => List.range p.1.1.length)
      (init := fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => [p.2])
      (step := fun ve R _ => reachStep ve.1 ve.2 R)
      (fst eVE encNat)
      (unary_range' ((length_list encNat).comp ((fst eV eE).comp (fst eVE encNat))))
      (cons' (snd eVE encNat) (const [])) hstep_poly
      (fun p consumed R => consumed = [] ∧ R = [p.2] ∨ R.Sublist p.1.1)
      (fun _ => Or.inl ⟨rfl, rfl⟩)
      (fun p _ _ _ _ _ => Or.inr (List.filter_sublist))
      (size := fun p : (List ℕ × List (ℕ × ℕ)) × ℕ =>
        (encList encNat p.1.1).length + 2 * (encNat p.2).length + 4)
      (by growth_poly)
      (fun p _ R _ hinv => by
        rcases hinv with ⟨_, rfl⟩ | hsub_R
        · simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil]
          omega
        · exact (length_encList_sublist hsub_R).trans (by omega))).1
  exact optionGetDWithInput
    (findWithInput ((fst (encList encNat) (encList (encPair encNat encNat))).comp (fst _ _))
      (contains (hcomp.comp (fst _ _)) (snd _ _)))
    (snd _ _)

private def eqEdges {Rel : Type} (kb : CSP (Rel ⊕ Unit) ℕ) : List (ℕ × ℕ) :=
  kb.flatMap fun c => match c.rel, c.scope with
    | Sum.inr (), [a, b] => [(a, b)]
    | _, _ => []

private def contractEqAux {Rel : Type} (eqArity : Rel ⊕ Unit → ℕ)
    (I : AbductionInstance (Rel ⊕ Unit)) : AbductionInstance (Rel ⊕ Unit) :=
  if validAbduction eqArity I then
    let V := I.kb.vars
    let edges := eqEdges I.kb
    let kb' : CSP (Rel ⊕ Unit) ℕ :=
      (I.kb.flatMap fun c => match c.rel with
        | Sum.inl r => [⟨Sum.inl r, c.scope.map (repOf V edges)⟩]
        | Sum.inr () => []) ++
      ((I.H ++ I.M).map fun v => ⟨Sum.inr (), [repOf V edges v]⟩)
    ⟨kb', I.H.map (repOf V edges), I.M.map (repOf V edges)⟩
  else abdNoInstance (Rel ⊕ Unit)

private theorem computableInPolyTime_eqEdges {Rel : Type} [Finite Rel]
    (encEq : Rel ⊕ Unit ↪ List Bool) :
    ComputableInPolyTime (fun I : AbductionInstance (Rel ⊕ Unit) => eqEdges I.kb)
      (encAbductionInstance encEq) (encList (encPair encNat encNat)) := by
  let _ : Fintype Rel := Fintype.ofFinite Rel
  let eI := encAbductionInstance encEq
  let eC := encConstraint encEq encNat
  let eIC := encPair eI eC
  have hkb := encAbductionInstance_kb_polyTime encEq
  unfold eqEdges
  refine flatMapWithInput hkb ?_
  have hrel := encConstraint_rel_polyTime (snd eI eC)
  have hsc := encConstraint_scope_polyTime (snd eI eC)
  have hlen2 : ComputableInPolyTime
      (fun p : AbductionInstance (Rel ⊕ Unit) × Constraint (Rel ⊕ Unit) ℕ =>
        decide (p.2.scope.length = 2))
      eIC encBool := decide_eq' ((length_list encNat).comp hsc) (const 2)
  have hisEq : ComputableInPolyTime
      (fun p : AbductionInstance (Rel ⊕ Unit) × Constraint (Rel ⊕ Unit) ℕ =>
        match p.2.rel with | Sum.inr () => true | Sum.inl _ => false)
      eIC encBool := by
    simpa only [Function.comp_def] using
      (of_finite (encIn := encEq) (encOut := encBool)
        (fun r : Rel ⊕ Unit => match r with | Sum.inr () => true | Sum.inl _ => false)).comp hrel
  convert (bool_and.comp (hisEq.prod hlen2)).ite
    (cons' (((listGetD (encA := encNat) (0 : ℕ)).comp (hsc.prod (const (encIn := eIC) 0))).prod
      ((listGetD (encA := encNat) (0 : ℕ)).comp (hsc.prod (const (encIn := eIC) 1))))
      (const (encIn := eIC) []))
    (const (encIn := eIC) []) using 1
  funext p
  rcases p with ⟨I, c⟩
  rcases c with ⟨r | ⟨⟩, sc⟩
  · rfl
  · rcases sc with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> rfl

private theorem computableInPolyTime_repI {Rel : Type} [Finite Rel]
    (encEq : Rel ⊕ Unit ↪ List Bool) :
    ComputableInPolyTime
      (fun p : AbductionInstance (Rel ⊕ Unit) × ℕ => repOf p.1.kb.vars (eqEdges p.1.kb) p.2)
      (encPair (encAbductionInstance encEq) encNat) encNat := by
  let eI := encAbductionInstance encEq
  let eC := encConstraint encEq encNat
  have hkb := encAbductionInstance_kb_polyTime encEq
  have hvars : ComputableInPolyTime (fun I : AbductionInstance (Rel ⊕ Unit) => I.kb.vars)
      eI (encList encNat) := by
    unfold CSP.vars
    exact flatMapWithInput hkb (encConstraint_scope_polyTime (snd eI eC))
  have hedges := computableInPolyTime_eqEdges encEq
  simpa only [Function.comp_def] using computableInPolyTime_repOf.comp
    (((hvars.comp (fst eI encNat)).prod (hedges.comp (fst eI encNat))).prod (snd eI encNat))

private theorem computableInPolyTime_contractEqKb {Rel : Type} [Finite Rel]
    (encEq : Rel ⊕ Unit ↪ List Bool) :
    ComputableInPolyTime
      (fun I : AbductionInstance (Rel ⊕ Unit) =>
        (I.kb.flatMap fun c => match c.rel with
          | Sum.inl r => [⟨Sum.inl r, c.scope.map (repOf I.kb.vars (eqEdges I.kb))⟩]
          | Sum.inr () => []) ++
        ((I.H ++ I.M).map fun v => ⟨Sum.inr (), [repOf I.kb.vars (eqEdges I.kb) v]⟩))
      (encAbductionInstance encEq) (encCSP encEq encNat) := by
  let _ : Fintype Rel := Fintype.ofFinite Rel
  let eI := encAbductionInstance encEq
  let eC := encConstraint encEq encNat
  let eIC := encPair eI eC
  let eIN := encPair eI encNat
  have hkb := encAbductionInstance_kb_polyTime encEq
  have hH := encAbductionInstance_H_polyTime encEq
  have hM := encAbductionInstance_M_polyTime encEq
  have hrepI := computableInPolyTime_repI encEq
  have hpart1 : ComputableInPolyTime
      (fun I : AbductionInstance (Rel ⊕ Unit) =>
        I.kb.flatMap fun c => match c.rel with
          | Sum.inl r => [⟨Sum.inl r, c.scope.map (repOf I.kb.vars (eqEdges I.kb))⟩]
          | Sum.inr () => [])
      eI (encCSP encEq encNat) := by
    refine flatMapWithInput hkb ?_
    have hrel := encConstraint_rel_polyTime (snd eI eC)
    have hsc := encConstraint_scope_polyTime (snd eI eC)
    have hisInl : ComputableInPolyTime
        (fun p : AbductionInstance (Rel ⊕ Unit) × Constraint (Rel ⊕ Unit) ℕ =>
          match p.2.rel with | Sum.inl _ => true | Sum.inr () => false)
        eIC encBool := by
      have hfin := of_finite (encIn := encEq) (encOut := encBool)
        (fun r : Rel ⊕ Unit => match r with | Sum.inl _ => true | Sum.inr () => false)
      simpa only [Function.comp_def] using hfin.comp hrel
    have hrepStep : ComputableInPolyTime
        (fun q : (AbductionInstance (Rel ⊕ Unit) × Constraint (Rel ⊕ Unit) ℕ) × ℕ =>
          repOf q.1.1.kb.vars (eqEdges q.1.1.kb) q.2)
        (encPair eIC encNat) encNat := by
      have harg := ((fst eI eC).comp (fst eIC encNat)).prod (snd eIC encNat)
      simpa only [Function.comp_def] using hrepI.comp harg
    have hmapped : ComputableInPolyTime
        (fun p : AbductionInstance (Rel ⊕ Unit) × Constraint (Rel ⊕ Unit) ℕ =>
          p.2.scope.map fun v => repOf p.1.kb.vars (eqEdges p.1.kb) v)
        eIC (encList encNat) :=
      mapWithInput hsc hrepStep
    have hbranch := hisInl.ite (cons' (encConstraint_mk_polyTime hrel hmapped) (const (encIn :=
      eIC) []))
      (const (encIn := eIC) [])
    have hfn :
        (fun p : AbductionInstance (Rel ⊕ Unit) × Constraint (Rel ⊕ Unit) ℕ =>
          match p.2.rel with
          | Sum.inl r =>
              [(⟨Sum.inl r, p.2.scope.map (repOf p.1.kb.vars (eqEdges p.1.kb))⟩ :
                Constraint (Rel ⊕ Unit) ℕ)]
          | Sum.inr () => []) =
        (fun p => if (match p.2.rel with | Sum.inl _ => true | Sum.inr () => false) = true then
          [(⟨p.2.rel, p.2.scope.map fun v => repOf p.1.kb.vars (eqEdges p.1.kb) v⟩ :
            Constraint (Rel ⊕ Unit) ℕ)] else []) := by
      funext p; rcases p.2 with ⟨r | ⟨⟩, sc⟩ <;> rfl
    rw [hfn]
    exact hbranch
  have hHM : ComputableInPolyTime
      (fun I : AbductionInstance (Rel ⊕ Unit) => I.H ++ I.M) eI (encList encNat) := by
    simpa only [Function.comp_def] using (listAppend (enc := encNat)).comp (hH.prod hM)
  have hpart2 : ComputableInPolyTime
      (fun I : AbductionInstance (Rel ⊕ Unit) =>
        (I.H ++ I.M).map fun v => ⟨Sum.inr (), [repOf I.kb.vars (eqEdges I.kb) v]⟩)
      eI (encCSP encEq encNat) :=
    mapWithInput hHM
      (encConstraint_mk_polyTime (const (encIn := eIN) (Sum.inr ()))
        (cons' hrepI (const (encIn := eIN) [])))
  simpa only [Function.comp_def] using (listAppend (enc := eC)).comp (hpart1.prod hpart2)

private theorem computableInPolyTime_contractEqAux {Rel : Type} [Finite Rel]
    (encEq : Rel ⊕ Unit ↪ List Bool) (eqArity : Rel ⊕ Unit → ℕ) :
    ComputableInPolyTime (contractEqAux eqArity)
      (encAbductionInstance encEq) (encAbductionInstance encEq) := by
  let eI := encAbductionInstance encEq
  let eC := encConstraint encEq encNat
  have hkb := encAbductionInstance_kb_polyTime encEq
  have hH := encAbductionInstance_H_polyTime encEq
  have hM := encAbductionInstance_M_polyTime encEq
  have hvars : ComputableInPolyTime (fun I : AbductionInstance (Rel ⊕ Unit) => I.kb.vars)
      eI (encList encNat) := by
    unfold CSP.vars
    exact flatMapWithInput hkb (encConstraint_scope_polyTime (snd eI eC))
  have hval : ComputableInPolyTime (validAbduction eqArity) eI encBool := by
    have h1 := (CSP.computableInPolyTime_validArity encEq eqArity).comp hkb
    have h2 : ComputableInPolyTime
        (fun I : AbductionInstance (Rel ⊕ Unit) => I.H.all fun v => I.kb.vars.contains v)
        eI encBool := allWithInput hH (contains (hvars.comp (fst eI encNat)) (snd eI encNat))
    have h3 : ComputableInPolyTime
        (fun I : AbductionInstance (Rel ⊕ Unit) => I.M.all fun v => I.kb.vars.contains v)
        eI encBool := allWithInput hM (contains (hvars.comp (fst eI encNat)) (snd eI encNat))
    have hfn : validAbduction eqArity = fun I =>
        I.kb.validArity eqArity && (I.H.all fun x => I.kb.vars.contains x) &&
        (I.M.all fun x => I.kb.vars.contains x) := funext (validAbduction_eq eqArity)
    rw [hfn]
    exact bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)
  have hrepI := computableInPolyTime_repI encEq
  have hkb' := computableInPolyTime_contractEqKb encEq
  have hH' : ComputableInPolyTime
      (fun I : AbductionInstance (Rel ⊕ Unit) => I.H.map (repOf I.kb.vars (eqEdges I.kb)))
      eI (encList encNat) := mapWithInput hH hrepI
  have hM' : ComputableInPolyTime
      (fun I : AbductionInstance (Rel ⊕ Unit) => I.M.map (repOf I.kb.vars (eqEdges I.kb)))
      eI (encList encNat) := mapWithInput hM hrepI
  have hres := hval.ite (encAbductionInstance_mk_polyTime encEq hkb' hH' hM')
    (const (encIn := eI) (abdNoInstance (Rel ⊕ Unit)))
  have hfn : contractEqAux eqArity =
      fun I => if validAbduction eqArity I = true then
        ⟨(I.kb.flatMap fun c => match c.rel with
            | Sum.inl r => [⟨Sum.inl r, c.scope.map (repOf I.kb.vars (eqEdges I.kb))⟩]
            | Sum.inr () => []) ++
          ((I.H ++ I.M).map fun v => ⟨Sum.inr (), [repOf I.kb.vars (eqEdges I.kb) v]⟩),
         I.H.map (repOf I.kb.vars (eqEdges I.kb)),
         I.M.map (repOf I.kb.vars (eqEdges I.kb))⟩
      else abdNoInstance (Rel ⊕ Unit) := by
    funext I; dsimp only [contractEqAux]
  rw [hfn]
  exact hres

/-- Parameter-preserving polynomial-time reduction `ABD(Γ') ≤^P_m ABD(Γ)` whenever `Γ' ⊆ ⟨Γ⟩`
and `Γ` has a relation with at least two tuples (so `t ∈ ⟨Γ⟩_≠`). -/
theorem lemma_ABD_baseInd {Src Rel : Type} [Finite Src] [Finite Rel]
    (encSrc : Src ↪ List Bool) (encRel : Rel ↪ List Bool)
    (srcArity : Src → ℕ) (srcSem : Src → List Bool → Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hsub : langOf srcArity srcSem ⊆ clos (langOf arity sem))
    (htwo : ∃ R ∈ langOf arity sem, HasAtLeastTwoTuples R) :
    ∃ f : AbductionInstance Src → AbductionInstance Rel,
      ComputableInPolyTime f (encAbductionInstance encSrc) (encAbductionInstance encRel) ∧
      (∀ I, I ∈ ABD srcArity srcSem ↔ f I ∈ ABD arity sem) ∧
      (∀ I, (f I).H.dedup.length ≤ I.H.dedup.length) := by
  classical
  let _ : Fintype Src := Fintype.ofFinite Src
  let _ : Fintype Rel := Fintype.ofFinite Rel
  -- Step 1: `trivialRel ∈ closNeq (langOf arity sem)`.
  have htriv : trivialRel ∈ closNeq (langOf arity sem) :=
    ((lemma_weak_def (langOf arity sem)).2.2.1 htwo) ▸ subset_closNeq _ (Or.inr rfl)
  -- Helper: efpp gadget replacement for `ABD` (handling empty relations via `abdNoInstance`).
  have hgad_abd : ∀ {A B : Type} [Finite A] [Finite B]
      (encA : A ↪ List Bool) (encB : B ↪ List Bool)
      (aAr : A → ℕ) (aSem : A → List Bool → Bool)
      (bAr : B → ℕ) (bSem : B → List Bool → Bool),
      langOf aAr aSem ⊆ closNeq (langOf bAr bSem) →
      ∃ g : AbductionInstance A → AbductionInstance B,
        ComputableInPolyTime g (encAbductionInstance encA) (encAbductionInstance encB) ∧
        (∀ I, I ∈ ABD aAr aSem ↔ g I ∈ ABD bAr bSem) ∧
        (∀ I, (g I).H.dedup.length ≤ I.H.dedup.length) := by
    intro A B _ _ encA encB aAr aSem bAr bSem hAB
    let _ : Fintype A := Fintype.ofFinite A
    let _ : Fintype B := Fintype.ofFinite B
    have hgad : ∀ r : A, (CSP.booleanRelation aAr aSem r).Nonempty →
        ∃ (gd : CSP.PPGadget bAr bSem (CSP.booleanRelation aAr aSem r)),
          ∀ i : Fin (aAr r), Sum.inl i ∈ gd.body.vars := by
      intro r hne
      obtain ⟨m, atoms, hcov, hev⟩ := hAB ⟨r, rfl⟩
      obtain ⟨t₀, ht₀⟩ := hne
      obtain ⟨b₀, hb₀⟩ := (hev t₀).mp ht₀
      have hat : ∀ c ∈ atoms, ∃ s : B, c.rel = ⟨bAr s, CSP.booleanRelation bAr bSem s⟩ := by
        intro c hc
        rcases c.mem with ⟨s, hs⟩ | hce
        · exact ⟨s, hs.symm⟩
        · exfalso; have := hb₀ c hc; rw [RelAtom.eval_iff, hce] at this; exact this
      choose sym hsym using fun c : {c // c ∈ atoms} => hat c.val c.property
      let body : CSP B (Fin (aAr r) ⊕ Fin m) :=
        atoms.attach.map fun c =>
          ⟨sym c, List.ofFn fun j => c.val.scope (Fin.cast (by rw [hsym c]) j)⟩
      refine ⟨⟨m, body, ?_, ?_⟩, ?_⟩
      · intro d hd; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd; simp
      · intro a; rw [hev]; refine exists_congr fun b => ?_
        simp only [CSP.eval, body, List.all_map, List.all_eq_true, List.mem_attach,
          forall_true_left, Function.comp_def, Constraint.eval, List.map_ofFn]
        constructor
        · intro h c
          exact (relAtom_eval_iff_of_eq (hsym c) (Sum.elim a b)).mp (h c.val c.property)
        · intro h c hc
          exact (relAtom_eval_iff_of_eq (hsym ⟨c, hc⟩) (Sum.elim a b)).mpr (h ⟨c, hc⟩)
      · intro i; obtain ⟨c, hc, j, hj⟩ := hcov i
        simp only [CSP.vars, body, List.mem_flatMap, List.mem_map, List.mem_attach, true_and,
          Subtype.exists]
        refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
        simp only [List.mem_ofFn]
        refine ⟨Fin.cast (congrArg BooleanRelation.arity (hsym ⟨c, hc⟩)) j, ?_⟩
        convert hj using 2; exact Fin.ext rfl
    let isNE : A → Bool := fun r => decide (CSP.booleanRelation aAr aSem r).Nonempty
    let dummyGad (r : A) : ℕ × CSP B (Bool × ℕ) :=
      if h : (CSP.booleanRelation aAr aSem r).Nonempty then
        ((hgad r h).choose.numAux, (hgad r h).choose.template)
      else (0, [])
    let Bmax : ℕ := (Finset.univ.sup fun r : A => (dummyGad r).1) + 1
    let templates : A → CSP B (Bool × ℕ) := fun r => (dummyGad r).2
    let g : AbductionInstance A → AbductionInstance B := fun I =>
      if validAbduction aAr I && I.kb.all (fun c => isNE c.rel) then
        ⟨CSP.replaceGadgets Bmax templates I.kb, I.H.map (2 * ·), I.M.map (2 * ·)⟩
      else abdNoInstance B
    have hg_poly : ComputableInPolyTime g (encAbductionInstance encA) (encAbductionInstance encB)
      := by
      have hkb := encAbductionInstance_kb_polyTime encA
      have hH := encAbductionInstance_H_polyTime encA
      have hM := encAbductionInstance_M_polyTime encA
      have hval : ComputableInPolyTime (validAbduction aAr)
        (encAbductionInstance encA) encBool := by
        have h1 := (CSP.computableInPolyTime_validArity encA aAr).comp hkb
        have hvars : ComputableInPolyTime (fun I : AbductionInstance A => I.kb.vars)
            (encAbductionInstance encA) (encList encNat) := by
          unfold CSP.vars
          exact flatMapWithInput hkb (encConstraint_scope_polyTime (snd _ _))
        have h2 : ComputableInPolyTime
            (fun I : AbductionInstance A => I.H.all fun v => I.kb.vars.contains v)
            (encAbductionInstance encA) encBool :=
          allWithInput hH (contains (hvars.comp (fst _ _)) (snd _ _))
        have h3 : ComputableInPolyTime
            (fun I : AbductionInstance A => I.M.all fun v => I.kb.vars.contains v)
            (encAbductionInstance encA) encBool :=
          allWithInput hM (contains (hvars.comp (fst _ _)) (snd _ _))
        have hfn : validAbduction aAr = fun I =>
            I.kb.validArity aAr && (I.H.all fun x => I.kb.vars.contains x) &&
            (I.M.all fun x => I.kb.vars.contains x) := funext (validAbduction_eq aAr)
        rw [hfn]
        exact bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)
      have hne_chk : ComputableInPolyTime (fun I : AbductionInstance A =>
          I.kb.all fun c => isNE c.rel) (encAbductionInstance encA) encBool :=
        allWithInput hkb ((of_finite isNE).comp (encConstraint_rel_polyTime (snd _ _)))
      have hrep := (CSP.computableInPolyTime_replaceGadgets encA encB Bmax templates).comp hkb
      have hH2 := mapWithInput (f := fun _ v => 2 * v) hH
        (binary_mul' (const (encIn := encPair (encAbductionInstance encA) encNat) 2)
          (snd (encAbductionInstance encA) encNat))
      have hM2 := mapWithInput (f := fun _ v => 2 * v) hM
        (binary_mul' (const (encIn := encPair (encAbductionInstance encA) encNat) 2)
          (snd (encAbductionInstance encA) encNat))
      exact (bool_and.comp (hval.prod hne_chk)).ite
        (encAbductionInstance_mk_polyTime encB hrep hH2 hM2) (const (abdNoInstance B))
    refine ⟨g, hg_poly, fun I => ?_, fun I => ?_⟩
    · by_cases hWF : I.WellFormed aAr
      · by_cases hne : ∀ c ∈ I.kb, (CSP.booleanRelation aAr aSem c.rel).Nonempty
        · have hval : validAbduction aAr I = true := (validAbduction_eq_true_iff aAr I).mpr hWF
          have hallne : (I.kb.all fun c => isNE c.rel) = true :=
            List.all_eq_true.mpr fun c hc => decide_eq_true (hne c hc)
          have hgx : g I =
            ⟨CSP.replaceGadgets Bmax templates I.kb, I.H.map (2 * ·), I.M.map (2 * ·)⟩ := by
            dsimp only [g]; rw [hval, hallne]; rfl
          have hsat_iff : ∀ (E₀ : Finset ℕ) (σ : ℕ → Bool),
              ((g I).kb.eval bSem σ = true ∧ ∀ v ∈ E₀.image (2 * ·), σ v = true) →
              (I.kb.eval aSem (fun v => σ (2 * v)) = true ∧ ∀ v ∈ E₀, σ (2 * v) = true) := by
            intro E₀ σ ⟨hσkb, hσE⟩
            refine ⟨?_, fun v hv => hσE (2 * v) (Finset.mem_image_of_mem _ hv)⟩
            rw [hgx] at hσkb; rw [CSP.eval, List.all_eq_true, List.forall_mem_iff_getElem]
            intro i hi
            have hci := hne I.kb[i] (List.getElem_mem hi)
            let gd := (hgad I.kb[i].rel hci).choose
            have hg_eval : (CSP.instantiate Bmax i I.kb[i].scope gd.template).eval bSem σ =
              true := by
              rw [CSP.replaceGadgets, CSP.eval, List.all_flatMap] at hσkb
              simpa only [CSP.eval, templates, dummyGad, hci, ↓reduceDIte, gd] using
                List.all_eq_true.mp hσkb (I.kb[i], i)
                  (List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]))
            rw [CSP.eval_instantiate] at hg_eval
            have hr := (gd.correct (fun j => σ (2 * I.kb[i].scope.getD j.val 0))).mpr ⟨_, hg_eval⟩
            have hscope : List.ofFn (fun j : Fin (aAr I.kb[i].rel) =>
                σ (2 * I.kb[i].scope.getD j.val 0)) = I.kb[i].scope.map (fun v => σ (2 * v)) := by
              have hlen := hWF.1 I.kb[i] (List.getElem_mem hi)
              refine List.ext_getElem (by simp [hlen]) fun j hj hk => ?_
              simp only [List.getElem_ofFn, List.getElem_map]
              rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hk)]
            change aSem I.kb[i].rel (List.ofFn _) = true at hr
            rwa [hscope] at hr
          have hlift : ∀ (E₀ : Finset ℕ) (σ₀ : ℕ → Bool),
              (I.kb.eval aSem σ₀ = true ∧ ∀ v ∈ E₀, σ₀ v = true) →
              ∃ σ : ℕ → Bool, (∀ v, σ (2 * v) = σ₀ v) ∧ (g I).kb.eval bSem σ = true ∧
                ∀ v ∈ E₀.image (2 * ·), σ v = true := by
            intro E₀ σ₀ ⟨hσkb, hσE⟩
            have hex : ∀ (i : ℕ) (hi : i < I.kb.length),
                ∃ b : Fin (hgad I.kb[i].rel (hne I.kb[i] (List.getElem_mem hi))).choose.numAux →
                  Bool,
                  (hgad I.kb[i].rel (hne I.kb[i] (List.getElem_mem hi))).choose.body.eval bSem
                    (Sum.elim (fun j => σ₀ (I.kb[i].scope.getD j.val 0)) b) = true := by
              intro i hi
              have hci := hne I.kb[i] (List.getElem_mem hi)
              have hlen := hWF.1 I.kb[i] (List.getElem_mem hi)
              have hscope : List.ofFn (fun j : Fin (aAr I.kb[i].rel) =>
                  σ₀ (I.kb[i].scope.getD j.val 0)) = I.kb[i].scope.map σ₀ := by
                refine List.ext_getElem (by simp [hlen]) fun j hj hk => ?_
                simp only [List.getElem_ofFn, List.getElem_map]
                rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hk)]
              exact ((hgad I.kb[i].rel hci).choose.correct _).mp (by
                change aSem _ _ = true; rw [hscope]
                exact (List.all_eq_true.mp hσkb) _ (List.getElem_mem hi))
            choose b hb using hex
            let aux : ℕ → ℕ → Bool := fun i j =>
              if hi : i < I.kb.length then
                if hj : j < (hgad I.kb[i].rel
                    (hne I.kb[i] (List.getElem_mem hi))).choose.numAux then
                  b i hi ⟨j, hj⟩
                else false
              else false
            let σ : ℕ → Bool := fun v =>
              if v % 2 = 0 then σ₀ (v / 2) else aux ((v / 2) / Bmax) ((v / 2) % Bmax)
            refine ⟨σ, fun v => by simp [σ], ?_, fun v hv => ?_⟩
            · rw [hgx, CSP.replaceGadgets, CSP.eval, List.all_flatMap, List.all_eq_true]
              rintro ⟨c, i⟩ hp
              have hget := List.mem_zipIdx_iff_getElem?.mp hp
              have hi : i < I.kb.length := by
                rcases lt_or_ge i I.kb.length with h | h
                · exact h
                · simp [List.getElem?_eq_none h] at hget
              have hc : c = I.kb[i] :=
                Option.some.inj (hget.symm.trans (List.getElem?_eq_getElem hi))
              subst hc
              have hci := hne I.kb[i] (List.getElem_mem hi)
              simp only [templates, dummyGad, hci, ↓reduceDIte]
              change (CSP.instantiate Bmax i I.kb[i].scope
                (hgad I.kb[i].rel hci).choose.template).eval bSem σ = true
              rw [CSP.eval_instantiate]
              have hB : (hgad I.kb[i].rel hci).choose.numAux ≤ Bmax := by
                have hle := Finset.le_sup (f := fun r : A => (dummyGad r).1)
                  (Finset.mem_univ I.kb[i].rel)
                have hdg : (dummyGad I.kb[i].rel).1 = (hgad I.kb[i].rel hci).choose.numAux := by
                  simp [dummyGad, hci]
                have hBdef : Bmax = (Finset.univ.sup fun r : A => (dummyGad r).1) + 1 := rfl
                omega
              have hfree (v : ℕ) : σ (2 * v) = σ₀ v := by simp [σ]
              have haux (j : Fin (hgad I.kb[i].rel hci).choose.numAux) :
                  σ (2 * (Bmax * i + j.val) + 1) = b i hi j := by
                have hj : j.val < Bmax := Nat.lt_of_lt_of_le j.isLt hB
                have hhalf : (2 * (Bmax * i + j.val) + 1) / 2 = Bmax * i + j.val := by omega
                have hdiv : (Bmax * i + j.val) / Bmax = i := by
                  rw [Nat.mul_add_div (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, Nat.add_zero]
                simp only [σ, ite_eq_right (by omega : (2 * (Bmax * i + j.val) + 1) % 2 ≠ 0),
                  hhalf, hdiv, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hj]
                simp [aux, hi, j.isLt]
              simpa only [hfree, haux] using hb i hi
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
              simp [σ, hσE u hu]
          have hvar_mem : ∀ u ∈ I.kb.vars,
            2 * u ∈ (CSP.replaceGadgets Bmax templates I.kb).vars := by
            intro u huv
            obtain ⟨c, hc, huc⟩ := List.mem_flatMap.mp huv
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
            obtain ⟨j, hj, hget⟩ := List.getElem_of_mem huc
            have hci := hne I.kb[i] (List.getElem_mem hi)
            have hlen := hWF.1 I.kb[i] (List.getElem_mem hi)
            have hocc := (hgad I.kb[i].rel hci).choose_spec ⟨j, hlen ▸ hj⟩
            obtain ⟨d, hd, hjd⟩ := List.mem_flatMap.mp hocc
            have htpl : d.relabel (Sum.elim (fun p => (false, p.val)) (fun p => (true, p.val))) ∈
                templates I.kb[i].rel := by
              simp only [templates, dummyGad, hci, ↓reduceDIte, CSP.PPGadget.template, CSP.relabel]
              exact List.mem_map.mpr ⟨d, hd, rfl⟩
            have hinst : Constraint.relabel
                (fun p : Bool × ℕ => if p.1 then 2 * (Bmax * i + p.2) +
                  1 else 2 * I.kb[i].scope.getD p.2 0)
                (d.relabel (Sum.elim (fun p => (false, p.val)) (fun p => (true, p.val)))) ∈
                CSP.replaceGadgets Bmax templates I.kb := by
              simp only [CSP.replaceGadgets, List.mem_flatMap]
              exact ⟨(I.kb[i], i), List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]),
                List.mem_map.mpr ⟨_, htpl, rfl⟩⟩
            refine List.mem_flatMap.mpr ⟨_, hinst, ?_⟩
            simp only [Constraint.relabel, List.mem_map]
            refine ⟨(false, j), ⟨Sum.inl ⟨j, hlen ▸ hj⟩, hjd, rfl⟩, ?_⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [List.getD_eq_getElem _ _ hj, hget]
          have hgx_WF : (g I).WellFormed bAr := by
            rw [hgx]
            refine ⟨CSP.wellFormed_replaceGadgets Bmax templates (fun r => by
                simp only [templates, dummyGad]; split_ifs with hr
                · exact (hgad r hr).choose.wellFormed_template
                · intro _ hc; exact nomatch hc) I.kb,
              fun v hv => let ⟨u, hu, he⟩ := List.mem_map.mp hv; he ▸ hvar_mem u (hWF.2.1 u hu),
              fun v hv => let ⟨u, hu, he⟩ := List.mem_map.mp hv; he ▸ hvar_mem u (hWF.2.2 u hu)⟩
          have heq : ∀ E₀ : Finset ℕ, IsExplanation aSem I E₀ ↔
              IsExplanation bSem (g I) (E₀.image (2 * ·)) := by
            intro E₀
            have hsub_iff : E₀ ⊆ I.H.toFinset ↔ E₀.image (2 * ·) ⊆ (g I).H.toFinset := by
              rw [hgx, toFinset_map_eq_image]
              refine ⟨Finset.image_subset_image, fun h u hu => ?_⟩
              obtain ⟨u', hu', he⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ hu))
              have : u' = u := by omega
              rwa [← this]
            have hcons : (∃ σ₀, I.kb.eval aSem σ₀ = true ∧ ∀ v ∈ E₀, σ₀ v = true) ↔
                (∃ σ, (g I).kb.eval bSem σ = true ∧ ∀ v ∈ E₀.image (2 * ·), σ v = true) :=
              ⟨fun ⟨σ₀, h⟩ => let ⟨σ, _, h1, h2⟩ := hlift E₀ σ₀ h; ⟨σ, h1, h2⟩,
               fun ⟨σ, h⟩ => ⟨fun v => σ (2 * v), hsat_iff E₀ σ h⟩⟩
            have hent : (∀ σ₀, I.kb.eval aSem σ₀ = true → (∀ v ∈ E₀, σ₀ v = true) →
              ∀ m ∈ I.M, σ₀ m = true) ↔
                (∀ σ, (g I).kb.eval bSem σ = true → (∀ v ∈ E₀.image (2 * ·), σ v = true) →
                  ∀ m ∈ (g I).M, σ m = true) := by
              constructor
              · intro h σ hkb hE m hm
                rw [hgx] at hm; obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
                obtain ⟨hkb₀, hE₀⟩ := hsat_iff E₀ σ ⟨hkb, hE⟩
                exact h _ hkb₀ hE₀ m₀ hm₀
              · intro h σ₀ hkb₀ hE₀ m₀ hm₀
                obtain ⟨σ, hσeq, hkb, hE⟩ := hlift E₀ σ₀ ⟨hkb₀, hE₀⟩
                rw [← hσeq m₀]
                exact h σ hkb hE (2 * m₀) (by rw [hgx]; exact List.mem_map.mpr ⟨m₀, hm₀, rfl⟩)
            exact ⟨fun ⟨h1, h2, h3⟩ => ⟨hsub_iff.mp h1, hcons.mp h2, hent.mp h3⟩,
                   fun ⟨h1, h2, h3⟩ => ⟨hsub_iff.mpr h1, hcons.mpr h2, hent.mpr h3⟩⟩
          constructor
          · rintro ⟨_, E₀, hE₀⟩
            exact ⟨hgx_WF, E₀.image (2 * ·), (heq E₀).mp hE₀⟩
          · rintro ⟨_, E, hE⟩
            let E₀ := I.H.toFinset.filter fun u => 2 * u ∈ E
            have hEeq : E = E₀.image (2 * ·) := by
              ext v; simp only [E₀, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
              constructor
              · intro hv; have := hE.1 hv; rw [hgx, List.mem_toFinset] at this
                obtain ⟨u, hu, rfl⟩ := List.mem_map.mp this; exact ⟨u, ⟨hu, hv⟩, rfl⟩
              · rintro ⟨u, ⟨_, hu⟩, rfl⟩; exact hu
            exact ⟨hWF, E₀, (heq E₀).mpr (hEeq ▸ hE)⟩
        · have hallne : (I.kb.all fun c => isNE c.rel) = false := by
            rw [List.all_eq_false]; push Not at hne; obtain ⟨c, hc, hce⟩ := hne
            exact ⟨c, hc, by simp [isNE, hce]⟩
          have hgx : g I = abdNoInstance B := by
            dsimp only [g]; rw [hallne, Bool.and_false]; rfl
          rw [hgx]
          refine ⟨fun ⟨_, E, _, ⟨σ, hσ, _⟩, _⟩ => ?_,
            fun h => (abdNoInstance_not_mem_ABD _ _ h).elim⟩
          exfalso; push Not at hne; obtain ⟨c, hc, hce⟩ := hne
          have := (List.all_eq_true.mp hσ) c hc
          have hlen := hWF.1 c hc
          have hmem : (fun i : Fin (aAr c.rel) => σ (c.scope.getD i.val 0)) ∈
              CSP.booleanRelation aAr aSem c.rel := by
            change aSem c.rel (List.ofFn _) = true
            have hsc : List.ofFn (fun i : Fin (aAr c.rel) => σ (c.scope.getD i.val 0)) =
                c.scope.map σ := by
              refine List.ext_getElem (by simp [hlen]) fun j hj hk => ?_
              simp only [List.getElem_ofFn, List.getElem_map]
              rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hk)]
            rwa [hsc]
          rw [hce] at hmem; exact hmem
      · have hval : validAbduction aAr I = false :=
          Bool.eq_false_iff.mpr (mt (validAbduction_eq_true_iff aAr I).mp hWF)
        simp only [g, hval, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun h => (hWF h.1).elim, fun h => (abdNoInstance_not_mem_ABD _ _ h).elim⟩
    · unfold g; split_ifs
      · have hsub_len : (I.H.map (2 * ·)).dedup.length = I.H.dedup.length := by
          rw [← List.toFinset_card_of_nodup (List.nodup_dedup _),
              ← List.toFinset_card_of_nodup (List.nodup_dedup _),
              List.toFinset_dedup, List.toFinset_dedup, toFinset_map_eq_image]
          exact Finset.card_image_of_injective _ (fun a b h => by omega)
        exact le_of_eq hsub_len
      · simp [abdNoInstance]
  -- Step 2: `eqRel`-contraction on `ABD (Rel ⊕ Unit)` → `ABD (Rel ⊕ Unit)` (replacing `eqRel` by
  -- `trivialRel`)!
  let eqArity : Rel ⊕ Unit → ℕ := Sum.elim arity (fun _ => 2)
  let eqSem : Rel ⊕ Unit → List Bool → Bool :=
    Sum.elim sem (fun _ bs => match bs with | [a, b] => a == b | _ => false)
  let encEq : Rel ⊕ Unit ↪ List Bool :=
    Function.Embedding.trans
      ⟨Sum.map id (fun _ => false),
       fun x y h => by
         rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩ <;> simp_all⟩
      (encSum encRel encBool)
  let trivArity : Rel ⊕ Unit → ℕ := Sum.elim arity (fun _ => 1)
  let trivSem : Rel ⊕ Unit → List Bool → Bool := Sum.elim sem (fun _ _ => true)
  have hlang_eq : langOf eqArity eqSem = langOf arity sem ∪ {eqRel} := by
    ext R; simp only [mem_langOf_iff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r | ⟨⟩, rfl⟩
      · exact Or.inl ⟨r, rfl⟩
      · right; ext; · rfl
        · refine heq_of_eq (Set.ext fun a => ?_)
          change Fin 2 → Bool at a
          change eqSem (Sum.inr ()) (List.ofFn a) = true ↔ a 0 = a 1
          simp [eqSem, List.ofFn_succ]
    · rintro (⟨r, rfl⟩ | rfl)
      · exact ⟨Sum.inl r, rfl⟩
      · refine ⟨Sum.inr (), ?_⟩; ext; · rfl
        · refine heq_of_eq (Set.ext fun a => ?_)
          change Fin 2 → Bool at a
          change eqSem (Sum.inr ()) (List.ofFn a) = true ↔ a 0 = a 1
          simp [eqSem, List.ofFn_succ]
  have hlang_triv : langOf trivArity trivSem ⊆ closNeq (langOf arity sem) := by
    rintro _ ⟨r | ⟨⟩, rfl⟩
    · exact subset_closNeq _ ⟨r, rfl⟩
    · convert htriv using 1; ext; · rfl
      · refine heq_of_eq (Set.ext fun a => ?_)
        change trivSem (Sum.inr ()) (List.ofFn a) = true ↔ True
        exact ⟨fun _ => trivial, fun _ => rfl⟩
  have hsub_eq : langOf srcArity srcSem ⊆ closNeq (langOf eqArity eqSem) := by
    rw [hlang_eq]
    intro R hR
    have h1 : R ∈ closNeq (langOf arity sem ∪ {trivialRel, eqRel}) := hsub hR
    have h2 : langOf arity sem ∪ {trivialRel, eqRel} ⊆ closNeq (langOf arity sem ∪ {eqRel}) := by
      refine Set.union_subset (Set.Subset.trans Set.subset_union_left (subset_closNeq _)) ?_
      rintro S (rfl | rfl)
      · exact closNeq_mono Set.subset_union_left htriv
      · exact subset_closNeq _ (Or.inr rfl)
    exact (closNeq_idem _ ▸ closNeq_mono h2) h1
  obtain ⟨f₁, hf₁_poly, hf₁_iff, hf₁_H⟩ :=
    hgad_abd encSrc encEq srcArity srcSem eqArity eqSem hsub_eq
  -- Step 3: Contract `eqRel` atoms in `AbductionInstance (Rel ⊕ Unit)` using `|V|` relaxation
  -- steps.
  let contractEq : AbductionInstance (Rel ⊕ Unit) → AbductionInstance (Rel ⊕ Unit) :=
    contractEqAux eqArity
  have hcontract_poly : ComputableInPolyTime contractEq
      (encAbductionInstance encEq) (encAbductionInstance encEq) :=
    computableInPolyTime_contractEqAux encEq eqArity
  have hcontract_iff : ∀ I, I ∈ ABD eqArity eqSem ↔ contractEq I ∈ ABD trivArity trivSem := by
    intro I
    by_cases hWF : I.WellFormed eqArity
    · have hv : validAbduction eqArity I = true := (validAbduction_eq_true_iff eqArity I).mpr hWF
      set V := I.kb.vars
      set edges := eqEdges I.kb
      let adj (a b : ℕ) : Prop := (a, b) ∈ edges ∨ (b, a) ∈ edges
      let equiv (a b : ℕ) : Prop := Relation.ReflTransGen adj a b
      have hreach_eq : ∀ u ∈ V, ∀ v,
          v ∈ (List.range V.length).foldl (fun R _ => reachStep V edges R) [u] ↔
          v ∈ V ∧ equiv u v := by
        intro u hu
        have hstep_sub : ∀ R, (∀ w ∈ R, w ∈ V) →
            (∀ w ∈ reachStep V edges R, w ∈ V) ∧
            ∀ v, v ∈ reachStep V edges R ↔
              v ∈ V ∧ (v ∈ R ∨ ∃ w ∈ R, adj v w) := by
          intro R _
          refine ⟨fun w hw => (List.mem_filter.mp hw).1, fun v => ?_⟩
          simp only [reachStep, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq,
            Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, adj]
          constructor
          · rintro ⟨hvV, h | ⟨e, he, ⟨rfl, h2⟩ | ⟨rfl, h1⟩⟩⟩
            · exact ⟨hvV, Or.inl h⟩
            · exact ⟨hvV, Or.inr ⟨e.2, h2, Or.inl he⟩⟩
            · exact ⟨hvV, Or.inr ⟨e.1, h1, Or.inr he⟩⟩
          · rintro ⟨hvV, h | ⟨w, hw, he | he⟩⟩
            · exact ⟨hvV, Or.inl h⟩
            · exact ⟨hvV, Or.inr ⟨(v, w), he, Or.inl ⟨rfl, hw⟩⟩⟩
            · exact ⟨hvV, Or.inr ⟨(w, v), he, Or.inr ⟨rfl, hw⟩⟩⟩
        have hiter : ∀ k (v : ℕ),
            v ∈ (List.range k).foldl (fun R _ => reachStep V edges R) [u] →
            v ∈ V ∧ equiv u v := by
          intro k
          induction k with
          | zero =>
            intro v hv; simp only [List.range_zero, List.foldl_nil, List.mem_singleton] at hv
            subst hv; exact ⟨hu, Relation.ReflTransGen.refl⟩
          | succ k ih =>
            intro v hv
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hv
            obtain ⟨hvV, h1 | ⟨w, hw, hadj⟩⟩ := (hstep_sub _ (fun w hw => (ih w hw).1)).2 v |>.mp hv
            · exact ih v h1
            · exact ⟨hvV, (ih w hw).2.tail (hadj.symm)⟩
        intro v
        refine ⟨hiter V.length v, fun ⟨hvV, heq⟩ => ?_⟩
        have hmono_k : ∀ k w, w ∈ (List.range k).foldl (fun R _ => reachStep V edges R) [u] →
            w ∈ (List.range (k + 1)).foldl (fun R _ => reachStep V edges R) [u] := by
          intro k w hw
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact (hstep_sub _ (fun z hz => (hiter k z hz).1)).2 w |>.mpr ⟨(hiter k w hw).1,
            Or.inl hw⟩
        have hfix : ∃ k ≤ V.length,
            ∀ w, w ∈ (List.range (k + 1)).foldl (fun R _ => reachStep V edges R) [u] →
              w ∈ (List.range k).foldl (fun R _ => reachStep V edges R) [u] := by
          by_contra hno; push Not at hno
          have hstrict : ∀ k ≤ V.length,
              ((List.range k).foldl (fun R _ => reachStep V edges R) [u]).toFinset.card <
              ((List.range (k + 1)).foldl (fun R _ => reachStep V edges R) [u]).toFinset.card := by
            intro k hk
            obtain ⟨w, hw1, hw2⟩ := hno k hk
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨fun z hz => List.mem_toFinset.mpr (hmono_k k z (List.mem_toFinset.mp hz)),
               fun he => hw2 (List.mem_toFinset.mp (he ▸ List.mem_toFinset.mpr hw1))⟩)
          have hge : ∀ k ≤ V.length + 1,
              k ≤ ((List.range k).foldl (fun R _ => reachStep V edges R) [u]).toFinset.card := by
            intro k; induction k with
            | zero => intro _; simp
            | succ k ih => intro hk; have := ih (by omega); have := hstrict k (by omega); omega
          have hcard_le : ((List.range (V.length +
            1)).foldl (fun R _ => reachStep V edges R) [u]).toFinset.card ≤
              V.toFinset.card :=
            Finset.card_le_card fun z hz =>
              List.mem_toFinset.mpr (hiter _ z (List.mem_toFinset.mp hz)).1
          have hVcard : V.toFinset.card ≤ V.length := List.toFinset_card_le V
          have := hge (V.length + 1) le_rfl; omega
        obtain ⟨k, hk, hfixed⟩ := hfix
        have hle_len : ∀ w, w ∈ (List.range k).foldl (fun R _ => reachStep V edges R) [u] →
            w ∈ (List.range V.length).foldl (fun R _ => reachStep V edges R) [u] := by
          have hstep_le : ∀ d w,
              w ∈ (List.range k).foldl (fun R _ => reachStep V edges R) [u] →
              w ∈ (List.range (k + d)).foldl (fun R _ => reachStep V edges R) [u] := by
            intro d; induction d with
            | zero => intro w hw; exact hw
            | succ d ih => intro w hw; exact hmono_k (k + d) w (ih w hw)
          intro w hw; have := hstep_le (V.length - k) w hw; rwa [Nat.add_sub_cancel' hk] at this
        have hmem_k : ∀ w, equiv u w →
            w ∈ (List.range k).foldl (fun R _ => reachStep V edges R) [u] := by
          have hbase : u ∈ (List.range k).foldl (fun R _ => reachStep V edges R) [u] := by
            have hup : ∀ d, u ∈ (List.range d).foldl (fun R _ => reachStep V edges R) [u] := by
              intro d; induction d with
              | zero => simp
              | succ d ih => exact hmono_k d u ih
            exact hup k
          intro w hw
          induction hw with
          | refl => exact hbase
          | @tail b c _ hbc ih =>
            have hmem_c : c ∈ V := by
              rcases hbc with he | he
              · simp only [edges, eqEdges, List.mem_flatMap] at he
                obtain ⟨d, hd, hsome⟩ := he
                rcases d with ⟨r | ⟨⟩, sc⟩; · simp at hsome
                rcases sc with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;>
                  simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at hsome
                obtain ⟨rfl, rfl⟩ := hsome
                exact List.mem_flatMap.mpr ⟨_, hd, by simp⟩
              · simp only [edges, eqEdges, List.mem_flatMap] at he
                obtain ⟨d, hd, hsome⟩ := he
                rcases d with ⟨r | ⟨⟩, sc⟩; · simp at hsome
                rcases sc with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;>
                  simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at hsome
                obtain ⟨rfl, rfl⟩ := hsome
                exact List.mem_flatMap.mpr ⟨_, hd, by simp⟩
            have hstep_c : c ∈ (List.range (k + 1)).foldl (fun R _ => reachStep V edges R) [u] := by
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              exact (hstep_sub _ (fun z hz => (hiter k z hz).1)).2 c |>.mpr
                ⟨hmem_c, Or.inr ⟨b, ih, hbc.symm⟩⟩
            exact hfixed c hstep_c
        exact hle_len v (hmem_k v heq)
      have hrep_mem : ∀ u ∈ V, repOf V edges u ∈ V := fun u hu => by
        unfold repOf; dsimp only
        cases hf : V.find? _ with
        | none => exact hu
        | some w => exact List.mem_of_find?_eq_some hf
      have hrep_equiv : ∀ u ∈ V, equiv u (repOf V edges u) := by
        intro u hu; unfold repOf; dsimp only
        have hmem_u : u ∈ (List.range V.length).foldl (fun R _ => reachStep V edges R) [u] :=
          (hreach_eq u hu u).mpr ⟨hu, Relation.ReflTransGen.refl⟩
        cases hfind : V.find? (fun v =>
            ((List.range V.length).foldl (fun R _ => reachStep V edges R) [u]).contains v) with
        | none =>
          exfalso; exact absurd (List.find?_eq_none.mp hfind u hu)
            (by simp [List.contains_eq_mem, hmem_u])
        | some w =>
          simp only [Option.getD_some]
          have hcw : w ∈ (List.range V.length).foldl (fun R _ => reachStep V edges R) [u] := by
            have := List.find?_some hfind
            rwa [List.contains_eq_mem, decide_eq_true_eq] at this
          exact ((hreach_eq u hu w).mp hcw).2
      have hequiv_symm : ∀ {a b}, equiv a b → equiv b a := fun h => by
        induction h with
        | refl => exact .refl
        | tail _ hbc ih => exact (Relation.ReflTransGen.single (r := adj) hbc.symm).trans ih
      have hrep_eq_of_equiv : ∀ u ∈ V, ∀ v ∈ V, equiv u v → repOf V edges u = repOf V edges v := by
        intro u hu v hv huv; unfold repOf; dsimp only
        have hfeq : V.find? (fun w =>
              ((List.range V.length).foldl (fun R _ => reachStep V edges R) [u]).contains w) =
            V.find? (fun w =>
              ((List.range V.length).foldl (fun R _ => reachStep V edges R) [v]).contains w) := by
          congr 1; funext w
          rw [Bool.eq_iff_iff]
          simp only [List.contains_eq_mem, decide_eq_true_eq, hreach_eq u hu, hreach_eq v hv]
          exact ⟨fun ⟨hwV, huw⟩ => ⟨hwV, (hequiv_symm huv).trans huw⟩,
                 fun ⟨hwV, hvw⟩ => ⟨hwV, huv.trans hvw⟩⟩
        rw [hfeq]
        cases hf : V.find? (fun w =>
            ((List.range V.length).foldl (fun R _ => reachStep V edges R) [v]).contains w) with
        | none =>
          exfalso; exact absurd (List.find?_eq_none.mp hf v hv)
            (by simp [List.contains_eq_mem, (hreach_eq v hv v).mpr ⟨hv,
              Relation.ReflTransGen.refl⟩])
        | some w => rfl
      have hI : contractEq I =
          ⟨(I.kb.flatMap fun c => match c.rel with
              | Sum.inl r => [⟨Sum.inl r, c.scope.map (repOf V edges)⟩]
              | Sum.inr () => []) ++
            ((I.H ++ I.M).map fun v => ⟨Sum.inr (), [repOf V edges v]⟩),
           I.H.map (repOf V edges), I.M.map (repOf V edges)⟩ := by
        dsimp only [contractEq, contractEqAux]; rw [hv]; rfl
      have hkb_eval_iff : ∀ σ : ℕ → Bool,
          I.kb.eval eqSem σ = true ↔
          (∀ u ∈ V, ∀ v ∈ V, equiv u v → σ u = σ v) ∧
          (contractEq I).kb.eval trivSem σ = true := by
        intro σ; rw [hI]
        constructor
        · intro hkb
          have hadj_eq : ∀ a b, adj a b → σ a = σ b := by
            rintro a b (he | he)
            · simp only [edges, eqEdges, List.mem_flatMap] at he
              obtain ⟨c, hc, hsome⟩ := he
              rcases c with ⟨r | ⟨⟩, sc⟩; · simp at hsome
              rcases sc with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;>
                simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at hsome
              obtain ⟨rfl, rfl⟩ := hsome
              simpa [Constraint.eval, eqSem] using (List.all_eq_true.mp hkb) _ hc
            · simp only [edges, eqEdges, List.mem_flatMap] at he
              obtain ⟨c, hc, hsome⟩ := he
              rcases c with ⟨r | ⟨⟩, sc⟩; · simp at hsome
              rcases sc with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;>
                simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at hsome
              obtain ⟨rfl, rfl⟩ := hsome
              simpa [Constraint.eval,
                eqSem] using (beq_iff_eq.mp ((List.all_eq_true.mp hkb) _ hc)).symm
          have hequiv_eq : ∀ u v, equiv u v → σ u = σ v := fun u v h => by
            induction h with
            | refl => rfl
            | tail _ hbc ih => exact ih.trans (hadj_eq _ _ hbc)
          refine ⟨fun u _ v _ h => hequiv_eq u v h, ?_⟩
          rw [CSP.eval, List.all_append, Bool.and_eq_true]
          refine ⟨List.all_eq_true.mpr fun d hd => ?_, List.all_eq_true.mpr fun d hd => ?_⟩
          · obtain ⟨c, hc, hsome⟩ := List.mem_flatMap.mp hd
            rcases c with ⟨r | ⟨⟩, sc⟩
            · simp only [List.mem_singleton] at hsome; subst hsome
              have hsc : sc.map (fun v => σ (repOf V edges v)) = sc.map σ := by
                refine List.map_congr_left fun u hu => ?_
                have huV : u ∈ V := List.mem_flatMap.mpr ⟨⟨Sum.inl r, sc⟩, hc, hu⟩
                exact (hequiv_eq u _ (hrep_equiv u huV)).symm
              simpa [Constraint.eval, trivSem, eqSem, List.map_map, Function.comp_def, hsc] using
                (List.all_eq_true.mp hkb) _ hc
            · simp at hsome
          · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hd; simp [Constraint.eval, trivSem]
        · rintro ⟨heqσ, hkb'⟩
          rw [CSP.eval, List.all_eq_true]
          intro c hc
          rcases c with ⟨r | ⟨⟩, sc⟩
          · have hmem : (⟨Sum.inl r, sc.map (repOf V edges)⟩ : Constraint (Rel ⊕ Unit) ℕ) ∈
                (I.kb.flatMap fun c => match c.rel with
                  | Sum.inl r => [⟨Sum.inl r, c.scope.map (repOf V edges)⟩]
                  | Sum.inr () => []) ++
                ((I.H ++ I.M).map fun v => ⟨Sum.inr (), [repOf V edges v]⟩) :=
              List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨Sum.inl r, sc⟩, hc,
                List.mem_singleton_self _⟩)
            have hce := (List.all_eq_true.mp hkb') _ hmem
            have hsc : sc.map (fun v => σ (repOf V edges v)) = sc.map σ := by
              refine List.map_congr_left fun u hu => ?_
              have huV : u ∈ V := List.mem_flatMap.mpr ⟨⟨Sum.inl r, sc⟩, hc, hu⟩
              exact (heqσ u huV _ (hrep_mem u huV) (hrep_equiv u huV)).symm
            simpa [Constraint.eval, trivSem, eqSem, List.map_map, Function.comp_def, hsc] using hce
          · have hlen := hWF.1 ⟨Sum.inr (), sc⟩ hc
            rcases sc with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [eqArity] at hlen
            have haV : a ∈ V := List.mem_flatMap.mpr ⟨⟨Sum.inr (), [a, b]⟩, hc, by simp⟩
            have hbV : b ∈ V := List.mem_flatMap.mpr ⟨⟨Sum.inr (), [a, b]⟩, hc, by simp⟩
            have hedge : (a, b) ∈ edges := List.mem_flatMap.mpr ⟨⟨Sum.inr (), [a, b]⟩, hc,
              List.mem_singleton_self _⟩
            have hab : σ a = σ b := heqσ a haV b hbV (Relation.ReflTransGen.single (Or.inl hedge))
            simp [Constraint.eval, eqSem, hab]
      have hWF' : (contractEq I).WellFormed trivArity := by
        rw [hI]
        refine ⟨fun c hc => ?_, fun v hv' => ?_, fun v hv' => ?_⟩
        · rcases List.mem_append.mp hc with h1 | h2
          · obtain ⟨d, hd, hsome⟩ := List.mem_flatMap.mp h1
            rcases d with ⟨r | ⟨⟩, sc⟩
            · simp only [List.mem_singleton] at hsome; subst hsome
              simpa [trivArity, eqArity] using hWF.1 ⟨Sum.inl r, sc⟩ hd
            · simp at hsome
          · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h2; rfl
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv'
          exact List.mem_flatMap.mpr ⟨⟨Sum.inr (), [repOf V edges u]⟩,
            List.mem_append_right _ (List.mem_map.mpr ⟨u, List.mem_append_left _ hu, rfl⟩), by simp⟩
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv'
          exact List.mem_flatMap.mpr ⟨⟨Sum.inr (), [repOf V edges u]⟩,
            List.mem_append_right _ (List.mem_map.mpr ⟨u, List.mem_append_right _ hu, rfl⟩),
              by simp⟩
      constructor
      · rintro ⟨_, E, hsubE, ⟨σ, hσkb, hσE⟩, hentE⟩
        obtain ⟨heqσ, hσkb'⟩ := (hkb_eval_iff σ).mp hσkb
        refine ⟨hWF', E.image (repOf V edges), ?_, ⟨σ, hσkb', ?_⟩, ?_⟩
        · rw [hI, toFinset_map_eq_image]; exact Finset.image_subset_image hsubE
        · intro v hv'; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv'
          have huV : u ∈ V := hWF.2.1 u (List.mem_toFinset.mp (hsubE hu))
          rw [← heqσ u huV _ (hrep_mem u huV) (hrep_equiv u huV)]; exact hσE u hu
        · intro τ hτkb' hτE m hm
          rw [hI] at hm; obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
          let τ₀ : ℕ → Bool := fun u => τ (repOf V edges u)
          have hτ₀kb : I.kb.eval eqSem τ₀ = true := by
            rw [hkb_eval_iff]
            refine ⟨fun u hu v hv huv => by simp [τ₀, hrep_eq_of_equiv u hu v hv huv], ?_⟩
            have hsame_kb : (contractEq I).kb.eval trivSem τ₀ =
              (contractEq I).kb.eval trivSem τ := by
              rw [hI, CSP.eval, CSP.eval, List.all_append, List.all_append]
              congr 1
              · refine list_all_congr_mem fun c hc => ?_
                obtain ⟨d, hd, hsome⟩ := List.mem_flatMap.mp hc
                rcases d with ⟨r | ⟨⟩, sc⟩
                · simp only [List.mem_singleton] at hsome; subst hsome
                  have hidem : sc.map (fun v => τ (repOf V edges (repOf V edges v))) =
                      sc.map (fun v => τ (repOf V edges v)) := by
                    refine List.map_congr_left fun u hu => ?_
                    have huV : u ∈ V := List.mem_flatMap.mpr ⟨⟨Sum.inl r, sc⟩, hd, hu⟩
                    rw [hrep_eq_of_equiv _ (hrep_mem u huV) _ huV (hequiv_symm (hrep_equiv u huV))]
                  simp [Constraint.eval, trivSem, τ₀, List.map_map, Function.comp_def, hidem]
                · simp at hsome
              · refine list_all_congr_mem fun c hc => ?_
                obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc; rfl
            rwa [hsame_kb]
          exact hentE τ₀ hτ₀kb (fun u hu => hτE _ (Finset.mem_image_of_mem _ hu)) m₀ hm₀
      · rintro ⟨_, E', hsubE', ⟨σ', hσ'kb', hσ'E'⟩, hentE'⟩
        let E : Finset ℕ := I.H.toFinset.filter fun u => repOf V edges u ∈ E'
        let σ : ℕ → Bool := fun u => σ' (repOf V edges u)
        have hσkb : I.kb.eval eqSem σ = true := by
          rw [hkb_eval_iff]
          refine ⟨fun u hu v hv huv => by simp [σ, hrep_eq_of_equiv u hu v hv huv], ?_⟩
          have hsame_kb : (contractEq I).kb.eval trivSem σ = (contractEq I).kb.eval trivSem σ' := by
            rw [hI, CSP.eval, CSP.eval, List.all_append, List.all_append]
            congr 1
            · refine list_all_congr_mem fun c hc => ?_
              obtain ⟨d, hd, hsome⟩ := List.mem_flatMap.mp hc
              rcases d with ⟨r | ⟨⟩, sc⟩
              · simp only [List.mem_singleton] at hsome; subst hsome
                have hidem : sc.map (fun v => σ' (repOf V edges (repOf V edges v))) =
                    sc.map (fun v => σ' (repOf V edges v)) := by
                  refine List.map_congr_left fun u hu => ?_
                  have huV : u ∈ V := List.mem_flatMap.mpr ⟨⟨Sum.inl r, sc⟩, hd, hu⟩
                  rw [hrep_eq_of_equiv _ (hrep_mem u huV) _ huV (hequiv_symm (hrep_equiv u huV))]
                simp [Constraint.eval, trivSem, σ, List.map_map, Function.comp_def, hidem]
              · simp at hsome
            · refine list_all_congr_mem fun c hc => ?_
              obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc; rfl
          rwa [hsame_kb]
        refine ⟨hWF, E, Finset.filter_subset _ _, ⟨σ, hσkb,
          fun u hu => hσ'E' _ (Finset.mem_filter.mp hu).2⟩,
          fun τ hτkb hτE m hm => ?_⟩
        obtain ⟨heqτ, hτkb'⟩ := (hkb_eval_iff τ).mp hτkb
        have hτE' : ∀ v ∈ E', τ v = true := fun v hv' => by
          have := hsubE' hv'
          rw [hI, List.mem_toFinset] at this
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp this
          have huV : u ∈ V := hWF.2.1 u hu
          rw [← heqτ u huV _ (hrep_mem u huV) (hrep_equiv u huV)]
          exact hτE u (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu, hv'⟩)
        have hmV : m ∈ V := hWF.2.2 m hm
        rw [heqτ m hmV _ (hrep_mem m hmV) (hrep_equiv m hmV)]
        exact hentE' τ hτkb' hτE' (repOf V edges m) (by rw [hI]; exact List.mem_map.mpr ⟨m, hm,
          rfl⟩)
    · have hv : validAbduction eqArity I = false :=
        Bool.eq_false_iff.mpr (mt (validAbduction_eq_true_iff eqArity I).mp hWF)
      simp only [contractEq, contractEqAux, hv, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun h => (hWF h.1).elim, fun h => (abdNoInstance_not_mem_ABD _ _ h).elim⟩
  have hcontract_H : ∀ I, (contractEq I).H.dedup.length ≤ I.H.dedup.length := by
    intro I; unfold contractEq contractEqAux; split_ifs
    · have hcard : ((I.H.map (repOf I.kb.vars (eqEdges I.kb))).dedup).length ≤
      I.H.dedup.length := by
        rw [← List.toFinset_card_of_nodup (List.nodup_dedup _),
            ← List.toFinset_card_of_nodup (List.nodup_dedup _),
            List.toFinset_dedup, List.toFinset_dedup, toFinset_map_eq_image]
        exact Finset.card_image_le
      exact hcard
    · simp [abdNoInstance]
  obtain ⟨f₃, hf₃_poly, hf₃_iff, hf₃_H⟩ :=
    hgad_abd encEq encRel trivArity trivSem arity sem hlang_triv
  exact ⟨fun I => f₃ (contractEq (f₁ I)),
    hf₃_poly.comp (hcontract_poly.comp hf₁_poly),
    fun I => (hf₁_iff I).trans ((hcontract_iff _).trans (hf₃_iff _)),
    fun I => (hf₃_H _).trans ((hcontract_H _).trans (hf₁_H I))⟩

end Papers.arxiv_2607_21183
