module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sk Ruhul Azgor, Diptarka Chakraborty, Le
   Van Cuong, Debarati Das, Tien Long Nguyen, "Hardness of Approximation of Rank Aggregation on
   Ulam Metric", arXiv:2608.29180, https://arxiv.org/abs/2608.29180. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29180.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.PolyTime.CSP.Vars
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subsections 3.1–3.3: Parity-Sensitive Local Gadget, Reduction, and Gadget Scores

This module formalizes Subsections 3.1–3.3 (plus Lemma 3.7) of `arXiv:2608.29180` under standard
Lean axioms:

* **Subsection 3.1**: the three-symbol parity-sensitive gadget `P₁ = abc`, `P₂ = bca` on `Fin 3`,
  its subset score `localScore`, **Lemma 3.2** (`lem_score_table`), **Lemma 3.7**
  (`lem_replacement`), the affine parity class `R_λ`, and coordinate polarity balance.
* **Subsection 3.2**: the polynomial-time reduction `reduceMaxE3Lin` mapping a 3-variable linear
  system `E : CSP Bool ℕ` with `q` equations to four permutations `Π_E = [π₁, π₂, σ₁, σ₂]` over
  `N + M = 36q + 1` symbols (`N = 12q` non-anchor symbols and `M = 2N + 1 = 24q + 1` anchor
  symbols), together with its `ComputableInPolyTime` certificate and polarity balance equation (1).
* **Subsection 3.3**: **Lemma 3.3** (`lem_block_decomposition`), gadget scores `eqScoreU` (`u(S)`)
  and `consistencyScoreV` (`v(S)`), **Lemma 3.4** (`lem_equation_score`), and **Lemma 3.5**
  (`lem_beta_lcs`).
-/

public section

namespace Papers.arxiv_2608_29180

open PaperLib Cslib.Algorithms.Lean.EditDistance Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Subsection 3.1: Parity-sensitive three-symbol local gadget (Lemma 3.2 & Lemma 3.7) -/

/-- First local three-symbol permutation `P₁ = abc` on `Fin 3 = {0, 1, 2}`
(`inapproximability.tex:242`). -/
def localP1 : Ranking (Finset.univ : Finset (Fin 3)) where
  toList := [0, 1, 2]
  nodup := by decide
  mem_iff x := by fin_cases x <;> decide

/-- Second local three-symbol permutation `P₂ = bca` on `Fin 3 = {0, 1, 2}`
(`inapproximability.tex:242, 303`). -/
def localP2 : Ranking (Finset.univ : Finset (Fin 3)) where
  toList := [1, 2, 0]
  nodup := by decide
  mem_iff x := by fin_cases x <;> decide

/-- Local subset score `h(T) = |T| + LCS(P₁|_T, P₂|_T)` for `T ⊆ {a, b, c}`
(`inapproximability.tex:246, 255`). -/
@[expose] def localScore (T : Finset (Fin 3)) : ℕ :=
  T.card + lcsLength (localP1.toList.filter (· ∈ T)) (localP2.toList.filter (· ∈ T))

/-- `localScore T` equals `Ranking.subsetPairScore localP1 localP2 T`. -/
theorem localScore_eq_subsetPairScore (T : Finset (Fin 3)) :
    localScore T = Ranking.subsetPairScore localP1 localP2 T := by
  rw [Ranking.subsetPairScore_eq, Finset.inter_eq_right.mpr (Finset.subset_univ T)]
  rfl

/-- `localScore T` equals `max_{τ ∈ P(T)} (LCS(τ, P₁|_T) + LCS(τ, P₂|_T))`
(`inapproximability.tex:246`). -/
theorem localScore_eq_twoRankingScore (T : Finset (Fin 3)) :
    localScore T = Ranking.twoRankingScore (localP1.restrict T) (localP2.restrict T) := by
  rw [Ranking.twoRankingScore_eq_card_add_lcsLength, Ranking.restrict_toList,
    Ranking.restrict_toList, Finset.inter_eq_right.mpr (Finset.subset_univ T)]
  rfl

/-- Explicit values of `h(T)` on all eight subsets of `{0, 1, 2}` (`inapproximability.tex:258–260`):
`0, 2, 2, 2, 3, 3, 4, 5`. -/
theorem localScore_values :
    localScore ∅ = 0 ∧
    localScore {0} = 2 ∧
    localScore {1} = 2 ∧
    localScore {2} = 2 ∧
    localScore {0, 1} = 3 ∧
    localScore {0, 2} = 3 ∧
    localScore {1, 2} = 4 ∧
    localScore {0, 1, 2} = 5 := by
  decide

/-- **Lemma 3.2** (`lem:score-table`, `inapproximability.tex:250–252`): the sum of `h(T)` over the
four odd-cardinality subsets of `{a, b, c}` is `11`, whereas its sum over the four even-cardinality
subsets is `10`. -/
theorem lem_score_table :
    (((Finset.univ : Finset (Finset (Fin 3))).filter fun T => Odd T.card).sum localScore = 11) ∧
    (((Finset.univ : Finset (Finset (Fin 3))).filter fun T => Even T.card).sum localScore =
      10) := by
  decide

/-- **Lemma 3.7** (`lem:replacement`, `inapproximability.tex:814–819`): for all
`S, T ⊆ {a, b, c}`, `h(T) - h(S) ≤ 2 |T \ S| - |S \ T|`. -/
theorem lem_replacement (S T : Finset (Fin 3)) :
    (localScore T : ℤ) - (localScore S : ℤ) ≤
      2 * ((T \ S).card : ℤ) - ((S \ T).card : ℤ) := by
  rw [localScore_eq_subsetPairScore, localScore_eq_subsetPairScore]
  exact Ranking.subsetPairScore_sub_le localP1 localP2 (Finset.subset_univ S) (Finset.subset_univ T)

/-- Fixed enumeration of the four bit-triples in the affine parity class
`R_λ = {r ∈ {0, 1}³ : r₁ ⊕ r₂ ⊕ r₃ = 1 ⊕ λ}` (`inapproximability.tex:267, 295`). -/
@[expose] def parityClassList : Bool → List (Bool × Bool × Bool)
  | false => [(true, false, false), (false, true, false), (false, false, true), (true, true, true)]
  | true => [(false, false, false), (true, true, false), (true, false, true), (false, true, true)]

/-- Coordinate projection `r_t` (`t ∈ Fin 3`) of a 3-bit vector `r`. -/
@[expose] def coordBit (r : Bool × Bool × Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => r.1
  | ⟨1, _⟩ => r.2.1
  | ⟨2, _⟩ => r.2.2

/-- Coordinatewise XOR `f ⊕ r` on 3-bit vectors. -/
@[expose] def xorBits (f r : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (f.1 ^^ r.1, f.2.1 ^^ r.2.1, f.2.2 ^^ r.2.2)

/-- Subset `T_u ⊆ Fin 3` with indicator bit-vector `u` (`inapproximability.tex:275`). -/
@[expose] def subsetOfBits (u : Bool × Bool × Bool) : Finset (Fin 3) :=
  Finset.univ.filter fun t => coordBit u t

@[simp]
theorem length_parityClassList (lam : Bool) : (parityClassList lam).length = 4 := by
  cases lam <;> rfl

theorem nodup_parityClassList (lam : Bool) : (parityClassList lam).Nodup := by
  cases lam <;> decide

theorem mem_parityClassList_iff (lam : Bool) (r : Bool × Bool × Bool) :
    r ∈ parityClassList lam ↔ parity3 r.1 r.2.1 r.2.2 = !lam := by
  rcases r with ⟨r₁, r₂, r₃⟩
  cases lam <;> cases r₁ <;> cases r₂ <;> cases r₃ <;> decide

/-- Coordinate polarity balance of `R_λ` (`inapproximability.tex:287, 324`): for each coordinate
`t ∈ Fin 3` and polarity `p ∈ {0, 1}`, exactly `2` vectors in `R_λ` have `r_t = p`. -/
theorem countP_coordBit_parityClassList (lam : Bool) (t : Fin 3) (p : Bool) :
    ((parityClassList lam).countP fun r => coordBit r t == p) = 2 := by
  cases lam <;> fin_cases t <;> cases p <;> decide

/-- Symmetrized parity-class sum (`inapproximability.tex:277–283`): translating `R_λ` by `f` yields
total `localScore` equal to `11` if `parity(f) = λ` and `10` otherwise. -/
theorem sum_parityClassList_localScore (lam : Bool) (f : Bool × Bool × Bool) :
    ((parityClassList lam).map fun r => localScore (subsetOfBits (xorBits f r))).sum =
      if parity3 f.1 f.2.1 f.2.2 == lam then 11 else 10 := by
  rcases f with ⟨f₁, f₂, f₃⟩
  cases lam <;> cases f₁ <;> cases f₂ <;> cases f₃ <;> decide

/-! ### Subsection 3.2: Reduction from MAX-E3-LIN-2 to Four-Input Ulam Median -/

/-- `t`-th variable occurrence `x_{j, t}` of constraint `e` (`t ∈ Fin 3`). -/
@[expose] def eqVar (e : Constraint Bool ℕ) : Fin 3 → ℕ
  | ⟨0, _⟩ => e.scope.headD 0
  | ⟨1, _⟩ => e.scope.tail.headD 0
  | ⟨2, _⟩ => e.scope.tail.tail.headD 0

theorem eval_paritySem_eq_eqVar {e : Constraint Bool ℕ} (he : e.scope.length = 3) (σ : ℕ → Bool) :
    Constraint.eval CSP.paritySem σ e =
      (parity3 (σ (eqVar e 0)) (σ (eqVar e 1)) (σ (eqVar e 2)) == e.rel) := by
  rcases he_eq : e.scope with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, rest⟩⟩⟩⟩
  · rw [he_eq] at he; simp at he
  · rw [he_eq] at he; simp at he
  · rw [he_eq] at he; simp at he
  · dsimp only [Constraint.eval, eqVar]
    rw [he_eq]
    simp only [List.map_cons, List.map_nil, List.headD_cons, List.tail_cons, paritySem_eq_parity3]
  · rw [he_eq] at he; simp at he

theorem eqVar_mem_scope {e : Constraint Bool ℕ} (he : e.scope.length = 3) (t : Fin 3) :
    eqVar e t ∈ e.scope := by
  rcases he_eq : e.scope with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, rest⟩⟩⟩⟩
  · rw [he_eq] at he; simp at he
  · rw [he_eq] at he; simp at he
  · rw [he_eq] at he; simp at he
  · fin_cases t <;> simp [eqVar, he_eq]
  · rw [he_eq] at he; simp at he

/-- Non-anchor alphabet `Σ = {0, …, 12q - 1}` of size `N = 12q` (`inapproximability.tex:297`). -/
@[expose] def nonAnchorAlphabet (q : ℕ) : Finset ℕ := Finset.range (12 * q)

/-- Anchor alphabet `Σ_Z = {12q, …, 36q}` of size `M = 24q + 1` (`inapproximability.tex:329`). -/
@[expose] def anchorAlphabet (q : ℕ) : Finset ℕ :=
  (Finset.range (24 * q + 1)).map ⟨(12 * q + ·), add_right_injective (12 * q)⟩

/-- Combined alphabet `Σ ⊔ Σ_Z = {0, …, 36q}` of size `36q + 1` (`inapproximability.tex:335`). -/
@[expose] def fullAlphabet (q : ℕ) : Finset ℕ := Finset.range (36 * q + 1)

theorem disjoint_nonAnchor_anchor (q : ℕ) : Disjoint (nonAnchorAlphabet q) (anchorAlphabet q) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [nonAnchorAlphabet, anchorAlphabet, Finset.mem_range, Finset.mem_map,
    Function.Embedding.coeFn_mk] at hx₁ hx₂
  obtain ⟨k, _, rfl⟩ := hx₂
  omega

theorem nonAnchor_union_anchor (q : ℕ) :
    nonAnchorAlphabet q ∪ anchorAlphabet q = fullAlphabet q := by
  ext x
  simp only [Finset.mem_union, nonAnchorAlphabet, anchorAlphabet, fullAlphabet, Finset.mem_range,
    Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro (h | ⟨k, hk, rfl⟩) <;> omega
  · intro hx
    by_cases h : x < 12 * q
    · exact Or.inl h
    · exact Or.inr ⟨x - 12 * q, by omega, by omega⟩

@[simp]
theorem card_nonAnchorAlphabet (q : ℕ) : (nonAnchorAlphabet q).card = 12 * q :=
  Finset.card_range _

@[simp]
theorem card_anchorAlphabet (q : ℕ) : (anchorAlphabet q).card = 24 * q + 1 := by
  simp [anchorAlphabet]

@[simp]
theorem card_fullAlphabet (q : ℕ) : (fullAlphabet q).card = 36 * q + 1 :=
  Finset.card_range _

theorem mem_nonAnchorAlphabet {q ξ : ℕ} : ξ ∈ nonAnchorAlphabet q ↔ ξ < 12 * q :=
  Finset.mem_range

/-- Embedding `ι_{j, s}⁻¹ : Fin 3 ↪ ℕ` mapping `{0, 1, 2}` onto the 3-symbol gadget block
`Σ_{j, r^{(s)}} = {12j + 3s, 12j + 3s + 1, 12j + 3s + 2}` (`inapproximability.tex:297, 509`). -/
def copyEmb (j : ℕ) (s : Fin 4) : Fin 3 ↪ ℕ where
  toFun t := 12 * j + 3 * s.1 + t.1
  inj' t₁ t₂ h := by dsimp at h; exact Fin.ext (by omega)

@[simp]
theorem copyEmb_apply (j : ℕ) (s : Fin 4) (t : Fin 3) :
    copyEmb j s t = 12 * j + 3 * s.1 + t.1 := by rfl

/-- Three-symbol gadget alphabet `Σ_{j, r^{(s)}}` (`inapproximability.tex:297`). -/
@[expose] def copyBlock (j : ℕ) (s : Fin 4) : Finset ℕ :=
  Finset.univ.map (copyEmb j s)

theorem mem_copyBlock {j : ℕ} {s : Fin 4} {ξ : ℕ} :
    ξ ∈ copyBlock j s ↔ ∃ t : Fin 3, copyEmb j s t = ξ := by
  simp [copyBlock]

/-- Twelve-symbol equation alphabet `Σ_j = ⋃_{s < 4} Σ_{j, r^{(s)}}`
(`inapproximability.tex:297`). -/
def eqBlock (j : ℕ) : Finset ℕ :=
  (Finset.range 12).map ⟨(12 * j + ·), add_right_injective (12 * j)⟩

/-- Variable assignment map `var : Σ → ℕ` (`inapproximability.tex:299`). -/
@[expose] def symVar (E : CSP Bool ℕ) (ξ : ℕ) : ℕ :=
  eqVar (E.getD (ξ / 12) ⟨false, [0, 0, 0]⟩) ⟨ξ % 3, Nat.mod_lt _ (by decide)⟩

/-- Polarity map `pol : Σ → Bool` (`inapproximability.tex:299`). -/
@[expose] def symPol (E : CSP Bool ℕ) (ξ : ℕ) : Bool :=
  coordBit ((parityClassList (E.getD (ξ / 12) ⟨false, [0, 0, 0]⟩).rel).getD
    ((ξ % 12) / 3) (false, false, false)) ⟨ξ % 3, Nat.mod_lt _ (by decide)⟩

theorem symVar_copyEmb {E : CSP Bool ℕ} {j : ℕ} (hj : j < E.length) (s : Fin 4) (t : Fin 3) :
    symVar E (copyEmb j s t) = eqVar E[j] t := by
  have hdiv : (12 * j + 3 * s.1 + t.1) / 12 = j := by omega
  have hmod : (12 * j + 3 * s.1 + t.1) % 3 = t.1 := by omega
  dsimp only [symVar]
  rw [copyEmb_apply, hdiv, List.getD_eq_getElem _ _ hj]
  congr 1
  exact Fin.ext hmod

theorem symPol_copyEmb {E : CSP Bool ℕ} {j : ℕ} (hj : j < E.length) (s : Fin 4) (t : Fin 3) :
    symPol E (copyEmb j s t) = coordBit ((parityClassList E[j].rel)[s.1]'(by simp)) t := by
  have hdiv : (12 * j + 3 * s.1 + t.1) / 12 = j := by omega
  have hs : ((12 * j + 3 * s.1 + t.1) % 12) / 3 = s.1 := by omega
  have hmod : (12 * j + 3 * s.1 + t.1) % 3 = t.1 := by omega
  have hslt : s.1 < (parityClassList E[j].rel).length := by simp
  dsimp only [symPol]
  rw [copyEmb_apply, hdiv, hs, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hslt]
  congr 1
  exact Fin.ext hmod

/-- First-occurrence duplicate-free list of occurring variables `𝒳` of `E`. -/
@[expose] def distinctVarsOf (E : CSP Bool ℕ) : List ℕ :=
  E.vars.eraseDupsBy (fun a b => decide (a = b))

theorem nodup_distinctVarsOf (E : CSP Bool ℕ) : (distinctVarsOf E).Nodup :=
  List.nodup_eraseDupsBy_eq E.vars

theorem mem_distinctVarsOf_iff (E : CSP Bool ℕ) (x : ℕ) :
    x ∈ distinctVarsOf E ↔ x ∈ E.vars :=
  List.mem_eraseDupsBy_eq

theorem symVar_mem_distinctVarsOf {E : CSP Bool ℕ} (hE : IsThreeLinSystem E) {ξ : ℕ}
    (hξ : ξ ∈ nonAnchorAlphabet E.length) : symVar E ξ ∈ distinctVarsOf E := by
  rw [mem_distinctVarsOf_iff, CSP.vars, List.mem_flatMap]
  have hlt : ξ < 12 * E.length := Finset.mem_range.mp hξ
  have hj : ξ / 12 < E.length := by omega
  refine ⟨E[ξ / 12], List.getElem_mem hj, ?_⟩
  dsimp only [symVar]
  rw [List.getD_eq_getElem _ _ hj]
  exact eqVar_mem_scope (hE E[ξ / 12] (List.getElem_mem hj)) ⟨ξ % 3, Nat.mod_lt _ (by decide)⟩

/-- Variable-polarity subset `Σ_x^p = {ξ ∈ Σ : var(ξ) = x ∧ pol(ξ) = p}`
(`inapproximability.tex:317`). -/
@[expose] def varPolSet (E : CSP Bool ℕ) (x : ℕ) (p : Bool) : Finset ℕ :=
  (nonAnchorAlphabet E.length).filter fun ξ => symVar E ξ = x ∧ symPol E ξ = p

theorem mem_varPolSet {E : CSP Bool ℕ} {x : ℕ} {p : Bool} {ξ : ℕ} :
    ξ ∈ varPolSet E x p ↔
      ξ ∈ nonAnchorAlphabet E.length ∧ symVar E ξ = x ∧ symPol E ξ = p := by
  simp [varPolSet]

/-- Variable subset `Σ_x = Σ_x^0 ⊔ Σ_x^1 = {ξ ∈ Σ : var(ξ) = x}`. -/
def varSet (E : CSP Bool ℕ) (x : ℕ) : Finset ℕ :=
  (nonAnchorAlphabet E.length).filter fun ξ => symVar E ξ = x

theorem disjoint_varPolSet (E : CSP Bool ℕ) (x : ℕ) :
    Disjoint (varPolSet E x false) (varPolSet E x true) := by
  rw [Finset.disjoint_left]
  intro ξ h₀ h₁
  simp only [varPolSet, Finset.mem_filter] at h₀ h₁
  exact Bool.false_ne_true (h₀.2.2.symm.trans h₁.2.2)

theorem varPolSet_union (E : CSP Bool ℕ) (x : ℕ) :
    varPolSet E x false ∪ varPolSet E x true = varSet E x := by
  ext ξ
  simp only [Finset.mem_union, varPolSet, varSet, Finset.mem_filter]
  cases symPol E ξ <;> simp

private def occEmb (j : ℕ) (t : Fin 3) : Fin 4 ↪ ℕ where
  toFun s := copyEmb j s t
  inj' s₁ s₂ h := Fin.ext (by dsimp only at h; rw [copyEmb_apply, copyEmb_apply] at h; omega)

@[simp]
private lemma occEmb_apply (j : ℕ) (t : Fin 3) (s : Fin 4) :
    occEmb j t s = copyEmb j s t := rfl

private def occSet (j : ℕ) (t : Fin 3) : Finset ℕ :=
  (Finset.univ : Finset (Fin 4)).map (occEmb j t)

private lemma nonAnchor_eq_biUnion_occSet (q : ℕ) :
    nonAnchorAlphabet q =
      (Finset.univ : Finset (Fin q × Fin 3)).biUnion fun jt => occSet jt.1.1 jt.2 := by
  ext ξ
  simp only [nonAnchorAlphabet, Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ, true_and,
    occSet, Finset.mem_map, occEmb_apply, copyEmb_apply, Prod.exists, Fin.exists_iff]
  constructor
  · intro hξ
    exact ⟨ξ / 12, by omega, ξ % 3, by omega, (ξ % 12) / 3, by omega, by omega⟩
  · rintro ⟨j, hj, t, ht, s, hs, rfl⟩
    omega

private lemma pairwiseDisjoint_occSet (q : ℕ) :
    ((Finset.univ : Finset (Fin q × Fin 3)) : Set (Fin q × Fin 3)).PairwiseDisjoint
      fun jt => occSet jt.1.1 jt.2 := by
  intro ⟨j₁, t₁⟩ _ ⟨j₂, t₂⟩ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro ξ h₁ h₂
  simp only [occSet, Finset.mem_map, Finset.mem_univ, true_and, occEmb_apply,
    copyEmb_apply] at h₁ h₂
  obtain ⟨s₁, rfl⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  have hj : j₁ = j₂ := Fin.ext (by omega)
  have ht : t₁ = t₂ := Fin.ext (by omega)
  exact hne (Prod.ext hj ht)

private lemma card_occSet_inter_varPolSet (E : CSP Bool ℕ) (j : Fin E.length) (t : Fin 3)
    (x : ℕ) (p : Bool) :
    (occSet j.1 t ∩ varPolSet E x p).card = if eqVar E[j.1] t = x then 2 else 0 := by
  have hsub : occSet j.1 t ⊆ nonAnchorAlphabet E.length := by
    intro ξ hξ
    rw [nonAnchor_eq_biUnion_occSet]
    exact Finset.mem_biUnion.mpr ⟨(j, t), Finset.mem_univ _, hξ⟩
  have heq : occSet j.1 t ∩ varPolSet E x p =
      ((Finset.univ : Finset (Fin 4)).filter fun s =>
        eqVar E[j.1] t = x ∧
          coordBit ((parityClassList E[j.1].rel)[s.1]'(by simp)) t = p).map
        (occEmb j.1 t) := by
    ext ξ
    simp only [Finset.mem_inter, occSet, varPolSet, Finset.mem_filter, Finset.mem_map,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨s, rfl⟩, _, hvar, hpol⟩
      refine ⟨s, ⟨?_, ?_⟩, rfl⟩
      · rwa [occEmb_apply, symVar_copyEmb j.2 s t] at hvar
      · rwa [occEmb_apply, symPol_copyEmb j.2 s t] at hpol
    · rintro ⟨s, ⟨hvar, hpol⟩, rfl⟩
      refine ⟨⟨s, rfl⟩, hsub (Finset.mem_map.mpr ⟨s, Finset.mem_univ s, rfl⟩), ?_, ?_⟩
      · rw [occEmb_apply, symVar_copyEmb j.2 s t, hvar]
      · rw [occEmb_apply, symPol_copyEmb j.2 s t, hpol]
  rw [heq, Finset.card_map]
  by_cases hvx : eqVar E[j.1] t = x
  · simp only [hvx, true_and, ↓reduceIte]
    have h4 : ∀ b : Bool,
        ((Finset.univ : Finset (Fin 4)).filter fun s =>
          coordBit ((parityClassList b)[s.1]'(by simp)) t = p).card =
        ((parityClassList b).countP fun r => coordBit r t == p) := by
      intro b; cases b <;> fin_cases t <;> cases p <;> decide
    rw [h4 E[j.1].rel, countP_coordBit_parityClassList]
  · simp [hvx]

/-- **Polarity Balance Equation (1), Part 1** (`eq:polarity-balance`, `inapproximability.tex:326`):
for every variable `x`, `|Σ_x^0| = |Σ_x^1|`. -/
theorem card_varPolSet_false_eq_true (E : CSP Bool ℕ) (x : ℕ) :
    (varPolSet E x false).card = (varPolSet E x true).card := by
  have hdecomp (p : Bool) :
      varPolSet E x p =
        (Finset.univ : Finset (Fin E.length × Fin 3)).biUnion
          fun jt => occSet jt.1.1 jt.2 ∩ varPolSet E x p := by
    ext ξ
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    refine ⟨fun h => ?_, fun ⟨_, _, h⟩ => h⟩
    have hξ : ξ ∈ nonAnchorAlphabet E.length := (Finset.mem_filter.mp h).1
    rw [nonAnchor_eq_biUnion_occSet] at hξ
    obtain ⟨jt, _, hjt⟩ := Finset.mem_biUnion.mp hξ
    exact ⟨jt, hjt, h⟩
  have hdisj (p : Bool) :
      ((Finset.univ : Finset (Fin E.length × Fin 3)) : Set (Fin E.length × Fin 3)).PairwiseDisjoint
        fun jt => occSet jt.1.1 jt.2 ∩ varPolSet E x p :=
    (pairwiseDisjoint_occSet E.length).mono fun _ => Finset.inter_subset_left
  rw [hdecomp false, hdecomp true, Finset.card_biUnion (hdisj false),
    Finset.card_biUnion (hdisj true)]
  refine Finset.sum_congr rfl fun ⟨j, t⟩ _ => ?_
  rw [card_occSet_inter_varPolSet E j t x false, card_occSet_inter_varPolSet E j t x true]

private lemma sum_map_eq_finset_sum {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (f : α → ℕ) : (l.map f).sum = l.toFinset.sum f :=
  (List.sum_toFinset f hl).symm

/-- **Polarity Balance Equation (1), Part 2** (`eq:polarity-balance`, `inapproximability.tex:326`):
for every 3-variable linear system `E` with `q = E.length` equations and any polarity choice
`polChoice : ℕ → Bool`, `∑_{x ∈ 𝒳} |Σ_x^{polChoice(x)}| = 6q`. -/
theorem sum_card_varPolSet_eq_six_mul {E : CSP Bool ℕ} (hE : IsThreeLinSystem E)
    (polChoice : ℕ → Bool) :
    ((distinctVarsOf E).map fun x => (varPolSet E x (polChoice x)).card).sum = 6 * E.length := by
  have htwo (x : ℕ) : 2 * (varPolSet E x (polChoice x)).card = (varSet E x).card := by
    rw [← varPolSet_union E x, Finset.card_union_of_disjoint (disjoint_varPolSet E x)]
    have hbal := card_varPolSet_false_eq_true E x
    cases polChoice x <;> omega
  have hpart : (distinctVarsOf E).toFinset.biUnion (varSet E) = nonAnchorAlphabet E.length := by
    ext ξ
    simp only [Finset.mem_biUnion, List.mem_toFinset, varSet, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hξ, _⟩ => hξ, fun hξ => ⟨symVar E ξ, symVar_mem_distinctVarsOf hE hξ, hξ,
      rfl⟩⟩
  have hdisj : ((distinctVarsOf E).toFinset : Set ℕ).PairwiseDisjoint (varSet E) := by
    intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro ξ hx hy
    simp only [varSet, Finset.mem_filter] at hx hy
    exact hxy (hx.2.symm.trans hy.2)
  have hsum2 :
      2 * ((distinctVarsOf E).map fun x => (varPolSet E x (polChoice x)).card).sum =
        12 * E.length := by
    rw [sum_map_eq_finset_sum (nodup_distinctVarsOf E), Finset.mul_sum]
    simp_rw [htwo]
    rw [← Finset.card_biUnion hdisj, hpart, card_nonAnchorAlphabet]
  omega

/-! ### Rankings and Concrete Lists for `Π_E = [π₁, π₂, σ₁, σ₂]` -/

/-- Local copy ranking `P₁(Σ_{j, r^{(s)}})` (`inapproximability.tex:303`). -/
def copyP1 (j : ℕ) (s : Fin 4) : Ranking (copyBlock j s) :=
  localP1.mapEmbedding (copyEmb j s)

/-- Local copy ranking `P₂(Σ_{j, r^{(s)}})` (`inapproximability.tex:303`). -/
def copyP2 (j : ℕ) (s : Fin 4) : Ranking (copyBlock j s) :=
  localP2.mapEmbedding (copyEmb j s)

private lemma mem_foldr_union {α ι : Type*} [DecidableEq α] (blocks : List ι) (B : ι → Finset α)
    (ξ : α) :
    ξ ∈ blocks.foldr (fun i acc => B i ∪ acc) ∅ ↔ ∃ i ∈ blocks, ξ ∈ B i := by
  induction blocks with
  | nil => simp
  | cons b bs ih => simp [ih]

private lemma pairwise_disjoint_copyBlock (j : ℕ) :
    (List.finRange 4).Pairwise fun s₁ s₂ => Disjoint (copyBlock j s₁) (copyBlock j s₂) := by
  refine (List.nodup_finRange 4).imp fun {s₁ s₂} hne => ?_
  rw [Finset.disjoint_left]
  intro ξ h₁ h₂
  simp only [copyBlock, Finset.mem_map, Finset.mem_univ, true_and, copyEmb_apply] at h₁ h₂
  obtain ⟨t₁, rfl⟩ := h₁
  obtain ⟨t₂, ht₂⟩ := h₂
  exact hne (Fin.ext (by omega))

private lemma foldr_copyBlock_eq_eqBlock (j : ℕ) :
    (List.finRange 4).foldr (fun s acc => copyBlock j s ∪ acc) ∅ = eqBlock j := by
  ext ξ
  rw [mem_foldr_union]
  simp only [List.mem_finRange, true_and, copyBlock, eqBlock, Finset.mem_map, Finset.mem_univ,
    Finset.mem_range, Function.Embedding.coeFn_mk, copyEmb_apply, Fin.exists_iff]
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨3 * s + t, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k / 3, by omega, k % 3, by omega, by omega⟩

/-- Equation block ranking `A_{1, j}` (`inapproximability.tex:307`). -/
def eqA1 (j : ℕ) : Ranking (eqBlock j) :=
  Ranking.castSet (foldr_copyBlock_eq_eqBlock j)
    (Ranking.flatMapBlocks (List.finRange 4) (copyBlock j) (pairwise_disjoint_copyBlock j)
      (copyP1 j))

/-- Equation block ranking `A_{2, j}` (`inapproximability.tex:308`). -/
def eqA2 (j : ℕ) : Ranking (eqBlock j) :=
  Ranking.castSet (foldr_copyBlock_eq_eqBlock j)
    (Ranking.flatMapBlocks (List.finRange 4) (copyBlock j) (pairwise_disjoint_copyBlock j)
      (copyP2 j))

private lemma pairwise_disjoint_eqBlock (q : ℕ) :
    (List.finRange q).Pairwise fun j₁ j₂ : Fin q => Disjoint (eqBlock j₁.1) (eqBlock j₂.1) := by
  refine (List.nodup_finRange q).imp fun {j₁ j₂} hne => ?_
  rw [Finset.disjoint_left]
  intro ξ h₁ h₂
  simp only [eqBlock, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at h₁ h₂
  obtain ⟨k₁, hk₁, rfl⟩ := h₁
  obtain ⟨k₂, hk₂, hk₂eq⟩ := h₂
  exact hne (Fin.ext (by omega))

private lemma foldr_eqBlock_eq_nonAnchor (q : ℕ) :
    (List.finRange q).foldr (fun j : Fin q => fun acc => eqBlock j.1 ∪ acc) ∅ =
      nonAnchorAlphabet q := by
  ext ξ
  rw [mem_foldr_union]
  simp only [List.mem_finRange, true_and, eqBlock, nonAnchorAlphabet, Finset.mem_map,
    Finset.mem_range, Function.Embedding.coeFn_mk, Fin.exists_iff]
  constructor
  · rintro ⟨j, hj, k, hk, rfl⟩
    omega
  · intro hξ
    exact ⟨ξ / 12, by omega, ξ % 12, by omega, by omega⟩

/-- First equation-gadget permutation `α₁ = A_{1,1} ⋯ A_{1,q}` (`inapproximability.tex:312`). -/
def alpha1Ranking (q : ℕ) : Ranking (nonAnchorAlphabet q) :=
  Ranking.castSet (foldr_eqBlock_eq_nonAnchor q)
    (Ranking.flatMapBlocks (List.finRange q) (fun j : Fin q => eqBlock j.1)
      (pairwise_disjoint_eqBlock q) (fun j => eqA1 j.1))

/-- Second equation-gadget permutation `α₂ = A_{2,1} ⋯ A_{2,q}` (`inapproximability.tex:312`). -/
def alpha2Ranking (q : ℕ) : Ranking (nonAnchorAlphabet q) :=
  Ranking.castSet (foldr_eqBlock_eq_nonAnchor q)
    (Ranking.flatMapBlocks (List.finRange q) (fun j : Fin q => eqBlock j.1)
      (pairwise_disjoint_eqBlock q) (fun j => eqA2 j.1))

/-- Induced permutation `B_x^p` of `Σ_x^p` under the canonical symbol order `0 < 1 < ⋯ < 12q - 1`
(`inapproximability.tex:319`). -/
def varPolRanking (E : CSP Bool ℕ) (x : ℕ) (p : Bool) : Ranking (varPolSet E x p) where
  toList := (List.range (12 * E.length)).filter fun ξ => (symVar E ξ == x) && (symPol E ξ == p)
  nodup := (List.nodup_range).filter _
  mem_iff ξ := by
    simp [varPolSet, nonAnchorAlphabet]

/-- Variable block `B_x^0 B_x^1` (`inapproximability.tex:319`). -/
def varBlock1 (E : CSP Bool ℕ) (x : ℕ) : Ranking (varSet E x) :=
  Ranking.castSet (varPolSet_union E x)
    (Ranking.append (disjoint_varPolSet E x) (varPolRanking E x false) (varPolRanking E x true))

/-- Reversed-polarity variable block `B_x^1 B_x^0` (`inapproximability.tex:319`). -/
def varBlock2 (E : CSP Bool ℕ) (x : ℕ) : Ranking (varSet E x) :=
  Ranking.castSet (Finset.union_comm _ _ |>.trans (varPolSet_union E x))
    (Ranking.append (disjoint_varPolSet E x).symm (varPolRanking E x true)
      (varPolRanking E x false))

private lemma pairwise_disjoint_varSet (E : CSP Bool ℕ) :
    (distinctVarsOf E).Pairwise fun x y => Disjoint (varSet E x) (varSet E y) := by
  refine (nodup_distinctVarsOf E).imp fun {x y} hne => ?_
  rw [Finset.disjoint_left]
  intro ξ hx hy
  simp only [varSet, Finset.mem_filter] at hx hy
  exact hne (hx.2.symm.trans hy.2)

private lemma foldr_varSet_eq_nonAnchor {E : CSP Bool ℕ} (hE : IsThreeLinSystem E) :
    (distinctVarsOf E).foldr (fun x acc => varSet E x ∪ acc) ∅ = nonAnchorAlphabet E.length := by
  ext ξ
  rw [mem_foldr_union]
  simp only [varSet, Finset.mem_filter]
  exact ⟨fun ⟨_, _, hξ, _⟩ => hξ, fun hξ => ⟨symVar E ξ, symVar_mem_distinctVarsOf hE hξ, hξ, rfl⟩⟩

/-- First consistency-gadget permutation `β₁ = B_{x₁}^0 B_{x₁}^1 ⋯ B_{x_k}^0 B_{x_k}^1`
(`inapproximability.tex:321`). -/
def beta1Ranking (E : CSP Bool ℕ) (hE : IsThreeLinSystem E) :
    Ranking (nonAnchorAlphabet E.length) :=
  Ranking.castSet (foldr_varSet_eq_nonAnchor hE)
    (Ranking.flatMapBlocks (distinctVarsOf E) (varSet E) (pairwise_disjoint_varSet E)
      (varBlock1 E))

/-- Second consistency-gadget permutation `β₂ = B_{x₁}^1 B_{x₁}^0 ⋯ B_{x_k}^1 B_{x_k}^0`
(`inapproximability.tex:321`). -/
def beta2Ranking (E : CSP Bool ℕ) (hE : IsThreeLinSystem E) :
    Ranking (nonAnchorAlphabet E.length) :=
  Ranking.castSet (foldr_varSet_eq_nonAnchor hE)
    (Ranking.flatMapBlocks (distinctVarsOf E) (varSet E) (pairwise_disjoint_varSet E)
      (varBlock2 E))

/-- Anchor permutation `Z` of `Σ_Z = {12q, …, 36q}` of length `M = 24q + 1`
(`inapproximability.tex:329`). -/
def anchorRanking (q : ℕ) : Ranking (anchorAlphabet q) where
  toList := (List.range (24 * q + 1)).map (12 * q + ·)
  nodup := List.nodup_range.map (add_right_injective (12 * q))
  mem_iff ξ := by simp [anchorAlphabet]

/-- First input permutation `π₁ = α₁ Z` (`inapproximability.tex:333`). -/
@[expose] def pi1Ranking (q : ℕ) : Ranking (fullAlphabet q) :=
  Ranking.castSet (nonAnchor_union_anchor q)
    (Ranking.append (disjoint_nonAnchor_anchor q) (alpha1Ranking q) (anchorRanking q))

/-- Second input permutation `π₂ = α₂ Z` (`inapproximability.tex:333`). -/
@[expose] def pi2Ranking (q : ℕ) : Ranking (fullAlphabet q) :=
  Ranking.castSet (nonAnchor_union_anchor q)
    (Ranking.append (disjoint_nonAnchor_anchor q) (alpha2Ranking q) (anchorRanking q))

/-- Third input permutation `σ₁ = Z β₁` (`inapproximability.tex:333`). -/
@[expose] def sigma1Ranking (E : CSP Bool ℕ) (hE : IsThreeLinSystem E) :
    Ranking (fullAlphabet E.length) :=
  Ranking.castSet (Finset.union_comm _ _ |>.trans (nonAnchor_union_anchor E.length))
    (Ranking.append (disjoint_nonAnchor_anchor E.length).symm (anchorRanking E.length)
      (beta1Ranking E hE))

/-- Fourth input permutation `σ₂ = Z β₂` (`inapproximability.tex:333`). -/
@[expose] def sigma2Ranking (E : CSP Bool ℕ) (hE : IsThreeLinSystem E) :
    Ranking (fullAlphabet E.length) :=
  Ranking.castSet (Finset.union_comm _ _ |>.trans (nonAnchor_union_anchor E.length))
    (Ranking.append (disjoint_nonAnchor_anchor E.length).symm (anchorRanking E.length)
      (beta2Ranking E hE))

/-- Abstract four-ranking instance `Π_E = [π₁, π₂, σ₁, σ₂]` over `fullAlphabet E.length`
(`inapproximability.tex:335`). -/
@[expose] def medianInstanceRankings (E : CSP Bool ℕ) (hE : IsThreeLinSystem E) :
    List (Ranking (fullAlphabet E.length)) :=
  [pi1Ranking E.length, pi2Ranking E.length, sigma1Ranking E hE, sigma2Ranking E hE]

theorem pi1Ranking_toList (q : ℕ) :
    (pi1Ranking q).toList = (alpha1Ranking q).toList ++ (anchorRanking q).toList := by
  simp [pi1Ranking]

theorem pi2Ranking_toList (q : ℕ) :
    (pi2Ranking q).toList = (alpha2Ranking q).toList ++ (anchorRanking q).toList := by
  simp [pi2Ranking]

theorem sigma1Ranking_toList (E : CSP Bool ℕ) (hE : IsThreeLinSystem E) :
    (sigma1Ranking E hE).toList =
      (anchorRanking E.length).toList ++ (beta1Ranking E hE).toList := by
  simp [sigma1Ranking]

theorem sigma2Ranking_toList (E : CSP Bool ℕ) (hE : IsThreeLinSystem E) :
    (sigma2Ranking E hE).toList =
      (anchorRanking E.length).toList ++ (beta2Ranking E hE).toList := by
  simp [sigma2Ranking]

theorem medianInstanceRankings_ne_nil (E : CSP Bool ℕ) (hE : IsThreeLinSystem E) :
    medianInstanceRankings E hE ≠ [] :=
  List.cons_ne_nil _ _

theorem sum_map_medianInstanceRankings {E : CSP Bool ℕ} (hE : IsThreeLinSystem E)
    (f : Ranking (fullAlphabet E.length) → ℕ) :
    ((medianInstanceRankings E hE).map f).sum =
      f (pi1Ranking E.length) + f (pi2Ranking E.length) +
        f (sigma1Ranking E hE) + f (sigma2Ranking E hE) := by
  simp [medianInstanceRankings, Nat.add_assoc]

theorem medianCost_medianInstanceRankings {E : CSP Bool ℕ} (hE : IsThreeLinSystem E)
    (τ : Ranking (fullAlphabet E.length)) :
    Ranking.medianCost (medianInstanceRankings E hE) τ =
      Ranking.ulamDist τ (pi1Ranking E.length) +
        Ranking.ulamDist τ (pi2Ranking E.length) +
        Ranking.ulamDist τ (sigma1Ranking E hE) +
        Ranking.ulamDist τ (sigma2Ranking E hE) := by
  simp [medianInstanceRankings, Nat.add_assoc]

/-! ### Polynomial-time Turing-machine realization of `Π_E` (`reduceMaxE3Lin`) -/

private def copySymbols (base v₀ v₁ v₂ : ℕ) (r : Bool × Bool × Bool) : List ((ℕ × ℕ) × Bool) :=
  [((base, v₀), r.1), ((base + 1, v₁), r.2.1), ((base + 2, v₂), r.2.2)]

private def eqSymbolEntries (ej : Constraint Bool ℕ × ℕ) : List ((ℕ × ℕ) × Bool) :=
  let e := ej.1
  let j := ej.2
  let v₀ := e.scope.headD 0
  let v₁ := e.scope.tail.headD 0
  let v₂ := e.scope.tail.tail.headD 0
  if e.rel then
    copySymbols (12 * j) v₀ v₁ v₂ (false, false, false) ++
    copySymbols (12 * j + 3) v₀ v₁ v₂ (true, true, false) ++
    copySymbols (12 * j + 6) v₀ v₁ v₂ (true, false, true) ++
    copySymbols (12 * j + 9) v₀ v₁ v₂ (false, true, true)
  else
    copySymbols (12 * j) v₀ v₁ v₂ (true, false, false) ++
    copySymbols (12 * j + 3) v₀ v₁ v₂ (false, true, false) ++
    copySymbols (12 * j + 6) v₀ v₁ v₂ (false, false, true) ++
    copySymbols (12 * j + 9) v₀ v₁ v₂ (true, true, true)

private def symTable (E : CSP Bool ℕ) : List ((ℕ × ℕ) × Bool) :=
  E.zipIdx.flatMap eqSymbolEntries

/-- Concrete polynomial-time list construction of `Π_E = [π₁, π₂, σ₁, σ₂]` from any
`E : CSP Bool ℕ`. -/
def reduceMaxE3Lin (E : CSP Bool ℕ) : List (List ℕ) :=
  let q := E.length
  let α₁ := (List.range (12 * q)).map id
  let α₂ := (List.range (4 * q)).flatMap fun u => [3 * u + 1, 3 * u + 2, 3 * u]
  let Z := (List.range (24 * q + 1)).map (12 * q + ·)
  let tbl := symTable E
  let vars := distinctVarsOf E
  let block (x : ℕ) (p : Bool) : List ℕ :=
    (tbl.filter fun entry => (entry.1.2 == x) && (entry.2 == p)).map (·.1.1)
  let β₁ := vars.flatMap fun x => block x false ++ block x true
  let β₂ := vars.flatMap fun x => block x true ++ block x false
  [α₁ ++ Z, α₂ ++ Z, Z ++ β₁, Z ++ β₂]

private lemma flatMap_eq_flatten_map {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

private def parityBit (b : Bool) (s : Fin 4) (t : Fin 3) : Bool :=
  coordBit ((parityClassList b)[s.1]'(by rw [length_parityClassList]; exact s.2)) t

private lemma eqSymbolEntries_eq_map_range (E : CSP Bool ℕ) (j : ℕ) (hj : j < E.length) :
    eqSymbolEntries (E[j], j) =
      (List.range 12).map fun k =>
        ((12 * j + k, symVar E (12 * j + k)), symPol E (12 * j + k)) := by
  have hsym (s : Fin 4) (t : Fin 3) :
      ((12 * j + (3 * s.1 + t.1), symVar E (12 * j + (3 * s.1 + t.1))),
        symPol E (12 * j + (3 * s.1 + t.1))) =
      ((12 * j + 3 * s.1 + t.1, eqVar E[j] t), parityBit E[j].rel s t) := by
    have heq : 12 * j + (3 * s.1 + t.1) = copyEmb j s t := by
      rw [copyEmb_apply]; omega
    rw [heq, symVar_copyEmb hj s t, symPol_copyEmb hj s t, copyEmb_apply]
    rfl
  have hr12 : List.range 12 =
      (List.finRange 4).flatMap fun s => (List.finRange 3).map fun t => 3 * s.1 + t.1 := by
    decide
  rw [hr12, List.map_flatMap]
  have hmap :
      ((List.finRange 4).flatMap fun s =>
        ((List.finRange 3).map fun t => 3 * s.1 + t.1).map fun k =>
          ((12 * j + k, symVar E (12 * j + k)), symPol E (12 * j + k))) =
      ((List.finRange 4).flatMap fun s =>
        (List.finRange 3).map fun t =>
          ((12 * j + 3 * s.1 + t.1, eqVar E[j] t), parityBit E[j].rel s t)) := by
    refine List.flatMap_congr fun s _ => ?_
    rw [List.map_map]
    exact List.map_congr_left fun t _ => hsym s t
  rw [hmap]
  have hf4 : List.finRange 4 = [0, 1, 2, 3] := by decide
  have hf3 : List.finRange 3 = [0, 1, 2] := by decide
  rw [hf4, hf3]
  dsimp only [eqSymbolEntries]
  cases E[j].rel <;> rfl

private lemma range_twelve_mul_eq_flatMap :
    ∀ q : ℕ, List.range (12 * q) = (List.range q).flatMap fun j => (List.range 12).map (12 * j + ·)
  | 0 => rfl
  | q + 1 => by
    rw [show List.range (q + 1) = List.range q ++ [q] from List.range_succ,
      List.flatMap_append, List.flatMap_singleton, ← range_twelve_mul_eq_flatMap q]
    have hadd : 12 * (q + 1) = 12 * q + 12 := by ring
    rw [hadd, List.range_add]

private lemma symTable_eq_map_range (E : CSP Bool ℕ) :
    symTable E =
      (List.range (12 * E.length)).map fun ξ => ((ξ, symVar E ξ), symPol E ξ) := by
  have hmap_eq : E.zipIdx.map eqSymbolEntries =
      (List.range E.length).map fun j =>
        (List.range 12).map fun k =>
          ((12 * j + k, symVar E (12 * j + k)), symPol E (12 * j + k)) := by
    apply List.ext_getElem (by simp)
    intro j hj₁ hj₂
    have hj : j < E.length := by simpa using hj₁
    simp [eqSymbolEntries_eq_map_range E j hj]
  rw [symTable, flatMap_eq_flatten_map, hmap_eq, ← flatMap_eq_flatten_map,
    range_twelve_mul_eq_flatMap E.length, List.map_flatMap]
  refine List.flatMap_congr fun j _ => ?_
  rw [List.map_map]
  rfl

private lemma alpha1Ranking_toList_eq (q : ℕ) : (alpha1Ranking q).toList = List.range (12 * q) := by
  induction q with
  | zero => simp [alpha1Ranking]
  | succ q ih =>
    have hfin : List.finRange (q + 1) = (List.finRange q).map Fin.castSucc ++ [Fin.last q] :=
      List.finRange_succ_last
    simp only [alpha1Ranking, Ranking.castSet_toList, Ranking.flatMapBlocks_toList] at ih ⊢
    rw [hfin, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hadd : 12 * (q + 1) = 12 * q + 12 := by ring
    have hr12 : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
    have h4 : List.finRange 4 = [0, 1, 2, 3] := by decide
    rw [hadd, List.range_add, hr12]
    congr 1
    simp [eqA1, copyP1, localP1, h4]

private lemma alpha2Ranking_toList_eq (q : ℕ) :
    (alpha2Ranking q).toList =
      (List.range (4 * q)).flatMap fun u => [3 * u + 1, 3 * u + 2, 3 * u] := by
  induction q with
  | zero => simp [alpha2Ranking]
  | succ q ih =>
    have hfin : List.finRange (q + 1) = (List.finRange q).map Fin.castSucc ++ [Fin.last q] :=
      List.finRange_succ_last
    simp only [alpha2Ranking, Ranking.castSet_toList, Ranking.flatMapBlocks_toList] at ih ⊢
    rw [hfin, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hadd : 4 * (q + 1) = 4 * q + 4 := by ring
    have hr4 : List.range 4 = [0, 1, 2, 3] := by decide
    have h4 : List.finRange 4 = [0, 1, 2, 3] := by decide
    rw [hadd, List.range_add, List.flatMap_append, hr4]
    congr 1
    simp only [eqA2, copyP2, localP2, h4, Ranking.castSet_toList, Ranking.flatMapBlocks_toList,
      Ranking.mapEmbedding_toList, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, copyEmb_apply, List.cons.injEq, and_true]
    omega

/-- Exact agreement: `(medianInstanceRankings E hE).map Ranking.toList = reduceMaxE3Lin E`. -/
theorem map_toList_medianInstanceRankings {E : CSP Bool ℕ} (hE : IsThreeLinSystem E) :
    (medianInstanceRankings E hE).map Ranking.toList = reduceMaxE3Lin E := by
  have hfilter (x : ℕ) (p : Bool) :
      ((symTable E).filter fun entry => (entry.1.2 == x) && (entry.2 == p)).map (·.1.1) =
        (varPolRanking E x p).toList := by
    rw [symTable_eq_map_range, List.filter_map, List.map_map]
    simp [varPolRanking, Function.comp_def]
  simp only [medianInstanceRankings, reduceMaxE3Lin, List.map_cons, List.map_nil, pi1Ranking,
    pi2Ranking, sigma1Ranking, sigma2Ranking, Ranking.castSet_toList, Ranking.append_toList,
    alpha1Ranking_toList_eq, alpha2Ranking_toList_eq, anchorRanking, List.map_id, beta1Ranking,
    beta2Ranking, Ranking.flatMapBlocks_toList, varBlock1, varBlock2, hfilter]

theorem isRankingInstance_reduceMaxE3Lin {E : CSP Bool ℕ} (hE : IsThreeLinSystem E) :
    IsRankingInstance (reduceMaxE3Lin E) := by
  rw [← map_toList_medianInstanceRankings hE]
  exact isRankingInstance_map_toList (List.cons_ne_nil _ _)

@[simp]
theorem length_reduceMaxE3Lin (E : CSP Bool ℕ) : (reduceMaxE3Lin E).length = 4 := by rfl

theorem alphabetSize_reduceMaxE3Lin {E : CSP Bool ℕ} (hE : IsThreeLinSystem E) :
    alphabetSize (reduceMaxE3Lin E) = 36 * E.length + 1 := by
  rw [← map_toList_medianInstanceRankings hE]
  dsimp only [medianInstanceRankings]
  rw [alphabetSize_map_toList (List.cons_ne_nil _ _), card_fullAlphabet]

private abbrev encSymEntry : ((ℕ × ℕ) × Bool) ↪ List Bool :=
  encPair (encPair encNat encNat) encBool

private theorem computableInPolyTime_ejScope :
    ComputableInPolyTime (fun p : Constraint Bool ℕ × ℕ => p.1.scope)
      (encPair (encConstraint encBool encNat) encUnary) (encList encNat) :=
  encConstraint_scope_polyTime (fst (encConstraint encBool encNat) encUnary)

private theorem computableInPolyTime_ejV0 :
    ComputableInPolyTime (fun p : Constraint Bool ℕ × ℕ => p.1.scope.headD 0)
      (encPair (encConstraint encBool encNat) encUnary) encNat :=
  (headD 0).comp computableInPolyTime_ejScope

private theorem computableInPolyTime_ejV1 :
    ComputableInPolyTime (fun p : Constraint Bool ℕ × ℕ => p.1.scope.tail.headD 0)
      (encPair (encConstraint encBool encNat) encUnary) encNat :=
  (headD 0).comp ((listTail encNat).comp computableInPolyTime_ejScope)

private theorem computableInPolyTime_ejV2 :
    ComputableInPolyTime (fun p : Constraint Bool ℕ × ℕ => p.1.scope.tail.tail.headD 0)
      (encPair (encConstraint encBool encNat) encUnary) encNat :=
  (headD 0).comp ((listTail encNat).comp ((listTail encNat).comp computableInPolyTime_ejScope))

private theorem computableInPolyTime_ej12j :
    ComputableInPolyTime (fun p : Constraint Bool ℕ × ℕ => 12 * p.2)
      (encPair (encConstraint encBool encNat) encUnary) encNat :=
  binary_mul' (const 12) (unary_to_binary.comp (snd (encConstraint encBool encNat) encUnary))

private theorem computableInPolyTime_mkCopy (off : ℕ) (r : Bool × Bool × Bool) :
    ComputableInPolyTime
      (fun p : Constraint Bool ℕ × ℕ =>
        copySymbols (12 * p.2 + off) (p.1.scope.headD 0) (p.1.scope.tail.headD 0)
          (p.1.scope.tail.tail.headD 0) r)
      (encPair (encConstraint encBool encNat) encUnary) (encList encSymEntry) :=
  cons' (((binary_add' computableInPolyTime_ej12j (const off)).prod
      computableInPolyTime_ejV0).prod (const r.1))
    (cons' (((binary_add' (binary_add' computableInPolyTime_ej12j (const off)) (const 1)).prod
        computableInPolyTime_ejV1).prod (const r.2.1))
      (cons' (((binary_add' (binary_add' computableInPolyTime_ej12j (const off)) (const 2)).prod
          computableInPolyTime_ejV2).prod (const r.2.2))
        (const [])))

private theorem computableInPolyTime_fourCopies (r₀ r₁ r₂ r₃ : Bool × Bool × Bool) :
    ComputableInPolyTime
      (fun p : Constraint Bool ℕ × ℕ =>
        copySymbols (12 * p.2 + 0) (p.1.scope.headD 0) (p.1.scope.tail.headD 0)
          (p.1.scope.tail.tail.headD 0) r₀ ++
        copySymbols (12 * p.2 + 3) (p.1.scope.headD 0) (p.1.scope.tail.headD 0)
          (p.1.scope.tail.tail.headD 0) r₁ ++
        copySymbols (12 * p.2 + 6) (p.1.scope.headD 0) (p.1.scope.tail.headD 0)
          (p.1.scope.tail.tail.headD 0) r₂ ++
        copySymbols (12 * p.2 + 9) (p.1.scope.headD 0) (p.1.scope.tail.headD 0)
          (p.1.scope.tail.tail.headD 0) r₃)
      (encPair (encConstraint encBool encNat) encUnary) (encList encSymEntry) :=
  listAppend' (listAppend' (listAppend'
    (computableInPolyTime_mkCopy 0 r₀) (computableInPolyTime_mkCopy 3 r₁))
    (computableInPolyTime_mkCopy 6 r₂)) (computableInPolyTime_mkCopy 9 r₃)

private lemma eqSymbolEntries_eq_ite :
    eqSymbolEntries = fun p : Constraint Bool ℕ × ℕ =>
      if p.1.rel then
        copySymbols (12 * p.2 + 0) (p.1.scope.headD 0) (p.1.scope.tail.headD 0)
          (p.1.scope.tail.tail.headD 0) (false, false, false) ++
        copySymbols (12 * p.2 + 3) (p.1.scope.headD 0) (p.1.scope.tail.headD 0)
          (p.1.scope.tail.tail.headD 0) (true, true, false) ++
        copySymbols (12 * p.2 + 6) (p.1.scope.headD 0) (p.1.scope.tail.headD 0)
          (p.1.scope.tail.tail.headD 0) (true, false, true) ++
        copySymbols (12 * p.2 + 9) (p.1.scope.headD 0) (p.1.scope.tail.headD 0)
          (p.1.scope.tail.tail.headD 0) (false, true, true)
      else
        copySymbols (12 * p.2 + 0) (p.1.scope.headD 0) (p.1.scope.tail.headD 0)
          (p.1.scope.tail.tail.headD 0) (true, false, false) ++
        copySymbols (12 * p.2 + 3) (p.1.scope.headD 0) (p.1.scope.tail.headD 0)
          (p.1.scope.tail.tail.headD 0) (false, true, false) ++
        copySymbols (12 * p.2 + 6) (p.1.scope.headD 0) (p.1.scope.tail.headD 0)
          (p.1.scope.tail.tail.headD 0) (false, false, true) ++
        copySymbols (12 * p.2 + 9) (p.1.scope.headD 0) (p.1.scope.tail.headD 0)
          (p.1.scope.tail.tail.headD 0) (true, true, true) := by
  funext p
  rfl

private theorem computableInPolyTime_eqSymbolEntries :
    ComputableInPolyTime eqSymbolEntries
      (encPair (encConstraint encBool encNat) encUnary) (encList encSymEntry) := by
  rw [eqSymbolEntries_eq_ite]
  exact ite (encConstraint_rel_polyTime (fst (encConstraint encBool encNat) encUnary))
    (computableInPolyTime_fourCopies (false, false, false) (true, true, false)
      (true, false, true) (false, true, true))
    (computableInPolyTime_fourCopies (true, false, false) (false, true, false)
      (false, false, true) (true, true, true))

private theorem computableInPolyTime_symTable :
    ComputableInPolyTime symTable (encCSP encBool encNat) (encList encSymEntry) := by
  have htbl0 : ComputableInPolyTime
      (fun E : CSP Bool ℕ => (E.zipIdx.map eqSymbolEntries).flatten)
      (encCSP encBool encNat) (encList encSymEntry) :=
    ((flatten encSymEntry).comp
      (map computableInPolyTime_eqSymbolEntries)).comp
        (zipIdx (encConstraint encBool encNat))
  have heq : (fun E : CSP Bool ℕ => (E.zipIdx.map eqSymbolEntries).flatten) = symTable := by
    funext E
    simp [symTable, ← flatMap_eq_flatten_map]
  rwa [heq] at htbl0

private theorem computableInPolyTime_distinctVarsOf :
    ComputableInPolyTime distinctVarsOf (encCSP encBool encNat) (encList encNat) :=
  eraseDupsByWithInput (Cslib.Complexity.CSP.computableInPolyTime_vars encBool encNat)
    (decide_eq' (fst (encPair (encCSP encBool encNat) encNat) encNat).snd'
      (snd (encPair (encCSP encBool encNat) encNat) encNat))

private theorem computableInPolyTime_varBlockFilt (p : Bool) :
    ComputableInPolyTime
      (fun Ex : CSP Bool ℕ × ℕ =>
        (symTable Ex.1).filter fun entry => (entry.1.2 == Ex.2) && (entry.2 == p))
      (encPair (encCSP encBool encNat) encNat) (encList encSymEntry) :=
  filterWithInput (computableInPolyTime_symTable.comp (fst (encCSP encBool encNat) encNat))
    (bool_and.comp
      ((ComputableInPolyTime.beq
          (snd (encPair (encCSP encBool encNat) encNat) encSymEntry).fst'.snd'
          (fst (encPair (encCSP encBool encNat) encNat) encSymEntry).snd').prod
        (ComputableInPolyTime.beq
          (snd (encPair (encCSP encBool encNat) encNat) encSymEntry).snd' (const p))))

private theorem computableInPolyTime_varBlock (p : Bool) :
    ComputableInPolyTime
      (fun Ex : CSP Bool ℕ × ℕ =>
        ((symTable Ex.1).filter fun entry => (entry.1.2 == Ex.2) && (entry.2 == p)).map (·.1.1))
      (encPair (encCSP encBool encNat) encNat) (encList encNat) :=
  (map (f := fun entry : (ℕ × ℕ) × Bool => entry.1.1)
    (fst (encPair encNat encNat) encBool).fst').comp (computableInPolyTime_varBlockFilt p)

private theorem computableInPolyTime_alpha1 :
    ComputableInPolyTime
      (fun E : CSP Bool ℕ => (List.range (12 * E.length)).map id)
      (encCSP encBool encNat) (encList encNat) :=
  (map (f := id) unary_to_binary).comp
    (range.comp (unary_mul' (const 12) (length_list (encConstraint encBool encNat))))

private theorem computableInPolyTime_alpha2Step :
    ComputableInPolyTime
      (fun p : CSP Bool ℕ × ℕ => [3 * p.2 + 1, 3 * p.2 + 2, 3 * p.2])
      (encPair (encCSP encBool encNat) encUnary) (encList encNat) :=
  let h3u := binary_mul' (const 3)
    (unary_to_binary.comp (snd (encCSP encBool encNat) encUnary))
  cons' (binary_add' h3u (const 1))
    (cons' (binary_add' h3u (const 2)) (cons' h3u (const [])))

private theorem computableInPolyTime_alpha2 :
    ComputableInPolyTime
      (fun E : CSP Bool ℕ => (List.range (4 * E.length)).flatMap fun u =>
        [3 * u + 1, 3 * u + 2, 3 * u])
      (encCSP encBool encNat) (encList encNat) :=
  flatMapWithInput
    (range.comp (unary_mul' (const 4) (length_list (encConstraint encBool encNat))))
    computableInPolyTime_alpha2Step

private theorem computableInPolyTime_anchorZ :
    ComputableInPolyTime
      (fun E : CSP Bool ℕ => (List.range (24 * E.length + 1)).map (12 * E.length + ·))
      (encCSP encBool encNat) (encList encNat) :=
  mapWith (binary_add' (fst encNat encUnary) (unary_to_binary.comp (snd encNat encUnary)))
    (binary_mul' (const 12) (unary_to_binary.comp (length_list (encConstraint encBool encNat))))
    (range.comp (unary_add' (unary_mul' (const 24) (length_list (encConstraint encBool encNat)))
      (const 1)))

private theorem computableInPolyTime_beta1 :
    ComputableInPolyTime
      (fun E : CSP Bool ℕ => (distinctVarsOf E).flatMap fun x =>
        ((symTable E).filter fun entry => (entry.1.2 == x) && (entry.2 == false)).map (·.1.1) ++
        ((symTable E).filter fun entry => (entry.1.2 == x) && (entry.2 == true)).map (·.1.1))
      (encCSP encBool encNat) (encList encNat) :=
  flatMapWithInput computableInPolyTime_distinctVarsOf
    (listAppend' (computableInPolyTime_varBlock false) (computableInPolyTime_varBlock true))

private theorem computableInPolyTime_beta2 :
    ComputableInPolyTime
      (fun E : CSP Bool ℕ => (distinctVarsOf E).flatMap fun x =>
        ((symTable E).filter fun entry => (entry.1.2 == x) && (entry.2 == true)).map (·.1.1) ++
        ((symTable E).filter fun entry => (entry.1.2 == x) && (entry.2 == false)).map (·.1.1))
      (encCSP encBool encNat) (encList encNat) :=
  flatMapWithInput computableInPolyTime_distinctVarsOf
    (listAppend' (computableInPolyTime_varBlock true) (computableInPolyTime_varBlock false))

/-- **Polynomial-time certificate for `reduceMaxE3Lin`**: the Section 3.2 reduction `E ↦ Π_E` is
computable in polynomial time on a multi-tape Turing machine under `(encCSP encBool encNat)` and
`encUlamInstance`. -/
theorem computableInPolyTime_reduceMaxE3Lin :
    ComputableInPolyTime reduceMaxE3Lin (encCSP encBool encNat) encUlamInstance :=
  cons' (listAppend' computableInPolyTime_alpha1 computableInPolyTime_anchorZ)
    (cons' (listAppend' computableInPolyTime_alpha2 computableInPolyTime_anchorZ)
      (cons' (listAppend' computableInPolyTime_anchorZ computableInPolyTime_beta1)
        (cons' (listAppend' computableInPolyTime_anchorZ computableInPolyTime_beta2) (const []))))

/-! ### Subsection 3.3: Gadget Scores (Lemmas 3.3, 3.4, and 3.5) -/

/-- **Lemma 3.3** (`lem:block-decomposition`, `inapproximability.tex:340–345`): when `V` is
partitioned into pairwise-disjoint blocks `B_1, …, B_t` visited in the same block order by `Q₁`
and `Q₂`, the maximum two-ranking LCS score on `S ⊆ V` equals the sum of independent blockwise
maxima. -/
theorem lem_block_decomposition {α ι : Type*} [DecidableEq α] (blocks : List ι)
    (B : ι → Finset α)
    (hdisj : blocks.Pairwise fun i j => Disjoint (B i) (B j))
    (Q₁ Q₂ : ∀ i, Ranking (B i))
    {S : Finset α}
    (hS : S ⊆ blocks.foldr (fun i acc => B i ∪ acc) ∅) :
    Ranking.twoRankingScore
      ((Ranking.flatMapBlocks blocks B hdisj Q₁).restrictSubset hS)
      ((Ranking.flatMapBlocks blocks B hdisj Q₂).restrictSubset hS) =
      (blocks.map fun i =>
        Ranking.twoRankingScore ((Q₁ i).restrict (S ∩ B i)) ((Q₂ i).restrict (S ∩ B i))).sum :=
  Ranking.max_sum_lcsLength_commonBlockOrder blocks B hdisj Q₁ Q₂ hS

/-- Equation-gadget score `u(S)` (`inapproximability.tex:450`). -/
noncomputable def eqScoreU (q : ℕ) (S : Finset ℕ) : ℕ :=
  ((List.finRange q).map fun j : Fin q =>
    Ranking.twoRankingScore ((eqA1 j.1).restrict (S ∩ eqBlock j.1))
      ((eqA2 j.1).restrict (S ∩ eqBlock j.1))).sum

/-- Variable-consistency gadget score `v(S) = ∑_{x ∈ 𝒳} max(|S ∩ Σ_x^0|, |S ∩ Σ_x^1|)`
(`inapproximability.tex:454`). -/
@[expose] def consistencyScoreV (E : CSP Bool ℕ) (S : Finset ℕ) : ℕ :=
  ((distinctVarsOf E).map fun x =>
    max (S ∩ varPolSet E x false).card (S ∩ varPolSet E x true).card).sum

theorem consistencyScoreV_eq_sum_toFinset (E : CSP Bool ℕ) (S : Finset ℕ) :
    consistencyScoreV E S =
      (distinctVarsOf E).toFinset.sum fun x =>
        max (S ∩ varPolSet E x false).card (S ∩ varPolSet E x true).card :=
  (List.sum_toFinset _ (nodup_distinctVarsOf E)).symm

/-- Assignment-induced true-symbol subset `S^F = {ξ ∈ Σ : F(var(ξ)) ⊕ pol(ξ) = 1}`
(`inapproximability.tex:464`). -/
@[expose] def trueSymbols (E : CSP Bool ℕ) (F : ℕ → Bool) : Finset ℕ :=
  (nonAnchorAlphabet E.length).filter fun ξ => (F (symVar E ξ) ^^ symPol E ξ) = true

theorem mem_trueSymbols {E : CSP Bool ℕ} {F : ℕ → Bool} {ξ : ℕ} :
    ξ ∈ trueSymbols E F ↔
      ξ ∈ nonAnchorAlphabet E.length ∧ (F (symVar E ξ) ^^ symPol E ξ) = true := by
  simp [trueSymbols]

theorem trueSymbols_subset (E : CSP Bool ℕ) (F : ℕ → Bool) :
    trueSymbols E F ⊆ nonAnchorAlphabet E.length :=
  Finset.filter_subset _ _

/-- Pullback `ι_{j, s}(S ∩ Σ_{j, s}) ⊆ Fin 3` of `S` along `copyEmb j s`
(`inapproximability.tex:519`). -/
@[expose] def pullbackCopy (j : ℕ) (s : Fin 4) (S : Finset ℕ) : Finset (Fin 3) :=
  Finset.univ.filter fun t => copyEmb j s t ∈ S

theorem mem_pullbackCopy {j : ℕ} {s : Fin 4} {S : Finset ℕ} {t : Fin 3} :
    t ∈ pullbackCopy j s S ↔ copyEmb j s t ∈ S := by
  simp [pullbackCopy]

private lemma twoRankingScore_copy_eq_localScore (j : ℕ) (s : Fin 4) (S : Finset ℕ) :
    Ranking.twoRankingScore ((copyP1 j s).restrict (S ∩ copyBlock j s))
      ((copyP2 j s).restrict (S ∩ copyBlock j s)) =
      localScore (pullbackCopy j s S) := by
  rw [Ranking.twoRankingScore_eq_card_add_lcsLength, localScore]
  have hcard : (copyBlock j s ∩ (S ∩ copyBlock j s)).card = (pullbackCopy j s S).card := by
    have heq : copyBlock j s ∩ (S ∩ copyBlock j s) = (pullbackCopy j s S).map (copyEmb j s) := by
      ext ξ
      simp only [Finset.mem_inter, copyBlock, pullbackCopy, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨t, rfl⟩, hS, _⟩
        exact ⟨t, hS, rfl⟩
      · rintro ⟨t, hS, rfl⟩
        exact ⟨⟨t, rfl⟩, hS, ⟨t, rfl⟩⟩
    rw [heq, Finset.card_map]
  have hlist (P : Ranking (Finset.univ : Finset (Fin 3))) :
      (P.mapEmbedding (copyEmb j s)).toList.filter (· ∈ S ∩ copyBlock j s) =
        (P.toList.filter (· ∈ pullbackCopy j s S)).map (copyEmb j s) := by
    rw [Ranking.mapEmbedding_toList, List.filter_map]
    congr 1
    refine List.filter_congr fun t _ => ?_
    simp [pullbackCopy, copyBlock]
  rw [hcard, Ranking.restrict_toList, Ranking.restrict_toList, copyP1, copyP2,
    hlist localP1, hlist localP2, Ranking.lcsLength_map_injective (copyEmb j s).injective]

/-- Copy-level decomposition of `eqScoreU` (`eq:equation-score-copy-decomposition`,
`inapproximability.tex:589`): `u(S) = ∑_{j < q} ∑_{s < 4} h(ι_{j, s}(S ∩ Σ_{j, s}))`. -/
theorem eqScoreU_eq_sum_localScore (q : ℕ) (S : Finset ℕ) :
    eqScoreU q S =
      ((List.finRange q).map fun j : Fin q =>
        ((List.finRange 4).map fun s : Fin 4 =>
          localScore (pullbackCopy j.1 s S)).sum).sum := by
  unfold eqScoreU
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  have hsub : eqBlock j.1 ∩ (S ∩ eqBlock j.1) ⊆
      (List.finRange 4).foldr (fun s acc => copyBlock j.1 s ∪ acc) ∅ := by
    rw [foldr_copyBlock_eq_eqBlock]
    exact Finset.inter_subset_left
  have hrestrict (Q : ∀ s, Ranking (copyBlock j.1 s)) :
      (Ranking.castSet (foldr_copyBlock_eq_eqBlock j.1)
        (Ranking.flatMapBlocks (List.finRange 4) (copyBlock j.1) (pairwise_disjoint_copyBlock j.1)
          Q)).restrict (S ∩ eqBlock j.1) =
      (Ranking.flatMapBlocks (List.finRange 4) (copyBlock j.1) (pairwise_disjoint_copyBlock j.1)
        Q).restrictSubset hsub := by
    apply Ranking.ext
    simp only [Ranking.restrict_toList, Ranking.castSet_toList, Ranking.restrictSubset_toList]
    refine List.filter_congr fun ξ hξ => ?_
    have hξB : ξ ∈ eqBlock j.1 := by
      rw [← foldr_copyBlock_eq_eqBlock]
      exact ((Ranking.flatMapBlocks (List.finRange 4) (copyBlock j.1)
        (pairwise_disjoint_copyBlock j.1) Q).mem_iff ξ).mp hξ
    simp [hξB]
  rw [eqA1, eqA2, hrestrict (copyP1 j.1), hrestrict (copyP2 j.1),
    lem_block_decomposition (List.finRange 4) (copyBlock j.1) (pairwise_disjoint_copyBlock j.1)
      (copyP1 j.1) (copyP2 j.1) hsub]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  have hinter : eqBlock j.1 ∩ (S ∩ eqBlock j.1) ∩ copyBlock j.1 s = S ∩ copyBlock j.1 s := by
    have hc_sub : copyBlock j.1 s ⊆ eqBlock j.1 := by
      intro ξ hξ
      rw [← foldr_copyBlock_eq_eqBlock, mem_foldr_union]
      exact ⟨s, List.mem_finRange s, hξ⟩
    ext ξ
    simp only [Finset.mem_inter]
    exact ⟨fun h => ⟨h.1.2.1, h.2⟩, fun ⟨hS, hc⟩ => ⟨⟨hc_sub hc, hS, hc_sub hc⟩, hc⟩⟩
  rw [hinter, twoRankingScore_copy_eq_localScore]

/-- **Lemma 3.4** (`lem:equation-score`, `inapproximability.tex:457–468`):
1. For every `S ⊆ Σ`, `max_{τ ∈ P(S)} (LCS(τ, α₁|_S) + LCS(τ, α₂|_S)) = u(S)`.
2. For every assignment `F : ℕ → Bool`, `u(S^F) = 10q + val_LIN(E, F)`. -/
theorem lem_equation_score {E : CSP Bool ℕ} (hE : IsThreeLinSystem E) :
    (∀ {S : Finset ℕ} (hS : S ⊆ nonAnchorAlphabet E.length),
      Ranking.twoRankingScore ((alpha1Ranking E.length).restrictSubset hS)
        ((alpha2Ranking E.length).restrictSubset hS) = eqScoreU E.length S) ∧
    (∀ F : ℕ → Bool, eqScoreU E.length (trueSymbols E F) = 10 * E.length + valLin E F) := by
  constructor
  · intro S hS
    have hS' : S ⊆ (List.finRange E.length).foldr (fun j : Fin E.length =>
        fun acc => eqBlock j.1 ∪ acc) ∅ := by
      rwa [foldr_eqBlock_eq_nonAnchor]
    have hcast (Q : ∀ j : Fin E.length, Ranking (eqBlock j.1)) :
        (Ranking.castSet (foldr_eqBlock_eq_nonAnchor E.length)
          (Ranking.flatMapBlocks (List.finRange E.length) (fun j : Fin E.length => eqBlock j.1)
            (pairwise_disjoint_eqBlock E.length) Q)).restrictSubset hS =
        (Ranking.flatMapBlocks (List.finRange E.length) (fun j : Fin E.length => eqBlock j.1)
          (pairwise_disjoint_eqBlock E.length) Q).restrictSubset hS' := by
      apply Ranking.ext
      simp only [Ranking.restrictSubset_toList, Ranking.castSet_toList]
    rw [alpha1Ranking, alpha2Ranking, hcast, hcast]
    exact lem_block_decomposition (List.finRange E.length) (fun j : Fin E.length => eqBlock j.1)
      (pairwise_disjoint_eqBlock E.length) (fun j => eqA1 j.1) (fun j => eqA2 j.1) hS'
  · intro F
    rw [eqScoreU_eq_sum_localScore]
    have hj_eq (j : Fin E.length) :
        ((List.finRange 4).map fun s : Fin 4 =>
          localScore (pullbackCopy j.1 s (trueSymbols E F))).sum =
          if Constraint.eval CSP.paritySem F E[j.1] then 11 else 10 := by
      let fj : Bool × Bool × Bool :=
        (F (eqVar E[j.1] 0), F (eqVar E[j.1] 1), F (eqVar E[j.1] 2))
      have hpull (s : Fin 4) :
          pullbackCopy j.1 s (trueSymbols E F) =
            subsetOfBits (xorBits fj ((parityClassList E[j.1].rel)[s.1]'(by simp))) := by
        ext t
        have hmem_non : copyEmb j.1 s t ∈ nonAnchorAlphabet E.length := by
          simp only [nonAnchorAlphabet, Finset.mem_range, copyEmb_apply]
          omega
        simp only [pullbackCopy, trueSymbols, subsetOfBits, Finset.mem_filter, Finset.mem_univ,
          true_and, hmem_non, symVar_copyEmb j.2 s t, symPol_copyEmb j.2 s t]
        fin_cases t <;> rfl
      simp_rw [hpull]
      have hmap4 :
          ((List.finRange 4).map fun s : Fin 4 =>
            localScore (subsetOfBits (xorBits fj ((parityClassList E[j.1].rel)[s.1]'(by simp))))) =
          (parityClassList E[j.1].rel).map fun r => localScore (subsetOfBits (xorBits fj r)) := by
        have h4 : List.finRange 4 = [0, 1, 2, 3] := by decide
        rw [h4]
        cases hrel : E[j.1].rel <;> simp [parityClassList]
      rw [hmap4, sum_parityClassList_localScore,
        eval_paritySem_eq_eqVar (hE E[j.1] (List.getElem_mem j.2))]
    have hcongr :
        ((List.finRange E.length).map fun j : Fin E.length =>
          ((List.finRange 4).map fun s : Fin 4 =>
            localScore (pullbackCopy j.1 s (trueSymbols E F))).sum) =
        (E.map fun e => if Constraint.eval CSP.paritySem F e then 11 else 10) := by
      apply List.ext_getElem (by simp)
      intro j hj₁ hj₂
      simp [hj_eq ⟨j, by simpa using hj₁⟩]
    rw [hcongr]
    clear hcongr hj_eq hE
    induction E with
    | nil => simp
    | cons e es ih =>
      cases h : Constraint.eval CSP.paritySem F e
      · simp only [List.map_cons, List.sum_cons, List.length_cons, valLin_cons, h, ih,
          Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [List.map_cons, List.sum_cons, List.length_cons, valLin_cons, h, ih,
          ↓reduceIte]
        omega

/-- **Lemma 3.5** (`lem:beta_lcs`, `inapproximability.tex:711–716`): for every `S ⊆ Σ`,
`max_{τ ∈ P(S)} (LCS(τ, β₁|_S) + LCS(τ, β₂|_S)) = |S| + v(S)`. -/
theorem lem_beta_lcs {E : CSP Bool ℕ} (hE : IsThreeLinSystem E) {S : Finset ℕ}
    (hS : S ⊆ nonAnchorAlphabet E.length) :
    Ranking.twoRankingScore ((beta1Ranking E hE).restrictSubset hS)
      ((beta2Ranking E hE).restrictSubset hS) = S.card + consistencyScoreV E S := by
  have hS' : S ⊆ (distinctVarsOf E).foldr (fun x acc => varSet E x ∪ acc) ∅ := by
    rwa [foldr_varSet_eq_nonAnchor hE]
  have hcast (Q : ∀ x, Ranking (varSet E x)) :
      (Ranking.castSet (foldr_varSet_eq_nonAnchor hE)
        (Ranking.flatMapBlocks (distinctVarsOf E) (varSet E) (pairwise_disjoint_varSet E)
          Q)).restrictSubset hS =
      (Ranking.flatMapBlocks (distinctVarsOf E) (varSet E) (pairwise_disjoint_varSet E)
        Q).restrictSubset hS' := by
    apply Ranking.ext
    simp only [Ranking.restrictSubset_toList, Ranking.castSet_toList]
  rw [beta1Ranking, beta2Ranking, hcast, hcast,
    lem_block_decomposition (distinctVarsOf E) (varSet E) (pairwise_disjoint_varSet E)
      (varBlock1 E) (varBlock2 E) hS']
  have hblock_eq (x : ℕ) :
      Ranking.twoRankingScore ((varBlock1 E x).restrict (S ∩ varSet E x))
        ((varBlock2 E x).restrict (S ∩ varSet E x)) =
      (S ∩ varSet E x).card +
        max (S ∩ varPolSet E x false).card (S ∩ varPolSet E x true).card := by
    rw [Ranking.twoRankingScore_eq_card_add_lcsLength]
    have hinter : varSet E x ∩ (S ∩ varSet E x) = S ∩ varSet E x :=
      Finset.inter_eq_right.mpr Finset.inter_subset_right
    rw [congrArg Finset.card hinter]
    set L₀ := (varPolRanking E x false).toList.filter (· ∈ S)
    set L₁ := (varPolRanking E x true).toList.filter (· ∈ S)
    have hb₁ : ((varBlock1 E x).restrict (S ∩ varSet E x)).toList = L₀ ++ L₁ := by
      simp only [varBlock1, Ranking.restrict_toList, Ranking.castSet_toList, Ranking.append_toList,
        List.filter_append]
      have hf (p : Bool) :
          (varPolRanking E x p).toList.filter (· ∈ S ∩ varSet E x) =
            (varPolRanking E x p).toList.filter (· ∈ S) := by
        refine List.filter_congr fun ξ hξ => ?_
        have hξv : ξ ∈ varSet E x := by
          rw [← varPolSet_union]
          cases p
          · exact Finset.mem_union_left _ (((varPolRanking E x false).mem_iff ξ).mp hξ)
          · exact Finset.mem_union_right _ (((varPolRanking E x true).mem_iff ξ).mp hξ)
        simp [hξv]
      rw [hf false, hf true]
    have hb₂ : ((varBlock2 E x).restrict (S ∩ varSet E x)).toList = L₁ ++ L₀ := by
      simp only [varBlock2, Ranking.restrict_toList, Ranking.castSet_toList, Ranking.append_toList,
        List.filter_append]
      have hf (p : Bool) :
          (varPolRanking E x p).toList.filter (· ∈ S ∩ varSet E x) =
            (varPolRanking E x p).toList.filter (· ∈ S) := by
        refine List.filter_congr fun ξ hξ => ?_
        have hξv : ξ ∈ varSet E x := by
          rw [← varPolSet_union]
          cases p
          · exact Finset.mem_union_left _ (((varPolRanking E x false).mem_iff ξ).mp hξ)
          · exact Finset.mem_union_right _ (((varPolRanking E x true).mem_iff ξ).mp hξ)
        simp [hξv]
      rw [hf true, hf false]
    have hdisj_L : ∀ a ∈ L₀, a ∉ L₁ := by
      intro a ha₀ ha₁
      have h₀ := ((varPolRanking E x false).mem_iff a).mp (List.mem_filter.mp ha₀).1
      have h₁ := ((varPolRanking E x true).mem_iff a).mp (List.mem_filter.mp ha₁).1
      exact Finset.disjoint_left.mp (disjoint_varPolSet E x) h₀ h₁
    have hlen (p : Bool) :
        ((varPolRanking E x p).toList.filter (· ∈ S)).length = (S ∩ varPolSet E x p).card := by
      have hcard := ((varPolRanking E x p).restrict S).length_toList
      rw [Ranking.restrict_toList, Finset.inter_comm] at hcard
      exact hcard
    rw [hb₁, hb₂, Ranking.lcsLength_append_swap_of_disjoint hdisj_L, hlen false, hlen true]
  simp_rw [hblock_eq, List.sum_map_add]
  congr 1
  rw [sum_map_eq_finset_sum (nodup_distinctVarsOf E)]
  have hdisj : ((distinctVarsOf E).toFinset : Set ℕ).PairwiseDisjoint
      fun x => S ∩ varSet E x :=
    (by
      intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro ξ hx hy
      simp only [Finset.mem_inter, varSet, Finset.mem_filter] at hx hy
      exact hxy (hx.2.2.symm.trans hy.2.2))
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext ξ
  simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_inter, varSet, Finset.mem_filter]
  exact ⟨fun ⟨_, _, hSξ, _⟩ => hSξ,
    fun hSξ => ⟨symVar E ξ, symVar_mem_distinctVarsOf hE (hS hSξ), hSξ, hS hSξ, rfl⟩⟩

end Papers.arxiv_2608_29180
