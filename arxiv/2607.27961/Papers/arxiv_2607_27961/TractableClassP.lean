module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jincheng Guan, Shuai Shao, Ke Shi, "An LP
   Algorithm for Counting Eulerian Orientations Through the Lens of Quasi-polymorphism",
   arXiv:2607.27961, https://arxiv.org/abs/2607.27961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27961.ClassPComponent
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Relation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Evaluation of `#EO(𝒫)` Grids (Theorem 2.12 for `𝒫`)

This module implements and verifies an exact polynomial-time algorithm `evalClassP` computing
`#EO_Ω` on any discrete `#EO` signature grid `G : EncodedEOGrid` whose vertex signatures lie in
the product-type tractable class `𝒫` (Theorem 2.12 of Guan–Shao–Shi, `arXiv:2607.27961`).

## Main definitions

- `Papers.arxiv_2607_27961.extractFixed`, `extractLinks`, `extractUWeights`,
  `extractBaseWeights`: extracts global edge constraints and unary weights from vertex truth tables.
- `Papers.arxiv_2607_27961.evalClassP`: exact polynomial-time evaluator for `#EO(𝒫)` grids.

## Main results

- `Papers.arxiv_2607_27961.isClassP_canonical_factorization`: canonical observable decomposition
  of any nonzero `IsClassP` signature.
- `Papers.arxiv_2607_27961.grToComplex_evalClassP`: exactness `grToComplex (evalClassP G) =
  Ω.ceoEval` whenever `G.Represents Ω` and every `Ω.sig v` satisfies `IsClassP (Ω.sig v)`.
- `Papers.arxiv_2607_27961.computableInPolyTime_evalClassP`: plain multi-tape Turing machine
  polynomial-time computability of `evalClassP`.
-/


public section

namespace Papers.arxiv_2607_27961

open Finset Cslib Turing.MultiTapeTM ComputableInPolyTime


/-! ### Part 1: Vertex `𝒫`-constraint extraction and `evalClassP` -/

/-- Check whether port `i` is constant across all entries of `S` (equal to `α₀[i]`). -/
def isFixedPort (S : EncodedSupport) (α₀ : List Bool) (i : ℕ) : Bool :=
  S.all fun p ↦ p.1.getD i false == α₀.getD i false

/-- Check whether ports `i` and `j` vary identically relative to `α₀` across all entries of `S`. -/
def samePortClass (S : EncodedSupport) (α₀ : List Bool) (i j : ℕ) : Bool :=
  S.all fun p ↦ (p.1.getD i false ^^ α₀.getD i false) == (p.1.getD j false ^^ α₀.getD j false)

/-- Minimum port index `< r` in the same variation class as `i`. -/
def minPortRep (r : ℕ) (S : EncodedSupport) (α₀ : List Bool) (i : ℕ) : ℕ :=
  ((List.range r).filter fun j ↦ samePortClass S α₀ i j).headD i

/-- Bit vector obtained from `α₀` by flipping all coordinates `< r` in the class of `i`. -/
def flipClassVec (r : ℕ) (S : EncodedSupport) (α₀ : List Bool) (i : ℕ) : List Bool :=
  (List.range r).map fun k ↦
    if samePortClass S α₀ i k then !(α₀.getD k false) else α₀.getD k false

/-- Flip weight `f(β_i) / f(α₀)` for a non-fixed minimal representative `i`. -/
def flipClassWeight (r : ℕ) (S : EncodedSupport) (α₀ : List Bool) (w₀ : GaussRat) (i : ℕ) :
    GaussRat :=
  let β := flipClassVec r S α₀ i
  grDiv ((S.find? fun p ↦ p.1 == β).getD ([], (0, 0))).2 w₀

/-- Fixed edge constraints `(e, val)` extracted from all vertices of `G`. -/
def extractFixed (G : EncodedEOGrid) : List (ℕ × Bool) :=
  (List.range G.1.1).flatMap fun v ↦
    let r := 2 * G.1.2.getD v 0
    let S := G.2.2.getD v []
    let α₀ := (S.headD ([], (0, 0))).1
    ((List.range r).filter fun i ↦ isFixedPort S α₀ i).map fun i ↦
      let ef := portEdge G v i
      (ef.1, α₀.getD i false ^^ ef.2)

/-- Binary edge links `((e₁, e₂), rhs)` encoding `σ(e₁) ⊕ σ(e₂) = rhs`. -/
def extractLinks (G : EncodedEOGrid) : List ((ℕ × ℕ) × Bool) :=
  (List.range G.1.1).flatMap fun v ↦
    let r := 2 * G.1.2.getD v 0
    let S := G.2.2.getD v []
    let α₀ := (S.headD ([], (0, 0))).1
    ((List.range r).filter fun i ↦
        !isFixedPort S α₀ i && !decide (minPortRep r S α₀ i = i)).map fun i ↦
      let rep := minPortRep r S α₀ i
      let ef1 := portEdge G v i
      let ef2 := portEdge G v rep
      ((ef1.1, ef2.1), α₀.getD i false ^^ α₀.getD rep false ^^ ef1.2 ^^ ef2.2)

/-- Unary edge weights `((e, targetVal), w)` multiplying by `w` when `σ(e) = targetVal`. -/
def extractUWeights (G : EncodedEOGrid) : List ((ℕ × Bool) × GaussRat) :=
  (List.range G.1.1).flatMap fun v ↦
    let r := 2 * G.1.2.getD v 0
    let S := G.2.2.getD v []
    let head := S.headD ([], (0, 0))
    let α₀ := head.1
    let w₀ := head.2
    ((List.range r).filter fun i ↦
        !isFixedPort S α₀ i && decide (minPortRep r S α₀ i = i)).map fun i ↦
      let ef := portEdge G v i
      ((ef.1, !(α₀.getD i false) ^^ ef.2), flipClassWeight r S α₀ w₀ i)

/-- Base vertex weights `[f_0(α₀), ..., f_{n-1}(α₀)]`. -/
def extractBaseWeights (G : EncodedEOGrid) : List GaussRat :=
  (List.range G.1.1).map fun v ↦ ((G.2.2.getD v []).headD ([], (0, 0))).2

/-- Exact polynomial-time evaluator for `#EO(𝒫)` signature grids. -/
def evalClassP (G : EncodedEOGrid) : GaussRat :=
  if (List.range G.1.1).all fun v ↦ !(G.2.2.getD v []).isEmpty then
    let m := G.2.1.length
    let fixed := extractFixed G
    let links := extractLinks G
    let uweights := extractUWeights G
    let base := grProd (extractBaseWeights G)
    let comps := grProd ((List.range m).map (compWeight m fixed links uweights))
    grMul base comps
  else
    (0, 0)


/-! ### Part 3: Exactness of vertex `𝒫`-decomposition -/

section ClassPDecomposition

private lemma zmod2_add_eq_iff (a b c d : ZMod 2) :
    a + b = c + d ↔ (a = b ↔ c = d) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one d with rfl | rfl <;> decide

private def factorAdj {r : ℕ} (factors : List (PFactor r)) (i j : Fin r) : Prop :=
  (PFactor.eq i j ∈ factors) ∨ (PFactor.eq j i ∈ factors) ∨
  (PFactor.neq i j ∈ factors) ∨ (PFactor.neq j i ∈ factors)

private lemma factorAdj_symm {r : ℕ} {factors : List (PFactor r)} {i j : Fin r}
    (h : factorAdj factors i j) : factorAdj factors j i := by
  rcases h with h | h | h | h <;> simp [factorAdj, h]

private lemma factorAdj_reflTransGen_symm {r : ℕ} {factors : List (PFactor r)} {i j : Fin r}
    (h : Relation.ReflTransGen (factorAdj factors) i j) :
    Relation.ReflTransGen (factorAdj factors) j i := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (factorAdj_symm hstep) ih

/-- Structure theorem for any nonzero `IsClassP` signature: its support and values are completely
determined by its observable fixed coordinates, variation classes, and single-class flip ratios. -/
theorem isClassP_canonical_factorization {r : ℕ} {f : (Fin r → ZMod 2) → ℂ}
    (hf : IsClassP f) {α₀ : Fin r → ZMod 2} (hα₀ : α₀ ∈ Function.support f) :
    let fixed : Fin r → Prop := fun i ↦ ∀ α ∈ Function.support f, α i = α₀ i
    let same : Fin r → Fin r → Prop := fun i j ↦
      ∀ α ∈ Function.support f, α i + α₀ i = α j + α₀ j
    let isMinRep : Fin r → Prop := fun i ↦ ¬fixed i ∧ ∀ j : Fin r, same i j → i ≤ j
    let flipOf : Fin r → Fin r → ZMod 2 := fun i k ↦
      by classical exact if same i k then α₀ k + 1 else α₀ k
    (∀ i, isMinRep i → flipOf i ∈ Function.support f) ∧
    (∀ x : Fin r → ZMod 2,
      (x ∈ Function.support f ↔
        (∀ i, fixed i → x i = α₀ i) ∧ (∀ i j, ¬fixed i → same i j → x i + α₀ i = x j + α₀ j)) ∧
      (x ∈ Function.support f →
        f x = f α₀ * ∏ i : Fin r,
          by classical exact
            if isMinRep i ∧ x i ≠ α₀ i then f (flipOf i) / f α₀ else 1)) := by
  classical
  rw [isClassP_iff] at hf
  obtain ⟨factors, hfactors⟩ := hf
  have hg_ne0 : ∀ g ∈ factors, g.eval α₀ ≠ 0 := by
    intro g hg h0
    apply hα₀
    rw [hfactors α₀]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨g, hg, h0⟩)
  let adj := factorAdj factors
  let equiv := Relation.ReflTransGen adj
  have hequiv_symm : ∀ {i j}, equiv i j → equiv j i := factorAdj_reflTransGen_symm
  let isUnaryFixed : Fin r → Prop := fun k ↦
    ∃ u : ZMod 2 → ℂ, PFactor.unary k u ∈ factors ∧ u (α₀ k + 1) = 0
  let compFixed : Fin r → Prop := fun i ↦ ∃ k, equiv i k ∧ isUnaryFixed k
  -- Every support element satisfies all graph equivalences and unary-fixed constraints.
  have hsupp_imp : ∀ x ∈ Function.support f,
      (∀ i, compFixed i → x i = α₀ i) ∧ (∀ i j, equiv i j → x i + α₀ i = x j + α₀ j) := by
    intro x hx
    have hxg : ∀ g ∈ factors, g.eval x ≠ 0 := fun g hg h0 ↦
      hx (by rw [hfactors x]; exact List.prod_eq_zero (List.mem_map.mpr ⟨g, hg, h0⟩))
    have hadj_eq : ∀ {i j}, adj i j → x i + α₀ i = x j + α₀ j := by
      intro i j hij
      rcases hij with h | h | h | h
      · have hx1 := hxg _ h; have h01 := hg_ne0 _ h
        simp only [PFactor.eval_eq, eq2_eq_ite, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
          not_not] at hx1 h01
        rw [hx1, h01]
      · have hx1 := hxg _ h; have h01 := hg_ne0 _ h
        simp only [PFactor.eval_eq, eq2_eq_ite, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
          not_not] at hx1 h01
        rw [hx1, h01]
      · have hx1 := hxg _ h; have h01 := hg_ne0 _ h
        simp only [PFactor.eval_neq, neq2_eq_ite, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
          not_not] at hx1 h01
        rcases zmod2_eq_zero_or_one (x i) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (x j) with h2 | h2 <;>
          rcases zmod2_eq_zero_or_one (α₀ i) with h3 | h3 <;>
          rcases zmod2_eq_zero_or_one (α₀ j) with h4 | h4
        all_goals rw [h1, h2] at hx1; rw [h3, h4] at h01; rw [h1, h2, h3, h4]
        all_goals first | decide | exact absurd rfl hx1 | exact absurd rfl h01
      · have hx1 := hxg _ h; have h01 := hg_ne0 _ h
        simp only [PFactor.eval_neq, neq2_eq_ite, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
          not_not] at hx1 h01
        rcases zmod2_eq_zero_or_one (x i) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (x j) with h2 | h2 <;>
          rcases zmod2_eq_zero_or_one (α₀ i) with h3 | h3 <;>
          rcases zmod2_eq_zero_or_one (α₀ j) with h4 | h4
        all_goals rw [h1, h2] at hx1; rw [h3, h4] at h01; rw [h1, h2, h3, h4]
        all_goals first | decide | exact absurd rfl hx1 | exact absurd rfl h01
    have heq_rel : ∀ i j, equiv i j → x i + α₀ i = x j + α₀ j := by
      intro i j hij
      induction hij with
      | refl => rfl
      | tail _ hstep ih => exact ih.trans (hadj_eq hstep)
    refine ⟨fun i ⟨k, hik, u, hu, hu0⟩ ↦ ?_, heq_rel⟩
    have hxk : x k = α₀ k := by
      have hne := hxg _ hu
      simp only [PFactor.eval_unary] at hne
      by_contra hne_bit
      have hflip : x k = α₀ k + 1 := by
        rcases zmod2_eq_zero_or_one (x k) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (α₀ k) with h2 | h2 <;>
          rw [h1, h2] at hne_bit ⊢ <;> first | decide | exact absurd rfl hne_bit
      rw [hflip] at hne
      exact hne hu0
    have hrel := heq_rel i k hik
    rw [hxk, zmod2_add_self] at hrel
    rcases zmod2_eq_zero_or_one (x i) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (α₀ i) with h2 | h2
    all_goals rw [h1, h2] at hrel ⊢
    all_goals exact absurd hrel (by decide)
  -- Conversely, any x satisfying `compFixed` and `equiv` belongs to `Function.support f`.
  have himp_supp : ∀ x : Fin r → ZMod 2,
      (∀ i, compFixed i → x i = α₀ i) → (∀ i j, equiv i j → x i + α₀ i = x j + α₀ j) →
      x ∈ Function.support f := by
    intro x hfix heq
    rw [Function.mem_support, hfactors x]
    intro h0
    obtain ⟨g, hg, hg0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
    have h0g := hg_ne0 g hg
    cases g with
    | const c => simp only [PFactor.eval_const] at hg0 h0g; exact h0g hg0
    | unary k u =>
      simp only [PFactor.eval_unary] at hg0 h0g
      by_cases hxk : x k = α₀ k
      · rw [hxk] at hg0; exact h0g hg0
      · have hflip : x k = α₀ k + 1 := by
          rcases zmod2_eq_zero_or_one (x k) with h1 | h1 <;>
            rcases zmod2_eq_zero_or_one (α₀ k) with h2 | h2 <;>
            rw [h1, h2] at hxk ⊢ <;> first | decide | exact absurd rfl hxk
        rw [hflip] at hg0
        exact hxk (hfix k ⟨k, .refl, u, hg, hg0⟩)
    | eq i j =>
      simp only [PFactor.eval_eq, eq2_eq_ite, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        not_not] at h0g
      simp only [PFactor.eval_eq, eq2_eq_ite, ite_eq_right_iff, one_ne_zero, imp_false] at hg0
      have hrel := heq i j (Relation.ReflTransGen.single (Or.inl hg))
      rw [h0g] at hrel
      exact hg0 (add_right_cancel hrel)
    | neq i j =>
      simp only [PFactor.eval_neq, neq2_eq_ite, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        not_not] at h0g
      simp only [PFactor.eval_neq, neq2_eq_ite, ite_eq_right_iff, one_ne_zero, imp_false] at hg0
      have hrel := heq i j (Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl hg))))
      rcases zmod2_eq_zero_or_one (x i) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (x j) with h2 | h2 <;>
        rcases zmod2_eq_zero_or_one (α₀ i) with h3 | h3 <;>
        rcases zmod2_eq_zero_or_one (α₀ j) with h4 | h4 <;>
        (rw [h1, h2] at hg0; rw [h3, h4] at h0g; rw [h1, h2, h3, h4] at hrel
         first | exact absurd hrel (by decide) | exact absurd rfl h0g | exact hg0 (by decide))
  -- For any non-fixed coordinate i, flipping its `equiv`-component stays in `Function.support f`.
  have hflip_comp_mem : ∀ i, ¬compFixed i →
      (fun k ↦ if equiv i k then α₀ k + 1 else α₀ k) ∈ Function.support f := by
    intro i hni
    apply himp_supp
    · intro k ⟨m, hkm, hm⟩
      have hne : ¬equiv i k := fun hik ↦ hni ⟨m, hik.trans hkm, hm⟩
      simp [hne]
    · intro a b hab
      by_cases hia : equiv i a
      · have hib : equiv i b := hia.trans hab
        simp only [hia, hib, ↓reduceIte]
        calc α₀ a + 1 + α₀ a = 1 + (α₀ a + α₀ a) := by ring
          _ = 1 + (α₀ b + α₀ b) := by rw [zmod2_add_self, zmod2_add_self]
          _ = α₀ b + 1 + α₀ b := by ring
      · have hib : ¬equiv i b := fun h ↦ hia (h.trans (hequiv_symm hab))
        simp only [hia, hib, ↓reduceIte, zmod2_add_self]
  -- Observable `fixed` equals `compFixed`.
  have hfixed_iff : ∀ i, (∀ α ∈ Function.support f, α i = α₀ i) ↔ compFixed i := by
    intro i
    constructor
    · intro h
      by_contra hni
      have h1 := h _ (hflip_comp_mem i hni)
      rw [ite_eq_left Relation.ReflTransGen.refl] at h1
      rcases zmod2_eq_zero_or_one (α₀ i) with h0 | h0 <;>
        rw [h0] at h1 <;> exact absurd h1 (by decide)
    · intro hi α hα
      exact (hsupp_imp α hα).1 i hi
  -- On non-fixed coordinates, observable `same` equals `equiv`.
  have hsame_iff : ∀ i j, ¬compFixed i →
      ((∀ α ∈ Function.support f, α i + α₀ i = α j + α₀ j) ↔ equiv i j) := by
    intro i j hni
    constructor
    · intro h
      by_contra hne
      have h1 := h _ (hflip_comp_mem i hni)
      rw [ite_eq_left Relation.ReflTransGen.refl, ite_eq_right hne] at h1
      rcases zmod2_eq_zero_or_one (α₀ i) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (α₀ j) with h2 | h2 <;>
        rw [h0, h2] at h1 <;> exact absurd h1 (by decide)
    · intro hij α hα
      exact (hsupp_imp α hα).2 i j hij
  dsimp only
  have hflip_mem : ∀ i, (¬(∀ α ∈ Function.support f, α i = α₀ i) ∧
      ∀ j, (∀ α ∈ Function.support f, α i + α₀ i = α j + α₀ j) → i ≤ j) →
      (fun k ↦ if ∀ α ∈ Function.support f, α i + α₀ i = α k + α₀ k then α₀ k + 1 else α₀ k) ∈
        Function.support f := by
    rintro i ⟨hni, -⟩
    have hni' : ¬compFixed i := fun h ↦ hni ((hfixed_iff i).mpr h)
    have hfun : (fun k ↦ if ∀ α ∈ Function.support f, α i + α₀ i = α k + α₀ k
        then α₀ k + 1 else α₀ k) = (fun k ↦ if equiv i k then α₀ k + 1 else α₀ k) := by
      funext k
      by_cases h : equiv i k
      · rw [ite_eq_left ((hsame_iff i k hni').mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun ht ↦ h ((hsame_iff i k hni').mp ht)), ite_eq_right h]
    rw [hfun]
    exact hflip_comp_mem i hni'
  refine ⟨hflip_mem, fun x ↦ ⟨?_, ?_⟩⟩
  · constructor
    · intro hx
      refine ⟨fun i hi ↦ hi x hx, fun i j _ hij ↦ hij x hx⟩
    · rintro ⟨hfix, hsame⟩
      apply himp_supp
      · intro i hi; exact hfix i ((hfixed_iff i).mpr hi)
      · intro i j hij
        by_cases hfi : compFixed i
        · have hfj : compFixed j := by
            obtain ⟨k, hik, hk⟩ := hfi; exact ⟨k, (hequiv_symm hij).trans hik, hk⟩
          rw [hfix i ((hfixed_iff i).mpr hfi), hfix j ((hfixed_iff j).mpr hfj),
            zmod2_add_self, zmod2_add_self]
        · exact hsame i j (fun h ↦ hfi ((hfixed_iff i).mp h)) ((hsame_iff i j hfi).mpr hij)
  · -- Product formula for `f x` when `x ∈ Function.support f`.
    intro hx
    have hfx_div : ∀ (y : Fin r → ZMod 2), y ∈ Function.support f →
        f y / f α₀ = (factors.map fun g ↦ g.eval y / g.eval α₀).prod := by
      intro y _
      rw [hfactors y, hfactors α₀]
      have hgen : ∀ l : List (PFactor r), (∀ g ∈ l, g.eval α₀ ≠ 0) →
          (l.map fun g ↦ g.eval y).prod / (l.map fun g ↦ g.eval α₀).prod =
            (l.map fun g ↦ g.eval y / g.eval α₀).prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons g gs ih =>
          simp only [List.map_cons, List.prod_cons]
          rw [mul_div_mul_comm, ih (fun g' hg' ↦ hl g' (List.mem_cons_of_mem _ hg'))]
      exact hgen factors hg_ne0
    have hratio_g : ∀ g ∈ factors, ∀ y ∈ Function.support f,
        g.eval y / g.eval α₀ =
          match g with
          | .unary k u => if y k ≠ α₀ k then u (α₀ k + 1) / u (α₀ k) else 1
          | _ => 1 := by
      intro g hg y hy
      have h0g := hg_ne0 g hg
      have hyg : g.eval y ≠ 0 := fun h0 ↦
        hy (by rw [hfactors y]; exact List.prod_eq_zero (List.mem_map.mpr ⟨g, hg, h0⟩))
      cases g with
      | const c => simp only [PFactor.eval_const] at h0g ⊢; exact div_self h0g
      | unary k u =>
        simp only [PFactor.eval_unary] at h0g ⊢
        split_ifs with hne
        · have hflip : y k = α₀ k + 1 := by
            rcases zmod2_eq_zero_or_one (y k) with h1 | h1 <;>
              rcases zmod2_eq_zero_or_one (α₀ k) with h2 | h2 <;>
              rw [h1, h2] at hne ⊢ <;> first | decide | exact absurd rfl hne
          rw [hflip]
        · push Not at hne; rw [hne, div_self h0g]
      | eq i j =>
        simp only [PFactor.eval_eq, eq2_eq_ite, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
          not_not] at h0g hyg
        simp [PFactor.eval_eq, eq2_eq_ite, h0g, hyg]
      | neq i j =>
        simp only [PFactor.eval_neq, neq2_eq_ite, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
          not_not] at h0g hyg
        simp [PFactor.eval_neq, neq2_eq_ite, h0g, hyg]
    -- Every non-fixed coordinate `k` has a unique minimum representative `rep k` in its class.
    have hexists_rep : ∀ k : Fin r, ¬compFixed k →
        ∃! i : Fin r, (¬compFixed i ∧ ∀ j, equiv i j → i ≤ j) ∧ equiv i k := by
      intro k hnk
      let C : Finset (Fin r) := Finset.univ.filter fun j ↦ equiv k j
      have hCne : C.Nonempty :=
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, Relation.ReflTransGen.refl⟩⟩
      let i := C.min' hCne
      have hi_mem : i ∈ C := Finset.min'_mem C hCne
      have hki : equiv k i := (Finset.mem_filter.mp hi_mem).2
      have hik : equiv i k := hequiv_symm hki
      have hni : ¬compFixed i := fun ⟨m, him, hm⟩ ↦ hnk ⟨m, hki.trans him, hm⟩
      have hmin : ∀ j, equiv i j → i ≤ j := fun j hij ↦
        Finset.min'_le C j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hki.trans hij⟩)
      refine ⟨i, ⟨⟨hni, hmin⟩, hik⟩, ?_⟩
      rintro i' ⟨⟨-, hmin'⟩, hi'k⟩
      exact le_antisymm (hmin' i (hi'k.trans hki)) (hmin i' (hik.trans (hequiv_symm hi'k)))
    have hfa0 : f α₀ ≠ 0 := hα₀
    have hgoal : f x / f α₀ =
        ∏ i : Fin r,
          if (¬(∀ α ∈ Function.support f, α i = α₀ i) ∧
              ∀ j, (∀ α ∈ Function.support f, α i + α₀ i = α j + α₀ j) → i ≤ j) ∧
              x i ≠ α₀ i then
            f (fun k ↦ if ∀ α ∈ Function.support f, α i + α₀ i = α k + α₀ k
              then α₀ k + 1 else α₀ k) / f α₀
          else 1 := by
      rw [hfx_div x hx]
      have hterm : ∀ i : Fin r,
          (if (¬(∀ α ∈ Function.support f, α i = α₀ i) ∧
              ∀ j, (∀ α ∈ Function.support f, α i + α₀ i = α j + α₀ j) → i ≤ j) ∧
              x i ≠ α₀ i then
            f (fun k ↦ if ∀ α ∈ Function.support f, α i + α₀ i = α k + α₀ k
              then α₀ k + 1 else α₀ k) / f α₀
          else 1) =
          (factors.map fun g ↦
            match g with
            | .unary k u =>
              if (¬compFixed i ∧ ∀ j, equiv i j → i ≤ j) ∧ equiv i k ∧ x i ≠ α₀ i then
                u (α₀ k + 1) / u (α₀ k)
              else 1
            | _ => 1).prod := by
        intro i
        have hcond_iff :
            (¬(∀ α ∈ Function.support f, α i = α₀ i) ∧
              ∀ j, (∀ α ∈ Function.support f, α i + α₀ i = α j + α₀ j) → i ≤ j) ↔
            (¬compFixed i ∧ ∀ j, equiv i j → i ≤ j) := by
          constructor
          · rintro ⟨h1, h2⟩
            have hni : ¬compFixed i := fun h ↦ h1 ((hfixed_iff i).mpr h)
            exact ⟨hni, fun j hij ↦ h2 j ((hsame_iff i j hni).mpr hij)⟩
          · rintro ⟨hni, h2⟩
            exact ⟨fun h ↦ hni ((hfixed_iff i).mp h), fun j hj ↦ h2 j ((hsame_iff i j hni).mp hj)⟩
        by_cases hci : (¬compFixed i ∧ ∀ j, equiv i j → i ≤ j) ∧ x i ≠ α₀ i
        · have hci' : (¬(∀ α ∈ Function.support f, α i = α₀ i) ∧
              ∀ j, (∀ α ∈ Function.support f, α i + α₀ i = α j + α₀ j) → i ≤ j) ∧
              x i ≠ α₀ i := ⟨hcond_iff.mpr hci.1, hci.2⟩
          rw [ite_eq_left hci', hfx_div _ (hflip_mem i hci'.1)]
          congr 1
          refine List.map_congr_left fun g hg ↦ ?_
          rw [hratio_g g hg _ (hflip_mem i hci'.1)]
          cases g with
          | const c => rfl
          | eq a b => rfl
          | neq a b => rfl
          | unary k u =>
            dsimp only
            have hsame_k : (∀ α ∈ Function.support f, α i + α₀ i = α k + α₀ k) ↔ equiv i k :=
              hsame_iff i k hci.1.1
            by_cases hik : equiv i k
            · have hk_all : ∀ α ∈ Function.support f, α i + α₀ i = α k + α₀ k := hsame_k.mpr hik
              rw [ite_eq_left hk_all]
              have hne : α₀ k + 1 ≠ α₀ k := by
                rcases zmod2_eq_zero_or_one (α₀ k) with h0 | h0 <;> simp [h0]
              rw [ite_eq_left hne, ite_eq_left ⟨hci.1, hik, hci.2⟩]
            · have hk_not : ¬(∀ α ∈ Function.support f, α i + α₀ i = α k + α₀ k) :=
                hsame_k.not.mpr hik
              rw [ite_eq_right hk_not]
              simp only [ne_eq, not_true_eq_false, ↓reduceIte]
              rw [ite_eq_right (fun h ↦ hik h.2.1)]
        · have hci' : ¬((¬(∀ α ∈ Function.support f, α i = α₀ i) ∧
              ∀ j, (∀ α ∈ Function.support f, α i + α₀ i = α j + α₀ j) → i ≤ j) ∧
              x i ≠ α₀ i) := fun h ↦ hci ⟨hcond_iff.mp h.1, h.2⟩
          rw [ite_eq_right hci']
          symm
          refine List.prod_eq_one fun z hz ↦ ?_
          obtain ⟨g, -, rfl⟩ := List.mem_map.mp hz
          cases g with
          | const c => rfl
          | eq a b => rfl
          | neq a b => rfl
          | unary k u =>
            have hfalse : ¬((¬compFixed i ∧ ∀ j, equiv i j → i ≤ j) ∧ equiv i k ∧ x i ≠ α₀ i) :=
              fun h ↦ hci ⟨h.1, h.2.2⟩
            simp [hfalse]
      simp_rw [hterm]
      -- Swap `∏ i : Fin r` and `(factors.map ...).prod`!
      have hswap : ∀ l : List (PFactor r), (∀ g ∈ l, g ∈ factors) →
          (l.map fun g ↦ g.eval x / g.eval α₀).prod =
          ∏ i : Fin r, (l.map fun g ↦
            match g with
            | .unary k u =>
              if (¬compFixed i ∧ ∀ j, equiv i j → i ≤ j) ∧ equiv i k ∧ x i ≠ α₀ i then
                u (α₀ k + 1) / u (α₀ k)
              else 1
            | _ => 1).prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons g gs ih =>
          simp only [List.map_cons, List.prod_cons, Finset.prod_mul_distrib]
          congr 1
          · rw [hratio_g g (hl g (List.mem_cons_self ..)) x hx]
            cases g with
            | const c => simp
            | eq a b => simp
            | neq a b => simp
            | unary k u =>
              by_cases hfk : compFixed k
              · have hxk : x k = α₀ k := (hsupp_imp x hx).1 k hfk
                simp only [hxk, ne_eq, not_true_eq_false, ↓reduceIte]
                symm
                refine Finset.prod_eq_one fun i _ ↦ ?_
                have hfalse :
                    ¬((¬compFixed i ∧ ∀ j, equiv i j → i ≤ j) ∧ equiv i k ∧ x i ≠ α₀ i) := by
                  rintro ⟨⟨hni, -⟩, hik, -⟩
                  obtain ⟨m, hkm, hm⟩ := hfk
                  exact hni ⟨m, hik.trans hkm, hm⟩
                simp [hfalse]
              · obtain ⟨i₀, ⟨hi₀_min, hi₀_k⟩, hi₀_uniq⟩ := hexists_rep k hfk
                rw [Finset.prod_eq_single i₀]
                · have hx_iff : x k ≠ α₀ k ↔ x i₀ ≠ α₀ i₀ := by
                    have hrel := (hsupp_imp x hx).2 i₀ k hi₀_k
                    rcases zmod2_eq_zero_or_one (x k) with h1 | h1 <;>
                      rcases zmod2_eq_zero_or_one (α₀ k) with h2 | h2 <;>
                      rcases zmod2_eq_zero_or_one (x i₀) with h3 | h3 <;>
                      rcases zmod2_eq_zero_or_one (α₀ i₀) with h4 | h4
                    all_goals rw [h1, h2, h3, h4] at hrel ⊢
                    all_goals first | decide | exact absurd hrel (by decide)
                  dsimp only
                  by_cases hxi : x i₀ = α₀ i₀
                  · rw [ite_eq_right (fun h ↦ (hx_iff.mp h) hxi),
                      ite_eq_right (fun h ↦ h.2.2 hxi)]
                  · rw [ite_eq_left (hx_iff.mpr hxi), ite_eq_left ⟨hi₀_min, hi₀_k, hxi⟩]
                · intro i _ hne
                  have hfalse :
                    ¬((¬compFixed i ∧ ∀ j, equiv i j → i ≤ j) ∧ equiv i k ∧ x i ≠ α₀ i) := by
                    rintro ⟨hmin, hik, -⟩
                    exact hne (hi₀_uniq i ⟨hmin, hik⟩)
                  simp [hfalse]
                · intro h; exact absurd (Finset.mem_univ _) h
          · exact ih (fun g' hg' ↦ hl g' (List.mem_cons_of_mem _ hg'))
      exact hswap factors (fun _ h ↦ h)
    calc f x = f α₀ * (f x / f α₀) := (mul_div_cancel₀ _ hfa0).symm
      _ = _ := by rw [hgoal]

end ClassPDecomposition


/-! ### Part 4: Exactness of `evalClassP` -/

/-- **Theorem 2.12 (exactness for `𝒫`)**: on any valid encoding `G` of a `#EO` signature grid `Ω`
whose vertex signatures all belong to `𝒫`, `evalClassP G` computes `#EO_Ω` exactly. -/
theorem grToComplex_evalClassP {G : EncodedEOGrid} {n m : ℕ}
    {Ω : SignatureGrid (Fin n) (Fin m)} (hG : G.Represents Ω)
    (hP : ∀ v : Fin n, IsClassP (Ω.sig v)) :
    grToComplex (evalClassP G) = Ω.ceoEval := by
  classical
  unfold evalClassP
  by_cases hne_all : ((List.range G.1.1).all fun v ↦ !(G.2.2.getD v []).isEmpty) = true
  · rw [ite_eq_left hne_all]
    dsimp only
    rw [grToComplex_grMul, grToComplex_grProd]
    have hS_ne : ∀ v : Fin n, G.2.2.getD v.1 [] ≠ [] := fun v ↦ by
      have h := List.all_eq_true.mp hne_all v.1 (by rw [List.mem_range, hG.numVertices]; exact v.2)
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
      exact h
    -- Extract head `(α₀_v, w₀_v)` for each vertex `v`.
    let headOf (v : Fin n) := (G.2.2.getD v.1 []).headD ([], (0, 0))
    have hhead_mem : ∀ v : Fin n, headOf v ∈ G.2.2.getD v.1 [] := fun v ↦ by
      cases h : G.2.2.getD v.1 [] with
      | nil => exact absurd h (hS_ne v)
      | cons p ps => dsimp only [headOf]; rw [h]; simp
    let α0 (v : Fin n) : Fin (2 * Ω.halfArity v) → ZMod 2 :=
      finOfBits (2 * Ω.halfArity v) (headOf v).1
    have hbits_α0 : ∀ v : Fin n, bitsOfFin (α0 v) = (headOf v).1 := fun v ↦
      bitsOfFin_finOfBits (hG.support_wf v (headOf v) (hhead_mem v)).1
    have hα0_supp : ∀ v : Fin n, α0 v ∈ Function.support (Ω.sig v) := fun v ↦
      ((hG.support_spec v (α0 v)).1).mpr ⟨(headOf v).2, by rw [hbits_α0 v]; exact hhead_mem v⟩
    have hα0_val : ∀ v : Fin n, Ω.sig v (α0 v) = grToComplex (headOf v).2 := fun v ↦
      (hG.support_spec v (α0 v)).2 (headOf v).2 (by rw [hbits_α0 v]; exact hhead_mem v)
    -- Relate executable `isFixedPort`, `samePortClass`, `minPortRep`, `flipClassWeight` to `Ω`.
    have hisFixed_iff : ∀ (v : Fin n) (i : Fin (2 * Ω.halfArity v)),
        isFixedPort (G.2.2.getD v.1 []) (headOf v).1 i.1 = true ↔
          ∀ α ∈ Function.support (Ω.sig v), α i = α0 v i := fun v i ↦ by
      simp only [isFixedPort, List.all_eq_true, beq_iff_eq, ← hbits_α0 v, bitsOfFin_getD]
      constructor
      · intro h α hα
        obtain ⟨w, hw⟩ := ((hG.support_spec v α).1).mp hα
        have h1 := h (bitsOfFin α, w) hw
        simp only [bitsOfFin_getD, decide_eq_decide] at h1
        rcases zmod2_eq_zero_or_one (α i) with h2 | h2 <;>
          rcases zmod2_eq_zero_or_one (α0 v i) with h3 | h3 <;> simp_all
      · intro h p hp
        have hwf := hG.support_wf v p hp
        have hα : finOfBits (2 * Ω.halfArity v) p.1 ∈ Function.support (Ω.sig v) :=
          ((hG.support_spec v _).1).mpr ⟨p.2, by rw [bitsOfFin_finOfBits hwf.1]; exact hp⟩
        have h1 := h _ hα
        simp only [finOfBits_apply] at h1
        cases hb : p.1.getD i.1 false <;>
          rcases zmod2_eq_zero_or_one (α0 v i) with h3 | h3 <;> simp_all
    have hsame_iff : ∀ (v : Fin n) (i j : Fin (2 * Ω.halfArity v)),
        samePortClass (G.2.2.getD v.1 []) (headOf v).1 i.1 j.1 = true ↔
          ∀ α ∈ Function.support (Ω.sig v), α i + α0 v i = α j + α0 v j := fun v i j ↦ by
      simp only [samePortClass, List.all_eq_true, beq_iff_eq, ← hbits_α0 v, bitsOfFin_getD]
      constructor
      · intro h α hα
        obtain ⟨w, hw⟩ := ((hG.support_spec v α).1).mp hα
        have h1 := h (bitsOfFin α, w) hw
        simp only [bitsOfFin_getD] at h1
        rcases zmod2_eq_zero_or_one (α i) with h2 | h2 <;>
          rcases zmod2_eq_zero_or_one (α0 v i) with h3 | h3 <;>
          rcases zmod2_eq_zero_or_one (α j) with h4 | h4 <;>
          rcases zmod2_eq_zero_or_one (α0 v j) with h5 | h5 <;>
          simp_all [show (1 : ZMod 2) + 1 = 0 by decide]
      · intro h p hp
        have hwf := hG.support_wf v p hp
        have hα : finOfBits (2 * Ω.halfArity v) p.1 ∈ Function.support (Ω.sig v) :=
          ((hG.support_spec v _).1).mpr ⟨p.2, by rw [bitsOfFin_finOfBits hwf.1]; exact hp⟩
        have h1 := h _ hα
        simp only [finOfBits_apply] at h1
        cases hbi : p.1.getD i.1 false <;> cases hbj : p.1.getD j.1 false <;>
          rcases zmod2_eq_zero_or_one (α0 v i) with h3 | h3 <;>
          rcases zmod2_eq_zero_or_one (α0 v j) with h5 | h5 <;> simp_all
    have hminRep_lt : ∀ (v : Fin n) (i : Fin (2 * Ω.halfArity v)),
        minPortRep (2 * Ω.halfArity v) (G.2.2.getD v.1 []) (headOf v).1 i.1 <
          2 * Ω.halfArity v := by
      intro v i
      unfold minPortRep
      cases hf : (List.range (2 * Ω.halfArity v)).filter
          (fun j ↦ samePortClass (G.2.2.getD v.1 []) (headOf v).1 i.1 j) with
      | nil => exact i.2
      | cons j js =>
        have hj : j ∈ (List.range (2 * Ω.halfArity v)).filter
            (fun j ↦ samePortClass (G.2.2.getD v.1 []) (headOf v).1 i.1 j) := by
          rw [hf]; exact List.mem_cons_self
        exact List.mem_range.mp (List.mem_filter.mp hj).1
    have hminRep_spec : ∀ (v : Fin n) (i : Fin (2 * Ω.halfArity v)),
        let repI : Fin (2 * Ω.halfArity v) :=
          ⟨minPortRep (2 * Ω.halfArity v) (G.2.2.getD v.1 []) (headOf v).1 i.1, hminRep_lt v i⟩
        (∀ α ∈ Function.support (Ω.sig v), α i + α0 v i = α repI + α0 v repI) ∧
        (∀ j : Fin (2 * Ω.halfArity v),
          (∀ α ∈ Function.support (Ω.sig v), α i + α0 v i = α j + α0 v j) → repI ≤ j) := by
      intro v i
      dsimp only
      set fl := (List.range (2 * Ω.halfArity v)).filter
        (fun j ↦ samePortClass (G.2.2.getD v.1 []) (headOf v).1 i.1 j)
      have hi_fl : i.1 ∈ fl := List.mem_filter.mpr
        ⟨List.mem_range.mpr i.2, (hsame_iff v i i).mpr fun _ _ ↦ rfl⟩
      cases hfl : fl with
      | nil => rw [hfl] at hi_fl; cases hi_fl
      | cons r rs =>
        have hr_eq : minPortRep (2 * Ω.halfArity v) (G.2.2.getD v.1 []) (headOf v).1 i.1 = r := by
          unfold minPortRep; change fl.headD i.1 = r; rw [hfl]; rfl
        have hr_mem : r ∈ fl := by rw [hfl]; simp
        have hr_filt := List.mem_filter.mp hr_mem
        have hr_lt : r < 2 * Ω.halfArity v := List.mem_range.mp hr_filt.1
        refine ⟨?_, ?_⟩
        · have : (⟨minPortRep (2 * Ω.halfArity v) (G.2.2.getD v.1 []) (headOf v).1 i.1,
              hminRep_lt v i⟩ : Fin (2 * Ω.halfArity v)) = ⟨r, hr_lt⟩ := Fin.ext hr_eq
          rw [this]
          exact (hsame_iff v i ⟨r, hr_lt⟩).mp hr_filt.2
        · intro j hj
          have hj_fl : j.1 ∈ fl := List.mem_filter.mpr
            ⟨List.mem_range.mpr j.2, (hsame_iff v i j).mpr hj⟩
          rw [hfl] at hj_fl
          have hpw : (r :: rs).Pairwise (· < ·) := by
            rw [← hfl]; exact List.pairwise_lt_range.filter _
          rcases List.mem_cons.mp hj_fl with rfl | hj_rs
          · rw [Fin.le_def]; dsimp only; rw [hr_eq]
          · have hlt := (List.pairwise_cons.mp hpw).1 j.1 hj_rs
            rw [Fin.le_def]; dsimp only; rw [hr_eq]; exact Nat.le_of_lt hlt
    have hisMinRep_iff : ∀ (v : Fin n) (i : Fin (2 * Ω.halfArity v)),
        (!isFixedPort (G.2.2.getD v.1 []) (headOf v).1 i.1 &&
          decide (minPortRep (2 * Ω.halfArity v) (G.2.2.getD v.1 []) (headOf v).1 i.1 = i.1)) =
            true ↔
        (¬(∀ α ∈ Function.support (Ω.sig v), α i = α0 v i) ∧
          ∀ j : Fin (2 * Ω.halfArity v),
            (∀ α ∈ Function.support (Ω.sig v), α i + α0 v i = α j + α0 v j) → i ≤ j) := by
      intro v i
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decide_eq_true_eq,
        hisFixed_iff v i]
      constructor
      · rintro ⟨hnf, hmin⟩
        refine ⟨hnf, fun j hj ↦ ?_⟩
        have hle := (hminRep_spec v i).2 j hj
        exact le_trans (le_of_eq (Fin.ext hmin.symm)) hle
      · rintro ⟨hnf, hmin⟩
        refine ⟨hnf, ?_⟩
        have h1 := (hminRep_spec v i).1
        have hle1 := hmin _ h1
        have hle2 := (hminRep_spec v i).2 i (fun _ _ ↦ rfl)
        exact congrArg Fin.val (le_antisymm hle2 hle1)
    have hflip_val : ∀ (v : Fin n) (i : Fin (2 * Ω.halfArity v)),
        (!isFixedPort (G.2.2.getD v.1 []) (headOf v).1 i.1 &&
          decide (minPortRep (2 * Ω.halfArity v) (G.2.2.getD v.1 []) (headOf v).1 i.1 = i.1)) =
            true →
        grToComplex (flipClassWeight (2 * Ω.halfArity v) (G.2.2.getD v.1 [])
            (headOf v).1 (headOf v).2 i.1) =
          Ω.sig v (fun k ↦ if ∀ α ∈ Function.support (Ω.sig v), α i + α0 v i = α k + α0 v k
            then α0 v k + 1 else α0 v k) / Ω.sig v (α0 v) := by
      intro v i hmin_b
      have hmin := (hisMinRep_iff v i).mp hmin_b
      have hflip_supp := (isClassP_canonical_factorization (hP v) (hα0_supp v)).1 i hmin
      let β : Fin (2 * Ω.halfArity v) → ZMod 2 :=
        fun k ↦ if ∀ α ∈ Function.support (Ω.sig v), α i + α0 v i = α k + α0 v k
          then α0 v k + 1 else α0 v k
      have hvec_eq : flipClassVec (2 * Ω.halfArity v) (G.2.2.getD v.1 []) (headOf v).1 i.1 =
          bitsOfFin β := by
        apply List.ext_getElem (by simp [flipClassVec, bitsOfFin_length])
        intro k h1 h2
        have hk : k < 2 * Ω.halfArity v := by simpa [flipClassVec] using h1
        simp only [flipClassVec, List.getElem_map, List.getElem_range, bitsOfFin_getElem]
        have hs_iff := hsame_iff v i ⟨k, hk⟩
        have h0k : (headOf v).1.getD k false = decide (α0 v ⟨k, hk⟩ = 1) := by
          change (headOf v).1.getD (⟨k, hk⟩ : Fin (2 * Ω.halfArity v)).1 false = _
          rw [← hbits_α0 v, bitsOfFin_getD]
        dsimp only [β]
        by_cases hsm : ∀ α ∈ Function.support (Ω.sig v), α i + α0 v i = α ⟨k, hk⟩ + α0 v ⟨k, hk⟩
        · have hβk : β ⟨k, hk⟩ = α0 v ⟨k, hk⟩ + 1 := ite_eq_left hsm
          simp only [h0k, hs_iff.mpr hsm, ↓reduceIte]
          change (!decide (α0 v ⟨k, hk⟩ = 1)) = decide (β ⟨k, hk⟩ = 1)
          rw [hβk]
          rcases zmod2_eq_zero_or_one (α0 v ⟨k, hk⟩) with h0 | h0 <;> rw [h0] <;> decide
        · have hβk : β ⟨k, hk⟩ = α0 v ⟨k, hk⟩ := ite_eq_right hsm
          have hsf : samePortClass (G.2.2.getD v.1 []) (headOf v).1 i.1 k = false :=
            Bool.eq_false_iff.mpr (fun ht ↦ hsm (hs_iff.mp ht))
          simp only [h0k, hsf, Bool.false_eq_true, ↓reduceIte]
          change decide (α0 v ⟨k, hk⟩ = 1) = decide (β ⟨k, hk⟩ = 1)
          rw [hβk]
      obtain ⟨wβ, hwβ⟩ := ((hG.support_spec v β).1).mp hflip_supp
      have hfind_β :
          ((G.2.2.getD v.1 []).find? fun p ↦ p.1 == bitsOfFin β) = some (bitsOfFin β, wβ) := by
        cases hf : (G.2.2.getD v.1 []).find? fun p ↦ p.1 == bitsOfFin β with
        | none =>
          have hfalse := List.find?_eq_none.mp hf (bitsOfFin β, wβ) hwβ
          simp at hfalse
        | some p =>
          have hp_mem := List.mem_of_find?_eq_some hf
          have hp_b : (p.1 == bitsOfFin β) = true :=
            List.find?_some (p := fun q : List Bool × GaussRat ↦ q.1 == bitsOfFin β) hf
          have hp_eq : p.1 = bitsOfFin β := beq_iff_eq.mp hp_b
          have hnodup := hG.support_nodup v
          have hsame_p : p = (bitsOfFin β, wβ) := by
            have h1 : ∀ (l : EncodedSupport), (l.map Prod.fst).Nodup →
                ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b := by
              intro l hnd a ha b hb hab
              induction l with
              | nil => cases ha
              | cons x xs ih =>
                rw [List.map_cons, List.nodup_cons] at hnd
                rcases List.mem_cons.mp ha with rfl | ha' <;>
                  rcases List.mem_cons.mp hb with rfl | hb'
                · rfl
                · exact absurd (hab ▸ List.mem_map.mpr ⟨b, hb', rfl⟩) hnd.1
                · exact absurd (hab.symm ▸ List.mem_map.mpr ⟨a, ha', rfl⟩) hnd.1
                · exact ih hnd.2 ha' hb'
            exact h1 _ hnodup p hp_mem (bitsOfFin β, wβ) hwβ hp_eq
          rw [hsame_p]
      unfold flipClassWeight
      dsimp only
      rw [hvec_eq, hfind_β]
      simp only [Option.getD_some]
      have hw0_ne : (headOf v).2 ≠ (0, 0) := (hG.support_wf v (headOf v) (hhead_mem v)).2
      rw [grToComplex_grDiv _ _ hw0_ne, hα0_val v, (hG.support_spec v β).2 wβ hwβ]
    -- Well-formedness of extracted `fixed`, `links`, `uweights`.
    have hfixed_wf : ∀ c ∈ extractFixed G, c.1 < m := by
      intro c hc
      simp only [extractFixed, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_filter] at hc
      obtain ⟨v, hv, i, ⟨hi, _⟩, rfl⟩ := hc
      have hv' : v < n := by rwa [← hG.numVertices]
      have hi' : i < 2 * Ω.halfArity ⟨v, hv'⟩ := by rwa [← hG.halfArity_eq ⟨v, hv'⟩]
      rw [portEdge_spec hG ⟨v, hv'⟩ ⟨i, hi'⟩]; exact (Ω.halfEdgeEquiv.symm _).1.2
    have hlinks_wf : ∀ l ∈ extractLinks G, l.1.1 < m ∧ l.1.2 < m := by
      intro l hl
      simp only [extractLinks, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_filter] at hl
      obtain ⟨v, hv, i, ⟨hi, _⟩, rfl⟩ := hl
      have hv' : v < n := by rwa [← hG.numVertices]
      have hi' : i < 2 * Ω.halfArity ⟨v, hv'⟩ := by rwa [← hG.halfArity_eq ⟨v, hv'⟩]
      have hrep_lt : minPortRep (2 * G.1.2.getD v 0) (G.2.2.getD v [])
          ((G.2.2.getD v []).headD ([], (0, 0))).1 i < 2 * Ω.halfArity ⟨v, hv'⟩ := by
        rw [hG.halfArity_eq ⟨v, hv'⟩]; exact hminRep_lt ⟨v, hv'⟩ ⟨i, hi'⟩
      rw [portEdge_spec hG ⟨v, hv'⟩ ⟨i, hi'⟩,
        portEdge_spec hG ⟨v, hv'⟩ ⟨_, hrep_lt⟩]
      exact ⟨(Ω.halfEdgeEquiv.symm _).1.2, (Ω.halfEdgeEquiv.symm _).1.2⟩
    have huw_wf : ∀ uw ∈ extractUWeights G, uw.1.1 < m := by
      intro uw huw
      simp only [extractUWeights, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_filter] at huw
      obtain ⟨v, hv, i, ⟨hi, _⟩, rfl⟩ := huw
      have hv' : v < n := by rwa [← hG.numVertices]
      have hi' : i < 2 * Ω.halfArity ⟨v, hv'⟩ := by rwa [← hG.halfArity_eq ⟨v, hv'⟩]
      rw [portEdge_spec hG ⟨v, hv'⟩ ⟨i, hi'⟩]; exact (Ω.halfEdgeEquiv.symm _).1.2
    -- Rewrite `grToComplex (grProd ...)` using `sum_validEdgeAssign_eq_prod_compWeight`.
    rw [hG.edgePorts_length,
      ← sum_validEdgeAssign_eq_prod_compWeight m _ _ _ hfixed_wf hlinks_wf huw_wf]
    -- Rewrite `Ω.ceoEval` as a sum over `σ : Fin m → Bool`.
    rw [Ω.ceoEval_eq_sum_all]
    let eBool : (Fin m → Bool) ≃ (Fin m → ZMod 2) :=
      Equiv.piCongrRight fun _ ↦
        { toFun := fun b ↦ if b then 1 else 0
          invFun := fun z ↦ decide (z = 1)
          left_inv := fun b ↦ by cases b <;> decide
          right_inv := fun z ↦ by rcases zmod2_eq_zero_or_one z with rfl | rfl <;> decide }
    rw [← Fintype.sum_equiv eBool _ _ (fun _ ↦ rfl), Finset.mul_sum]
    have hbase_eq :
        ((extractBaseWeights G).map grToComplex).prod = ∏ v : Fin n, Ω.sig v (α0 v) := by
      rw [← List.prod_ofFn]
      congr 1
      refine List.ext_getElem (by simp [extractBaseWeights, hG.numVertices]) fun k h1 h2 ↦ ?_
      have hk : k < n := by simpa [extractBaseWeights, hG.numVertices] using h1
      simp only [extractBaseWeights, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact (hα0_val ⟨k, hk⟩).symm
    rw [hbase_eq]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hrestr_bit : ∀ (v : Fin n) (i : Fin (2 * Ω.halfArity v)),
        decide (Ω.restrictAt (eBool σ) v i = 1) =
          ((List.ofFn σ).getD (portEdge G v.1 i.1).1 false ^^ (portEdge G v.1 i.1).2) := by
      intro v i
      rw [portEdge_spec hG v i]
      set eb := Ω.halfEdgeEquiv.symm ⟨v, i⟩
      have hhe : Ω.halfEdgeEquiv eb = ⟨v, i⟩ := Ω.halfEdgeEquiv.apply_symm_apply ⟨v, i⟩
      rw [list_getD_eq_getElem _ _ (by simp [eb.1.2]), List.getElem_ofFn]
      have hval : Ω.restrictAt (eBool σ) v i =
          Ω.restrictAt (eBool σ) (Ω.halfEdgeEquiv eb).1 (Ω.halfEdgeEquiv eb).2 := by
        generalize hx : Ω.halfEdgeEquiv eb = x at hhe ⊢
        cases hhe; rfl
      rw [hval]
      rcases eb with ⟨e, b⟩
      have hb : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
      rcases hb b with rfl | rfl
      · rw [SignatureGrid.restrictAt_halfEdgeEquiv_zero]
        change decide ((if σ e then (1 : ZMod 2) else 0) = 1) = (σ e ^^ decide ((0 : Fin 2) = 1))
        cases σ e <;> decide
      · rw [SignatureGrid.restrictAt_halfEdgeEquiv_one]
        change decide ((if σ e then (1 : ZMod 2) else 0) + 1 = 1) =
          (σ e ^^ decide ((1 : Fin 2) = 1))
        cases σ e <;> decide
    have hvalid_iff :
        (((extractFixed G).all fun c ↦ (List.ofFn σ).getD c.1 false == c.2) &&
         ((extractLinks G).all fun l ↦
          ((List.ofFn σ).getD l.1.1 false ^^ (List.ofFn σ).getD l.1.2 false) == l.2)) = true ↔
        ∀ v : Fin n, Ω.restrictAt (eBool σ) v ∈ Function.support (Ω.sig v) := by
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hf, hl⟩ v
        refine ((isClassP_canonical_factorization (hP v) (hα0_supp v)).2 _).1.mpr ⟨?_, ?_⟩
        · intro i hfix
          have hc_mem :
              ((portEdge G v.1 i.1).1, (headOf v).1.getD i.1 false ^^ (portEdge G v.1 i.1).2) ∈
                extractFixed G := by
            simp only [extractFixed, List.mem_flatMap, List.mem_range, List.mem_map,
              List.mem_filter]
            refine ⟨v.1, by rw [hG.numVertices]; exact v.2, i.1,
              ⟨by rw [hG.halfArity_eq v]; exact i.2, (hisFixed_iff v i).mpr hfix⟩, rfl⟩
          have hc := hf _ hc_mem
          have hbit := hrestr_bit v i
          rw [hc, ← hbits_α0 v, bitsOfFin_getD] at hbit
          have hbit' : decide (Ω.restrictAt (eBool σ) v i = 1) = decide (α0 v i = 1) := by
            simpa [Bool.xor_assoc] using hbit
          rcases zmod2_eq_zero_or_one (Ω.restrictAt (eBool σ) v i) with h1 | h1 <;>
            rcases zmod2_eq_zero_or_one (α0 v i) with h2 | h2
          all_goals rw [h1, h2] at hbit' ⊢
          all_goals exact absurd hbit' (by decide)
        · intro i j hnf hsame
          have hlink_rep : ∀ k : Fin (2 * Ω.halfArity v),
              ¬(∀ α ∈ Function.support (Ω.sig v), α k = α0 v k) →
              Ω.restrictAt (eBool σ) v k + α0 v k =
                Ω.restrictAt (eBool σ) v
                  ⟨minPortRep (2 * Ω.halfArity v) (G.2.2.getD v.1 []) (headOf v).1 k.1,
                    hminRep_lt v k⟩ +
                α0 v ⟨minPortRep (2 * Ω.halfArity v) (G.2.2.getD v.1 []) (headOf v).1 k.1,
                    hminRep_lt v k⟩ := by
            intro k hnk
            set repK : Fin (2 * Ω.halfArity v) :=
              ⟨minPortRep (2 * Ω.halfArity v) (G.2.2.getD v.1 []) (headOf v).1 k.1, hminRep_lt v k⟩
            by_cases hkr : repK.1 = k.1
            · have : repK = k := Fin.ext hkr; rw [this]
            · have hl_mem :
                  (((portEdge G v.1 k.1).1, (portEdge G v.1 repK.1).1),
                    (headOf v).1.getD k.1 false ^^ (headOf v).1.getD repK.1 false ^^
                      (portEdge G v.1 k.1).2 ^^ (portEdge G v.1 repK.1).2) ∈ extractLinks G := by
                simp only [extractLinks, List.mem_flatMap, List.mem_range, List.mem_map,
                  List.mem_filter]
                refine ⟨v.1, by rw [hG.numVertices]; exact v.2, k.1, ?_, ?_⟩
                · refine ⟨by rw [hG.halfArity_eq v]; exact k.2, ?_⟩
                  rw [hG.halfArity_eq v]
                  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
                    decide_eq_true_eq]
                  exact ⟨fun ht ↦ hnk ((hisFixed_iff v k).mp ht), hkr⟩
                · simp only [hG.halfArity_eq v]; rfl
              have hll := hl _ hl_mem
              dsimp only at hll
              have hbk := hrestr_bit v k
              have hbr := hrestr_bit v repK
              have h0k : (headOf v).1.getD k.1 false = decide (α0 v k = 1) := by
                rw [← hbits_α0 v, bitsOfFin_getD]
              have h0r : (headOf v).1.getD repK.1 false = decide (α0 v repK = 1) := by
                rw [← hbits_α0 v, bitsOfFin_getD]
              rw [h0k, h0r] at hll
              have hxor : (decide (Ω.restrictAt (eBool σ) v k = 1) ^^ decide (α0 v k = 1)) =
                  (decide (Ω.restrictAt (eBool σ) v repK = 1) ^^ decide (α0 v repK = 1)) := by
                rw [hbk, hbr]
                generalize (List.ofFn σ).getD (portEdge G v.1 k.1).1 false = a at hll ⊢
                generalize (List.ofFn σ).getD (portEdge G v.1 repK.1).1 false = b at hll ⊢
                generalize (portEdge G v.1 k.1).2 = f1 at hll ⊢
                generalize (portEdge G v.1 repK.1).2 = f2 at hll ⊢
                generalize decide (α0 v k = 1) = c1 at hll ⊢
                generalize decide (α0 v repK = 1) = c2 at hll ⊢
                cases a <;> cases b <;> cases f1 <;> cases f2 <;> cases c1 <;> cases c2 <;>
                  first | rfl | exact absurd hll (by decide)
              rcases zmod2_eq_zero_or_one (Ω.restrictAt (eBool σ) v k) with h1 | h1 <;>
                rcases zmod2_eq_zero_or_one (α0 v k) with h2 | h2 <;>
                rcases zmod2_eq_zero_or_one (Ω.restrictAt (eBool σ) v repK) with h3 | h3 <;>
                rcases zmod2_eq_zero_or_one (α0 v repK) with h4 | h4 <;>
                rw [h1, h2, h3, h4] at hxor ⊢ <;> first | decide | exact absurd hxor (by decide)
          have hnj : ¬(∀ α ∈ Function.support (Ω.sig v), α j = α0 v j) := by
            intro hfj; apply hnf; intro α hα
            have h1 := hsame α hα; rw [hfj α hα, zmod2_add_self] at h1
            rcases zmod2_eq_zero_or_one (α i) with h2 | h2 <;>
              rcases zmod2_eq_zero_or_one (α0 v i) with h3 | h3
            all_goals rw [h2, h3] at h1 ⊢
            all_goals exact absurd h1 (by decide)
          have hrep_eq :
              (⟨minPortRep (2 * Ω.halfArity v) (G.2.2.getD v.1 []) (headOf v).1 i.1,
                hminRep_lt v i⟩ : Fin (2 * Ω.halfArity v)) =
              ⟨minPortRep (2 * Ω.halfArity v) (G.2.2.getD v.1 []) (headOf v).1 j.1,
                hminRep_lt v j⟩ := by
            apply le_antisymm
            · exact (hminRep_spec v i).2 _ fun α hα ↦ (hsame α hα).trans ((hminRep_spec v j).1 α hα)
            · exact (hminRep_spec v j).2 _ fun α hα ↦
                (hsame α hα).symm.trans ((hminRep_spec v i).1 α hα)
          rw [hlink_rep i hnf, hlink_rep j hnj, hrep_eq]
      · intro hsupp
        refine ⟨fun c hc ↦ ?_, fun l hl' ↦ ?_⟩
        · simp only [extractFixed, List.mem_flatMap, List.mem_range, List.mem_map,
            List.mem_filter] at hc
          obtain ⟨v, hv, i, ⟨hi, hfix_b⟩, rfl⟩ := hc
          have hv' : v < n := by rwa [← hG.numVertices]
          have hi' : i < 2 * Ω.halfArity ⟨v, hv'⟩ := by rwa [← hG.halfArity_eq ⟨v, hv'⟩]
          have hfix := (hisFixed_iff ⟨v, hv'⟩ ⟨i, hi'⟩).mp hfix_b
          have heq := hfix _ (hsupp ⟨v, hv'⟩)
          have hbit := hrestr_bit ⟨v, hv'⟩ ⟨i, hi'⟩
          rw [heq, ← bitsOfFin_getD, hbits_α0 ⟨v, hv'⟩] at hbit
          dsimp only
          generalize (List.ofFn σ).getD (portEdge G v i).1 false = a at hbit ⊢
          generalize (portEdge G v i).2 = f at hbit ⊢
          generalize (headOf ⟨v, hv'⟩).1.getD i false = c0 at hbit ⊢
          cases a <;> cases f <;> cases c0 <;> first | rfl | exact absurd hbit (by decide)
        · simp only [extractLinks, List.mem_flatMap, List.mem_range, List.mem_map,
            List.mem_filter] at hl'
          obtain ⟨v, hv, i, ⟨hi, hcond⟩, rfl⟩ := hl'
          have hv' : v < n := by rwa [← hG.numVertices]
          have hi' : i < 2 * Ω.halfArity ⟨v, hv'⟩ := by rwa [← hG.halfArity_eq ⟨v, hv'⟩]
          have hrep_lt : minPortRep (2 * G.1.2.getD v 0) (G.2.2.getD v [])
              ((G.2.2.getD v []).headD ([], (0, 0))).1 i < 2 * Ω.halfArity ⟨v, hv'⟩ := by
            rw [hG.halfArity_eq ⟨v, hv'⟩]; exact hminRep_lt ⟨v, hv'⟩ ⟨i, hi'⟩
          set repI : Fin (2 * Ω.halfArity ⟨v, hv'⟩) := ⟨_, hrep_lt⟩
          have hrel : Ω.restrictAt (eBool σ) ⟨v, hv'⟩ ⟨i, hi'⟩ + α0 ⟨v, hv'⟩ ⟨i, hi'⟩ =
              Ω.restrictAt (eBool σ) ⟨v, hv'⟩ repI + α0 ⟨v, hv'⟩ repI := by
            have h1 := (hminRep_spec ⟨v, hv'⟩ ⟨i, hi'⟩).1 _ (hsupp ⟨v, hv'⟩)
            have hrep_eq : (⟨minPortRep (2 * Ω.halfArity ⟨v, hv'⟩) (G.2.2.getD v [])
                (headOf ⟨v, hv'⟩).1 i, hminRep_lt ⟨v, hv'⟩ ⟨i, hi'⟩⟩ :
                Fin (2 * Ω.halfArity ⟨v, hv'⟩)) = repI := by
              apply Fin.ext
              dsimp only [repI, headOf]
              rw [hG.halfArity_eq ⟨v, hv'⟩]
            rwa [hrep_eq] at h1
          have hbi := hrestr_bit ⟨v, hv'⟩ ⟨i, hi'⟩
          have hbr := hrestr_bit ⟨v, hv'⟩ repI
          have h0i : (headOf ⟨v, hv'⟩).1.getD i false = decide (α0 ⟨v, hv'⟩ ⟨i, hi'⟩ = 1) := by
            change (headOf ⟨v, hv'⟩).1.getD (⟨i, hi'⟩ : Fin (2 * Ω.halfArity ⟨v, hv'⟩)).1 false = _
            rw [← hbits_α0 ⟨v, hv'⟩, bitsOfFin_getD]
          have h0r : (headOf ⟨v, hv'⟩).1.getD repI.1 false = decide (α0 ⟨v, hv'⟩ repI = 1) := by
            rw [← hbits_α0 ⟨v, hv'⟩, bitsOfFin_getD]
          have hxor : (decide (Ω.restrictAt (eBool σ) ⟨v, hv'⟩ ⟨i, hi'⟩ = 1) ^^
              decide (α0 ⟨v, hv'⟩ ⟨i, hi'⟩ = 1)) =
            (decide (Ω.restrictAt (eBool σ) ⟨v, hv'⟩ repI = 1) ^^
              decide (α0 ⟨v, hv'⟩ repI = 1)) := by
            rcases zmod2_eq_zero_or_one (Ω.restrictAt (eBool σ) ⟨v, hv'⟩ ⟨i, hi'⟩) with h1 | h1 <;>
              rcases zmod2_eq_zero_or_one (α0 ⟨v, hv'⟩ ⟨i, hi'⟩) with h2 | h2 <;>
              rcases zmod2_eq_zero_or_one (Ω.restrictAt (eBool σ) ⟨v, hv'⟩ repI) with h3 | h3 <;>
              rcases zmod2_eq_zero_or_one (α0 ⟨v, hv'⟩ repI) with h4 | h4 <;>
              rw [h1, h2, h3, h4] at hrel ⊢ <;> first | decide | exact absurd hrel (by decide)
          rw [hbi, hbr, ← h0i, ← h0r] at hxor
          dsimp only
          change ((List.ofFn σ).getD (portEdge G v i).1 false ^^
              (List.ofFn σ).getD (portEdge G v repI.1).1 false) =
            ((headOf ⟨v, hv'⟩).1.getD i false ^^ (headOf ⟨v, hv'⟩).1.getD repI.1 false ^^
              (portEdge G v i).2 ^^ (portEdge G v repI.1).2)
          generalize (List.ofFn σ).getD (portEdge G v i).1 false = a at hxor ⊢
          generalize (List.ofFn σ).getD (portEdge G v repI.1).1 false = b at hxor ⊢
          generalize (portEdge G v i).2 = f1 at hxor ⊢
          generalize (portEdge G v repI.1).2 = f2 at hxor ⊢
          generalize (headOf ⟨v, hv'⟩).1.getD i false = c1 at hxor ⊢
          generalize (headOf ⟨v, hv'⟩).1.getD repI.1 false = c2 at hxor ⊢
          cases a <;> cases b <;> cases f1 <;> cases f2 <;> cases c1 <;> cases c2 <;>
            first | rfl | exact absurd hxor (by decide)
    by_cases hv : ∀ v : Fin n, Ω.restrictAt (eBool σ) v ∈ Function.support (Ω.sig v)
    · rw [ite_eq_left (hvalid_iff.mpr hv)]
      have hprod_v : ∀ v : Fin n,
          Ω.sig v (Ω.restrictAt (eBool σ) v) =
            Ω.sig v (α0 v) *
              (((List.range (2 * Ω.halfArity v)).filter fun i ↦
                !isFixedPort (G.2.2.getD v.1 []) (headOf v).1 i &&
                  decide (minPortRep (2 * Ω.halfArity v)
                    (G.2.2.getD v.1 []) (headOf v).1 i = i)).map
                fun i ↦
                  let ef := portEdge G v.1 i
                  if (List.ofFn σ).getD ef.1 false == (!((headOf v).1.getD i false) ^^ ef.2) then
                    grToComplex (flipClassWeight (2 * Ω.halfArity v) (G.2.2.getD v.1 [])
                      (headOf v).1 (headOf v).2 i)
                  else 1).prod := by
        intro v
        rw [((isClassP_canonical_factorization (hP v) (hα0_supp v)).2 _).2 (hv v)]
        congr 1
        rw [← Finset.prod_filter]
        have hfl :
            (((List.range (2 * Ω.halfArity v)).filter fun i ↦
              !isFixedPort (G.2.2.getD v.1 []) (headOf v).1 i &&
                decide (minPortRep (2 * Ω.halfArity v) (G.2.2.getD v.1 []) (headOf v).1 i = i)).map
              fun i ↦
                let ef := portEdge G v.1 i
                if (List.ofFn σ).getD ef.1 false == (!((headOf v).1.getD i false) ^^ ef.2) then
                  grToComplex (flipClassWeight (2 * Ω.halfArity v) (G.2.2.getD v.1 [])
                    (headOf v).1 (headOf v).2 i)
                else 1).prod =
            ∏ i : Fin (2 * Ω.halfArity v),
              if (!isFixedPort (G.2.2.getD v.1 []) (headOf v).1 i.1 &&
                decide (minPortRep (2 * Ω.halfArity v)
                  (G.2.2.getD v.1 []) (headOf v).1 i.1 = i.1)) =
                  true then
                let ef := portEdge G v.1 i.1
                if (List.ofFn σ).getD ef.1 false == (!((headOf v).1.getD i.1 false) ^^ ef.2) then
                  grToComplex (flipClassWeight (2 * Ω.halfArity v) (G.2.2.getD v.1 [])
                    (headOf v).1 (headOf v).2 i.1)
                else 1
              else 1 := by
          have hgen : ∀ (l : List ℕ) (p : ℕ → Bool) (g : ℕ → ℂ),
              ((l.filter p).map g).prod = (l.map fun i ↦ if p i then g i else 1).prod := by
            intro l p g
            induction l with
            | nil => simp
            | cons a as ih =>
              simp only [List.filter_cons, List.map_cons, List.prod_cons]
              cases p a <;> simp [ih]
          rw [hgen, ← List.prod_ofFn]
          congr 1
          refine List.ext_getElem (by simp) fun k h1 h2 ↦ by simp
        rw [hfl, Finset.prod_filter]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hmin_b : (!isFixedPort (G.2.2.getD v.1 []) (headOf v).1 i.1 &&
          decide (minPortRep (2 * Ω.halfArity v) (G.2.2.getD v.1 []) (headOf v).1 i.1 = i.1)) = true
        · have hmin := (hisMinRep_iff v i).mp hmin_b
          rw [ite_eq_left hmin_b, hflip_val v i hmin_b]
          have hneq_iff :
              ((List.ofFn σ).getD (portEdge G v.1 i.1).1 false ==
                (!((headOf v).1.getD i.1 false) ^^ (portEdge G v.1 i.1).2)) = true ↔
              Ω.restrictAt (eBool σ) v i ≠ α0 v i := by
            have hbi := hrestr_bit v i
            have h0i : (headOf v).1.getD i.1 false = decide (α0 v i = 1) := by
              rw [← hbits_α0 v, bitsOfFin_getD]
            rw [h0i, beq_iff_eq]
            have hxor : ((List.ofFn σ).getD (portEdge G v.1 i.1).1 false =
                (!decide (α0 v i = 1) ^^ (portEdge G v.1 i.1).2)) ↔
              decide (Ω.restrictAt (eBool σ) v i = 1) ≠ decide (α0 v i = 1) := by
              rw [hbi]
              generalize (List.ofFn σ).getD (portEdge G v.1 i.1).1 false = a
              generalize (portEdge G v.1 i.1).2 = f
              generalize decide (α0 v i = 1) = c0
              cases a <;> cases f <;> cases c0 <;> decide
            rw [hxor]
            rcases zmod2_eq_zero_or_one (Ω.restrictAt (eBool σ) v i) with h1 | h1 <;>
              rcases zmod2_eq_zero_or_one (α0 v i) with h2 | h2 <;> rw [h1, h2] <;> decide
          by_cases hne : Ω.restrictAt (eBool σ) v i ≠ α0 v i
          · rw [ite_eq_left ⟨hmin, hne⟩, ite_eq_left (hneq_iff.mpr hne)]
          · rw [ite_eq_right (fun h ↦ hne h.2), ite_eq_right (fun h ↦ hne (hneq_iff.mp h))]
        · have hnmin : ¬(¬(∀ α ∈ Function.support (Ω.sig v), α i = α0 v i) ∧
              ∀ j, (∀ α ∈ Function.support (Ω.sig v), α i + α0 v i = α j + α0 v j) → i ≤ j) :=
            fun h ↦ hmin_b ((hisMinRep_iff v i).mpr h)
          rw [ite_eq_right hmin_b, ite_eq_right (fun h ↦ hnmin h.1)]
      -- Combine the per-vertex products with `extractUWeights`.
      simp_rw [hprod_v, Finset.prod_mul_distrib]
      congr 1
      have hflat :
          ((extractUWeights G).map fun uw ↦
            if (List.ofFn σ).getD uw.1.1 false == uw.1.2 then grToComplex uw.2 else 1).prod =
          ((List.range n).map fun v ↦
            (((List.range (2 * G.1.2.getD v 0)).filter fun i ↦
              !isFixedPort (G.2.2.getD v []) ((G.2.2.getD v []).headD ([], (0, 0))).1 i &&
                decide (minPortRep (2 * G.1.2.getD v 0) (G.2.2.getD v [])
                  ((G.2.2.getD v []).headD ([], (0, 0))).1 i = i)).map fun i ↦
              let ef := portEdge G v i
              if (List.ofFn σ).getD ef.1 false ==
                  (!(((G.2.2.getD v []).headD ([], (0, 0))).1.getD i false) ^^ ef.2) then
                grToComplex (flipClassWeight (2 * G.1.2.getD v 0) (G.2.2.getD v [])
                  ((G.2.2.getD v []).headD ([], (0, 0))).1
                  ((G.2.2.getD v []).headD ([], (0, 0))).2 i)
              else 1).prod).prod := by
        unfold extractUWeights
        have hfp : ∀ (l : List ℕ) (g : ℕ → List ((ℕ × Bool) × GaussRat))
            (h : ((ℕ × Bool) × GaussRat) → ℂ),
            ((l.flatMap g).map h).prod = (l.map fun v ↦ ((g v).map h).prod).prod := by
          intro l g h; induction l with
          | nil => simp
          | cons a as ih => simp [List.flatMap_cons, ih]
        rw [hG.numVertices, hfp]
        congr 1
        refine List.map_congr_left fun v _ ↦ ?_
        rw [List.map_map]; rfl
      rw [hflat, ← List.prod_ofFn]
      congr 1
      refine List.ext_getElem (by simp) fun k h1 h2 ↦ ?_
      have hk : k < n := by simpa using h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      simp only [hG.halfArity_eq ⟨k, hk⟩, headOf]
    · rw [ite_eq_right (fun h ↦ hv (hvalid_iff.mp h)), mul_zero]
      push Not at hv
      obtain ⟨v, hv0⟩ := hv
      rw [Function.mem_support, not_not] at hv0
      exact (Finset.prod_eq_zero (Finset.mem_univ v) hv0).symm
  · rw [ite_eq_right hne_all, grToComplex_zero, Ω.ceoEval_eq_sum_all]
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, not_forall, not_not] at hne_all
    obtain ⟨v, hv, hempty⟩ := hne_all
    have hv' : v < n := by rwa [← hG.numVertices]
    symm
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨v, hv'⟩) ?_
    by_contra hne0
    obtain ⟨w, hw⟩ := ((hG.support_spec ⟨v, hv'⟩ _).1).mp hne0
    rw [hempty] at hw
    cases hw

/-! ### Part 5: Polynomial-time computability of `evalClassP` -/

section PolyTimeEvalClassP

private lemma computableInPolyTime_isFixedPort :
    ComputableInPolyTime (fun p : (EncodedSupport × List Bool) × ℕ ↦ isFixedPort p.1.1 p.1.2 p.2)
      (encPair (encPair encEncodedSupport encBits) encUnary) encBool := by
  let encIn := encPair (encPair encEncodedSupport encBits) encUnary
  unfold isFixedPort
  apply allWithInput ((fst (encPair encEncodedSupport encBits) encUnary).fst')
  have hp := fst encIn (encPair encBits encGaussRat)
  have hq := snd encIn (encPair encBits encGaussRat)
  have hbe : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 == p.2)
      (encPair encBool encBool) encBool := by fun_prop
  exact hbe.comp ((bitsGetDWithInput hq.fst' hp.snd' false).prod
    (bitsGetDWithInput hp.fst'.snd' hp.snd' false))

private lemma computableInPolyTime_samePortClass :
    ComputableInPolyTime (fun p : ((EncodedSupport × List Bool) × ℕ) × ℕ ↦
      samePortClass p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encEncodedSupport encBits) encUnary) encUnary) encBool := by
  let encIn := encPair (encPair (encPair encEncodedSupport encBits) encUnary) encUnary
  unfold samePortClass
  apply allWithInput ((fst _ _).fst'.fst')
  have hp := fst encIn (encPair encBits encGaussRat)
  have hq := snd encIn (encPair encBits encGaussRat)
  have hbe : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 == p.2)
      (encPair encBool encBool) encBool := by fun_prop
  have hbx : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 ^^ p.2)
      (encPair encBool encBool) encBool := by fun_prop
  have hl := hbx.comp ((bitsGetDWithInput hq.fst' hp.fst'.snd' false).prod
    (bitsGetDWithInput hp.fst'.fst'.snd' hp.fst'.snd' false))
  have hr := hbx.comp ((bitsGetDWithInput hq.fst' hp.snd' false).prod
    (bitsGetDWithInput hp.fst'.fst'.snd' hp.snd' false))
  exact hbe.comp (hl.prod hr)

private lemma computableInPolyTime_minPortRep :
    ComputableInPolyTime (fun p : ((ℕ × EncodedSupport) × List Bool) × ℕ ↦
      minPortRep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encEncodedSupport) encBits) encUnary) encUnary := by
  let encIn := encPair (encPair (encPair encUnary encEncodedSupport) encBits) encUnary
  have hp1 := fst (encPair (encPair encUnary encEncodedSupport) encBits) encUnary
  have hr := hp1.fst'.fst'
  have hS := hp1.fst'.snd'
  have hα := hp1.snd'
  have hi := snd (encPair (encPair encUnary encEncodedSupport) encBits) encUnary
  have hfilt : ComputableInPolyTime (fun p : ((ℕ × EncodedSupport) × List Bool) × ℕ ↦
      (List.range p.1.1.1).filter fun j ↦ samePortClass p.1.1.2 p.1.2 p.2 j)
      encIn (encList encUnary) := by
    apply filterWithInput (range.comp hr)
    have hp := fst encIn encUnary
    have hj := snd encIn encUnary
    exact computableInPolyTime_samePortClass.comp
      ((((hS.comp hp).prod (hα.comp hp)).prod (hi.comp hp)).prod hj)
  unfold minPortRep
  exact listHeadDWithInput hfilt hi

private lemma computableInPolyTime_flipClassVec :
    ComputableInPolyTime (fun p : ((ℕ × EncodedSupport) × List Bool) × ℕ ↦
      flipClassVec p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encEncodedSupport) encBits) encUnary) encBits := by
  let encIn := encPair (encPair (encPair encUnary encEncodedSupport) encBits) encUnary
  have hp1 := fst (encPair (encPair encUnary encEncodedSupport) encBits) encUnary
  have hr := hp1.fst'.fst'
  have hS := hp1.fst'.snd'
  have hα := hp1.snd'
  have hi := snd (encPair (encPair encUnary encEncodedSupport) encBits) encUnary
  have hlist : ComputableInPolyTime (fun p : ((ℕ × EncodedSupport) × List Bool) × ℕ ↦
      (List.range p.1.1.1).map fun k ↦
        if samePortClass p.1.1.2 p.1.2 p.2 k then !(p.1.2.getD k false) else p.1.2.getD k false)
      encIn (encList encBool) := by
    apply mapWithInput (range.comp hr)
    have hp := fst encIn encUnary
    have hk := snd encIn encUnary
    have hcond := computableInPolyTime_samePortClass.comp
      ((((hS.comp hp).prod (hα.comp hp)).prod (hi.comp hp)).prod hk)
    have hbit := bitsGetDWithInput (hα.comp hp) hk false
    have hnot : ComputableInPolyTime (fun b : Bool ↦ !b) encBool encBool := by fun_prop
    exact hcond.ite' (hnot.comp hbit) hbit
  unfold flipClassVec
  exact listToBits.comp hlist

private lemma computableInPolyTime_flipClassFind :
    ComputableInPolyTime (fun p : (((ℕ × EncodedSupport) × (List Bool × GaussRat)) × ℕ) ↦
      p.1.1.2.find? fun q ↦ q.1 == flipClassVec p.1.1.1 p.1.1.2 p.1.2.1 p.2)
      (encPair (encPair (encPair encUnary encEncodedSupport)
        (encPair encBits encGaussRat)) encUnary)
      (encOption (encPair encBits encGaussRat)) := by
  let encIn :=
    encPair (encPair (encPair encUnary encEncodedSupport) (encPair encBits encGaussRat)) encUnary
  have hp1 :=
    fst (encPair (encPair encUnary encEncodedSupport) (encPair encBits encGaussRat)) encUnary
  have hr := hp1.fst'.fst'
  have hS := hp1.fst'.snd'
  have hα := hp1.snd'.fst'
  have hi := snd (encPair (encPair encUnary encEncodedSupport) (encPair encBits encGaussRat))
    encUnary
  have hβ := computableInPolyTime_flipClassVec.comp (((hr.prod hS).prod hα).prod hi)
  apply findWithInput hS
  have hp := fst encIn (encPair encBits encGaussRat)
  have hq := snd encIn (encPair encBits encGaussRat)
  have hbeq : ComputableInPolyTime (fun r : List Bool × List Bool ↦ r.1 == r.2)
      (encPair encBits encBits) encBool := by fun_prop
  exact hbeq.comp (hq.fst'.prod (hβ.comp hp))

private lemma computableInPolyTime_flipClassWeight :
    ComputableInPolyTime (fun p : (((ℕ × EncodedSupport) × (List Bool × GaussRat)) × ℕ) ↦
      flipClassWeight p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encUnary encEncodedSupport)
        (encPair encBits encGaussRat)) encUnary)
      encGaussRat := by
  have hp1 :=
    fst (encPair (encPair encUnary encEncodedSupport) (encPair encBits encGaussRat)) encUnary
  have hw0 := hp1.snd'.snd'
  have hval := (optionGetDWithInput computableInPolyTime_flipClassFind (const ([], (0, 0)))).snd'
  exact (computableInPolyTime_grDiv.comp (hval.prod hw0)).of_enc_eq fun p ↦
    congrArg encGaussRat (by unfold flipClassWeight; rfl)

private lemma computableInPolyTime_flatMapVertexPorts {α : Type} {enc : α ↪ List Bool}
    {pred : (EncodedEOGrid × ℕ) × ℕ → Bool} {emit : (EncodedEOGrid × ℕ) × ℕ → α}
    (hpred : ComputableInPolyTime pred
      (encPair (encPair encEncodedEOGrid encUnary) encUnary) encBool)
    (hemit : ComputableInPolyTime emit
      (encPair (encPair encEncodedEOGrid encUnary) encUnary) enc) :
    ComputableInPolyTime (fun G : EncodedEOGrid ↦
      (List.range G.1.1).flatMap fun v ↦
        ((List.range (2 * G.1.2.getD v 0)).filter fun i ↦ pred ((G, v), i)).map fun i ↦
          emit ((G, v), i)) encEncodedEOGrid (encList enc) := by
  apply flatMapWithInput (range.comp (fst _ _).fst')
  have hr := unary_mul' (const 2)
    (listGetDWithInput (fst encEncodedEOGrid encUnary).fst'.snd' (snd _ _) 0)
  exact mapWithInput (filterWithInput (range.comp hr) hpred) hemit

private lemma computableInPolyTime_extractFixed :
    ComputableInPolyTime extractFixed encEncodedEOGrid (encList encFixed) := by
  let encV := encPair encEncodedEOGrid encUnary
  have hp := fst encV encUnary
  have hi := snd encV encUnary
  have hS := listGetDWithInput hp.fst'.snd'.snd' hp.snd' []
  have hα := (listHeadDWithInput hS (const ([], (0, 0)))).fst'
  have hpred := computableInPolyTime_isFixedPort.comp ((hS.prod hα).prod hi)
  have hef := computableInPolyTime_portEdge.comp (hp.prod hi)
  have hbx : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 ^^ p.2)
      (encPair encBool encBool) encBool := by fun_prop
  have hemit := hef.fst'.prod (hbx.comp ((bitsGetDWithInput hα hi false).prod hef.snd'))
  exact (computableInPolyTime_flatMapVertexPorts hpred hemit).of_enc_eq fun _ ↦
    congrArg (encList encFixed) (by unfold extractFixed; rfl)

private lemma computableInPolyTime_extractLinks :
    ComputableInPolyTime extractLinks encEncodedEOGrid (encList encLink) := by
  let encV := encPair encEncodedEOGrid encUnary
  have hp := fst encV encUnary
  have hi := snd encV encUnary
  have hr := unary_mul' (const 2) (listGetDWithInput hp.fst'.fst'.snd' hp.snd' 0)
  have hS := listGetDWithInput hp.fst'.snd'.snd' hp.snd' []
  have hα := (listHeadDWithInput hS (const ([], (0, 0)))).fst'
  have hnot : ComputableInPolyTime (fun b : Bool ↦ !b) encBool encBool := by fun_prop
  have hfix := computableInPolyTime_isFixedPort.comp ((hS.prod hα).prod hi)
  have hrep := computableInPolyTime_minPortRep.comp (((hr.prod hS).prod hα).prod hi)
  have hpred := bool_and' (hnot.comp hfix) (hnot.comp (unary_decEq' hrep hi))
  have hef1 := computableInPolyTime_portEdge.comp (hp.prod hi)
  have hef2 := computableInPolyTime_portEdge.comp (hp.prod hrep)
  have hbx : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 ^^ p.2)
      (encPair encBool encBool) encBool := by fun_prop
  have hb1 := bitsGetDWithInput hα hi false
  have hb2 := bitsGetDWithInput hα hrep false
  have hemit := (hef1.fst'.prod hef2.fst').prod
    (hbx.comp ((hbx.comp ((hbx.comp (hb1.prod hb2)).prod hef1.snd')).prod hef2.snd'))
  exact (computableInPolyTime_flatMapVertexPorts hpred hemit).of_enc_eq fun _ ↦
    congrArg (encList encLink) (by unfold extractLinks; rfl)

private lemma computableInPolyTime_extractUWeights :
    ComputableInPolyTime extractUWeights encEncodedEOGrid (encList encUWeight) := by
  let encV := encPair encEncodedEOGrid encUnary
  have hp := fst encV encUnary
  have hi := snd encV encUnary
  have hr := unary_mul' (const 2) (listGetDWithInput hp.fst'.fst'.snd' hp.snd' 0)
  have hS := listGetDWithInput hp.fst'.snd'.snd' hp.snd' []
  have hhead := listHeadDWithInput hS (const ([], (0, 0)))
  have hα := hhead.fst'
  have hnot : ComputableInPolyTime (fun b : Bool ↦ !b) encBool encBool := by fun_prop
  have hfix := computableInPolyTime_isFixedPort.comp ((hS.prod hα).prod hi)
  have hrep := computableInPolyTime_minPortRep.comp (((hr.prod hS).prod hα).prod hi)
  have hpred := bool_and' (hnot.comp hfix) (unary_decEq' hrep hi)
  have hef := computableInPolyTime_portEdge.comp (hp.prod hi)
  have hbx : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 ^^ p.2)
      (encPair encBool encBool) encBool := by fun_prop
  have hbit := bitsGetDWithInput hα hi false
  have hw := computableInPolyTime_flipClassWeight.comp (((hr.prod hS).prod hhead).prod hi)
  have hemit := (hef.fst'.prod (hbx.comp ((hnot.comp hbit).prod hef.snd'))).prod hw
  exact (computableInPolyTime_flatMapVertexPorts hpred hemit).of_enc_eq fun _ ↦
    congrArg (encList encUWeight) (by unfold extractUWeights; rfl)

private lemma computableInPolyTime_extractBaseWeights :
    ComputableInPolyTime extractBaseWeights encEncodedEOGrid (encList encGaussRat) := by
  unfold extractBaseWeights
  apply mapWithInput (range.comp (fst _ _).fst')
  have hS := listGetDWithInput (fst encEncodedEOGrid encUnary).snd'.snd' (snd _ _) []
  exact (listHeadDWithInput hS (const ([], (0, 0)))).snd'


private lemma computableInPolyTime_evalClassPComps :
    ComputableInPolyTime (fun G : EncodedEOGrid ↦
      (List.range G.2.1.length).map
        (compWeight G.2.1.length (extractFixed G) (extractLinks G) (extractUWeights G)))
      encEncodedEOGrid (encList encGaussRat) := by
  have hm := (length_list encEdgePort).comp
    (snd (encPair encUnary (encList encUnary))
      (encPair (encList encEdgePort) (encList encEncodedSupport))).fst'
  have hcfg := hm.prod ((computableInPolyTime_extractFixed.prod
    computableInPolyTime_extractLinks).prod computableInPolyTime_extractUWeights)
  apply mapWithInput (range.comp hm)
  exact (computableInPolyTime_compWeight.comp
    ((hcfg.comp (fst encEncodedEOGrid encUnary)).prod (snd encEncodedEOGrid encUnary))).of_enc_eq
    fun _ ↦ rfl

/-- **Theorem 2.12 (polynomial-time computability for `𝒫`)**: `evalClassP` runs in polynomial time
on plain multi-tape Turing machines. -/
theorem computableInPolyTime_evalClassP :
    ComputableInPolyTime evalClassP encEncodedEOGrid encGaussRat := by
  have hnot : ComputableInPolyTime (fun b : Bool ↦ !b) encBool encBool := by fun_prop
  have hne : ComputableInPolyTime (fun G : EncodedEOGrid ↦
      (List.range G.1.1).all fun v ↦ !(G.2.2.getD v []).isEmpty) encEncodedEOGrid encBool := by
    apply allWithInput (range.comp (fst _ _).fst')
    have hS := listGetDWithInput (fst encEncodedEOGrid encUnary).snd'.snd' (snd _ _) []
    exact hnot.comp ((listIsEmpty' (encPair encBits encGaussRat)).comp hS)
  have hbase := computableInPolyTime_grProd.comp computableInPolyTime_extractBaseWeights
  have hprod := computableInPolyTime_grMul.comp
    (hbase.prod (computableInPolyTime_grProd.comp computableInPolyTime_evalClassPComps))
  exact (hne.ite' hprod (const (encOut := encGaussRat) (0, 0))).of_enc_eq fun G ↦
    congrArg encGaussRat (by unfold evalClassP; rfl)

end PolyTimeEvalClassP

end Papers.arxiv_2607_27961
