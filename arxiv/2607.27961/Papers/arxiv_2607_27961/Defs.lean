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

public import CslibFrontier.Logics.Polymorphism
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Counting Eulerian Orientations and Quasi-polymorphisms

This module formalizes the foundational objects and Section 2 preliminaries of
Jincheng Guan, Shuai Shao, and Ke Shi, *"An LP Algorithm for Counting Eulerian Orientations
Through the Lens of Quasi-polymorphism"* (`arXiv:2607.27961`,
`main.tex`).

## Main definitions

- `Papers.arxiv_2607_27961.hammingWeight`, `hwEq`, `hwGt`, `hwLt`, `IsEOSignature`:
  Hamming-weight partition `HW^=`, `HW^>`, `HW^<` of `{0, 1}^{2d}` and EO signatures (Section 2.1).
- `Papers.arxiv_2607_27961.SignatureGrid`, `ceoEval`, `IsEffectiveOrientation`,
  `locallyEffectiveSupport`, `ttIndicator`: counting weighted Eulerian orientation instances `#EO`,
  effective orientations, locally effective support sets `E(f_v)`, and truth-table indicator
  vectors `λ^σ` (Definitions 2.2–2.4, 2.6).
- `Papers.arxiv_2607_27961.ternaryXor`, `IsPolXor3`, `IsUpPolXor3`, `IsDownPolXor3`,
  `IsAffineSet`: polymorphisms (via `Cslib.Logic.IsPolymorphism`) and quasi-polymorphisms of
  ternary XOR, and affine subspaces over `ZMod 2` (Definition 2.7, Remark 2.8).
- `Papers.arxiv_2607_27961.AffineForm`, `IsClassA`, `PFactor`, `IsClassP`: the tractable
  signature classes `𝒜` and `𝒫` (Definition 2.10).
- `Papers.arxiv_2607_27961.PerfectPairing`, `pairingSet`, `IsEOClassA`, `IsEOClassP`:
  perfect pairings `M`, opposite-pair sets `{0, 1}^M`, and classes `EO^𝒜`, `EO^𝒫` (Definition 2.14).

## Main results

- `ceoEval_restrictGrid_eq` (Lemma 2.5, ):
  restricting each vertex signature to any superset of `E(f_v)` preserves `#EO_Ω`.
- `isPolXor3_iff_isAffineSet` (Remark 2.8): an EO signature admits `⊕_3` as a polymorphism iff
  its support is an affine linear subspace over `ZMod 2`.
- `isAffineSet_locallyEffectiveSupport` (Lemma 2.9, ):
  under `Pol^↑(⊕_3)` or `Pol^↓(⊕_3)`, every locally effective support `E(f_v)` is affine.
- `isAffineSet_support_of_isClassA`, `isAffineSet_support_of_isClassP` (Remark 2.11):
  every signature in `𝒜` or `𝒫` has affine support.
-/

public section

namespace Papers.arxiv_2607_27961

open Finset

/-! ### 1. Bit Strings, Hamming Weight, and EO Signatures (Section 2.1) -/

/-- Hamming weight `wt(α)` of a binary string `α : Fin r → ZMod 2`, counting coordinates equal
to `1`. -/
def hammingWeight {r : ℕ} (α : Fin r → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin r ↦ α i = 1).card

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- In `ZMod 2`, `x ≠ 0` iff `x = 1`. -/
theorem zmod2_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h zero_ne_one⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ one_ne_zero⟩

/-- In `ZMod 2`, `x + x = 0`. -/
theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

/-- In `ZMod 2`, `(x + 1).val + x.val = 1`. -/
theorem zmod2_val_add_one_add (x : ZMod 2) : (x + 1).val + x.val = 1 := by
  fin_cases x <;> decide

/-- In `ZMod 2`, `x.val + (x + 1).val = 1`. -/
theorem zmod2_val_add_add_one (x : ZMod 2) : x.val + (x + 1).val = 1 := by
  fin_cases x <;> decide

/-- Hamming weight equals the sum of `{0, 1}` natural values of the coordinates. -/
theorem hammingWeight_eq_sum_val {r : ℕ} (α : Fin r → ZMod 2) :
    hammingWeight α = ∑ i : Fin r, (α i).val := by
  unfold hammingWeight
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod2_eq_zero_or_one (α i) with h | h
  · rw [h]; decide
  · rw [h]; decide

/-- Hamming weight of an `r`-bit string is at most `r`. -/
theorem hammingWeight_le {r : ℕ} (α : Fin r → ZMod 2) : hammingWeight α ≤ r := by
  unfold hammingWeight
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The set `HW^=` of bit strings of length `2d` with Hamming weight exactly `d`. -/
def hwEq (d : ℕ) : Set (Fin (2 * d) → ZMod 2) :=
  {α | hammingWeight α = d}

/-- The set `HW^>` of bit strings of length `2d` with Hamming weight strictly greater than `d`. -/
def hwGt (d : ℕ) : Set (Fin (2 * d) → ZMod 2) :=
  {α | d < hammingWeight α}

/-- The set `HW^<` of bit strings of length `2d` with Hamming weight strictly less than `d`. -/
def hwLt (d : ℕ) : Set (Fin (2 * d) → ZMod 2) :=
  {α | hammingWeight α < d}

theorem mem_hwEq_iff {d : ℕ} {α : Fin (2 * d) → ZMod 2} :
    α ∈ hwEq d ↔ hammingWeight α = d := Iff.rfl

theorem mem_hwGt_iff {d : ℕ} {α : Fin (2 * d) → ZMod 2} :
    α ∈ hwGt d ↔ d < hammingWeight α := Iff.rfl

theorem mem_hwLt_iff {d : ℕ} {α : Fin (2 * d) → ZMod 2} :
    α ∈ hwLt d ↔ hammingWeight α < d := Iff.rfl

/-- An EO signature of even arity `2d` is a complex-valued function `f : {0, 1}^{2d} → ℂ`
whose support `S(f) = Function.support f` lies in `HW^=`. -/
def IsEOSignature {d : ℕ} (f : (Fin (2 * d) → ZMod 2) → ℂ) : Prop :=
  Function.support f ⊆ hwEq d

theorem isEOSignature_iff {d : ℕ} {f : (Fin (2 * d) → ZMod 2) → ℂ} :
    IsEOSignature f ↔ Function.support f ⊆ hwEq d := by rfl

theorem IsEOSignature.hammingWeight_eq {d : ℕ} {f : (Fin (2 * d) → ZMod 2) → ℂ}
    (hf : IsEOSignature f) {α : Fin (2 * d) → ZMod 2} (hα : α ∈ Function.support f) :
    hammingWeight α = d :=
  hf hα

/-- Restricting an EO signature to any subset `T` yields an EO signature. -/
theorem IsEOSignature.indicator {d : ℕ} {f : (Fin (2 * d) → ZMod 2) → ℂ}
    (hf : IsEOSignature f) (T : Set (Fin (2 * d) → ZMod 2)) :
    IsEOSignature (Set.indicator T f) := by
  intro α hα
  rw [Function.mem_support] at hα
  by_cases h : α ∈ T
  · rw [Set.indicator_of_mem h] at hα
    exact hf hα
  · rw [Set.indicator_of_notMem h] at hα
    exact absurd rfl hα

/-- The support of a signature `f` as a `Finset`. -/
noncomputable def supportFinset {r : ℕ} (f : (Fin r → ZMod 2) → ℂ) :
    Finset (Fin r → ZMod 2) := by
  classical
  exact Finset.univ.filter fun α ↦ f α ≠ 0

theorem mem_supportFinset {r : ℕ} {f : (Fin r → ZMod 2) → ℂ} {α : Fin r → ZMod 2} :
    α ∈ supportFinset f ↔ α ∈ Function.support f := by
  classical
  simp [supportFinset, Function.mem_support]

/-! ### 2. Signature Grids, Orientations, and Counting EO (Definitions 2.2–2.6, Lemma 2.5) -/

/-- A `#EO` signature grid `Ω = (G, π)` over an undirected finite multigraph `G = (V, E)`
with even vertex degrees `2 * halfArity v`, linear port orderings encoded by the half-edge
bijection `halfEdgeEquiv : E × Fin 2 ≃ Σ v : V, Fin (2 * halfArity v)`, and an EO signature
`sig v` assigned to each vertex `v`. -/
structure SignatureGrid (V E : Type*) [Fintype V] [Fintype E] where
  /-- Half the degree (half the arity) of each vertex. -/
  halfArity : V → ℕ
  /-- Bijection between the two half-edges of each edge and the ordered vertex ports. -/
  halfEdgeEquiv : E × Fin 2 ≃ Σ v : V, Fin (2 * halfArity v)
  /-- Complex-valued signature assigned to each vertex. -/
  sig : (v : V) → (Fin (2 * halfArity v) → ZMod 2) → ℂ
  /-- Every vertex signature is an EO signature. -/
  isEO : ∀ v, IsEOSignature (sig v)

namespace SignatureGrid

/-- Construct a `SignatureGrid` from a finite `SimpleGraph V` with even vertex degrees and
explicit linear orderings of the incident edges at each vertex. -/
noncomputable def ofSimpleGraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (halfArity : V → ℕ)
    (portEquiv : ∀ v : V, {e : G.edgeSet // v ∈ e.1} ≃ Fin (2 * halfArity v))
    (sig : (v : V) → (Fin (2 * halfArity v) → ZMod 2) → ℂ)
    (isEO : ∀ v, IsEOSignature (sig v)) :
    SignatureGrid V G.edgeSet where
  halfArity := halfArity
  halfEdgeEquiv :=
    let eEdge : G.edgeSet × Fin 2 ≃ {p : V × G.edgeSet // p.1 ∈ p.2.1} :=
      { toFun := fun q ↦ match q.2 with
          | 0 => ⟨(q.1.1.out.1, q.1), Sym2.out_fst_mem q.1.1⟩
          | 1 => ⟨(q.1.1.out.2, q.1), Sym2.out_snd_mem q.1.1⟩
        invFun := fun p ↦ (p.1.2, if p.1.1 = p.1.2.1.out.1 then 0 else 1)
        left_inv := fun ⟨e, b⟩ ↦ by
          have hne : e.1.out.1 ≠ e.1.out.2 := by
            have hadj : G.Adj e.1.out.1 e.1.out.2 := by
              have he := e.2
              rwa [← Sym2.mk_fst_out_snd_out e.1, SimpleGraph.mem_edgeSet] at he
            exact hadj.ne
          fin_cases b
          · simp
          · simp [hne.symm]
        right_inv := fun ⟨⟨v, e⟩, hv⟩ ↦ by
          have hv' : v = e.1.out.1 ∨ v = e.1.out.2 := by
            have hmem : v ∈ s(e.1.out.1, e.1.out.2) := by rwa [Sym2.mk_fst_out_snd_out]
            exact Sym2.mem_iff.mp hmem
          have hne : e.1.out.1 ≠ e.1.out.2 := by
            have hadj : G.Adj e.1.out.1 e.1.out.2 := by
              have he := e.2
              rwa [← Sym2.mk_fst_out_snd_out e.1, SimpleGraph.mem_edgeSet] at he
            exact hadj.ne
          rcases hv' with rfl | rfl
          · simp
          · simp [hne.symm] }
    let eSigma : {p : V × G.edgeSet // p.1 ∈ p.2.1} ≃ Σ v : V, {e : G.edgeSet // v ∈ e.1} :=
      { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
        invFun := fun s ↦ ⟨(s.1, s.2.1), s.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    (eEdge.trans eSigma).trans (Equiv.sigmaCongrRight portEquiv)
  sig := sig
  isEO := isEO

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The bit assigned by an edge orientation `σ : E → ZMod 2` to a vertex half-edge port `h`:
endpoint `0` receives `σ e` and endpoint `1` receives `σ e + 1`. -/
def halfEdgeBit (Ω : SignatureGrid V E) (σ : E → ZMod 2)
    (h : Σ v : V, Fin (2 * Ω.halfArity v)) : ZMod 2 :=
  let p := Ω.halfEdgeEquiv.symm h
  if p.2 = 0 then σ p.1 else σ p.1 + 1

/-- Restriction `σ|_{E(v)}` of an orientation `σ : E → ZMod 2` to the incident ports of `v`. -/
def restrictAt (Ω : SignatureGrid V E) (σ : E → ZMod 2) (v : V) :
    Fin (2 * Ω.halfArity v) → ZMod 2 :=
  fun i ↦ Ω.halfEdgeBit σ ⟨v, i⟩

theorem restrictAt_halfEdgeEquiv_zero (Ω : SignatureGrid V E) (σ : E → ZMod 2) (e : E) :
    Ω.restrictAt σ (Ω.halfEdgeEquiv (e, 0)).1 (Ω.halfEdgeEquiv (e, 0)).2 = σ e := by
  simp [restrictAt, halfEdgeBit]

theorem restrictAt_halfEdgeEquiv_one (Ω : SignatureGrid V E) (σ : E → ZMod 2) (e : E) :
    Ω.restrictAt σ (Ω.halfEdgeEquiv (e, 1)).1 (Ω.halfEdgeEquiv (e, 1)).2 = σ e + 1 := by
  simp [restrictAt, halfEdgeBit]

/-- The half-edge bijection yields `∑ v, halfArity v = |E|`. -/
theorem sum_halfArity_eq_card_edges (Ω : SignatureGrid V E) :
    ∑ v : V, Ω.halfArity v = Fintype.card E := by
  have hcard := Fintype.card_congr Ω.halfEdgeEquiv
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma, ← Finset.mul_sum] at hcard
  omega

/-- For any orientation `σ`, the sum of Hamming weights at all vertices equals `|E|`. -/
theorem sum_hammingWeight_restrictAt (Ω : SignatureGrid V E) (σ : E → ZMod 2) :
    ∑ v : V, hammingWeight (Ω.restrictAt σ v) = Fintype.card E := by
  have h1 :
      ∑ v : V, hammingWeight (Ω.restrictAt σ v) =
        ∑ h : Σ v : V, Fin (2 * Ω.halfArity v), (Ω.restrictAt σ h.1 h.2).val := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ hammingWeight_eq_sum_val _
  rw [h1]
  have h2 := Fintype.sum_equiv Ω.halfEdgeEquiv
    (fun p : E × Fin 2 ↦ (Ω.restrictAt σ (Ω.halfEdgeEquiv p).1 (Ω.halfEdgeEquiv p).2).val)
    (fun h : Σ v : V, Fin (2 * Ω.halfArity v) ↦ (Ω.restrictAt σ h.1 h.2).val)
    (fun _ ↦ rfl)
  rw [← h2, Fintype.sum_prod_type]
  calc
    ∑ e : E, ∑ b : Fin 2,
        (Ω.restrictAt σ (Ω.halfEdgeEquiv (e, b)).1 (Ω.halfEdgeEquiv (e, b)).2).val
      = ∑ e : E, ((σ e).val + (σ e + 1).val) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Fin.sum_univ_two, restrictAt_halfEdgeEquiv_zero, restrictAt_halfEdgeEquiv_one]
    _ = ∑ _e : E, 1 := Finset.sum_congr rfl fun e _ ↦ zmod2_val_add_add_one (σ e)
    _ = Fintype.card E := by simp

/-- Ternary XOR of orientations commutes with restriction to vertex ports. -/
theorem restrictAt_xor3 (Ω : SignatureGrid V E) (σ₁ σ₂ σ₃ : E → ZMod 2) (v : V) :
    Ω.restrictAt (σ₁ + σ₂ + σ₃) v =
      Ω.restrictAt σ₁ v + Ω.restrictAt σ₂ v + Ω.restrictAt σ₃ v := by
  funext i
  simp only [restrictAt, halfEdgeBit, Pi.add_apply]
  split_ifs with h
  · rfl
  · have h1 : (1 : ZMod 2) + 1 + 1 = 1 := by decide
    ring_nf
    rw [show (3 : ZMod 2) = 1 by decide]

/-- An orientation `σ` is an Eulerian orientation of `Ω` (`σ ∈ EO(G)`) iff at every vertex `v`,
the incident bits have Hamming weight `halfArity v` (equal numbers of `0`s and `1`s). -/
def IsEulerianOrientation (Ω : SignatureGrid V E) (σ : E → ZMod 2) : Prop :=
  ∀ v : V, Ω.restrictAt σ v ∈ hwEq (Ω.halfArity v)

/-- The partition function `#EO_Ω = ∑_{σ ∈ EO(G)} ∏_{v ∈ V} f_v(σ|_{E(v)})` (Definition 2.2). -/
noncomputable def ceoEval (Ω : SignatureGrid V E) : ℂ := by
  classical
  exact ∑ σ : E → ZMod 2,
    if Ω.IsEulerianOrientation σ then ∏ v : V, Ω.sig v (Ω.restrictAt σ v) else 0

/-- Because every vertex signature is supported in `HW^=`, `#EO_Ω` equals the unrestricted sum
over all orientations of `G`. -/
theorem ceoEval_eq_sum_all [DecidableEq E] (Ω : SignatureGrid V E) :
    Ω.ceoEval = ∑ σ : E → ZMod 2, ∏ v : V, Ω.sig v (Ω.restrictAt σ v) := by
  unfold ceoEval
  refine Finset.sum_congr (by ext σ; simp) fun σ _ ↦ ?_
  split_ifs with h
  · rfl
  · unfold IsEulerianOrientation at h
    push Not at h
    obtain ⟨v, hv⟩ := h
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    by_contra hne
    exact hv (Ω.isEO v hne)

/-- An orientation `σ` is an *effective Eulerian orientation* of `Ω` iff it is Eulerian and
`∏_{v ∈ V} f_v(σ|_{E(v)}) ≠ 0` (Definition 2.3). -/
def IsEffectiveOrientation (Ω : SignatureGrid V E) (σ : E → ZMod 2) : Prop :=
  Ω.IsEulerianOrientation σ ∧ ∏ v : V, Ω.sig v (Ω.restrictAt σ v) ≠ 0

theorem isEffectiveOrientation_iff_forall_mem_support (Ω : SignatureGrid V E) (σ : E → ZMod 2) :
    Ω.IsEffectiveOrientation σ ↔ ∀ v : V, Ω.restrictAt σ v ∈ Function.support (Ω.sig v) := by
  constructor
  · intro ⟨_, hprod⟩ v
    rw [Function.mem_support]
    intro hzero
    exact hprod (Finset.prod_eq_zero (Finset.mem_univ v) hzero)
  · intro hsupp
    refine ⟨fun v ↦ Ω.isEO v (hsupp v), ?_⟩
    exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ hsupp v

/-- The Decision EO predicate: whether `Ω` admits an effective Eulerian orientation
(Definition 2.3). -/
def DecisionEO (Ω : SignatureGrid V E) : Prop :=
  ∃ σ : E → ZMod 2, Ω.IsEffectiveOrientation σ

/-- The *locally effective support set* `E(f_v)` of vertex `v` in `Ω` (Definition 2.4). -/
def locallyEffectiveSupport (Ω : SignatureGrid V E) (v : V) :
    Set (Fin (2 * Ω.halfArity v) → ZMod 2) :=
  {α | ∃ σ : E → ZMod 2, Ω.IsEffectiveOrientation σ ∧ Ω.restrictAt σ v = α}

theorem mem_locallyEffectiveSupport_iff (Ω : SignatureGrid V E) (v : V)
    {α : Fin (2 * Ω.halfArity v) → ZMod 2} :
    α ∈ Ω.locallyEffectiveSupport v ↔
      ∃ σ : E → ZMod 2, Ω.IsEffectiveOrientation σ ∧ Ω.restrictAt σ v = α := by rfl

theorem locallyEffectiveSupport_subset_support (Ω : SignatureGrid V E) (v : V) :
    Ω.locallyEffectiveSupport v ⊆ Function.support (Ω.sig v) := by
  rintro α ⟨σ, hσ, rfl⟩
  exact (Ω.isEffectiveOrientation_iff_forall_mem_support σ).mp hσ v

/-- Restrict each vertex signature `f_v` of `Ω` to a subset `T v`. -/
@[expose] noncomputable def restrictGrid (Ω : SignatureGrid V E)
    (T : ∀ v : V, Set (Fin (2 * Ω.halfArity v) → ZMod 2)) : SignatureGrid V E where
  halfArity := Ω.halfArity
  halfEdgeEquiv := Ω.halfEdgeEquiv
  sig := fun v ↦ Set.indicator (T v) (Ω.sig v)
  isEO := fun v ↦ (Ω.isEO v).indicator (T v)

theorem restrictGrid_halfArity (Ω : SignatureGrid V E)
    (T : ∀ v : V, Set (Fin (2 * Ω.halfArity v) → ZMod 2)) (v : V) :
    (Ω.restrictGrid T).halfArity v = Ω.halfArity v := by rfl

theorem restrictGrid_sig (Ω : SignatureGrid V E)
    (T : ∀ v : V, Set (Fin (2 * Ω.halfArity v) → ZMod 2)) (v : V) :
    (Ω.restrictGrid T).sig v = Set.indicator (T v) (Ω.sig v) := by rfl

theorem restrictAt_restrictGrid (Ω : SignatureGrid V E)
    (T : ∀ v : V, Set (Fin (2 * Ω.halfArity v) → ZMod 2)) (σ : E → ZMod 2) (v : V) :
    (Ω.restrictGrid T).restrictAt σ v = Ω.restrictAt σ v := by rfl

/-- **Lemma 2.5**: if `E(f_v) ⊆ T_v` for
every vertex `v ∈ V`, then restricting each `f_v` to `T_v` preserves the partition function
`#EO_Ω = #EO_{Ω'}`. -/
theorem ceoEval_restrictGrid_eq (Ω : SignatureGrid V E)
    (T : ∀ v : V, Set (Fin (2 * Ω.halfArity v) → ZMod 2))
    (hT : ∀ v : V, Ω.locallyEffectiveSupport v ⊆ T v) :
    (Ω.restrictGrid T).ceoEval = Ω.ceoEval := by
  classical
  rw [ceoEval_eq_sum_all, ceoEval_eq_sum_all]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases heff : Ω.IsEffectiveOrientation σ
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hv : Ω.restrictAt σ v ∈ T v := hT v ⟨σ, heff, rfl⟩
    rw [restrictAt_restrictGrid]
    exact Set.indicator_of_mem hv (Ω.sig v)
  · have hzero : ∏ v : V, Ω.sig v (Ω.restrictAt σ v) = 0 := by
      by_contra hne
      have hsupp : ∀ v, Ω.restrictAt σ v ∈ Function.support (Ω.sig v) := fun v ↦
        (Finset.prod_ne_zero_iff.mp hne) v (Finset.mem_univ v)
      exact heff ((Ω.isEffectiveOrientation_iff_forall_mem_support σ).mpr hsupp)
    rw [hzero]
    obtain ⟨v, _, hv0⟩ := Finset.prod_eq_zero_iff.mp hzero
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    rw [restrictAt_restrictGrid]
    change Set.indicator (T v) (Ω.sig v) (Ω.restrictAt σ v) = 0
    by_cases hmem : Ω.restrictAt σ v ∈ T v
    · rw [Set.indicator_of_mem hmem, hv0]
    · exact Set.indicator_of_notMem hmem _

/-- The effective truth-table indicator vector `λ^σ` of an orientation `σ` (Definition 2.6):
`λ^σ_{v, α} = 1` if `σ|_{E(v)} = α` and `0` otherwise. -/
def ttIndicator (Ω : SignatureGrid V E) (σ : E → ZMod 2) (v : V)
    (α : Fin (2 * Ω.halfArity v) → ZMod 2) : ℝ :=
  if Ω.restrictAt σ v = α then 1 else 0

theorem ttIndicator_eq_ite (Ω : SignatureGrid V E) (σ : E → ZMod 2) (v : V)
    (α : Fin (2 * Ω.halfArity v) → ZMod 2) :
    Ω.ttIndicator σ v α = if Ω.restrictAt σ v = α then 1 else 0 := by rfl

theorem ttIndicator_nonneg (Ω : SignatureGrid V E) (σ : E → ZMod 2) (v : V)
    (α : Fin (2 * Ω.halfArity v) → ZMod 2) : 0 ≤ Ω.ttIndicator σ v α := by
  unfold ttIndicator
  split_ifs <;> norm_num

end SignatureGrid

/-! ### 3. Polymorphism, Quasi-polymorphism, and Affine Subspaces (Section 2.2) -/

/-- The ternary XOR operation `⊕_3 : (Fin 3 → ZMod 2) → ZMod 2`. -/
def ternaryXor : (Fin 3 → ZMod 2) → ZMod 2 :=
  fun v ↦ v 0 + v 1 + v 2

/-- A signature `f` admits `⊕_3` as a polymorphism (`f ∈ Pol(⊕_3)`) iff `ternaryXor` is a
polymorphism of `Function.support f` in the sense of `Cslib.Logic.IsPolymorphism`
(Definition 2.7(1)). -/
def IsPolXor3 {d : ℕ} (f : (Fin (2 * d) → ZMod 2) → ℂ) : Prop :=
  Cslib.Logic.IsPolymorphism ternaryXor (Function.support f)

theorem isPolXor3_iff {d : ℕ} {f : (Fin (2 * d) → ZMod 2) → ℂ} :
    IsPolXor3 f ↔
      ∀ α ∈ Function.support f, ∀ β ∈ Function.support f, ∀ γ ∈ Function.support f,
        α + β + γ ∈ Function.support f := by
  constructor
  · intro h α hα β hβ γ hγ
    have hmem := h ![α, β, γ] (fun j ↦ by fin_cases j <;> assumption)
    exact hmem
  · intro h a ha
    have hmem := h (a 0) (ha 0) (a 1) (ha 1) (a 2) (ha 2)
    exact hmem

/-- A signature `f` admits `⊕_3` as an up-polymorphism (`f ∈ Pol^↑(⊕_3)`) iff for all
`α, β, γ ∈ S(f)`, `α ⊕ β ⊕ γ ∈ S(f) ∪ HW^>` (Definition 2.7(2)). -/
def IsUpPolXor3 {d : ℕ} (f : (Fin (2 * d) → ZMod 2) → ℂ) : Prop :=
  ∀ α ∈ Function.support f, ∀ β ∈ Function.support f, ∀ γ ∈ Function.support f,
    α + β + γ ∈ Function.support f ∪ hwGt d

theorem isUpPolXor3_iff {d : ℕ} {f : (Fin (2 * d) → ZMod 2) → ℂ} :
    IsUpPolXor3 f ↔
      ∀ α ∈ Function.support f, ∀ β ∈ Function.support f, ∀ γ ∈ Function.support f,
        α + β + γ ∈ Function.support f ∪ hwGt d := by rfl

/-- A signature `f` admits `⊕_3` as a down-polymorphism (`f ∈ Pol^↓(⊕_3)`) iff for all
`α, β, γ ∈ S(f)`, `α ⊕ β ⊕ γ ∈ S(f) ∪ HW^<` (Definition 2.7(3)). -/
def IsDownPolXor3 {d : ℕ} (f : (Fin (2 * d) → ZMod 2) → ℂ) : Prop :=
  ∀ α ∈ Function.support f, ∀ β ∈ Function.support f, ∀ γ ∈ Function.support f,
    α + β + γ ∈ Function.support f ∪ hwLt d

theorem isDownPolXor3_iff {d : ℕ} {f : (Fin (2 * d) → ZMod 2) → ℂ} :
    IsDownPolXor3 f ↔
      ∀ α ∈ Function.support f, ∀ β ∈ Function.support f, ∀ γ ∈ Function.support f,
        α + β + γ ∈ Function.support f ∪ hwLt d := by rfl

/-- A subset `S ⊆ (Fin r → ZMod 2)` is an affine linear subspace over `ZMod 2`. -/
def IsAffineSet {r : ℕ} (S : Set (Fin r → ZMod 2)) : Prop :=
  ∃ A : AffineSubspace (ZMod 2) (Fin r → ZMod 2), (A : Set (Fin r → ZMod 2)) = S

/-- **Remark 2.8** (set form): a subset `S ⊆ (Fin r → ZMod 2)` is an affine linear subspace over
`ZMod 2` iff it is closed under ternary XOR `α + β + γ`. -/
theorem isAffineSet_iff_xor3_closed {r : ℕ} {S : Set (Fin r → ZMod 2)} :
    IsAffineSet S ↔ ∀ α ∈ S, ∀ β ∈ S, ∀ γ ∈ S, α + β + γ ∈ S := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  constructor
  · rintro ⟨A, rfl⟩ α hα β hβ γ hγ
    have hsub : (α -ᵥ β) +ᵥ γ ∈ A :=
      AffineSubspace.vadd_mem_of_mem_direction (AffineSubspace.vsub_mem_direction hα hβ) hγ
    have heq : (α -ᵥ β) +ᵥ γ = α + β + γ := by
      ext i
      simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.sub_apply]
      rcases zmod2_eq_zero_or_one (α i) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (β i) with h2 | h2 <;>
        rcases zmod2_eq_zero_or_one (γ i) with h3 | h3 <;>
        simp [h1, h2, h3, h11]
    rwa [← heq]
  · intro hclosed
    by_cases hne : S.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      let L : Submodule (ZMod 2) (Fin r → ZMod 2) :=
        { carrier := {v | v + p₀ ∈ S}
          zero_mem' := by simpa using hp₀
          add_mem' := fun {u v} hu hv ↦ by
            have h := hclosed (u + p₀) hu p₀ hp₀ (v + p₀) hv
            have heq : (u + p₀) + p₀ + (v + p₀) = (u + v) + p₀ := by
              ext i
              simp only [Pi.add_apply]
              rcases zmod2_eq_zero_or_one (u i) with h1 | h1 <;>
                rcases zmod2_eq_zero_or_one (v i) with h2 | h2 <;>
                rcases zmod2_eq_zero_or_one (p₀ i) with h3 | h3 <;>
                simp [h1, h2, h3, h11]
            rwa [Set.mem_ofPred_eq, ← heq]
          smul_mem' := fun c {v} hv ↦ by
            rcases zmod2_eq_zero_or_one c with rfl | rfl
            · simpa using hp₀
            · simpa using hv }
      refine ⟨AffineSubspace.mk' p₀ L, ?_⟩
      ext x
      change x - p₀ + p₀ ∈ S ↔ x ∈ S
      rw [sub_add_cancel]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨⊥, rfl⟩

/-- **Remark 2.8**: a signature `f` admits `⊕_3` as a polymorphism iff its support `S(f)` is an
affine linear subspace over `ZMod 2`. -/
theorem isPolXor3_iff_isAffineSet {d : ℕ} {f : (Fin (2 * d) → ZMod 2) → ℂ} :
    IsPolXor3 f ↔ IsAffineSet (Function.support f) :=
  isPolXor3_iff.trans isAffineSet_iff_xor3_closed.symm

/-- Intersection of a family of affine subsets is affine. -/
theorem isAffineSet_iInter {r : ℕ} {ι : Type*} {S : ι → Set (Fin r → ZMod 2)}
    (hS : ∀ i, IsAffineSet (S i)) : IsAffineSet (⋂ i, S i) := by
  rw [isAffineSet_iff_xor3_closed]
  intro α hα β hβ γ hγ
  rw [Set.mem_iInter] at hα hβ hγ ⊢
  intro i
  exact (isAffineSet_iff_xor3_closed.mp (hS i)) α (hα i) β (hβ i) γ (hγ i)

/-- Intersection of two affine subsets is affine. -/
theorem isAffineSet_inter {r : ℕ} {S T : Set (Fin r → ZMod 2)}
    (hS : IsAffineSet S) (hT : IsAffineSet T) : IsAffineSet (S ∩ T) := by
  rw [isAffineSet_iff_xor3_closed]
  intro α hα β hβ γ hγ
  exact ⟨(isAffineSet_iff_xor3_closed.mp hS) α hα.1 β hβ.1 γ hγ.1,
    (isAffineSet_iff_xor3_closed.mp hT) α hα.2 β hβ.2 γ hγ.2⟩

/-- Any subset of `{0, 1}^r` of cardinality at most `2` is affine. -/
theorem isAffineSet_of_ncard_le_two {r : ℕ} {S : Set (Fin r → ZMod 2)}
    (hcard : ∀ α ∈ S, ∀ β ∈ S, ∀ γ ∈ S, α = β ∨ β = γ ∨ α = γ) : IsAffineSet S := by
  rw [isAffineSet_iff_xor3_closed]
  intro α hα β hβ γ hγ
  have cancel2 : ∀ x y : Fin r → ZMod 2, x + x + y = y := fun x y ↦ by
    ext i; simp only [Pi.add_apply]; rw [zmod2_add_self, zero_add]
  rcases hcard α hα β hβ γ hγ with rfl | rfl | rfl
  · rwa [cancel2]
  · rw [add_assoc, show β + β = 0 from funext fun i ↦ zmod2_add_self _, add_zero]; exact hα
  · rw [add_right_comm, show α + α = 0 from funext fun i ↦ zmod2_add_self _, zero_add]; exact hβ

/-- **Lemma 2.9** (, cited from Meng–Wang–Xia 2025
and proved directly here): if every vertex signature of `Ω` is in `Pol^↑(⊕_3)` (or every vertex
signature is in `Pol^↓(⊕_3)`), then every locally effective support set `E(f_v)` is affine. -/
theorem isAffineSet_locallyEffectiveSupport {V E : Type*} [Fintype V] [Fintype E]
    (Ω : SignatureGrid V E)
    (hpol : (∀ v : V, IsUpPolXor3 (Ω.sig v)) ∨ (∀ v : V, IsDownPolXor3 (Ω.sig v)))
    (v : V) : IsAffineSet (Ω.locallyEffectiveSupport v) := by
  rw [isAffineSet_iff_xor3_closed]
  rintro α ⟨σ₁, hσ₁, rfl⟩ β ⟨σ₂, hσ₂, rfl⟩ γ ⟨σ₃, hσ₃, rfl⟩
  let σ : E → ZMod 2 := σ₁ + σ₂ + σ₃
  have hrestr : ∀ w : V,
      Ω.restrictAt σ w = Ω.restrictAt σ₁ w + Ω.restrictAt σ₂ w + Ω.restrictAt σ₃ w :=
    fun w ↦ Ω.restrictAt_xor3 σ₁ σ₂ σ₃ w
  have h1 := (Ω.isEffectiveOrientation_iff_forall_mem_support σ₁).mp hσ₁
  have h2 := (Ω.isEffectiveOrientation_iff_forall_mem_support σ₂).mp hσ₂
  have h3 := (Ω.isEffectiveOrientation_iff_forall_mem_support σ₃).mp hσ₃
  have hsum : ∑ w : V, hammingWeight (Ω.restrictAt σ w) = ∑ w : V, Ω.halfArity w :=
    (Ω.sum_hammingWeight_restrictAt σ).trans Ω.sum_halfArity_eq_card_edges.symm
  have heff : Ω.IsEffectiveOrientation σ := by
    rw [Ω.isEffectiveOrientation_iff_forall_mem_support]
    rcases hpol with hup | hdown
    · have hle : ∀ w : V, Ω.halfArity w ≤ hammingWeight (Ω.restrictAt σ w) := fun w ↦ by
        have hmem := hup w _ (h1 w) _ (h2 w) _ (h3 w)
        rw [← hrestr w] at hmem
        rcases hmem with hs | hg
        · exact (Ω.isEO w hs).ge
        · exact le_of_lt hg
      have heq : ∀ w ∈ (Finset.univ : Finset V),
          Ω.halfArity w = hammingWeight (Ω.restrictAt σ w) :=
        (Finset.sum_eq_sum_iff_of_le fun w _ ↦ hle w).mp hsum.symm
      intro w
      have hmem := hup w _ (h1 w) _ (h2 w) _ (h3 w)
      rw [← hrestr w] at hmem
      rcases hmem with hs | hg
      · exact hs
      · have hEq := heq w (Finset.mem_univ w)
        exact absurd hg (not_lt.mpr hEq.ge)
    · have hle : ∀ w : V, hammingWeight (Ω.restrictAt σ w) ≤ Ω.halfArity w := fun w ↦ by
        have hmem := hdown w _ (h1 w) _ (h2 w) _ (h3 w)
        rw [← hrestr w] at hmem
        rcases hmem with hs | hl
        · exact (Ω.isEO w hs).le
        · exact le_of_lt hl
      have heq : ∀ w ∈ (Finset.univ : Finset V),
          hammingWeight (Ω.restrictAt σ w) = Ω.halfArity w :=
        (Finset.sum_eq_sum_iff_of_le fun w _ ↦ hle w).mp hsum
      intro w
      have hmem := hdown w _ (h1 w) _ (h2 w) _ (h3 w)
      rw [← hrestr w] at hmem
      rcases hmem with hs | hl
      · exact hs
      · have hEq := heq w (Finset.mem_univ w)
        exact absurd hl (not_lt.mpr hEq.ge)
  exact ⟨σ, heff, hrestr v⟩

/-! ### 4. Tractable Classes `𝒜`, `𝒫`, Perfect Pairings, `EO^𝒜`, and `EO^𝒫` (Section 2.3) -/

/-- An affine linear form `ℓ(x) = (∑ i, coeffs i * x i) + const` over `ZMod 2`. -/
@[ext]
structure AffineForm (r : ℕ) where
  /-- Linear coefficients on the `r` Boolean variables. -/
  coeffs : Fin r → ZMod 2
  /-- Constant offset term (coefficient of `1` in `X = (x_1, ..., x_r, 1)^T`). -/
  const : ZMod 2
  deriving DecidableEq

/-- Evaluate an affine linear form at `x : Fin r → ZMod 2`. -/
def AffineForm.eval {r : ℕ} (ℓ : AffineForm r) (x : Fin r → ZMod 2) : ZMod 2 :=
  (∑ i : Fin r, ℓ.coeffs i * x i) + ℓ.const

theorem AffineForm.eval_eq {r : ℕ} (ℓ : AffineForm r) (x : Fin r → ZMod 2) :
    ℓ.eval x = (∑ i : Fin r, ℓ.coeffs i * x i) + ℓ.const := by rfl

/-- An affine linear form preserves ternary XOR: `ℓ(α + β + γ) = ℓ(α) + ℓ(β) + ℓ(γ)`. -/
theorem AffineForm.eval_xor3 {r : ℕ} (ℓ : AffineForm r) (α β γ : Fin r → ZMod 2) :
    ℓ.eval (α + β + γ) = ℓ.eval α + ℓ.eval β + ℓ.eval γ := by
  unfold eval
  have hsum :
      ∑ i : Fin r, ℓ.coeffs i * (α i + β i + γ i) =
        (∑ i : Fin r, ℓ.coeffs i * α i) + (∑ i : Fin r, ℓ.coeffs i * β i) +
          (∑ i : Fin r, ℓ.coeffs i * γ i) := by
    simp only [mul_add, Finset.sum_add_distrib]
  simp only [Pi.add_apply, hsum]
  have hc : ℓ.const + ℓ.const + ℓ.const = ℓ.const := by
    rw [zmod2_add_self, zero_add]
  calc
    (∑ i, ℓ.coeffs i * α i) + (∑ i, ℓ.coeffs i * β i) + (∑ i, ℓ.coeffs i * γ i) + ℓ.const
      = (∑ i, ℓ.coeffs i * α i) + (∑ i, ℓ.coeffs i * β i) + (∑ i, ℓ.coeffs i * γ i) +
          (ℓ.const + ℓ.const + ℓ.const) := by rw [hc]
    _ = ((∑ i, ℓ.coeffs i * α i) + ℓ.const) + ((∑ i, ℓ.coeffs i * β i) + ℓ.const) +
          ((∑ i, ℓ.coeffs i * γ i) + ℓ.const) := by ring

/-- The zero set `{x | ℓ.eval x = 0}` of an affine linear form is affine. -/
theorem isAffineSet_affineForm_zero {r : ℕ} (ℓ : AffineForm r) :
    IsAffineSet {x : Fin r → ZMod 2 | ℓ.eval x = 0} := by
  rw [isAffineSet_iff_xor3_closed]
  intro α hα β hβ γ hγ
  simp only [Set.mem_ofPred_eq] at hα hβ hγ ⊢
  rw [ℓ.eval_xor3, hα, hβ, hγ]
  simp

/-- The tractable signature class `𝒜` (Definition 2.10): either `f ≡ 0`, or there exist
`λ ≠ 0`, an affine linear system `A X = 0` over `ZMod 2`, and `0`-`1`-valued affine linear forms
`ℓ_1, ..., ℓ_m` over `ZMod 2` such that `f(x) = λ · χ_{AX=0} · i^{ℓ_1(X) + ... + ℓ_m(X)}`. -/
def IsClassA {r : ℕ} (f : (Fin r → ZMod 2) → ℂ) : Prop :=
  f = 0 ∨
    ∃ (c : ℂ) (_ : c ≠ 0) (k : ℕ) (A : Fin k → AffineForm r) (m : ℕ)
      (ℓ : Fin m → AffineForm r),
      ∀ x : Fin r → ZMod 2,
        f x =
          if ∀ j : Fin k, (A j).eval x = 0 then
            c * Complex.I ^ (∑ t : Fin m, ((ℓ t).eval x).val)
          else 0

theorem isClassA_iff {r : ℕ} {f : (Fin r → ZMod 2) → ℂ} :
    IsClassA f ↔
      f = 0 ∨
        ∃ (c : ℂ) (_ : c ≠ 0) (k : ℕ) (A : Fin k → AffineForm r) (m : ℕ)
          (ℓ : Fin m → AffineForm r),
          ∀ x : Fin r → ZMod 2,
            f x =
              if ∀ j : Fin k, (A j).eval x = 0 then
                c * Complex.I ^ (∑ t : Fin m, ((ℓ t).eval x).val)
              else 0 := by rfl

/-- Binary equality signature `=_2`. -/
def eq2 (a b : ZMod 2) : ℂ :=
  if a = b then 1 else 0

theorem eq2_eq_ite (a b : ZMod 2) : eq2 a b = if a = b then 1 else 0 := by rfl

/-- Binary disequality signature `≠_2`. -/
def neq2 (a b : ZMod 2) : ℂ :=
  if a ≠ b then 1 else 0

theorem neq2_eq_ite (a b : ZMod 2) : neq2 a b = if a ≠ b then 1 else 0 := by rfl

/-- Atomic factors of the product class `𝒫`: scalar constants, unary signatures, binary equality
`=_2`, and binary disequality `≠_2` (Definition 2.10). -/
inductive PFactor (r : ℕ) where
  /-- Scalar constant factor (needed only for arity `r = 0`; subsumed by `unary` for `r ≥ 1`). -/
  | const (c : ℂ)
  /-- Unary signature on coordinate `i`. -/
  | unary (i : Fin r) (u : ZMod 2 → ℂ)
  /-- Binary equality `=_2(x_i, x_j)`. -/
  | eq (i j : Fin r)
  /-- Binary disequality `≠_2(x_i, x_j)`. -/
  | neq (i j : Fin r)

/-- Evaluate an atomic `𝒫`-factor at an input `x : Fin r → ZMod 2`. -/
def PFactor.eval {r : ℕ} : PFactor r → (Fin r → ZMod 2) → ℂ
  | .const c, _ => c
  | .unary i u, x => u (x i)
  | .eq i j, x => eq2 (x i) (x j)
  | .neq i j, x => neq2 (x i) (x j)

@[simp]
theorem PFactor.eval_const {r : ℕ} (c : ℂ) (x : Fin r → ZMod 2) :
    (PFactor.const c).eval x = c := by rfl

@[simp]
theorem PFactor.eval_unary {r : ℕ} (i : Fin r) (u : ZMod 2 → ℂ) (x : Fin r → ZMod 2) :
    (PFactor.unary i u).eval x = u (x i) := by rfl

@[simp]
theorem PFactor.eval_eq {r : ℕ} (i j : Fin r) (x : Fin r → ZMod 2) :
    (PFactor.eq i j).eval x = eq2 (x i) (x j) := by rfl

@[simp]
theorem PFactor.eval_neq {r : ℕ} (i j : Fin r) (x : Fin r → ZMod 2) :
    (PFactor.neq i j).eval x = neq2 (x i) (x j) := by rfl

/-- The tractable signature class `𝒫` (Definition 2.10): products of unary signatures, binary
equality signatures `=_2`, and binary disequality signatures `≠_2`. -/
def IsClassP {r : ℕ} (f : (Fin r → ZMod 2) → ℂ) : Prop :=
  ∃ factors : List (PFactor r), ∀ x : Fin r → ZMod 2, f x = (factors.map fun g ↦ g.eval x).prod

theorem isClassP_iff {r : ℕ} {f : (Fin r → ZMod 2) → ℂ} :
    IsClassP f ↔
      ∃ factors : List (PFactor r),
        ∀ x : Fin r → ZMod 2, f x = (factors.map fun g ↦ g.eval x).prod := by rfl

/-- **Remark 2.11** (for `𝒜`): every signature `f ∈ 𝒜` has affine support. -/
theorem isAffineSet_support_of_isClassA {r : ℕ} {f : (Fin r → ZMod 2) → ℂ}
    (hf : IsClassA f) : IsAffineSet (Function.support f) := by
  rcases hf with rfl | ⟨c, hc, k, A, m, ℓ, hf⟩
  · exact ⟨⊥, by simp⟩
  · have hsupp : Function.support f = ⋂ j : Fin k, {x : Fin r → ZMod 2 | (A j).eval x = 0} := by
      ext x
      simp only [Function.mem_support, hf x, Set.mem_iInter, Set.mem_ofPred_eq]
      split_ifs with h
      · have hne : c * Complex.I ^ (∑ t : Fin m, ((ℓ t).eval x).val) ≠ 0 :=
          mul_ne_zero hc (pow_ne_zero _ Complex.I_ne_zero)
        exact ⟨fun _ ↦ h, fun _ ↦ hne⟩
      · exact ⟨fun h0 ↦ absurd rfl h0, fun h' ↦ absurd h' h⟩
    rw [hsupp]
    exact isAffineSet_iInter fun j ↦ isAffineSet_affineForm_zero (A j)

private theorem isAffineSet_support_pFactor {r : ℕ} (g : PFactor r) :
    IsAffineSet (Function.support g.eval) := by
  rw [isAffineSet_iff_xor3_closed]
  intro α hα β hβ γ hγ
  simp only [Function.mem_support] at hα hβ hγ ⊢
  cases g with
  | const c => simpa [PFactor.eval] using hα
  | unary i u =>
    simp only [PFactor.eval, Pi.add_apply] at hα hβ hγ ⊢
    rcases zmod2_eq_zero_or_one (α i) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (β i) with h2 | h2 <;>
      rcases zmod2_eq_zero_or_one (γ i) with h3 | h3
    all_goals simp only [h1, h2, h3] at hα hβ hγ ⊢
    all_goals first | exact hα | exact hβ | exact hγ
  | eq i j =>
    simp only [PFactor.eval, eq2, Pi.add_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hα hβ hγ ⊢
    rw [hα, hβ, hγ]
  | neq i j =>
    simp only [PFactor.eval, neq2, Pi.add_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hα hβ hγ ⊢
    rcases zmod2_eq_zero_or_one (α i) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (α j) with h2 | h2 <;>
      rcases zmod2_eq_zero_or_one (β i) with h3 | h3 <;>
      rcases zmod2_eq_zero_or_one (β j) with h4 | h4 <;>
      rcases zmod2_eq_zero_or_one (γ i) with h5 | h5 <;>
      rcases zmod2_eq_zero_or_one (γ j) with h6 | h6 <;>
      simp_all [show (1 : ZMod 2) + 1 = 0 by decide]

/-- **Remark 2.11** (for `𝒫`): every signature `f ∈ 𝒫` has affine support. -/
theorem isAffineSet_support_of_isClassP {r : ℕ} {f : (Fin r → ZMod 2) → ℂ}
    (hf : IsClassP f) : IsAffineSet (Function.support f) := by
  rcases hf with ⟨factors, hf⟩
  rw [isAffineSet_iff_xor3_closed]
  intro α hα β hβ γ hγ
  simp only [Function.mem_support, hf] at hα hβ hγ ⊢
  intro hzero
  obtain ⟨g, hg, hg0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hzero)
  have hmem : ∀ x, (factors.map fun g' ↦ g'.eval x).prod ≠ 0 → g.eval x ≠ 0 := fun x hx h0 ↦
    hx (List.prod_eq_zero (List.mem_map.mpr ⟨g, hg, h0⟩))
  have hclosed := (isAffineSet_iff_xor3_closed.mp (isAffineSet_support_pFactor g))
    α (hmem α hα) β (hmem β hβ) γ (hmem γ hγ)
  exact hclosed hg0

/-- A perfect pairing `M` of `2d` variables, canonically represented as a fixed-point-free
involution on `Fin (2 * d)` (pairing each index `i` with `mate i`). -/
@[ext]
structure PerfectPairing (d : ℕ) where
  /-- The involution mapping each variable to its partner. -/
  mate : Equiv.Perm (Fin (2 * d))
  /-- Involution property: `mate (mate i) = i`. -/
  involutive : Function.Involutive mate
  /-- No variable is paired with itself. -/
  no_fixed : ∀ i : Fin (2 * d), mate i ≠ i

/-- The opposite-pair set `{0, 1}^M` of bit strings taking distinct values on every pair of `M`. -/
def pairingSet {d : ℕ} (M : PerfectPairing d) : Set (Fin (2 * d) → ZMod 2) :=
  {α | ∀ i : Fin (2 * d), α (M.mate i) ≠ α i}

theorem mem_pairingSet_iff {d : ℕ} {M : PerfectPairing d} {α : Fin (2 * d) → ZMod 2} :
    α ∈ pairingSet M ↔ ∀ i : Fin (2 * d), α (M.mate i) ≠ α i := Iff.rfl

/-- Every vector in `{0, 1}^M` has Hamming weight `d`, i.e., `{0, 1}^M ⊆ HW^=`. -/
theorem pairingSet_subset_hwEq {d : ℕ} (M : PerfectPairing d) : pairingSet M ⊆ hwEq d := by
  intro α hα
  rw [mem_hwEq_iff]
  have h2 : 2 * hammingWeight α = 2 * d := by
    rw [hammingWeight_eq_sum_val, two_mul]
    have hperm : ∑ i : Fin (2 * d), (α (M.mate i)).val = ∑ i : Fin (2 * d), (α i).val :=
      Equiv.sum_comp M.mate (fun i ↦ (α i).val)
    conv_lhs => rhs; rw [← hperm]
    rw [← Finset.sum_add_distrib]
    have hpair : ∀ i : Fin (2 * d), (α i).val + (α (M.mate i)).val = 1 := fun i ↦ by
      have hne := hα i
      rcases zmod2_eq_zero_or_one (α i) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (α (M.mate i)) with h2 | h2 <;>
        simp_all [show (1 : ZMod 2).val = 1 by decide]
    simp [hpair]
  omega

/-- The class `EO^𝒜` (Definition 2.14): EO signatures `f` of arity `2d` such that `f|_{{0,1}^M} ∈ 𝒜`
for every perfect pairing `M`. -/
def IsEOClassA {d : ℕ} (f : (Fin (2 * d) → ZMod 2) → ℂ) : Prop :=
  IsEOSignature f ∧ ∀ M : PerfectPairing d, IsClassA (Set.indicator (pairingSet M) f)

theorem isEOClassA_iff {d : ℕ} {f : (Fin (2 * d) → ZMod 2) → ℂ} :
    IsEOClassA f ↔
      IsEOSignature f ∧ ∀ M : PerfectPairing d, IsClassA (Set.indicator (pairingSet M) f) := by
  rfl

/-- The class `EO^𝒫` (Definition 2.14): EO signatures `f` of arity `2d` such that `f|_{{0,1}^M} ∈ 𝒫`
for every perfect pairing `M`. -/
def IsEOClassP {d : ℕ} (f : (Fin (2 * d) → ZMod 2) → ℂ) : Prop :=
  IsEOSignature f ∧ ∀ M : PerfectPairing d, IsClassP (Set.indicator (pairingSet M) f)

theorem isEOClassP_iff {d : ℕ} {f : (Fin (2 * d) → ZMod 2) → ℂ} :
    IsEOClassP f ↔
      IsEOSignature f ∧ ∀ M : PerfectPairing d, IsClassP (Set.indicator (pairingSet M) f) := by
  rfl

end Papers.arxiv_2607_27961
