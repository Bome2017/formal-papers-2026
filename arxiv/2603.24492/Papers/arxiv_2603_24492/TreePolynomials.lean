module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kratsch, "A faster polynomial-space
   algorithm for Hamiltonian cycle parameterized by treedepth", arXiv:2603.24492v1,
   https://arxiv.org/abs/2603.24492v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2603_24492.InclusionExclusion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Treedepth Polynomial Recurrences for Consistent Matching Counts

This module formalizes the algebraic part of Section 4 (`\label{section:computingwdpm}`,
`main.tex:262-562`) of Stefan Kratsch, *"A faster polynomial-space algorithm for Hamiltonian cycle
parameterized by treedepth"* (`arXiv:2603.24492`):

* The tuple family `tpl(W)`, monomial `mon(E₁, E₂, L) ∈ ℤ[x, y, z, ω]`, and disjointness predicate
  `dsj(I)`.
* The polynomials `P_{(v)}(J)` (`polyP`) and `Q_{[v]}(J')` (`polyQ`) in `MvPolynomial (Fin 4) ℤ`.
* Leaf base case (`polyQ_eq_one_of_isLeaf`, `main.tex:294`).
* Lemma `lemma:qfromp` (`polyQ_eq_prod_children`, `main.tex:300-305`):
  `Q_{[v]}(J') = ∏_{u ∈ children(v)} P_{(u)}(J')`.
* Claim (`edgeFactor_eq_sum_dsj`, `main.tex:377-384`) and Lemma `lemma:pfromq`
  (`polyP_eq_sum_polyQ`, `main.tex:365-371`).
* Lemma `lemma:wdpmfrompremptyset` (`coeff_polyP_root_eq_card_consistentMatchingPairs`,
  `main.tex:497-500`) and its elimination-forest product generalization
  (`coeff_prod_polyP_roots_eq_card_consistentMatchingPairs`), plus the coefficient magnitude bound
  (`natAbs_coeff_polyP_le`, `main.tex:597`).
-/

public section

namespace Papers.arxiv_2603_24492

open Finset MvPolynomial

/-! ### Private Finset partition helpers -/

private theorem disjoint_union_eq_split {α : Type*} [DecidableEq α]
    {U₁ U₂ S₁ S₂ S₁' S₂' : Finset α}
    (hU : Disjoint U₁ U₂) (h1 : S₁ ⊆ U₁) (h2 : S₂ ⊆ U₂) (h1' : S₁' ⊆ U₁) (h2' : S₂' ⊆ U₂)
    (hEq : S₁ ∪ S₂ = S₁' ∪ S₂') : S₁ = S₁' ∧ S₂ = S₂' := by
  constructor
  · ext x
    have hx := Finset.ext_iff.mp hEq x
    simp only [mem_union] at hx
    exact ⟨fun h => (hx.mp (Or.inl h)).resolve_right
        fun h' => Finset.disjoint_left.mp hU (h1 h) (h2' h'),
      fun h => (hx.mpr (Or.inl h)).resolve_right
        fun h' => Finset.disjoint_left.mp hU (h1' h) (h2 h')⟩
  · ext x
    have hx := Finset.ext_iff.mp hEq x
    simp only [mem_union] at hx
    exact ⟨fun h => (hx.mp (Or.inr h)).resolve_left
        fun h' => Finset.disjoint_left.mp hU (h1' h') (h2 h),
      fun h => (hx.mpr (Or.inr h)).resolve_left
        fun h' => Finset.disjoint_left.mp hU (h1 h') (h2' h)⟩

private theorem inter_union_inter_eq_self {α : Type*} [DecidableEq α]
    {U₁ U₂ S : Finset α} (hS : S ⊆ U₁ ∪ U₂) : (S ∩ U₁) ∪ (S ∩ U₂) = S := by
  ext x
  simp only [mem_union, mem_inter]
  exact ⟨fun h => h.elim And.left And.left,
    fun hx => (mem_union.mp (hS hx)).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩

/-! ### Monomials, partial tuples, and disjointness -/

section PolyBasics

/-- Indeterminate `x` (tracks `|E₁|`). -/
noncomputable def polyX : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0

/-- Indeterminate `y` (tracks `|E₂|`). -/
noncomputable def polyY : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1

/-- Indeterminate `z` (tracks `|L|`). -/
noncomputable def polyZ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2

/-- Indeterminate `ω` (tracks `w(E₁ ∪ E₂)`). -/
noncomputable def polyW : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3

/-- Exponent vector `(a, b, c, d)` in `Fin 4 →₀ ℕ` for the monomial `x^a y^b z^c ω^d`. -/
noncomputable def monomialExp (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d

@[simp]
theorem monomialExp_apply_0 (a b c d : ℕ) : monomialExp a b c d 0 = a := by
  simp [monomialExp]

@[simp]
theorem monomialExp_apply_1 (a b c d : ℕ) : monomialExp a b c d 1 = b := by
  simp [monomialExp]

@[simp]
theorem monomialExp_apply_2 (a b c d : ℕ) : monomialExp a b c d 2 = c := by
  simp [monomialExp]

@[simp]
theorem monomialExp_apply_3 (a b c d : ℕ) : monomialExp a b c d 3 = d := by
  simp [monomialExp]

theorem monomialExp_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ) :
    monomialExp a₁ b₁ c₁ d₁ + monomialExp a₂ b₂ c₂ d₂ =
      monomialExp (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i
  fin_cases i <;> simp [monomialExp]

theorem monomialExp_zero : monomialExp 0 0 0 0 = 0 := by
  simp [monomialExp]

theorem monomialExp_inj {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ}
    (h : monomialExp a₁ b₁ c₁ d₁ = monomialExp a₂ b₂ c₂ d₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  exact ⟨by simpa [monomialExp] using DFunLike.congr_fun h 0,
    by simpa [monomialExp] using DFunLike.congr_fun h 1,
    by simpa [monomialExp] using DFunLike.congr_fun h 2,
    by simpa [monomialExp] using DFunLike.congr_fun h 3⟩

theorem monomial_monomialExp_eq_pow (a b c d : ℕ) :
    MvPolynomial.monomial (monomialExp a b c d) (1 : ℤ) =
      polyX ^ a * polyY ^ b * polyZ ^ c * polyW ^ d := by
  rw [polyX, polyY, polyZ, polyW, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
  simp only [MvPolynomial.monomial_mul_monomial, one_mul, monomialExp]

variable {V : Type*}

/-- The monomial `mon(E₁, E₂, L) = x^{|E₁|} y^{|E₂|} z^{|L|} ω^{w(E₁ ∪ E₂)}`. -/
noncomputable def tupleMonomial [DecidableEq V] (w : Sym2 V → ℕ)
    (t : Finset (Sym2 V) × Finset (Sym2 V) × Finset V) : MvPolynomial (Fin 4) ℤ :=
  MvPolynomial.monomial
    (monomialExp t.1.card t.2.1.card t.2.2.card (edgeWeight w (t.1 ∪ t.2.1))) 1

theorem tupleMonomial_eq_pow [DecidableEq V] (w : Sym2 V → ℕ)
    (t : Finset (Sym2 V) × Finset (Sym2 V) × Finset V) :
    tupleMonomial w t =
      polyX ^ t.1.card * polyY ^ t.2.1.card * polyZ ^ t.2.2.card *
        polyW ^ edgeWeight w (t.1 ∪ t.2.1) :=
  monomial_monomialExp_eq_pow _ _ _ _

theorem tupleMonomial_empty [DecidableEq V] (w : Sym2 V → ℕ) :
    tupleMonomial w (∅, ∅, ∅) = 1 := by
  simp [tupleMonomial, monomialExp_zero, edgeWeight_empty]

theorem tupleMonomial_mul [DecidableEq V] (w : Sym2 V → ℕ)
    {E₁ E₂ E₁' E₂' : Finset (Sym2 V)} {L L' : Finset V}
    (h1 : Disjoint E₁ E₁') (h2 : Disjoint E₂ E₂')
    (h12 : Disjoint (E₁ ∪ E₂) (E₁' ∪ E₂')) (hL : Disjoint L L') :
    tupleMonomial w (E₁, E₂, L) * tupleMonomial w (E₁', E₂', L') =
      tupleMonomial w (E₁ ∪ E₁', E₂ ∪ E₂', L ∪ L') := by
  unfold tupleMonomial
  rw [MvPolynomial.monomial_mul_monomial, one_mul, monomialExp_add]
  have hunion : (E₁ ∪ E₁') ∪ (E₂ ∪ E₂') = (E₁ ∪ E₂) ∪ (E₁' ∪ E₂') := by
    ext e; simp only [mem_union]; tauto
  rw [card_union_of_disjoint h1, card_union_of_disjoint h2, card_union_of_disjoint hL,
    hunion, edgeWeight_union_disjoint w h12]

/-- The family `tpl(E₀, W)` of triples `(E₁, E₂, L)` with `E₁, E₂ ⊆ E₀`, `L ⊆ W`, and
`E₁ ∩ E₂ = ∅`. -/
noncomputable def tplOfEdges [DecidableEq V] (E₀ : Finset (Sym2 V)) (W : Finset V) :
    Finset (Finset (Sym2 V) × Finset (Sym2 V) × Finset V) := by
  classical
  exact (E₀.powerset ×ˢ (E₀.powerset ×ˢ W.powerset)).filter fun t => Disjoint t.1 t.2.1

/-- The family `tpl(W)` of triples `(E₁, E₂, L)` with `E₁, E₂ ⊆ δ[W]`, `L ⊆ W`, and
`E₁ ∩ E₂ = ∅`. -/
noncomputable def tplSet [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) : Finset (Finset (Sym2 V) × Finset (Sym2 V) × Finset V) :=
  tplOfEdges (incidentEdges G W) W

/-- The eligibility predicate `(E₁, E₂, L) ∈ dsj(I)`:
no endpoint of `E₁` lies in `I` (left copy), no endpoint of `E₂` lies in `I` (right copy),
and `L⁺ ∩ I = ∅`. -/
def IsDisjointFrom (I : Finset (V ⊕ V))
    (t : Finset (Sym2 V) × Finset (Sym2 V) × Finset V) : Prop :=
  (∀ e ∈ t.1, ∀ v ∈ e, Sum.inl v ∉ I) ∧ (∀ e ∈ t.2.1, ∀ v ∈ e, Sum.inr v ∉ I) ∧
    Disjoint (doubleVerts t.2.2) I

/-- Computable decidability of `IsDisjointFrom`. -/
instance instDecidableIsDisjointFrom [DecidableEq V] (I : Finset (V ⊕ V))
    (t : Finset (Sym2 V) × Finset (Sym2 V) × Finset V) :
    Decidable (IsDisjointFrom I t) :=
  decidable_of_iff
    ((∀ e ∈ t.1, ∀ v ∈ e.toFinset, Sum.inl v ∉ I) ∧
      (∀ e ∈ t.2.1, ∀ v ∈ e.toFinset, Sum.inr v ∉ I) ∧
      Disjoint (doubleVerts t.2.2) I)
    (by simp [IsDisjointFrom])

theorem mem_tplOfEdges [DecidableEq V] {E₀ : Finset (Sym2 V)} {W : Finset V}
    {t : Finset (Sym2 V) × Finset (Sym2 V) × Finset V} :
    t ∈ tplOfEdges E₀ W ↔ t.1 ⊆ E₀ ∧ t.2.1 ⊆ E₀ ∧ t.2.2 ⊆ W ∧ Disjoint t.1 t.2.1 := by
  classical
  simp only [tplOfEdges, mem_filter, mem_product, mem_powerset]
  tauto

theorem mem_tplSet [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W : Finset V} {t : Finset (Sym2 V) × Finset (Sym2 V) × Finset V} :
    t ∈ tplSet G W ↔
      t.1 ⊆ incidentEdges G W ∧ t.2.1 ⊆ incidentEdges G W ∧ t.2.2 ⊆ W ∧ Disjoint t.1 t.2.1 :=
  mem_tplOfEdges

theorem isDisjointFrom_iff {I : Finset (V ⊕ V)}
    {t : Finset (Sym2 V) × Finset (Sym2 V) × Finset V} :
    IsDisjointFrom I t ↔
      (∀ e ∈ t.1, ∀ v ∈ e, Sum.inl v ∉ I) ∧ (∀ e ∈ t.2.1, ∀ v ∈ e, Sum.inr v ∉ I) ∧
        Disjoint (doubleVerts t.2.2) I := by
  rfl

theorem isDisjointFrom_iff_forall_not_reqSatisfied [DecidableEq V] {I : Finset (V ⊕ V)}
    {t : Finset (Sym2 V) × Finset (Sym2 V) × Finset V} :
    IsDisjointFrom I t ↔ ∀ i ∈ I, ¬reqSatisfied t i := by
  rw [isDisjointFrom_iff, Finset.disjoint_left]
  constructor
  · rintro ⟨h1, h2, hL⟩ i hi
    cases i with
    | inl v =>
      rw [reqSatisfied_inl]
      intro hreq
      rcases mem_union.mp hreq with hv | hv
      · obtain ⟨e, he, hve⟩ := mem_edgeVerts.mp hv
        exact h1 e he v hve hi
      · exact hL (mem_doubleVerts_inl.mpr hv) hi
    | inr v =>
      rw [reqSatisfied_inr]
      intro hreq
      rcases mem_union.mp hreq with hv | hv
      · obtain ⟨e, he, hve⟩ := mem_edgeVerts.mp hv
        exact h2 e he v hve hi
      · exact hL (mem_doubleVerts_inr.mpr hv) hi
  · intro hall
    refine ⟨fun e he v hve hi => hall (Sum.inl v) hi ?_,
      fun e he v hve hi => hall (Sum.inr v) hi ?_, fun x hx hi => ?_⟩
    · exact reqSatisfied_inl.mpr (mem_union_left _ (mem_edgeVerts.mpr ⟨e, he, hve⟩))
    · exact reqSatisfied_inr.mpr (mem_union_left _ (mem_edgeVerts.mpr ⟨e, he, hve⟩))
    · cases x with
      | inl v =>
        exact hall (Sum.inl v) hi
          (reqSatisfied_inl.mpr (mem_union_right _ (mem_doubleVerts_inl.mp hx)))
      | inr v =>
        exact hall (Sum.inr v) hi
          (reqSatisfied_inr.mpr (mem_union_right _ (mem_doubleVerts_inr.mp hx)))

theorem isDisjointFrom_empty (I : Finset (V ⊕ V)) : IsDisjointFrom I (∅, ∅, ∅) := by
  rw [isDisjointFrom_iff]
  simp

theorem tplOfEdges_empty [DecidableEq V] :
    tplOfEdges (∅ : Finset (Sym2 V)) (∅ : Finset V) = {(∅, ∅, ∅)} := by
  ext t
  rw [mem_tplOfEdges, mem_singleton]
  constructor
  · rintro ⟨h1, h2, hL, _⟩
    exact Prod.ext (subset_empty.mp h1) (Prod.ext (subset_empty.mp h2) (subset_empty.mp hL))
  · rintro rfl
    simp

/-- General partial-tuple polynomial over edge set `E₀`, vertex set `W`, and fixed requirement
set `J`. Both `P_{(v)}(J)` and `Q_{[v]}(J')` are instances of this construction. -/
noncomputable def polyOfEdgesVerts [DecidableEq V] (w : Sym2 V → ℕ)
    (E₀ : Finset (Sym2 V)) (W : Finset V) (J : Finset (V ⊕ V)) : MvPolynomial (Fin 4) ℤ :=
  ∑ t ∈ tplOfEdges E₀ W, tupleMonomial w t *
    MvPolynomial.C (∑ K ∈ (doubleVerts W).powerset,
      if IsDisjointFrom (J ∪ K) t then (-1 : ℤ) ^ K.card else 0)

/-- The polynomial `P_{(v)}(J)` for a node `v` and `J ⊆ tail⁺(v)` (`main.tex:282`). -/
noncomputable def polyP [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : EliminationForest G) (w : Sym2 V → ℕ) (v : V) (J : Finset (V ⊕ V)) :
    MvPolynomial (Fin 4) ℤ :=
  polyOfEdgesVerts w (incidentEdges G (T.subtreeClosed v)) (T.subtreeClosed v) J

/-- The polynomial `Q_{[v]}(J')` for a node `v` and `J' ⊆ tail⁺[v]` (`main.tex:286`). -/
noncomputable def polyQ [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : EliminationForest G) (w : Sym2 V → ℕ) (v : V) (J' : Finset (V ⊕ V)) :
    MvPolynomial (Fin 4) ℤ :=
  polyOfEdgesVerts w (incidentEdges G (T.subtreeOpen v)) (T.subtreeOpen v) J'

end PolyBasics

/-! ### Binary product decomposition of `polyOfEdgesVerts` -/

section ProductDecomposition

variable {V : Type*} [DecidableEq V]

/-- Merging two disjoint edge/vertex blocks into their union. -/
private theorem polyOfEdgesVerts_mul (w : Sym2 V → ℕ)
    {E₁ E₂ : Finset (Sym2 V)} {W₁ W₂ : Finset V} {J : Finset (V ⊕ V)}
    (hE : Disjoint E₁ E₂) (hW : Disjoint W₁ W₂)
    (hcross1 : ∀ e ∈ E₁, ∀ x ∈ e, x ∉ W₂)
    (hcross2 : ∀ e ∈ E₂, ∀ x ∈ e, x ∉ W₁) :
    polyOfEdgesVerts w E₁ W₁ J * polyOfEdgesVerts w E₂ W₂ J =
      polyOfEdgesVerts w (E₁ ∪ E₂) (W₁ ∪ W₂) J := by
  classical
  unfold polyOfEdgesVerts
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [← sum_product']
  have hterm : ∀ p ∈ tplOfEdges E₁ W₁ ×ˢ tplOfEdges E₂ W₂,
      tupleMonomial w p.1 *
        MvPolynomial.C (∑ K₁ ∈ (doubleVerts W₁).powerset,
          if IsDisjointFrom (J ∪ K₁) p.1 then (-1 : ℤ) ^ K₁.card else 0) *
      (tupleMonomial w p.2 *
        MvPolynomial.C (∑ K₂ ∈ (doubleVerts W₂).powerset,
          if IsDisjointFrom (J ∪ K₂) p.2 then (-1 : ℤ) ^ K₂.card else 0)) =
      tupleMonomial w (p.1.1 ∪ p.2.1, p.1.2.1 ∪ p.2.2.1, p.1.2.2 ∪ p.2.2.2) *
        MvPolynomial.C (∑ K ∈ (doubleVerts (W₁ ∪ W₂)).powerset,
          if IsDisjointFrom (J ∪ K) (p.1.1 ∪ p.2.1, p.1.2.1 ∪ p.2.2.1, p.1.2.2 ∪ p.2.2.2)
          then (-1 : ℤ) ^ K.card else 0) := by
    rintro ⟨⟨A₁, B₁, L₁⟩, ⟨A₂, B₂, L₂⟩⟩ hp
    rw [mem_product, mem_tplOfEdges, mem_tplOfEdges] at hp
    obtain ⟨⟨hA1, hB1, hL1, _⟩, ⟨hA2, hB2, hL2, _⟩⟩ := hp
    have hA : Disjoint A₁ A₂ := hE.mono hA1 hA2
    have hB : Disjoint B₁ B₂ := hE.mono hB1 hB2
    have hAB : Disjoint (A₁ ∪ B₁) (A₂ ∪ B₂) := hE.mono (union_subset hA1 hB1) (union_subset hA2 hB2)
    have hL : Disjoint L₁ L₂ := hW.mono hL1 hL2
    calc tupleMonomial w (A₁, B₁, L₁) *
          MvPolynomial.C (∑ K₁ ∈ (doubleVerts W₁).powerset,
            if IsDisjointFrom (J ∪ K₁) (A₁, B₁, L₁) then (-1 : ℤ) ^ K₁.card else 0) *
        (tupleMonomial w (A₂, B₂, L₂) *
          MvPolynomial.C (∑ K₂ ∈ (doubleVerts W₂).powerset,
            if IsDisjointFrom (J ∪ K₂) (A₂, B₂, L₂) then (-1 : ℤ) ^ K₂.card else 0))
        = (tupleMonomial w (A₁, B₁, L₁) * tupleMonomial w (A₂, B₂, L₂)) *
            MvPolynomial.C ((∑ K₁ ∈ (doubleVerts W₁).powerset,
              if IsDisjointFrom (J ∪ K₁) (A₁, B₁, L₁) then (-1 : ℤ) ^ K₁.card else 0) *
            (∑ K₂ ∈ (doubleVerts W₂).powerset,
              if IsDisjointFrom (J ∪ K₂) (A₂, B₂, L₂) then (-1 : ℤ) ^ K₂.card else 0)) := by
          rw [map_mul]; ring
      _ = tupleMonomial w (A₁ ∪ A₂, B₁ ∪ B₂, L₁ ∪ L₂) *
            MvPolynomial.C (∑ K ∈ (doubleVerts (W₁ ∪ W₂)).powerset,
              if IsDisjointFrom (J ∪ K) (A₁ ∪ A₂, B₁ ∪ B₂, L₁ ∪ L₂)
              then (-1 : ℤ) ^ K.card else 0) := by
          rw [tupleMonomial_mul w hA hB hAB hL]
          congr 2
          rw [sum_mul]
          simp_rw [mul_sum]
          rw [← sum_product']
          refine Finset.sum_bij (fun q _ => q.1 ∪ q.2) ?_ ?_ ?_ ?_
          · rintro ⟨K₁, K₂⟩ hq
            rw [mem_product, mem_powerset, mem_powerset] at hq
            rw [mem_powerset, doubleVerts_union]
            exact union_subset_union hq.1 hq.2
          · rintro ⟨K₁, K₂⟩ hq ⟨K₁', K₂'⟩ hq' heq
            rw [mem_product, mem_powerset, mem_powerset] at hq hq'
            obtain ⟨h1, h2⟩ := disjoint_union_eq_split (doubleVerts_disjoint hW)
              hq.1 hq.2 hq'.1 hq'.2 heq
            exact Prod.ext h1 h2
          · intro K hK
            rw [mem_powerset, doubleVerts_union] at hK
            refine ⟨(K ∩ doubleVerts W₁, K ∩ doubleVerts W₂), ?_, ?_⟩
            · rw [mem_product, mem_powerset, mem_powerset]
              exact ⟨inter_subset_right, inter_subset_right⟩
            · exact inter_union_inter_eq_self hK
          · rintro ⟨K₁, K₂⟩ hq
            rw [mem_product, mem_powerset, mem_powerset] at hq
            have hdisjK : Disjoint K₁ K₂ := (doubleVerts_disjoint hW).mono hq.1 hq.2
            have hiff : (IsDisjointFrom (J ∪ K₁) (A₁, B₁, L₁) ∧
                IsDisjointFrom (J ∪ K₂) (A₂, B₂, L₂)) ↔
                IsDisjointFrom (J ∪ (K₁ ∪ K₂)) (A₁ ∪ A₂, B₁ ∪ B₂, L₁ ∪ L₂) := by
              simp only [isDisjointFrom_iff, mem_union, not_or, doubleVerts_union]
              constructor
              · rintro ⟨⟨ha1, hb1, hl1⟩, ⟨ha2, hb2, hl2⟩⟩
                refine ⟨fun e he v hve => ?_, fun e he v hve => ?_, ?_⟩
                · rcases he with he1 | he2
                  · have hno2 : Sum.inl v ∉ K₂ := fun hmem =>
                      hcross1 e (hA1 he1) v hve (mem_doubleVerts_inl.mp (hq.2 hmem))
                    have hno1 := ha1 e he1 v hve
                    tauto
                  · have hno1 : Sum.inl v ∉ K₁ := fun hmem =>
                      hcross2 e (hA2 he2) v hve (mem_doubleVerts_inl.mp (hq.1 hmem))
                    have hno2 := ha2 e he2 v hve
                    tauto
                · rcases he with he1 | he2
                  · have hno2 : Sum.inr v ∉ K₂ := fun hmem =>
                      hcross1 e (hB1 he1) v hve (mem_doubleVerts_inr.mp (hq.2 hmem))
                    have hno1 := hb1 e he1 v hve
                    tauto
                  · have hno1 : Sum.inr v ∉ K₁ := fun hmem =>
                      hcross2 e (hB2 he2) v hve (mem_doubleVerts_inr.mp (hq.1 hmem))
                    have hno2 := hb2 e he2 v hve
                    tauto
                · rw [Finset.disjoint_left]
                  intro x hx hxI
                  rw [mem_union] at hx hxI
                  rcases hx with hx1 | hx2
                  · rcases hxI with hxJ | hxK
                    · exact Finset.disjoint_left.mp hl1 hx1 (mem_union_left _ hxJ)
                    · rcases mem_union.mp hxK with hxK1 | hxK2
                      · exact Finset.disjoint_left.mp hl1 hx1 (mem_union_right _ hxK1)
                      · exact Finset.disjoint_left.mp (doubleVerts_disjoint hW)
                          (by
                            cases x with
                            | inl v =>
                              exact mem_doubleVerts_inl.mpr (hL1 (mem_doubleVerts_inl.mp hx1))
                            | inr v =>
                              exact mem_doubleVerts_inr.mpr (hL1 (mem_doubleVerts_inr.mp hx1)))
                          (hq.2 hxK2)
                  · rcases hxI with hxJ | hxK
                    · exact Finset.disjoint_left.mp hl2 hx2 (mem_union_left _ hxJ)
                    · rcases mem_union.mp hxK with hxK1 | hxK2
                      · exact Finset.disjoint_left.mp (doubleVerts_disjoint hW)
                          (hq.1 hxK1)
                          (by
                            cases x with
                            | inl v =>
                              exact mem_doubleVerts_inl.mpr (hL2 (mem_doubleVerts_inl.mp hx2))
                            | inr v =>
                              exact mem_doubleVerts_inr.mpr (hL2 (mem_doubleVerts_inr.mp hx2)))
                      · exact Finset.disjoint_left.mp hl2 hx2 (mem_union_right _ hxK2)
              · rintro ⟨ha, hb, hl⟩
                refine ⟨⟨fun e he v hve => ?_, fun e he v hve => ?_, ?_⟩,
                  ⟨fun e he v hve => ?_, fun e he v hve => ?_, ?_⟩⟩
                · have h := ha e (Or.inl he) v hve; tauto
                · have h := hb e (Or.inl he) v hve; tauto
                · exact hl.mono subset_union_left (union_subset_union_right subset_union_left)
                · have h := ha e (Or.inr he) v hve; tauto
                · have h := hb e (Or.inr he) v hve; tauto
                · exact hl.mono subset_union_right (union_subset_union_right subset_union_right)
            dsimp only
            rw [card_union_of_disjoint hdisjK, pow_add]
            by_cases h1 : IsDisjointFrom (J ∪ K₁) (A₁, B₁, L₁) <;>
              by_cases h2 : IsDisjointFrom (J ∪ K₂) (A₂, B₂, L₂)
            · have h3 : IsDisjointFrom (J ∪ (K₁ ∪ K₂)) (A₁ ∪ A₂, B₁ ∪ B₂, L₁ ∪ L₂) :=
                hiff.mp ⟨h1, h2⟩
              simp [h1, h2, h3]
            · have h3 : ¬IsDisjointFrom (J ∪ (K₁ ∪ K₂)) (A₁ ∪ A₂, B₁ ∪ B₂, L₁ ∪ L₂) :=
                fun h => h2 (hiff.mpr h).2
              simp [h1, h2, h3]
            · have h3 : ¬IsDisjointFrom (J ∪ (K₁ ∪ K₂)) (A₁ ∪ A₂, B₁ ∪ B₂, L₁ ∪ L₂) :=
                fun h => h1 (hiff.mpr h).1
              simp [h1, h2, h3]
            · have h3 : ¬IsDisjointFrom (J ∪ (K₁ ∪ K₂)) (A₁ ∪ A₂, B₁ ∪ B₂, L₁ ∪ L₂) :=
                fun h => h1 (hiff.mpr h).1
              simp [h1, h2, h3]
  rw [sum_congr rfl hterm]
  refine Finset.sum_bij (fun p _ => (p.1.1 ∪ p.2.1, p.1.2.1 ∪ p.2.2.1, p.1.2.2 ∪ p.2.2.2))
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨A₁, B₁, L₁⟩, ⟨A₂, B₂, L₂⟩⟩ hp
    rw [mem_product, mem_tplOfEdges, mem_tplOfEdges] at hp
    obtain ⟨⟨hA1, hB1, hL1, hd1⟩, ⟨hA2, hB2, hL2, hd2⟩⟩ := hp
    rw [mem_tplOfEdges]
    refine ⟨union_subset_union hA1 hA2, union_subset_union hB1 hB2, union_subset_union hL1 hL2, ?_⟩
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hd1, hE.mono hA1 hB2⟩, ⟨hE.symm.mono hA2 hB1, hd2⟩⟩
  · rintro ⟨⟨A₁, B₁, L₁⟩, ⟨A₂, B₂, L₂⟩⟩ hp ⟨⟨A₁', B₁', L₁'⟩, ⟨A₂', B₂', L₂'⟩⟩ hp' heq
    rw [mem_product, mem_tplOfEdges, mem_tplOfEdges] at hp hp'
    obtain ⟨hAeq, hBLeq⟩ := Prod.mk.inj heq
    obtain ⟨hBeq, hLeq⟩ := Prod.mk.inj hBLeq
    obtain ⟨hA1, hA2⟩ := disjoint_union_eq_split hE hp.1.1 hp.2.1 hp'.1.1 hp'.2.1 hAeq
    obtain ⟨hB1, hB2⟩ := disjoint_union_eq_split hE hp.1.2.1 hp.2.2.1 hp'.1.2.1 hp'.2.2.1 hBeq
    obtain ⟨hL1, hL2⟩ :=
      disjoint_union_eq_split hW hp.1.2.2.1 hp.2.2.2.1 hp'.1.2.2.1 hp'.2.2.2.1 hLeq
    exact Prod.ext (Prod.ext hA1 (Prod.ext hB1 hL1)) (Prod.ext hA2 (Prod.ext hB2 hL2))
  · rintro ⟨A, B, L⟩ ht
    rw [mem_tplOfEdges] at ht
    obtain ⟨hA, hB, hL, hd⟩ := ht
    refine ⟨((A ∩ E₁, B ∩ E₁, L ∩ W₁), (A ∩ E₂, B ∩ E₂, L ∩ W₂)), ?_, ?_⟩
    · rw [mem_product, mem_tplOfEdges, mem_tplOfEdges]
      exact ⟨⟨inter_subset_right, inter_subset_right, inter_subset_right,
          hd.mono inter_subset_left inter_subset_left⟩,
        ⟨inter_subset_right, inter_subset_right, inter_subset_right,
          hd.mono inter_subset_left inter_subset_left⟩⟩
    · exact Prod.ext (inter_union_inter_eq_self hA)
        (Prod.ext (inter_union_inter_eq_self hB) (inter_union_inter_eq_self hL))
  · intro _ _; rfl

/-- General product decomposition over a pairwise-disjoint family of subtrees in an elimination
forest. Simultaneously yields Lemma `lemma:qfromp` (at `S = children(v)`) and the forest-root
product formula (at `S = roots`). -/
theorem prod_polyP_eq_polyOfEdgesVerts [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : EliminationForest G) (w : Sym2 V → ℕ) (S : Finset V) (J' : Finset (V ⊕ V))
    (hdisjV : (S : Set V).PairwiseDisjoint T.subtreeClosed)
    (hdisjE : (S : Set V).PairwiseDisjoint (fun u => incidentEdges G (T.subtreeClosed u)))
    (hno_adj : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ →
      ∀ x ∈ T.subtreeClosed u₁, ∀ y ∈ T.subtreeClosed u₂, ¬G.Adj x y) :
    ∏ u ∈ S, polyP T w u J' =
      polyOfEdgesVerts w
        (S.biUnion fun u => incidentEdges G (T.subtreeClosed u))
        (S.biUnion T.subtreeClosed) J' := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty, biUnion_empty]
    unfold polyOfEdgesVerts
    rw [tplOfEdges_empty, sum_singleton, tupleMonomial_empty, doubleVerts_empty, powerset_empty,
      sum_singleton]
    simp [isDisjointFrom_empty]
  | @insert u S' hu ih =>
    have hS'_sub : S' ⊆ insert u S' := subset_insert u S'
    have ih' := ih (hdisjV.subset hS'_sub) (hdisjE.subset hS'_sub)
      (fun u₁ hu₁ u₂ hu₂ => hno_adj u₁ (hS'_sub hu₁) u₂ (hS'_sub hu₂))
    rw [prod_insert hu, ih', biUnion_insert, biUnion_insert]
    unfold polyP
    refine polyOfEdgesVerts_mul w ?_ ?_ ?_ ?_
    · rw [Finset.disjoint_biUnion_right]
      intro u' hu'
      exact hdisjE (mem_insert_self u S') (mem_insert_of_mem hu') (fun h => hu (h ▸ hu'))
    · rw [Finset.disjoint_biUnion_right]
      intro u' hu'
      exact hdisjV (mem_insert_self u S') (mem_insert_of_mem hu') (fun h => hu (h ▸ hu'))
    · intro e he x hxe hxW
      rw [mem_incidentEdges] at he
      obtain ⟨y, hy, hye⟩ := he.2
      obtain ⟨u', hu', hxu'⟩ := mem_biUnion.mp hxW
      have hne : u ≠ u' := fun h => hu (h ▸ hu')
      have hxy_ne : x ≠ y := by
        intro hxy
        subst hxy
        exact Finset.disjoint_left.mp
          (hdisjV (mem_insert_self u S') (mem_insert_of_mem hu') hne) hy hxu'
      have he_eq : e = s(y, x) := by
        induction e using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hye with rfl | rfl <;> rcases Sym2.mem_iff.mp hxe with rfl | rfl
          · exact absurd rfl hxy_ne
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hxy_ne
      rw [he_eq, SimpleGraph.mem_edgeFinset] at he
      exact hno_adj u (mem_insert_self u S') u' (mem_insert_of_mem hu') hne y hy x hxu' he.1
    · intro e he x hxe hxu
      obtain ⟨u', hu', he'⟩ := mem_biUnion.mp he
      rw [mem_incidentEdges] at he'
      obtain ⟨y, hy, hye⟩ := he'.2
      have hne : u' ≠ u := fun h => hu (h ▸ hu')
      have hxy_ne : x ≠ y := by
        intro hxy
        subst hxy
        exact Finset.disjoint_left.mp
          (hdisjV (mem_insert_of_mem hu') (mem_insert_self u S') hne) hy hxu
      have he_eq : e = s(y, x) := by
        induction e using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hye with rfl | rfl <;> rcases Sym2.mem_iff.mp hxe with rfl | rfl
          · exact absurd rfl hxy_ne
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hxy_ne
      rw [he_eq, SimpleGraph.mem_edgeFinset] at he'
      exact hno_adj u' (mem_insert_of_mem hu') u (mem_insert_self u S') hne y hy x hxu he'.1

end ProductDecomposition

/-! ### Leaf base case and Lemma `lemma:qfromp` -/

section QRecurrence

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Base case for `Q_{[v]}` at leaf nodes** (`main.tex:294`): if `v` has no children in `T`,
then `Q_{[v]}(J') = 1`. -/
theorem polyQ_eq_one_of_isLeaf (T : EliminationForest G) (w : Sym2 V → ℕ)
    {v : V} (hv : T.children v = ∅) (J' : Finset (V ⊕ V)) :
    polyQ T w v J' = 1 := by
  have hsub : T.subtreeOpen v = ∅ := (T.subtreeOpen_eq_empty_iff v).mpr hv
  unfold polyQ polyOfEdgesVerts
  rw [hsub, incidentEdges_empty, tplOfEdges_empty, sum_singleton, tupleMonomial_empty,
    doubleVerts_empty, powerset_empty, sum_singleton]
  simp [isDisjointFrom_empty]

/-- **Lemma `lemma:qfromp`** (`main.tex:300-305`): for every node `v` of `T` and `J' ⊆ tail⁺[v]`,
`Q_{[v]}(J') = ∏_{u ∈ children(v)} P_{(u)}(J')`. -/
theorem polyQ_eq_prod_children (T : EliminationForest G) (w : Sym2 V → ℕ)
    (v : V) (J' : Finset (V ⊕ V)) :
    polyQ T w v J' = ∏ u ∈ T.children v, polyP T w u J' := by
  rw [prod_polyP_eq_polyOfEdgesVerts T w (T.children v) J'
    (T.children_disjoint_subtreeClosed v)
    (T.incidentEdges_children_disjoint v)
    (fun u₁ hu₁ u₂ hu₂ hne x hx y hy => T.not_adj_between_children hu₁ hu₂ hne hx hy)]
  rw [T.biUnion_incidentEdges_children v, T.biUnion_children_subtreeClosed v]
  rfl

/-- Forest-level product of `P_{(r)}(∅)` over all roots `r` of `T`. -/
theorem prod_polyP_roots_eq (T : EliminationForest G) (w : Sym2 V → ℕ) :
    ∏ r ∈ T.roots, polyP T w r ∅ = polyOfEdgesVerts w G.edgeFinset Finset.univ ∅ := by
  rw [prod_polyP_eq_polyOfEdgesVerts T w T.roots ∅
    T.roots_disjoint_subtreeClosed
    T.incidentEdges_roots_disjoint
    (fun r₁ hr₁ r₂ hr₂ hne x hx y hy => T.not_adj_between_roots hr₁ hr₂ hne hx hy)]
  rw [T.biUnion_incidentEdges_roots, T.biUnion_roots_subtreeClosed]

end QRecurrence

/-! ### Claim and Lemma `lemma:pfromq` -/

section PRecurrence

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The edge factor `1 + x ω^{w(e)} ⟦e_L ∩ J' = ∅⟧ + y ω^{w(e)} ⟦e_R ∩ J' = ∅⟧`
appearing in Lemma `lemma:pfromq` (`main.tex:369`). -/
noncomputable def backEdgeFactor (w : Sym2 V → ℕ) (J' : Finset (V ⊕ V)) (e : Sym2 V) :
    MvPolynomial (Fin 4) ℤ := by
  classical
  exact 1 + (if ∀ x ∈ e, Sum.inl x ∉ J' then polyX * polyW ^ w e else 0) +
    (if ∀ x ∈ e, Sum.inr x ∉ J' then polyY * polyW ^ w e else 0)

/-- The vertex factor `1 + z ⟦J_v = ∅⟧` appearing in Lemma `lemma:pfromq` (`main.tex:368`). -/
noncomputable def vertexFactor (Jv : Finset (V ⊕ V)) : MvPolynomial (Fin 4) ℤ :=
  1 + if Jv = ∅ then polyZ else 0

omit [Fintype V] in
theorem vertexFactor_empty : vertexFactor (∅ : Finset (V ⊕ V)) = 1 + polyZ := by
  simp [vertexFactor]

omit [Fintype V] in
theorem vertexFactor_of_ne_empty {Jv : Finset (V ⊕ V)} (h : Jv ≠ ∅) :
    vertexFactor Jv = 1 := by
  simp [vertexFactor, h]

theorem backEdgeFactor_mk (w : Sym2 V → ℕ) (J' : Finset (V ⊕ V)) (u v : V) :
    backEdgeFactor w J' s(u, v) =
      1 + (if (decide (Sum.inl u ∉ J') && decide (Sum.inl v ∉ J')) = true then
            polyX * polyW ^ w s(u, v) else 0) +
          (if (decide (Sum.inr u ∉ J') && decide (Sum.inr v ∉ J')) = true then
            polyY * polyW ^ w s(u, v) else 0) := by
  classical
  unfold backEdgeFactor
  have h1 : (∀ x ∈ s(u, v), Sum.inl x ∉ J') ↔
      ((decide (Sum.inl u ∉ J') && decide (Sum.inl v ∉ J')) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Sym2.mem_iff]
    exact ⟨fun h => ⟨h u (Or.inl rfl), h v (Or.inr rfl)⟩,
      fun ⟨hu, hv⟩ x hx => hx.elim (· ▸ hu) (· ▸ hv)⟩
  have h2 : (∀ x ∈ s(u, v), Sum.inr x ∉ J') ↔
      ((decide (Sum.inr u ∉ J') && decide (Sum.inr v ∉ J')) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Sym2.mem_iff]
    exact ⟨fun h => ⟨h u (Or.inl rfl), h v (Or.inr rfl)⟩,
      fun ⟨hu, hv⟩ x hx => hx.elim (· ▸ hu) (· ▸ hv)⟩
  simp only [h1, h2]

/-- Helper: expansion of `∏_{e ∈ E₀} backEdgeFactor w J' e` over disjoint `Ê₁, Ê₂ ⊆ E₀`. -/
private theorem prod_backEdgeFactor_eq_sum (w : Sym2 V → ℕ) (J' : Finset (V ⊕ V))
    (E₀ : Finset (Sym2 V)) :
    ∏ e ∈ E₀, backEdgeFactor w J' e =
      ∑ p ∈ (E₀.powerset ×ˢ E₀.powerset).filter (fun p => Disjoint p.1 p.2),
        if (∀ e ∈ p.1, ∀ x ∈ e, Sum.inl x ∉ J') ∧ (∀ e ∈ p.2, ∀ x ∈ e, Sum.inr x ∉ J') then
          tupleMonomial w (p.1, p.2, ∅)
        else 0 := by
  classical
  induction E₀ using Finset.induction_on with
  | empty =>
    rw [prod_empty, powerset_empty]
    have hfilt : (({∅} : Finset (Finset (Sym2 V))) ×ˢ {∅}).filter
        (fun p => Disjoint p.1 p.2) = {(∅, ∅)} := by
      ext ⟨A, B⟩
      simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq, and_iff_left_iff_imp]
      rintro ⟨rfl, rfl⟩
      exact disjoint_empty_left _
    rw [hfilt, sum_singleton]
    simp [tupleMonomial_empty]
  | @insert e E₀ he ih =>
    rw [prod_insert he, ih]
    let S := (E₀.powerset ×ˢ E₀.powerset).filter (fun p => Disjoint p.1 p.2)
    let S' := ((insert e E₀).powerset ×ˢ (insert e E₀).powerset).filter (fun p => Disjoint p.1 p.2)
    let f : Finset (Sym2 V) × Finset (Sym2 V) → MvPolynomial (Fin 4) ℤ := fun p =>
      if (∀ e' ∈ p.1, ∀ x ∈ e', Sum.inl x ∉ J') ∧ (∀ e' ∈ p.2, ∀ x ∈ e', Sum.inr x ∉ J') then
        tupleMonomial w (p.1, p.2, ∅)
      else 0
    let S0 := S
    let S1 := S.image fun p => (insert e p.1, p.2)
    let S2 := S.image fun p => (p.1, insert e p.2)
    have hS'_eq : S' = S0 ∪ (S1 ∪ S2) := by
      ext ⟨A, B⟩
      simp only [S', S0, S1, S2, S, mem_union, mem_image, mem_filter, mem_product, mem_powerset]
      constructor
      · rintro ⟨⟨hA, hB⟩, hAB⟩
        by_cases heA : e ∈ A
        · have heB : e ∉ B := Finset.disjoint_left.mp hAB heA
          refine Or.inr (Or.inl ⟨(A.erase e, B), ?_, ?_⟩)
          · exact ⟨⟨subset_iff.mpr fun a ha => by
                have h1 := mem_erase.mp ha
                exact (mem_insert.mp (hA h1.2)).resolve_left h1.1,
              subset_iff.mpr fun b hb =>
                (mem_insert.mp (hB hb)).resolve_left (fun h => heB (h ▸ hb))⟩,
              hAB.mono (erase_subset _ _) Subset.rfl⟩
          · exact Prod.ext (insert_erase heA) rfl
        · by_cases heB : e ∈ B
          · refine Or.inr (Or.inr ⟨(A, B.erase e), ?_, ?_⟩)
            · exact ⟨⟨subset_iff.mpr fun a ha =>
                  (mem_insert.mp (hA ha)).resolve_left (fun h => heA (h ▸ ha)),
                subset_iff.mpr fun b hb => by
                  have h1 := mem_erase.mp hb
                  exact (mem_insert.mp (hB h1.2)).resolve_left h1.1⟩,
                hAB.mono Subset.rfl (erase_subset _ _)⟩
            · exact Prod.ext rfl (insert_erase heB)
          · exact Or.inl ⟨⟨subset_iff.mpr fun a ha =>
                (mem_insert.mp (hA ha)).resolve_left (fun h => heA (h ▸ ha)),
              subset_iff.mpr fun b hb =>
                (mem_insert.mp (hB hb)).resolve_left (fun h => heB (h ▸ hb))⟩, hAB⟩
      · rintro (⟨⟨hA, hB⟩, hAB⟩ | ⟨⟨A₀, B₀⟩, ⟨⟨hA, hB⟩, hAB⟩, hEq⟩ |
            ⟨⟨A₀, B₀⟩, ⟨⟨hA, hB⟩, hAB⟩, hEq⟩)
        · exact ⟨⟨hA.trans (subset_insert _ _), hB.trans (subset_insert _ _)⟩, hAB⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          refine ⟨⟨insert_subset_insert e hA, hB.trans (subset_insert _ _)⟩, ?_⟩
          exact Finset.disjoint_insert_left.mpr ⟨fun h => he (hB h), hAB⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          refine ⟨⟨hA.trans (subset_insert _ _), insert_subset_insert e hB⟩, ?_⟩
          exact Finset.disjoint_insert_right.mpr ⟨fun h => he (hA h), hAB⟩
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      rintro ⟨A, B⟩ h1 h2
      obtain ⟨⟨A₁, B₁⟩, _, hEq1⟩ := mem_image.mp h1
      obtain ⟨⟨A₂, B₂⟩, hS2, hEq2⟩ := mem_image.mp h2
      have hA1 : insert e A₁ = A := (Prod.mk.inj hEq1).1
      have hA2 : A₂ = A := (Prod.mk.inj hEq2).1
      have hA_mem : e ∈ A₂ := hA2.symm ▸ (hA1 ▸ mem_insert_self e A₁)
      have hA2_sub : A₂ ⊆ E₀ := mem_powerset.mp (mem_product.mp (mem_filter.mp hS2).1).1
      exact he (hA2_sub hA_mem)
    have hdisj012 : Disjoint S0 (S1 ∪ S2) := by
      rw [Finset.disjoint_left]
      rintro ⟨A, B⟩ h0 h12
      have hA0 : A ⊆ E₀ := mem_powerset.mp (mem_product.mp (mem_filter.mp h0).1).1
      have hB0 : B ⊆ E₀ := mem_powerset.mp (mem_product.mp (mem_filter.mp h0).1).2
      rcases mem_union.mp h12 with h1 | h2
      · obtain ⟨⟨A₁, _⟩, _, hEq⟩ := mem_image.mp h1
        have hA1 : insert e A₁ = A := (Prod.mk.inj hEq).1
        exact he (hA0 (hA1 ▸ mem_insert_self e A₁))
      · obtain ⟨⟨_, B₂⟩, _, hEq⟩ := mem_image.mp h2
        have hB2 : insert e B₂ = B := (Prod.mk.inj hEq).2
        exact he (hB0 (hB2 ▸ mem_insert_self e B₂))
    have hinj1 :
        Set.InjOn (fun p : Finset (Sym2 V) × Finset (Sym2 V) => (insert e p.1, p.2)) S := by
      rintro ⟨A₁, B₁⟩ h1 ⟨A₂, B₂⟩ h2 hEq
      have hA1 : e ∉ A₁ := fun h => he (mem_powerset.mp (mem_product.mp (mem_filter.mp h1).1).1 h)
      have hA2 : e ∉ A₂ := fun h => he (mem_powerset.mp (mem_product.mp (mem_filter.mp h2).1).1 h)
      obtain ⟨hAeq, hBeq⟩ := Prod.mk.inj hEq
      have hA : A₁ = A₂ := by
        have := congrArg (fun u => u.erase e) hAeq
        simpa [erase_insert hA1, erase_insert hA2] using this
      exact Prod.ext hA hBeq
    have hinj2 :
        Set.InjOn (fun p : Finset (Sym2 V) × Finset (Sym2 V) => (p.1, insert e p.2)) S := by
      rintro ⟨A₁, B₁⟩ h1 ⟨A₂, B₂⟩ h2 hEq
      have hB1 : e ∉ B₁ := fun h => he (mem_powerset.mp (mem_product.mp (mem_filter.mp h1).1).2 h)
      have hB2 : e ∉ B₂ := fun h => he (mem_powerset.mp (mem_product.mp (mem_filter.mp h2).1).2 h)
      obtain ⟨hAeq, hBeq⟩ := Prod.mk.inj hEq
      have hB : B₁ = B₂ := by
        have := congrArg (fun u => u.erase e) hBeq
        simpa [erase_insert hB1, erase_insert hB2] using this
      exact Prod.ext hAeq hB
    have hsum1 : (if ∀ x ∈ e, Sum.inl x ∉ J' then polyX * polyW ^ w e else 0) * ∑ p ∈ S, f p =
        ∑ p ∈ S1, f p := by
      rw [mul_sum, sum_image hinj1]
      refine sum_congr rfl fun p hp => ?_
      have hA : e ∉ p.1 := fun h => he (mem_powerset.mp (mem_product.mp (mem_filter.mp hp).1).1 h)
      have hB : e ∉ p.2 := fun h => he (mem_powerset.mp (mem_product.mp (mem_filter.mp hp).1).2 h)
      have hmon : (polyX * polyW ^ w e) * tupleMonomial w (p.1, p.2, ∅) =
          tupleMonomial w (insert e p.1, p.2, ∅) := by
        have h1 : tupleMonomial w ({e}, ∅, ∅) = polyX * polyW ^ w e := by
          rw [tupleMonomial_eq_pow]
          simp [edgeWeight_singleton]
        rw [← h1, tupleMonomial_mul w (Finset.disjoint_singleton_left.mpr hA)
          (disjoint_empty_left _)
          (by simpa [Finset.disjoint_singleton_left] using ⟨hA, hB⟩) (disjoint_empty_left _)]
        simp
      dsimp only [f]
      by_cases hcond : ∀ x ∈ e, Sum.inl x ∉ J' <;>
        by_cases hp_cond :
          (∀ e' ∈ p.1, ∀ x ∈ e', Sum.inl x ∉ J') ∧ (∀ e' ∈ p.2, ∀ x ∈ e', Sum.inr x ∉ J')
      · have hall : (∀ e' ∈ insert e p.1, ∀ x ∈ e', Sum.inl x ∉ J') ∧
            (∀ e' ∈ p.2, ∀ x ∈ e', Sum.inr x ∉ J') :=
          ⟨fun e' he' => (mem_insert.mp he').elim (· ▸ hcond) (hp_cond.1 e'), hp_cond.2⟩
        split_ifs
        exact hmon
      · have hnot : ¬((∀ e' ∈ insert e p.1, ∀ x ∈ e', Sum.inl x ∉ J') ∧
            (∀ e' ∈ p.2, ∀ x ∈ e', Sum.inr x ∉ J')) := by
          intro ⟨h1, h2⟩
          exact hp_cond ⟨fun e' he' => h1 e' (mem_insert_of_mem he'), h2⟩
        split_ifs
        exact mul_zero _
      · have hnot : ¬((∀ e' ∈ insert e p.1, ∀ x ∈ e', Sum.inl x ∉ J') ∧
            (∀ e' ∈ p.2, ∀ x ∈ e', Sum.inr x ∉ J')) := by
          intro ⟨h1, _⟩
          exact hcond (h1 e (mem_insert_self e p.1))
        split_ifs
        exact zero_mul _
      · have hnot : ¬((∀ e' ∈ insert e p.1, ∀ x ∈ e', Sum.inl x ∉ J') ∧
            (∀ e' ∈ p.2, ∀ x ∈ e', Sum.inr x ∉ J')) := by
          intro ⟨h1, _⟩
          exact hcond (h1 e (mem_insert_self e p.1))
        split_ifs
        exact zero_mul _
    have hsum2 : (if ∀ x ∈ e, Sum.inr x ∉ J' then polyY * polyW ^ w e else 0) * ∑ p ∈ S, f p =
        ∑ p ∈ S2, f p := by
      rw [mul_sum, sum_image hinj2]
      refine sum_congr rfl fun p hp => ?_
      have hA : e ∉ p.1 := fun h => he (mem_powerset.mp (mem_product.mp (mem_filter.mp hp).1).1 h)
      have hB : e ∉ p.2 := fun h => he (mem_powerset.mp (mem_product.mp (mem_filter.mp hp).1).2 h)
      have hmon : (polyY * polyW ^ w e) * tupleMonomial w (p.1, p.2, ∅) =
          tupleMonomial w (p.1, insert e p.2, ∅) := by
        have h1 : tupleMonomial w (∅, {e}, ∅) = polyY * polyW ^ w e := by
          rw [tupleMonomial_eq_pow]
          simp [edgeWeight_singleton]
        rw [← h1, tupleMonomial_mul w (disjoint_empty_left _)
          (Finset.disjoint_singleton_left.mpr hB)
          (by simpa [Finset.disjoint_singleton_left] using ⟨hA, hB⟩) (disjoint_empty_left _)]
        simp
      dsimp only [f]
      by_cases hcond : ∀ x ∈ e, Sum.inr x ∉ J' <;>
        by_cases hp_cond :
          (∀ e' ∈ p.1, ∀ x ∈ e', Sum.inl x ∉ J') ∧ (∀ e' ∈ p.2, ∀ x ∈ e', Sum.inr x ∉ J')
      · have hall : (∀ e' ∈ p.1, ∀ x ∈ e', Sum.inl x ∉ J') ∧
            (∀ e' ∈ insert e p.2, ∀ x ∈ e', Sum.inr x ∉ J') :=
          ⟨hp_cond.1, fun e' he' => (mem_insert.mp he').elim (· ▸ hcond) (hp_cond.2 e')⟩
        split_ifs
        exact hmon
      · have hnot : ¬((∀ e' ∈ p.1, ∀ x ∈ e', Sum.inl x ∉ J') ∧
            (∀ e' ∈ insert e p.2, ∀ x ∈ e', Sum.inr x ∉ J')) := by
          intro ⟨h1, h2⟩
          exact hp_cond ⟨h1, fun e' he' => h2 e' (mem_insert_of_mem he')⟩
        split_ifs
        exact mul_zero _
      · have hnot : ¬((∀ e' ∈ p.1, ∀ x ∈ e', Sum.inl x ∉ J') ∧
            (∀ e' ∈ insert e p.2, ∀ x ∈ e', Sum.inr x ∉ J')) := by
          intro ⟨_, h2⟩
          exact hcond (h2 e (mem_insert_self e p.2))
        split_ifs
        exact zero_mul _
      · have hnot : ¬((∀ e' ∈ p.1, ∀ x ∈ e', Sum.inl x ∉ J') ∧
            (∀ e' ∈ insert e p.2, ∀ x ∈ e', Sum.inr x ∉ J')) := by
          intro ⟨_, h2⟩
          exact hcond (h2 e (mem_insert_self e p.2))
        split_ifs
        exact zero_mul _
    change backEdgeFactor w J' e * ∑ p ∈ S, f p = ∑ p ∈ S', f p
    rw [hS'_eq, sum_union hdisj012, sum_union hdisj12, ← hsum1, ← hsum2]
    unfold backEdgeFactor
    ring

/-- **Claim inside Lemma `lemma:pfromq`** (`main.tex:377-384`): expanding the vertex and back-edge
factors as a sum over eligible partial tuples in `E(v, tail(v))` and `{v}`. -/
theorem edgeFactor_eq_sum_dsj (T : EliminationForest G) (w : Sym2 V → ℕ)
    (v : V) {J Jv : Finset (V ⊕ V)}
    (hJ : J ⊆ doubleVerts (T.tailOpen v)) (hJv : Jv ⊆ doubleVerts {v}) :
    vertexFactor Jv * ∏ e ∈ T.backEdges v, backEdgeFactor w (J ∪ Jv) e =
      ∑ t ∈ tplOfEdges (T.backEdges v) {v},
        if IsDisjointFrom (J ∪ Jv) t then tupleMonomial w t else 0 := by
  classical
  rw [prod_backEdgeFactor_eq_sum w (J ∪ Jv) (T.backEdges v)]
  let S := ((T.backEdges v).powerset ×ˢ (T.backEdges v).powerset).filter
    (fun p => Disjoint p.1 p.2)
  let g : Finset (Sym2 V) × Finset (Sym2 V) → MvPolynomial (Fin 4) ℤ := fun p =>
    if (∀ e ∈ p.1, ∀ x ∈ e, Sum.inl x ∉ J ∪ Jv) ∧ (∀ e ∈ p.2, ∀ x ∈ e, Sum.inr x ∉ J ∪ Jv) then
      tupleMonomial w (p.1, p.2, ∅)
    else 0
  have hJv_disj : Disjoint (doubleVerts {v}) (J ∪ Jv) ↔ Jv = ∅ := by
    have hv_not : v ∉ T.tailOpen v := T.notMem_tailOpen_self v
    have hJ_disj : Disjoint (doubleVerts {v}) J :=
      (doubleVerts_disjoint (Finset.disjoint_singleton_left.mpr hv_not)).mono_right hJ
    rw [Finset.disjoint_union_right]
    constructor
    · intro ⟨_, h2⟩
      exact Finset.disjoint_iff_inter_eq_empty.mp h2 |> fun h => by
        rwa [inter_eq_right.mpr hJv] at h
    · rintro rfl
      exact ⟨hJ_disj, disjoint_empty_right _⟩
  let T0 := S.image fun p => (p.1, p.2, (∅ : Finset V))
  let T1 := S.image fun p => (p.1, p.2, ({v} : Finset V))
  have hT_eq : tplOfEdges (T.backEdges v) {v} = T0 ∪ T1 := by
    ext ⟨A, B, L⟩
    simp only [mem_tplOfEdges, T0, T1, S, mem_union, mem_image, mem_filter, mem_product,
      mem_powerset]
    constructor
    · rintro ⟨hA, hB, hL, hAB⟩
      rcases Finset.subset_singleton_iff.mp hL with rfl | rfl
      · exact Or.inl ⟨(A, B), ⟨⟨hA, hB⟩, hAB⟩, rfl⟩
      · exact Or.inr ⟨(A, B), ⟨⟨hA, hB⟩, hAB⟩, rfl⟩
    · rintro (⟨⟨A', B'⟩, ⟨⟨hA, hB⟩, hAB⟩, hEq⟩ | ⟨⟨A', B'⟩, ⟨⟨hA, hB⟩, hAB⟩, hEq⟩)
      · obtain ⟨rfl, hBL⟩ := Prod.mk.inj hEq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hBL
        exact ⟨hA, hB, empty_subset _, hAB⟩
      · obtain ⟨rfl, hBL⟩ := Prod.mk.inj hEq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hBL
        exact ⟨hA, hB, Subset.rfl, hAB⟩
  have hdisjT : Disjoint T0 T1 := by
    rw [Finset.disjoint_left]
    rintro ⟨A, B, L⟩ h0 h1
    obtain ⟨_, _, hEq0⟩ := mem_image.mp h0
    obtain ⟨_, _, hEq1⟩ := mem_image.mp h1
    have hL0 : L = ∅ := (Prod.mk.inj (Prod.mk.inj hEq0).2).2.symm
    have hL1 : L = {v} := (Prod.mk.inj (Prod.mk.inj hEq1).2).2.symm
    exact singleton_ne_empty v (hL1.symm.trans hL0)
  have hinj0 : Set.InjOn (fun p : Finset (Sym2 V) × Finset (Sym2 V) => (p.1, p.2, (∅ : Finset V)))
      S := fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
  have hinj1 : Set.InjOn (fun p : Finset (Sym2 V) × Finset (Sym2 V) => (p.1, p.2, ({v} : Finset V)))
      S := fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
  have hsum0 : ∑ p ∈ S, g p =
      ∑ t ∈ T0, if IsDisjointFrom (J ∪ Jv) t then tupleMonomial w t else 0 := by
    rw [sum_image hinj0]
    refine sum_congr rfl fun p _ => ?_
    simp [g, isDisjointFrom_iff]
  have hsum1 : (if Jv = ∅ then polyZ else 0) * ∑ p ∈ S, g p =
      ∑ t ∈ T1, if IsDisjointFrom (J ∪ Jv) t then tupleMonomial w t else 0 := by
    rw [mul_sum, sum_image hinj1]
    refine sum_congr rfl fun p _ => ?_
    have hmon : polyZ * tupleMonomial w (p.1, p.2, ∅) = tupleMonomial w (p.1, p.2, {v}) := by
      have hz : tupleMonomial w (∅, ∅, {v}) = polyZ := by
        rw [tupleMonomial_eq_pow]; simp [edgeWeight_empty]
      rw [← hz, tupleMonomial_mul w (disjoint_empty_left _) (disjoint_empty_left _)
        (by simp) (disjoint_empty_right _)]
      simp
    simp only [g, isDisjointFrom_iff, hJv_disj]
    by_cases hJv0 : Jv = ∅
    · simp only [hJv0, ↓reduceIte, and_true]
      split_ifs with hc
      · exact hmon
      · simp
    · simp [hJv0]
  rw [hT_eq, sum_union hdisjT, ← hsum0, ← hsum1]
  unfold vertexFactor
  change (1 + if Jv = ∅ then polyZ else 0) * ∑ p ∈ S, g p = _
  ring

/-- **Lemma `lemma:pfromq`** (`main.tex:365-371`): recurrence expressing `P_{(v)}(J)` via
`Q_{[v]}(J ∪ J_v)` over `J_v ⊆ {v, v + n}` and the back-edges `E(v, tail(v))`. -/
theorem polyP_eq_sum_polyQ (T : EliminationForest G) (w : Sym2 V → ℕ)
    (v : V) {J : Finset (V ⊕ V)} (hJ : J ⊆ doubleVerts (T.tailOpen v)) :
    polyP T w v J =
      ∑ Jv ∈ (doubleVerts {v}).powerset,
        MvPolynomial.C ((-1 : ℤ) ^ Jv.card) * polyQ T w v (J ∪ Jv) *
          vertexFactor Jv * ∏ e ∈ T.backEdges v, backEdgeFactor w (J ∪ Jv) e := by
  classical
  have hstep1 :
      ∑ Jv ∈ (doubleVerts {v}).powerset,
        MvPolynomial.C ((-1 : ℤ) ^ Jv.card) * polyQ T w v (J ∪ Jv) *
          vertexFactor Jv * ∏ e ∈ T.backEdges v, backEdgeFactor w (J ∪ Jv) e =
      ∑ Jv ∈ (doubleVerts {v}).powerset,
        MvPolynomial.C ((-1 : ℤ) ^ Jv.card) * polyQ T w v (J ∪ Jv) *
          ∑ th ∈ tplOfEdges (T.backEdges v) {v},
            if IsDisjointFrom (J ∪ Jv) th then tupleMonomial w th else 0 := by
    refine sum_congr rfl fun Jv hJv => ?_
    rw [mul_assoc _ (vertexFactor Jv), edgeFactor_eq_sum_dsj T w v hJ (mem_powerset.mp hJv)]
  rw [hstep1]
  have hEdisj : Disjoint (incidentEdges G (T.subtreeOpen v)) (T.backEdges v) :=
    T.disjoint_incidentEdges_subtreeOpen_backEdges v
  have hVdisj : Disjoint (T.subtreeOpen v) {v} :=
    Finset.disjoint_singleton_right.mpr (T.notMem_subtreeOpen_self v)
  have hback_no_sub : ∀ e ∈ T.backEdges v, ∀ x ∈ e, x ∉ T.subtreeOpen v := by
    intro e he x hxe hxsub
    rw [EliminationForest.mem_backEdges] at he
    obtain ⟨u, hu, rfl⟩ := he.2.2
    rcases Sym2.mem_iff.mp hxe with hxu | hxv
    · subst hxu
      exact Finset.disjoint_left.mp (T.disjoint_subtreeOpen_tailClosed v) hxsub
        (T.tailOpen_subset_tailClosed v hu)
    · subst hxv
      exact T.notMem_subtreeOpen_self x hxsub
  have hswap :
      (∑ Jv ∈ (doubleVerts {v}).powerset,
        MvPolynomial.C ((-1 : ℤ) ^ Jv.card) * polyQ T w v (J ∪ Jv) *
          (∑ th ∈ tplOfEdges (T.backEdges v) {v},
            if IsDisjointFrom (J ∪ Jv) th then tupleMonomial w th else 0)) =
      ∑ p ∈ tplOfEdges (incidentEdges G (T.subtreeOpen v)) (T.subtreeOpen v) ×ˢ
          tplOfEdges (T.backEdges v) {v},
        tupleMonomial w (p.1.1 ∪ p.2.1, p.1.2.1 ∪ p.2.2.1, p.1.2.2 ∪ p.2.2.2) *
          MvPolynomial.C (∑ K ∈ (doubleVerts (T.subtreeClosed v)).powerset,
            if IsDisjointFrom (J ∪ K) (p.1.1 ∪ p.2.1, p.1.2.1 ∪ p.2.2.1, p.1.2.2 ∪ p.2.2.2)
            then (-1 : ℤ) ^ K.card else 0) := by
    have hexpand : ∀ Jv ∈ (doubleVerts {v}).powerset,
        (MvPolynomial.C ((-1 : ℤ) ^ Jv.card) * polyQ T w v (J ∪ Jv) *
          (∑ th ∈ tplOfEdges (T.backEdges v) {v},
            if IsDisjointFrom (J ∪ Jv) th then tupleMonomial w th else 0)) =
        ∑ p ∈ tplOfEdges (incidentEdges G (T.subtreeOpen v)) (T.subtreeOpen v) ×ˢ
            tplOfEdges (T.backEdges v) {v},
          tupleMonomial w p.1 * tupleMonomial w p.2 *
            MvPolynomial.C (∑ K' ∈ (doubleVerts (T.subtreeOpen v)).powerset,
              if IsDisjointFrom (J ∪ Jv ∪ K') p.1 ∧ IsDisjointFrom (J ∪ Jv) p.2
              then (-1 : ℤ) ^ Jv.card * (-1 : ℤ) ^ K'.card else 0) := by
      intro Jv _
      unfold polyQ polyOfEdgesVerts
      rw [Finset.mul_sum (s := tplOfEdges (incidentEdges G (T.subtreeOpen v)) (T.subtreeOpen v)),
        sum_mul]
      simp_rw [mul_sum]
      rw [← sum_product']
      refine sum_congr rfl fun p _ => ?_
      split_ifs with hdsj2
      · simp only [hdsj2, and_true]
        have hpush : MvPolynomial.C ((-1 : ℤ) ^ Jv.card) *
            (tupleMonomial w p.1 * MvPolynomial.C (∑ K' ∈ (doubleVerts (T.subtreeOpen v)).powerset,
              if IsDisjointFrom (J ∪ Jv ∪ K') p.1 then (-1 : ℤ) ^ K'.card else 0)) *
            tupleMonomial w p.2 =
          tupleMonomial w p.1 * tupleMonomial w p.2 *
            (MvPolynomial.C ((-1 : ℤ) ^ Jv.card) *
              MvPolynomial.C (∑ K' ∈ (doubleVerts (T.subtreeOpen v)).powerset,
                if IsDisjointFrom (J ∪ Jv ∪ K') p.1 then (-1 : ℤ) ^ K'.card else 0)) := by ring
        rw [hpush]
        congr 1
        rw [← map_mul, Finset.mul_sum]
        congr 1
        refine sum_congr rfl fun K' _ => ?_
        split_ifs <;> simp
      · simp [hdsj2]
    rw [sum_congr rfl hexpand, sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_product, mem_tplOfEdges, mem_tplOfEdges] at hp
    obtain ⟨⟨hA1, hB1, hL1, _⟩, ⟨hA2, hB2, hL2, _⟩⟩ := hp
    rw [← mul_sum, ← map_sum]
    have hmon := tupleMonomial_mul w (hEdisj.mono hA1 hA2) (hEdisj.mono hB1 hB2)
      (hEdisj.mono (union_subset hA1 hB1) (union_subset hA2 hB2)) (hVdisj.mono hL1 hL2)
    rw [hmon]
    congr 2
    rw [← sum_product']
    have hsub_eq : T.subtreeClosed v = T.subtreeOpen v ∪ {v} := by
      rw [← T.insert_subtreeOpen v, Finset.union_comm, Finset.singleton_union]
    refine Finset.sum_bij (fun q _ => q.1 ∪ q.2) ?_ ?_ ?_ ?_
    · rintro ⟨Jv, K'⟩ hq
      rw [mem_product, mem_powerset, mem_powerset] at hq
      rw [mem_powerset, hsub_eq, doubleVerts_union,
        Finset.union_comm (doubleVerts (T.subtreeOpen v))]
      exact union_subset_union hq.1 hq.2
    · rintro ⟨Jv₁, K₁⟩ hq₁ ⟨Jv₂, K₂⟩ hq₂ heq
      rw [mem_product, mem_powerset, mem_powerset] at hq₁ hq₂
      obtain ⟨h1, h2⟩ := disjoint_union_eq_split (doubleVerts_disjoint hVdisj).symm
        hq₁.1 hq₁.2 hq₂.1 hq₂.2 heq
      exact Prod.ext h1 h2
    · intro K hK
      rw [mem_powerset, hsub_eq, doubleVerts_union,
        Finset.union_comm (doubleVerts (T.subtreeOpen v))] at hK
      refine ⟨(K ∩ doubleVerts {v}, K ∩ doubleVerts (T.subtreeOpen v)), ?_, ?_⟩
      · rw [mem_product, mem_powerset, mem_powerset]
        exact ⟨inter_subset_right, inter_subset_right⟩
      · exact inter_union_inter_eq_self hK
    · rintro ⟨Jv, K'⟩ hq
      rw [mem_product, mem_powerset, mem_powerset] at hq
      have hdisjJK : Disjoint Jv K' := (doubleVerts_disjoint hVdisj).symm.mono hq.1 hq.2
      have hiff : (IsDisjointFrom (J ∪ Jv ∪ K') p.1 ∧ IsDisjointFrom (J ∪ Jv) p.2) ↔
          IsDisjointFrom (J ∪ (Jv ∪ K')) (p.1.1 ∪ p.2.1, p.1.2.1 ∪ p.2.2.1, p.1.2.2 ∪ p.2.2.2) := by
        rw [← Finset.union_assoc J Jv K']
        simp only [isDisjointFrom_iff, mem_union, not_or, doubleVerts_union]
        constructor
        · rintro ⟨⟨ha1, hb1, hl1⟩, ⟨ha2, hb2, hl2⟩⟩
          refine ⟨fun e he x hxe => ?_, fun e he x hxe => ?_, ?_⟩
          · rcases he with he1 | he2
            · exact ha1 e he1 x hxe
            · have hnoK' : Sum.inl x ∉ K' := fun hk =>
                hback_no_sub e (hA2 he2) x hxe (mem_doubleVerts_inl.mp (hq.2 hk))
              have h2 := ha2 e he2 x hxe
              tauto
          · rcases he with he1 | he2
            · exact hb1 e he1 x hxe
            · have hnoK' : Sum.inr x ∉ K' := fun hk =>
                hback_no_sub e (hB2 he2) x hxe (mem_doubleVerts_inr.mp (hq.2 hk))
              have h2 := hb2 e he2 x hxe
              tauto
          · rw [Finset.disjoint_left]
            intro x hx hxI
            rcases mem_union.mp hx with hx1 | hx2
            · exact Finset.disjoint_left.mp hl1 hx1 hxI
            · rcases mem_union.mp hxI with hxJJv | hxK'
              · exact Finset.disjoint_left.mp hl2 hx2 hxJJv
              · exact Finset.disjoint_left.mp (doubleVerts_disjoint hVdisj) (hq.2 hxK')
                  (by
                    cases x with
                    | inl y => exact mem_doubleVerts_inl.mpr (hL2 (mem_doubleVerts_inl.mp hx2))
                    | inr y => exact mem_doubleVerts_inr.mpr (hL2 (mem_doubleVerts_inr.mp hx2)))
        · rintro ⟨ha, hb, hl⟩
          refine ⟨⟨fun e he x hxe => ha e (Or.inl he) x hxe,
            fun e he x hxe => hb e (Or.inl he) x hxe,
            hl.mono subset_union_left Subset.rfl⟩,
            ⟨fun e he x hxe => (ha e (Or.inr he) x hxe).1,
            fun e he x hxe => (hb e (Or.inr he) x hxe).1,
            hl.mono subset_union_right subset_union_left⟩⟩
      dsimp only
      rw [card_union_of_disjoint hdisjJK, pow_add]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · rfl
  rw [hswap]
  unfold polyP polyOfEdgesVerts
  have hsub_eq : T.subtreeClosed v = T.subtreeOpen v ∪ {v} := by
    rw [← T.insert_subtreeOpen v, Finset.union_comm, Finset.singleton_union]
  have hedge_eq : incidentEdges G (T.subtreeClosed v) =
      incidentEdges G (T.subtreeOpen v) ∪ T.backEdges v :=
    T.incidentEdges_subtreeClosed_eq_union v
  refine (Finset.sum_bij (fun p _ => (p.1.1 ∪ p.2.1, p.1.2.1 ∪ p.2.2.1, p.1.2.2 ∪ p.2.2.2))
    ?_ ?_ ?_ ?_).symm
  · rintro ⟨⟨A₁, B₁, L₁⟩, ⟨A₂, B₂, L₂⟩⟩ hp
    rw [mem_product, mem_tplOfEdges, mem_tplOfEdges] at hp
    obtain ⟨⟨hA1, hB1, hL1, hd1⟩, ⟨hA2, hB2, hL2, hd2⟩⟩ := hp
    rw [mem_tplOfEdges, hedge_eq, hsub_eq]
    refine ⟨union_subset_union hA1 hA2, union_subset_union hB1 hB2, union_subset_union hL1 hL2, ?_⟩
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hd1, hEdisj.mono hA1 hB2⟩, ⟨hEdisj.symm.mono hA2 hB1, hd2⟩⟩
  · rintro ⟨⟨A₁, B₁, L₁⟩, ⟨A₂, B₂, L₂⟩⟩ hp ⟨⟨A₁', B₁', L₁'⟩, ⟨A₂', B₂', L₂'⟩⟩ hp' heq
    rw [mem_product, mem_tplOfEdges, mem_tplOfEdges] at hp hp'
    obtain ⟨hAeq, hBLeq⟩ := Prod.mk.inj heq
    obtain ⟨hBeq, hLeq⟩ := Prod.mk.inj hBLeq
    obtain ⟨hA1, hA2⟩ := disjoint_union_eq_split hEdisj hp.1.1 hp.2.1 hp'.1.1 hp'.2.1 hAeq
    obtain ⟨hB1, hB2⟩ := disjoint_union_eq_split hEdisj hp.1.2.1 hp.2.2.1 hp'.1.2.1 hp'.2.2.1 hBeq
    obtain ⟨hL1, hL2⟩ :=
      disjoint_union_eq_split hVdisj hp.1.2.2.1 hp.2.2.2.1 hp'.1.2.2.1 hp'.2.2.2.1 hLeq
    exact Prod.ext (Prod.ext hA1 (Prod.ext hB1 hL1)) (Prod.ext hA2 (Prod.ext hB2 hL2))
  · rintro ⟨A, B, L⟩ ht
    rw [mem_tplOfEdges, hedge_eq, hsub_eq] at ht
    obtain ⟨hA, hB, hL, hd⟩ := ht
    refine ⟨((A ∩ incidentEdges G (T.subtreeOpen v), B ∩ incidentEdges G (T.subtreeOpen v),
        L ∩ T.subtreeOpen v),
      (A ∩ T.backEdges v, B ∩ T.backEdges v, L ∩ {v})), ?_, ?_⟩
    · rw [mem_product, mem_tplOfEdges, mem_tplOfEdges]
      exact ⟨⟨inter_subset_right, inter_subset_right, inter_subset_right,
          hd.mono inter_subset_left inter_subset_left⟩,
        ⟨inter_subset_right, inter_subset_right, inter_subset_right,
          hd.mono inter_subset_left inter_subset_left⟩⟩
    · exact Prod.ext (inter_union_inter_eq_self hA)
        (Prod.ext (inter_union_inter_eq_self hB) (inter_union_inter_eq_self hL))
  · intro _ _; rfl

end PRecurrence

/-! ### Extracting `|ℳ_{W, ℓ}|` and coefficient magnitude bounds -/

section Extraction

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Extracting the `(ℓ/2, ℓ/2, n - ℓ, W)` coefficient of `polyOfEdgesVerts w G.edgeFinset univ ∅`
yields `|ℳ_{W, ℓ}|`. -/
theorem coeff_polyOfEdgesVerts_univ_eq_card_consistentMatchingPairs
    (w : Sym2 V → ℕ) (W ℓ : ℕ) (hℓ_even : Even ℓ) (hℓ_le : ℓ ≤ Fintype.card V) :
    (polyOfEdgesVerts w G.edgeFinset Finset.univ ∅).coeff
        (monomialExp (ℓ / 2) (ℓ / 2) (Fintype.card V - ℓ) W) =
      ((consistentMatchingPairs G w W ℓ).card : ℤ) := by
  classical
  rcases hℓ_even with ⟨k, rfl⟩
  have h2k : (k + k) / 2 = k := by omega
  rw [h2k]
  unfold polyOfEdgesVerts
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ t ∈ tplOfEdges G.edgeFinset (Finset.univ : Finset V),
      (tupleMonomial w t * MvPolynomial.C (∑ K ∈ (doubleVerts (Finset.univ : Finset V)).powerset,
          if IsDisjointFrom (∅ ∪ K) t then (-1 : ℤ) ^ K.card else 0)).coeff
        (monomialExp k k (Fintype.card V - (k + k)) W) =
      if t ∈ groundTriples G w W (k + k) then
        ∑ I : Finset (V ⊕ V), if IsDisjointFrom I t then (-1 : ℤ) ^ I.card else 0
      else 0 := by
    intro t ht
    unfold tupleMonomial
    rw [mul_comm, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
      doubleVerts_univ]
    have hpow_univ : (Finset.univ : Finset (V ⊕ V)).powerset = Finset.univ := by
      ext I; simp
    rw [hpow_univ]
    simp only [Finset.empty_union]
    have hcond : monomialExp t.1.card t.2.1.card t.2.2.card (edgeWeight w (t.1 ∪ t.2.1)) =
        monomialExp k k (Fintype.card V - (k + k)) W ↔ t ∈ groundTriples G w W (k + k) := by
      rw [mem_tplOfEdges] at ht
      rw [mem_groundTriples]
      constructor
      · intro h
        obtain ⟨h1, h2, h3, h4⟩ := monomialExp_inj h
        exact ⟨ht.1, ht.2.1, by omega, by omega, ht.2.2.2, h4, h3⟩
      · intro h
        have hc1 : t.1.card = k := by omega
        have hc2 : t.2.1.card = k := by omega
        rw [hc1, hc2, h.2.2.2.2.2.1, h.2.2.2.2.2.2]
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (hcond.mp h1))
    · exact False.elim (h1 (hcond.mpr h2))
    · rfl
  rw [sum_congr rfl hterm, ← sum_filter]
  have hfilt : (tplOfEdges G.edgeFinset (Finset.univ : Finset V)).filter
      (fun t => t ∈ groundTriples G w W (k + k)) = groundTriples G w W (k + k) := by
    ext t
    simp only [mem_filter, mem_tplOfEdges, mem_groundTriples, subset_univ, true_and,
      and_iff_right_iff_imp]
    intro h
    exact ⟨h.1, h.2.1, h.2.2.2.2.1⟩
  rw [hfilt, sum_comm, card_consistentMatchingPairs_eq_ie_sum G w W (k + k) hℓ_le]
  refine sum_congr rfl fun I _ => ?_
  have hcard_eq : interComplReqs G w W (k + k) I =
      (groundTriples G w W (k + k)).filter fun t => ∀ i ∈ I, ¬reqSatisfied t i := by
    ext t
    simp [mem_interComplReqs]
  rw [hcard_eq, card_filter, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (isDisjointFrom_iff_forall_not_reqSatisfied.mp h1) h2
  · exact absurd (isDisjointFrom_iff_forall_not_reqSatisfied.mpr h2) h1
  · simp

/-- **Forest generalization of Lemma `lemma:wdpmfrompremptyset`**: for any elimination forest `T`
of `G`, the `(ℓ/2, ℓ/2, n - ℓ, W)` coefficient of `∏_{r ∈ roots(T)} P_{(r)}(∅)` equals
`|ℳ_{W, ℓ}|`. -/
theorem coeff_prod_polyP_roots_eq_card_consistentMatchingPairs (T : EliminationForest G)
    (w : Sym2 V → ℕ) (W ℓ : ℕ) (hℓ_even : Even ℓ) (hℓ_le : ℓ ≤ Fintype.card V) :
    (∏ r ∈ T.roots, polyP T w r ∅).coeff
        (monomialExp (ℓ / 2) (ℓ / 2) (Fintype.card V - ℓ) W) =
      ((consistentMatchingPairs G w W ℓ).card : ℤ) := by
  rw [prod_polyP_roots_eq T w]
  exact coeff_polyOfEdgesVerts_univ_eq_card_consistentMatchingPairs w W ℓ hℓ_even hℓ_le

/-- **Lemma `lemma:wdpmfrompremptyset`** (`main.tex:497-500`): for an elimination tree `T` of `G`
with root `r`, the `(ℓ/2, ℓ/2, n - ℓ, W)` coefficient of `P_{(r)}(∅)` equals `|ℳ_{W, ℓ}|`. -/
theorem coeff_polyP_root_eq_card_consistentMatchingPairs (T : EliminationForest G)
    {r : V} (hT : T.IsEliminationTree r) (w : Sym2 V → ℕ) (W ℓ : ℕ)
    (hℓ_even : Even ℓ) (hℓ_le : ℓ ≤ Fintype.card V) :
    (polyP T w r ∅).coeff (monomialExp (ℓ / 2) (ℓ / 2) (Fintype.card V - ℓ) W) =
      ((consistentMatchingPairs G w W ℓ).card : ℤ) := by
  have h := coeff_prod_polyP_roots_eq_card_consistentMatchingPairs T w W ℓ hℓ_even hℓ_le
  rwa [T.roots_eq_singleton_of_isEliminationTree hT, prod_singleton] at h

private theorem natAbs_sum_le {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ a ∈ s, f a).natAbs ≤ ∑ a ∈ s, (f a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

omit [Fintype V] in
/-- **Coefficient magnitude bound** (`main.tex:597`): every coefficient of `polyOfEdgesVerts`
(hence every coefficient of `P_{(v)}(J)` and `Q_{[v]}(J')`) has absolute value at most
`2 ^ (2 * |E₀| + 3 * |W|)`. -/
theorem natAbs_coeff_polyOfEdgesVerts_le (w : Sym2 V → ℕ)
    (E₀ : Finset (Sym2 V)) (W : Finset V) (J : Finset (V ⊕ V)) (d : Fin 4 →₀ ℕ) :
    ((polyOfEdgesVerts w E₀ W J).coeff d).natAbs ≤
      2 ^ (2 * E₀.card + 3 * W.card) := by
  have hterm_le : ∀ t ∈ tplOfEdges E₀ W,
      ((tupleMonomial w t *
        MvPolynomial.C (∑ K ∈ (doubleVerts W).powerset,
          if IsDisjointFrom (J ∪ K) t then (-1 : ℤ) ^ K.card else 0)).coeff d).natAbs ≤
        2 ^ (2 * W.card) := by
    intro t _
    unfold tupleMonomial
    rw [mul_comm, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    split_ifs
    · calc (∑ K ∈ (doubleVerts W).powerset,
              if IsDisjointFrom (J ∪ K) t then (-1 : ℤ) ^ K.card else 0).natAbs
          ≤ ∑ K ∈ (doubleVerts W).powerset,
              (if IsDisjointFrom (J ∪ K) t then (-1 : ℤ) ^ K.card else 0).natAbs :=
            natAbs_sum_le _ _
        _ ≤ ∑ _K ∈ (doubleVerts W).powerset, 1 := by
            refine sum_le_sum fun K _ => ?_
            split_ifs <;> simp
        _ = (doubleVerts W).powerset.card := by simp
        _ = 2 ^ (2 * W.card) := by rw [card_powerset, card_doubleVerts]
    · simp
  have htpl_le : (tplOfEdges E₀ W).card ≤ 2 ^ E₀.card * (2 ^ E₀.card * 2 ^ W.card) := by
    calc (tplOfEdges E₀ W).card
        ≤ (E₀.powerset ×ˢ (E₀.powerset ×ˢ W.powerset)).card := card_filter_le _ _
      _ = 2 ^ E₀.card * (2 ^ E₀.card * 2 ^ W.card) := by
          simp only [card_product, card_powerset]
  have hsum_le : ((polyOfEdgesVerts w E₀ W J).coeff d).natAbs ≤
      ∑ t ∈ tplOfEdges E₀ W,
        ((tupleMonomial w t *
          MvPolynomial.C (∑ K ∈ (doubleVerts W).powerset,
            if IsDisjointFrom (J ∪ K) t then (-1 : ℤ) ^ K.card else 0)).coeff d).natAbs := by
    unfold polyOfEdgesVerts
    rw [MvPolynomial.coeff_sum]
    exact natAbs_sum_le _ _
  calc ((polyOfEdgesVerts w E₀ W J).coeff d).natAbs
      ≤ ∑ _t ∈ tplOfEdges E₀ W, 2 ^ (2 * W.card) := hsum_le.trans (sum_le_sum hterm_le)
    _ = (tplOfEdges E₀ W).card * 2 ^ (2 * W.card) := by simp
    _ ≤ (2 ^ E₀.card * (2 ^ E₀.card * 2 ^ W.card)) * 2 ^ (2 * W.card) :=
        Nat.mul_le_mul_right _ htpl_le
    _ = 2 ^ (2 * E₀.card + 3 * W.card) := by
        rw [show 2 * E₀.card + 3 * W.card = E₀.card + E₀.card + W.card + 2 * W.card by omega]
        simp only [pow_add]
        ring

/-- Every coefficient of `P_{(v)}(J)` has absolute value at most `2 ^ (2 * |E| + 3 * n)`. -/
theorem natAbs_coeff_polyP_le (T : EliminationForest G) (w : Sym2 V → ℕ)
    (v : V) (J : Finset (V ⊕ V)) (d : Fin 4 →₀ ℕ) :
    ((polyP T w v J).coeff d).natAbs ≤
      2 ^ (2 * G.edgeFinset.card + 3 * Fintype.card V) := by
  refine (natAbs_coeff_polyOfEdgesVerts_le w _ _ J d).trans ?_
  refine Nat.pow_le_pow_right (by omega) ?_
  have hE : (incidentEdges G (T.subtreeClosed v)).card ≤ G.edgeFinset.card :=
    card_le_card (incidentEdges_subset_edgeFinset G _)
  have hV : (T.subtreeClosed v).card ≤ Fintype.card V := card_le_univ _
  omega

end Extraction

end Papers.arxiv_2603_24492
