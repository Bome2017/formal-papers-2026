module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congyi Luo, "A proof of the
   Athanasiadis-Chapoton ordinal-sum conjecture", arXiv:2609.28507v1,
   https://arxiv.org/abs/2609.28507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePolytope.SimplicialEhrhart
public import Mathlib.Order.Sigma
public import Papers.arxiv_2609_28507.SingleClassSimplex

/-!
# Ordinal-Sum Order Theory, Quotient Decomposition, and Combinatorial Statistics

This module formalizes the order-theoretic, Ehrhart-rationality, quotient-poset, and combinatorial
statistic foundations of Congyi Luo, *"A proof of the Athanasiadis–Chapoton ordinal-sum
conjecture"* (`arXiv:2609.28507v1`), under standard Lean axioms:
1. General Ehrhart rationality, degree bounds, coefficient integrality, and
   $\mathrm{Vol}_{\mathbb{Z}}(\mathcal{R}_\tau^\vee) = h^*(\mathcal{R}_\tau^\vee; 1)$ for finite
   polar preorder polytopes.
2. Canonical order isomorphisms (`≃o`) for binary (`⊕ₗ`) and iterated (`Σₗ`) ordinal sums: empty
   unit laws, associativity, congruence, opposite-order reversal, `Fin` peeling, and finite linear
   reindexing to `Fin |ι|`.
3. Total-quotient decomposition $E \simeq_o \Sigma^{\mathrm{lex}}_{c} E_c$ into single-class fibers
   `EquivClassFiber E c` over `Antisymmetrization E (· ≤ ·)`, with fiber $h^*$-polynomials and
   opposite-preorder invariance.
4. The word model $\mathcal{W} = \prod_j \{0, \dots, d_j\}$ and statistic $\mathrm{stat}(w) =
   \sum_j w_j$ for totally ordered equivalence classes, with generating-function factorization,
   disjoint-union splitting, complement involution, and coordinate reindexing.

## Main declarations

- `Papers.arxiv_2609_28507.hasEhrhartRationalSeries_polarPreorderPolytope`,
  `Papers.arxiv_2609_28507.one_sub_X_pow_mul_ehrhartSeries_polarPreorderPolytope`,
  `Papers.arxiv_2609_28507.normalizedVolume_polarPreorderPolytope_eq_eval_one`: Ehrhart rationality
  and normalized volume formula for finite polar preorder polytopes.
- `Papers.arxiv_2609_28507.sumLexEmptyLeftOrderIso`,
  `Papers.arxiv_2609_28507.sumLexEmptyRightOrderIso`,
  `Papers.arxiv_2609_28507.sumLexAssocOrderIso`, `Papers.arxiv_2609_28507.sumLexCongrOrderIso`,
  `Papers.arxiv_2609_28507.orderDualSumLexOrderIso`,
  `Papers.arxiv_2609_28507.orderDualSigmaLexOrderIso`,
  `Papers.arxiv_2609_28507.sigmaLexCongrOrderIso`,
  `Papers.arxiv_2609_28507.sigmaLexFinSuccOrderIso`,
  `Papers.arxiv_2609_28507.sigmaLexLinearOrderIsoFin`: binary and iterated ordinal-sum order
  isomorphisms.
- `Papers.arxiv_2609_28507.antisymmetrizationLinearOrder`,
  `Papers.arxiv_2609_28507.EquivClassFiber`,
  `Papers.arxiv_2609_28507.hStarPoly_polarPreorderPolytope_equivClassFiber`,
  `Papers.arxiv_2609_28507.totalQuotientSigmaLexOrderIso`: quotient linear order, single-class
  fibers, and lexicographic decomposition.
- `Papers.arxiv_2609_28507.TotalQuotientWord`, `Papers.arxiv_2609_28507.totalQuotientStat`,
  `Papers.arxiv_2609_28507.sum_X_pow_totalQuotientStat`,
  `Papers.arxiv_2609_28507.totalQuotientWordSumEquiv`,
  `Papers.arxiv_2609_28507.totalQuotientComplement`: combinatorial statistic model.

## Source correspondence

- `sections/introduction.tex` (`arXiv:2609.28507v1`,
  `\label{ehrdefinition}`): `hasEhrhartRationalSeries_polarPreorderPolytope`,
  `Papers.arxiv_2609_28507.one_sub_X_pow_mul_ehrhartSeries_polarPreorderPolytope`,
  `Papers.arxiv_2609_28507.natDegree_hStarPoly_polarPreorderPolytope_le`,
  `Papers.arxiv_2609_28507.exists_int_coeff_hStarPoly_polarPreorderPolytope`
- `sections/consequences.tex` (`arXiv:2609.28507v1`,
  `\label{sec:consequences}`):
  `Papers.arxiv_2609_28507.normalizedVolume_polarPreorderPolytope_eq_eval_one`,
  `Papers.arxiv_2609_28507.normalizedVolume_polarPreorderPolytope_congr`,
  `Papers.arxiv_2609_28507.sumLexEmptyLeftOrderIso`,
  `Papers.arxiv_2609_28507.sumLexEmptyRightOrderIso`,
  `Papers.arxiv_2609_28507.sumLexAssocOrderIso`, `Papers.arxiv_2609_28507.sumLexCongrOrderIso`,
  `Papers.arxiv_2609_28507.sigmaLexCongrOrderIso`,
  `Papers.arxiv_2609_28507.sigmaLexFinZeroIsEmpty`,
  `Papers.arxiv_2609_28507.sigmaLexFinOneOrderIso`,
  `Papers.arxiv_2609_28507.sigmaLexFinSuccOrderIso`,
  `Papers.arxiv_2609_28507.sigmaLexLinearOrderIsoFin`
- `sections/equivalence.tex` (`arXiv:2609.28507v1`,
  `\label{app:equivalence}`): `Papers.arxiv_2609_28507.antisymmetrizationLinearOrder`,
  `Papers.arxiv_2609_28507.EquivClassFiber`, `Papers.arxiv_2609_28507.forall_le_equivClassFiber`,
  `Papers.arxiv_2609_28507.hStarPoly_polarPreorderPolytope_equivClassFiber`,
  `Papers.arxiv_2609_28507.hStarPoly_polarPreorderPolytope_equivClassFiber_fintype`,
  `Papers.arxiv_2609_28507.totalQuotientSigmaLexOrderIso`
- `sections/discussion.tex` (`arXiv:2609.28507v1`,
  `\label{sec:discussion}`): `Papers.arxiv_2609_28507.orderDualSumLexOrderIso`,
  `Papers.arxiv_2609_28507.orderDualSigmaLexOrderIso`,
  `Papers.arxiv_2609_28507.polarPreorderOppositeConjectureFor_equivClassFiber`,
  `Papers.arxiv_2609_28507.TotalQuotientWord`, `Papers.arxiv_2609_28507.totalQuotientStat`,
  `Papers.arxiv_2609_28507.sum_X_pow_totalQuotientStat`,
  `Papers.arxiv_2609_28507.totalQuotientWordSumEquiv`,
  `Papers.arxiv_2609_28507.totalQuotientStat_sumEquiv`,
  `Papers.arxiv_2609_28507.totalQuotientComplement`,
  `Papers.arxiv_2609_28507.totalQuotientStat_complement_add`
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2609_28507

open Order LatticePolytope

/-! ### Ehrhart rationality and normalized volume of polar preorder polytopes -/

section PolarPreorderEhrhart

/-- Ehrhart's rationality theorem for polar preorder polytopes: for every finite preorder `E`,
`Order.polarPreorderPolytope E` satisfies `LatticePolytope.HasEhrhartRationalSeries`. -/
theorem hasEhrhartRationalSeries_polarPreorderPolytope (E : Type*) [Preorder E] [Finite E] :
    LatticePolytope.HasEhrhartRationalSeries (polarPreorderPolytope E) := by
  have := Fintype.ofFinite E
  rw [polarPreorderPolytope_eq_convexHull_intCast E, ← LatticePolytope.latticePolytope_def]
  exact LatticePolytope.hasEhrhartRationalSeries_latticePolytope
    (polarPreorderIntGenerators_nonempty E)

/-- Formal Ehrhart series identity for any finite preorder `E`:
$(1 - X)^{|E| + 1} \mathrm{Ehr}_{\mathcal{R}_\tau^\vee}(X) = h^*(\mathcal{R}_\tau^\vee; X)$ in
$\mathbb{R}\llbracket X \rrbracket$. -/
theorem one_sub_X_pow_mul_ehrhartSeries_polarPreorderPolytope (E : Type*) [Preorder E] [Fintype E] :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (Fintype.card E + 1) *
      LatticePolytope.ehrhartSeries (polarPreorderPolytope E) =
    (LatticePolytope.hStarPoly (polarPreorderPolytope E) : PowerSeries ℝ) := by
  rw [← affineDim_polarPreorderPolytope E]
  exact LatticePolytope.hasEhrhartRationalSeries_iff.mp
    (hasEhrhartRationalSeries_polarPreorderPolytope E)

/-- The intrinsic $h^*$-polynomial of `Order.polarPreorderPolytope E` has degree at most $|E|$. -/
theorem natDegree_hStarPoly_polarPreorderPolytope_le (E : Type*) [Preorder E] [Fintype E] :
    (LatticePolytope.hStarPoly (polarPreorderPolytope E)).natDegree ≤ Fintype.card E :=
  (LatticePolytope.natDegree_hStarPoly_le (polarPreorderPolytope E)).trans_eq
    (affineDim_polarPreorderPolytope E)

/-- Every coefficient of $h^*(\mathcal{R}_\tau^\vee; X)$ is an integer. -/
theorem exists_int_coeff_hStarPoly_polarPreorderPolytope (E : Type*) [Preorder E] (j : ℕ) :
    ∃ c : ℤ, (LatticePolytope.hStarPoly (polarPreorderPolytope E)).coeff j = (c : ℝ) :=
  LatticePolytope.exists_int_coeff_hStarPoly (polarPreorderPolytope E) j

/-- Constant term of $h^*(\mathcal{R}_\tau^\vee; X)$: $h^*(\mathcal{R}_\tau^\vee; 0) = 1$ for every
preorder `E`. -/
@[simp] theorem eval_zero_hStarPoly_polarPreorderPolytope (E : Type*) [Preorder E] :
    (LatticePolytope.hStarPoly (polarPreorderPolytope E)).eval 0 = 1 := by
  rw [LatticePolytope.hStarPoly_def]
  exact LatticePolytope.eval_zero_hStarPolyAt _ (polarPreorderPolytope_nonempty E)

/-- For every finite preorder `E`, there exists a polynomial $p \in \mathbb{R}[X]$ of degree at most
$|E|$ agreeing with $\mathrm{ehr}_{\mathcal{R}_\tau^\vee}(m)$ at every $m \in \mathbb{N}$. -/
theorem exists_ehrhartPoly_polarPreorderPolytope (E : Type*) [Preorder E] [Fintype E] :
    ∃ p : ℝ[X], p.natDegree ≤ Fintype.card E ∧
      ∀ m : ℕ, (LatticePolytope.ehrCount (polarPreorderPolytope E) m : ℝ) = p.eval (m : ℝ) := by
  rw [← affineDim_polarPreorderPolytope E]
  exact LatticePolytope.hasEhrhartRationalSeries_iff_exists_poly.mp
    (hasEhrhartRationalSeries_polarPreorderPolytope E)

/-- Normalized volume formula for polar preorder polytopes: for every finite preorder `E`,
$\mathrm{Vol}_{\mathbb{Z}}(\mathcal{R}_\tau^\vee) = h^*(\mathcal{R}_\tau^\vee; 1)$. -/
theorem normalizedVolume_polarPreorderPolytope_eq_eval_one (E : Type*) [Preorder E] [Fintype E] :
    LatticePolytope.normalizedVolume (polarPreorderPolytope E) =
      (LatticePolytope.hStarPoly (polarPreorderPolytope E)).eval 1 :=
  LatticePolytope.normalizedVolume_eq_eval_one_hStarPoly
    (isCompact_polarPreorderPolytope E)
    (convex_polarPreorderPolytope E)
    (hasEhrhartRationalSeries_polarPreorderPolytope E)
    (affineDim_polarPreorderPolytope E)

/-- The normalized volume of `Order.polarPreorderPolytope E` is strictly positive for every finite
preorder `E` (including the empty preorder, where it equals $1$). -/
theorem normalizedVolume_polarPreorderPolytope_pos (E : Type*) [Preorder E] [Fintype E] :
    0 < LatticePolytope.normalizedVolume (polarPreorderPolytope E) :=
  (LatticePolytope.normalizedVolume_pos_iff_affineDim_eq_card
    (polarPreorderPolytope_nonempty E) (isBounded_polarPreorderPolytope E)
    (convex_polarPreorderPolytope E)).mpr (affineDim_polarPreorderPolytope E)

/-- Preorder isomorphisms preserve the normalized lattice volume of polar preorder polytopes. -/
theorem normalizedVolume_polarPreorderPolytope_congr {E₁ E₂ : Type*} [Preorder E₁] [Preorder E₂]
    [Fintype E₁] [Fintype E₂] (e : E₁ ≃o E₂) :
    LatticePolytope.normalizedVolume (polarPreorderPolytope E₁) =
      LatticePolytope.normalizedVolume (polarPreorderPolytope E₂) := by
  rw [normalizedVolume_polarPreorderPolytope_eq_eval_one E₁,
    normalizedVolume_polarPreorderPolytope_eq_eval_one E₂,
    hStarPoly_polarPreorderPolytope_congr e]

/-- For an empty preorder `E`, the normalized volume of `Order.polarPreorderPolytope E` is $1$. -/
theorem normalizedVolume_polarPreorderPolytope_of_isEmpty (E : Type*) [Preorder E]
    [Fintype E] [IsEmpty E] :
    LatticePolytope.normalizedVolume (polarPreorderPolytope E) = 1 := by
  rw [normalizedVolume_polarPreorderPolytope_eq_eval_one E,
    hStarPoly_polarPreorderPolytope_of_isEmpty E, Polynomial.eval_one]

/-- On a one-element preorder `E` (`Unique E`), `Order.polarPreorderPolytope E` has normalized
volume $2$. -/
theorem normalizedVolume_polarPreorderPolytope_of_unique (E : Type*) [Preorder E] [Fintype E]
    [Unique E] : LatticePolytope.normalizedVolume (polarPreorderPolytope E) = 2 := by
  rw [normalizedVolume_polarPreorderPolytope_eq_eval_one E,
    hStarPoly_polarPreorderPolytope_of_unique E]
  norm_num

end PolarPreorderEhrhart

/-! ### Binary and iterated ordinal-sum (`⊕ₗ` and `Σₗ`) order isomorphisms -/

section OrdinalSumOrderIso

/-- Left empty-summand unit law for binary ordinal sums: when `A` is empty, `(A ⊕ₗ B) ≃o B`. -/
def sumLexEmptyLeftOrderIso (A B : Type*) [LE A] [LE B] [IsEmpty A] : (A ⊕ₗ B) ≃o B where
  toEquiv := ofLex.trans ((Equiv.sumComm A B).trans (Equiv.sumEmpty B A))
  map_rel_iff' := @fun x y ↦ by
    cases x with | h sx =>
    cases y with | h sy =>
    rcases sx with a | b₁
    · exact isEmptyElim a
    · rcases sy with a | b₂
      · exact isEmptyElim a
      · exact Sum.Lex.inr_le_inr_iff.symm

@[simp] theorem sumLexEmptyLeftOrderIso_apply_inr (A B : Type*) [LE A] [LE B] [IsEmpty A] (b : B) :
    sumLexEmptyLeftOrderIso A B (toLex (Sum.inr b)) = b := rfl

@[simp] theorem sumLexEmptyLeftOrderIso_symm_apply (A B : Type*) [LE A] [LE B] [IsEmpty A] (b : B) :
    (sumLexEmptyLeftOrderIso A B).symm b = toLex (Sum.inr b) := rfl

/-- Right empty-summand unit law for binary ordinal sums: when `B` is empty, `(A ⊕ₗ B) ≃o A`. -/
def sumLexEmptyRightOrderIso (A B : Type*) [LE A] [LE B] [IsEmpty B] : (A ⊕ₗ B) ≃o A where
  toEquiv := ofLex.trans (Equiv.sumEmpty A B)
  map_rel_iff' := @fun x y ↦ by
    cases x with | h sx =>
    cases y with | h sy =>
    rcases sx with a₁ | b
    · rcases sy with a₂ | b
      · exact Sum.Lex.inl_le_inl_iff.symm
      · exact isEmptyElim b
    · exact isEmptyElim b

@[simp] theorem sumLexEmptyRightOrderIso_apply_inl (A B : Type*) [LE A] [LE B] [IsEmpty B] (a : A) :
    sumLexEmptyRightOrderIso A B (toLex (Sum.inl a)) = a := rfl

@[simp] theorem sumLexEmptyRightOrderIso_symm_apply (A B : Type*) [LE A] [LE B] [IsEmpty B]
    (a : A) : (sumLexEmptyRightOrderIso A B).symm a = toLex (Sum.inl a) := rfl

/-- Associativity order isomorphism for binary ordinal sums:
`((A ⊕ₗ B) ⊕ₗ C) ≃o (A ⊕ₗ (B ⊕ₗ C))`. -/
def sumLexAssocOrderIso (A B C : Type*) [LE A] [LE B] [LE C] :
    ((A ⊕ₗ B) ⊕ₗ C) ≃o (A ⊕ₗ (B ⊕ₗ C)) where
  toFun x :=
    match ofLex x with
    | Sum.inl ab =>
      match ofLex ab with
      | Sum.inl a => toLex (Sum.inl a)
      | Sum.inr b => toLex (Sum.inr (toLex (Sum.inl b)))
    | Sum.inr c => toLex (Sum.inr (toLex (Sum.inr c)))
  invFun y :=
    match ofLex y with
    | Sum.inl a => toLex (Sum.inl (toLex (Sum.inl a)))
    | Sum.inr bc =>
      match ofLex bc with
      | Sum.inl b => toLex (Sum.inl (toLex (Sum.inr b)))
      | Sum.inr c => toLex (Sum.inr c)
  left_inv x := by
    cases x with | h sx =>
    rcases sx with ab | c
    · cases ab with | h sab => rcases sab with a | b <;> rfl
    · rfl
  right_inv y := by
    cases y with | h sy =>
    rcases sy with a | bc
    · rfl
    · cases bc with | h sbc => rcases sbc with b | c <;> rfl
  map_rel_iff' := @fun x₁ x₂ ↦ by
    dsimp only [Equiv.coe_fn_mk]
    cases x₁ with | h sx₁ =>
    cases x₂ with | h sx₂ =>
    rcases sx₁ with ab₁ | c₁ <;> rcases sx₂ with ab₂ | c₂
    · cases ab₁ with | h sab₁ =>
      cases ab₂ with | h sab₂ =>
      rcases sab₁ with a₁ | b₁ <;> rcases sab₂ with a₂ | b₂
      · simp only [ofLex_toLex, Sum.Lex.inl_le_inl_iff]
      · simp only [ofLex_toLex, Sum.Lex.inl_le_inl_iff, Sum.Lex.inl_le_inr]
      · simp only [ofLex_toLex, Sum.Lex.inl_le_inl_iff, Sum.Lex.not_inr_le_inl]
      · simp only [ofLex_toLex, Sum.Lex.inl_le_inl_iff, Sum.Lex.inr_le_inr_iff]
    · cases ab₁ with | h sab₁ =>
      rcases sab₁ with a₁ | b₁ <;>
        simp only [ofLex_toLex, Sum.Lex.inl_le_inr, Sum.Lex.inr_le_inr_iff]
    · cases ab₂ with | h sab₂ =>
      rcases sab₂ with a₂ | b₂ <;>
        simp only [ofLex_toLex, Sum.Lex.not_inr_le_inl, Sum.Lex.inr_le_inr_iff]
    · simp only [ofLex_toLex, Sum.Lex.inr_le_inr_iff]

@[simp] theorem sumLexAssocOrderIso_apply_inl_inl (A B C : Type*) [LE A] [LE B] [LE C] (a : A) :
    sumLexAssocOrderIso A B C (toLex (Sum.inl (toLex (Sum.inl a)))) = toLex (Sum.inl a) := rfl

@[simp] theorem sumLexAssocOrderIso_apply_inl_inr (A B C : Type*) [LE A] [LE B] [LE C] (b : B) :
    sumLexAssocOrderIso A B C (toLex (Sum.inl (toLex (Sum.inr b)))) =
      toLex (Sum.inr (toLex (Sum.inl b))) := rfl

@[simp] theorem sumLexAssocOrderIso_apply_inr (A B C : Type*) [LE A] [LE B] [LE C] (c : C) :
    sumLexAssocOrderIso A B C (toLex (Sum.inr c)) = toLex (Sum.inr (toLex (Sum.inr c))) := rfl

/-- Factor congruence for binary ordinal sums: `A₁ ≃o A₂` and `B₁ ≃o B₂` induce
`(A₁ ⊕ₗ B₁) ≃o (A₂ ⊕ₗ B₂)`. -/
def sumLexCongrOrderIso {A₁ A₂ B₁ B₂ : Type*} [LE A₁] [LE A₂] [LE B₁] [LE B₂]
    (eA : A₁ ≃o A₂) (eB : B₁ ≃o B₂) : (A₁ ⊕ₗ B₁) ≃o (A₂ ⊕ₗ B₂) where
  toEquiv := ofLex.trans ((Equiv.sumCongr eA.toEquiv eB.toEquiv).trans toLex)
  map_rel_iff' := @fun x y ↦ by
    cases x with | h sx =>
    cases y with | h sy =>
    rcases sx with a₁ | b₁ <;> rcases sy with a₂ | b₂ <;> simp

@[simp] theorem sumLexCongrOrderIso_apply_inl {A₁ A₂ B₁ B₂ : Type*} [LE A₁] [LE A₂] [LE B₁] [LE B₂]
    (eA : A₁ ≃o A₂) (eB : B₁ ≃o B₂) (a : A₁) :
    sumLexCongrOrderIso eA eB (toLex (Sum.inl a)) = toLex (Sum.inl (eA a)) := rfl

@[simp] theorem sumLexCongrOrderIso_apply_inr {A₁ A₂ B₁ B₂ : Type*} [LE A₁] [LE A₂] [LE B₁] [LE B₂]
    (eA : A₁ ≃o A₂) (eB : B₁ ≃o B₂) (b : B₁) :
    sumLexCongrOrderIso eA eB (toLex (Sum.inr b)) = toLex (Sum.inr (eB b)) := rfl

/-- Opposite of a binary ordinal sum reverses the order of the summands and dualizes each factor:
`(A ⊕ₗ B)ᵒᵈ ≃o (Bᵒᵈ ⊕ₗ Aᵒᵈ)`. -/
def orderDualSumLexOrderIso (A B : Type*) [LE A] [LE B] : (A ⊕ₗ B)ᵒᵈ ≃o (Bᵒᵈ ⊕ₗ Aᵒᵈ) where
  toFun x :=
    match ofLex (OrderDual.ofDual x) with
    | Sum.inl a => toLex (Sum.inr (OrderDual.toDual a))
    | Sum.inr b => toLex (Sum.inl (OrderDual.toDual b))
  invFun y :=
    match ofLex y with
    | Sum.inl b => OrderDual.toDual (toLex (Sum.inr (OrderDual.ofDual b)))
    | Sum.inr a => OrderDual.toDual (toLex (Sum.inl (OrderDual.ofDual a)))
  left_inv x := by
    induction x using OrderDual.rec with | _ lx =>
    cases lx with | h sx => rcases sx with a | b <;> rfl
  right_inv y := by
    cases y with | h sy => rcases sy with b | a <;> rfl
  map_rel_iff' := @fun x y ↦ by
    dsimp only [Equiv.coe_fn_mk]
    induction x using OrderDual.rec with | _ lx =>
    induction y using OrderDual.rec with | _ ly =>
    cases lx with | h sx =>
    cases ly with | h sy =>
    rcases sx with a₁ | b₁ <;> rcases sy with a₂ | b₂
    · change (toLex (Sum.inr (OrderDual.toDual a₁)) : Bᵒᵈ ⊕ₗ Aᵒᵈ) ≤
          toLex (Sum.inr (OrderDual.toDual a₂)) ↔
        (toLex (Sum.inl a₂) : A ⊕ₗ B) ≤ toLex (Sum.inl a₁)
      rw [Sum.Lex.inr_le_inr_iff, Sum.Lex.inl_le_inl_iff, OrderDual.toDual_le_toDual]
    · change (toLex (Sum.inr (OrderDual.toDual a₁)) : Bᵒᵈ ⊕ₗ Aᵒᵈ) ≤
          toLex (Sum.inl (OrderDual.toDual b₂)) ↔
        (toLex (Sum.inr b₂) : A ⊕ₗ B) ≤ toLex (Sum.inl a₁)
      simp only [Sum.Lex.not_inr_le_inl]
    · change (toLex (Sum.inl (OrderDual.toDual b₁)) : Bᵒᵈ ⊕ₗ Aᵒᵈ) ≤
          toLex (Sum.inr (OrderDual.toDual a₂)) ↔
        (toLex (Sum.inl a₂) : A ⊕ₗ B) ≤ toLex (Sum.inr b₁)
      simp only [Sum.Lex.inl_le_inr]
    · change (toLex (Sum.inl (OrderDual.toDual b₁)) : Bᵒᵈ ⊕ₗ Aᵒᵈ) ≤
          toLex (Sum.inl (OrderDual.toDual b₂)) ↔
        (toLex (Sum.inr b₂) : A ⊕ₗ B) ≤ toLex (Sum.inr b₁)
      rw [Sum.Lex.inl_le_inl_iff, Sum.Lex.inr_le_inr_iff, OrderDual.toDual_le_toDual]

@[simp] theorem orderDualSumLexOrderIso_apply_inl (A B : Type*) [LE A] [LE B] (a : A) :
    orderDualSumLexOrderIso A B (OrderDual.toDual (toLex (Sum.inl a))) =
      toLex (Sum.inr (OrderDual.toDual a)) := rfl

@[simp] theorem orderDualSumLexOrderIso_apply_inr (A B : Type*) [LE A] [LE B] (b : B) :
    orderDualSumLexOrderIso A B (OrderDual.toDual (toLex (Sum.inr b))) =
      toLex (Sum.inl (OrderDual.toDual b)) := rfl

/-- Opposite of an indexed lexicographic sigma sum dualizes both the index order and every fiber:
`(Σₗ i : ι, E i)ᵒᵈ ≃o (Σₗ i : ιᵒᵈ, (E (OrderDual.ofDual i))ᵒᵈ)`. -/
def orderDualSigmaLexOrderIso {ι : Type*} [PartialOrder ι] (E : ι → Type*) [∀ i, LE (E i)] :
    (Σₗ i : ι, E i)ᵒᵈ ≃o (Σₗ i : ιᵒᵈ, (E (OrderDual.ofDual i))ᵒᵈ) where
  toFun x :=
    toLex ⟨OrderDual.toDual (ofLex (OrderDual.ofDual x)).1,
      OrderDual.toDual (ofLex (OrderDual.ofDual x)).2⟩
  invFun y :=
    OrderDual.toDual (toLex ⟨OrderDual.ofDual (ofLex y).1, OrderDual.ofDual (ofLex y).2⟩)
  left_inv x := by
    induction x using OrderDual.rec with | _ lx =>
    cases lx with | h p => rcases p with ⟨i, u⟩; rfl
  right_inv y := by cases y with | h p => rcases p with ⟨i, u⟩; rfl
  map_rel_iff' := @fun x y ↦ by
    dsimp only [Equiv.coe_fn_mk]
    induction x using OrderDual.rec with | _ lx =>
    induction y using OrderDual.rec with | _ ly =>
    cases lx with | h p₁ =>
    cases ly with | h p₂ =>
    rcases p₁ with ⟨i, u⟩; rcases p₂ with ⟨j, v⟩
    change Sigma.Lex (· < ·) (fun _ ↦ (· ≤ ·))
        (⟨OrderDual.toDual i, OrderDual.toDual u⟩ : Σ k : ιᵒᵈ, (E (OrderDual.ofDual k))ᵒᵈ)
        ⟨OrderDual.toDual j, OrderDual.toDual v⟩ ↔
      Sigma.Lex (· < ·) (fun _ ↦ (· ≤ ·)) (⟨j, v⟩ : Σ k : ι, E k) ⟨i, u⟩
    rw [Sigma.lex_iff, Sigma.lex_iff, OrderDual.toDual_lt_toDual]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨h, huv⟩
      have hij : i = j := OrderDual.toDual.injective h
      subst hij
      have hrfl : h = rfl := Subsingleton.elim _ _
      subst hrfl
      exact ⟨rfl, OrderDual.toDual_le_toDual.mp huv⟩
    · rintro ⟨h, hvu⟩
      dsimp only at h
      subst h
      exact ⟨rfl, OrderDual.toDual_le_toDual.mpr hvu⟩

@[simp] theorem orderDualSigmaLexOrderIso_apply {ι : Type*} [PartialOrder ι] (E : ι → Type*)
    [∀ i, LE (E i)] (i : ι) (u : E i) :
    orderDualSigmaLexOrderIso E (OrderDual.toDual (toLex ⟨i, u⟩)) =
      toLex ⟨OrderDual.toDual i, OrderDual.toDual u⟩ := rfl

/-- Index and fiber congruence for indexed lexicographic sigma sums. -/
def sigmaLexCongrOrderIso {ι₁ ι₂ : Type*} [PartialOrder ι₁] [PartialOrder ι₂]
    {E₁ : ι₁ → Type*} {E₂ : ι₂ → Type*} [∀ i, LE (E₁ i)] [∀ j, LE (E₂ j)]
    (eι : ι₁ ≃o ι₂) (eE : ∀ i, E₁ i ≃o E₂ (eι i)) :
    (Σₗ i : ι₁, E₁ i) ≃o (Σₗ j : ι₂, E₂ j) where
  toEquiv := ofLex.trans ((Equiv.sigmaCongr eι.toEquiv fun i ↦ (eE i).toEquiv).trans toLex)
  map_rel_iff' := @fun x y ↦ by
    cases x with | h p₁ =>
    cases y with | h p₂ =>
    rcases p₁ with ⟨i₁, u₁⟩; rcases p₂ with ⟨i₂, u₂⟩
    change Sigma.Lex (· < ·) (fun _ ↦ (· ≤ ·))
        (⟨eι i₁, eE i₁ u₁⟩ : Σ j : ι₂, E₂ j) ⟨eι i₂, eE i₂ u₂⟩ ↔
      Sigma.Lex (· < ·) (fun _ ↦ (· ≤ ·)) (⟨i₁, u₁⟩ : Σ i : ι₁, E₁ i) ⟨i₂, u₂⟩
    rw [Sigma.lex_iff, Sigma.lex_iff, eι.lt_iff_lt]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨h, hu⟩
      have hi : i₁ = i₂ := eι.injective h
      subst hi
      have hrfl : h = rfl := Subsingleton.elim _ _
      subst hrfl
      exact ⟨rfl, (eE i₁).map_rel_iff.mp hu⟩
    · rintro ⟨h, hu⟩
      dsimp only at h
      subst h
      exact ⟨rfl, (eE i₁).map_rel_iff.mpr hu⟩

@[simp] theorem sigmaLexCongrOrderIso_apply {ι₁ ι₂ : Type*} [PartialOrder ι₁] [PartialOrder ι₂]
    {E₁ : ι₁ → Type*} {E₂ : ι₂ → Type*} [∀ i, LE (E₁ i)] [∀ j, LE (E₂ j)]
    (eι : ι₁ ≃o ι₂) (eE : ∀ i, E₁ i ≃o E₂ (eι i)) (i : ι₁) (u : E₁ i) :
    sigmaLexCongrOrderIso eι eE (toLex ⟨i, u⟩) = toLex ⟨eι i, eE i u⟩ := rfl

/-- Over `Fin 0`, the lexicographic sigma sum `Σₗ j : Fin 0, E j` is empty. -/
instance sigmaLexFinZeroIsEmpty (E : Fin 0 → Type*) : IsEmpty (Σₗ j : Fin 0, E j) :=
  ⟨fun x ↦ Fin.elim0 (ofLex x).1⟩

/-- Over `Fin 1`, the lexicographic sigma sum `Σₗ j : Fin 1, E j` is canonically order-isomorphic
to `E 0`. -/
def sigmaLexFinOneOrderIso (E : Fin 1 → Type*) [∀ j, LE (E j)] : (Σₗ j : Fin 1, E j) ≃o E 0 where
  toFun x := (Subsingleton.elim (ofLex x).1 0) ▸ (ofLex x).2
  invFun u := toLex ⟨0, u⟩
  left_inv x := by
    cases x with | h p =>
    rcases p with ⟨j, u⟩
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rfl
  right_inv := fun _ ↦ rfl
  map_rel_iff' := @fun x y ↦ by
    cases x with | h p₁ =>
    cases y with | h p₂ =>
    rcases p₁ with ⟨j₁, u₁⟩; rcases p₂ with ⟨j₂, u₂⟩
    obtain rfl : j₁ = 0 := Subsingleton.elim j₁ 0
    obtain rfl : j₂ = 0 := Subsingleton.elim j₂ 0
    change u₁ ≤ u₂ ↔ Sigma.Lex (· < ·) (fun _ ↦ (· ≤ ·)) (⟨0, u₁⟩ : Σ j : Fin 1, E j) ⟨0, u₂⟩
    rw [Sigma.lex_iff]
    simp only [lt_irrefl, false_or, exists_const]

@[simp] theorem sigmaLexFinOneOrderIso_symm_apply (E : Fin 1 → Type*) [∀ j, LE (E j)] (u : E 0) :
    (sigmaLexFinOneOrderIso E).symm u = toLex ⟨0, u⟩ := rfl

/-- Peeling off the last summand of a `Fin (k + 1)`-indexed lexicographic sigma sum as a binary
ordinal sum `((Σₗ j : Fin k, E j.castSucc) ⊕ₗ E (Fin.last k))`. -/
def sigmaLexFinSuccOrderIso {k : ℕ} (E : Fin (k + 1) → Type*) [∀ j, LE (E j)] :
    (Σₗ j : Fin (k + 1), E j) ≃o ((Σₗ j : Fin k, E j.castSucc) ⊕ₗ E (Fin.last k)) where
  toFun x :=
    @Fin.lastCases k
      (fun j : Fin (k + 1) ↦ E j → ((Σₗ i : Fin k, E i.castSucc) ⊕ₗ E (Fin.last k)))
      (fun u ↦ toLex (Sum.inr u))
      (fun i u ↦ toLex (Sum.inl (toLex ⟨i, u⟩)))
      (ofLex x).1 (ofLex x).2
  invFun y :=
    match ofLex y with
    | Sum.inl p => toLex ⟨(ofLex p).1.castSucc, (ofLex p).2⟩
    | Sum.inr u => toLex ⟨Fin.last k, u⟩
  left_inv x := by
    cases x with | h p =>
    rcases p with ⟨j, u⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) j u <;> intro u' <;> simp
  right_inv y := by
    cases y with | h sy =>
    rcases sy with p | u
    · cases p with | h sp => rcases sp with ⟨i, u⟩; simp
    · simp
  map_rel_iff' := @fun x₁ x₂ ↦ by
    dsimp only [Equiv.coe_fn_mk]
    cases x₁ with | h p₁ =>
    cases x₂ with | h p₂ =>
    rcases p₁ with ⟨j₁, u₁⟩; rcases p₂ with ⟨j₂, u₂⟩
    revert u₁ u₂
    refine Fin.lastCases ?_ (fun i₁ ↦ ?_) j₁
    · refine Fin.lastCases ?_ (fun i₂ ↦ ?_) j₂
      · intro u₁ u₂
        simp only [ofLex_toLex, Fin.lastCases_last, Sum.Lex.inr_le_inr_iff]
        change u₁ ≤ u₂ ↔ Sigma.Lex (· < ·) (fun _ ↦ (· ≤ ·))
          (⟨Fin.last k, u₁⟩ : Σ j : Fin (k + 1), E j) ⟨Fin.last k, u₂⟩
        rw [Sigma.lex_iff]
        simp only [lt_irrefl, false_or, exists_const]
      · intro u₁ u₂
        simp only [ofLex_toLex, Fin.lastCases_last, Fin.lastCases_castSucc, Sum.Lex.not_inr_le_inl]
        change False ↔ Sigma.Lex (· < ·) (fun _ ↦ (· ≤ ·))
          (⟨Fin.last k, u₁⟩ : Σ j : Fin (k + 1), E j) ⟨i₂.castSucc, u₂⟩
        rw [Sigma.lex_iff, false_iff, not_or]
        exact ⟨not_lt_of_gt (Fin.castSucc_lt_last i₂), fun ⟨h, _⟩ ↦ (Fin.castSucc_lt_last i₂).ne' h⟩
    · refine Fin.lastCases ?_ (fun i₂ ↦ ?_) j₂
      · intro u₁ u₂
        simp only [ofLex_toLex, Fin.lastCases_castSucc, Fin.lastCases_last, Sum.Lex.inl_le_inr]
        change True ↔ Sigma.Lex (· < ·) (fun _ ↦ (· ≤ ·))
          (⟨i₁.castSucc, u₁⟩ : Σ j : Fin (k + 1), E j) ⟨Fin.last k, u₂⟩
        rw [Sigma.lex_iff, true_iff]
        exact Or.inl (Fin.castSucc_lt_last i₁)
      · intro u₁ u₂
        simp only [ofLex_toLex, Fin.lastCases_castSucc, Sum.Lex.inl_le_inl_iff]
        change Sigma.Lex (· < ·) (fun _ ↦ (· ≤ ·))
            (⟨i₁, u₁⟩ : Σ i : Fin k, E i.castSucc) ⟨i₂, u₂⟩ ↔
          Sigma.Lex (· < ·) (fun _ ↦ (· ≤ ·))
            (⟨i₁.castSucc, u₁⟩ : Σ j : Fin (k + 1), E j) ⟨i₂.castSucc, u₂⟩
        rw [Sigma.lex_iff, Sigma.lex_iff, Fin.castSucc_lt_castSucc_iff]
        refine or_congr_right ⟨?_, ?_⟩
        · rintro ⟨h, hu⟩
          dsimp only at h
          subst h
          exact ⟨rfl, hu⟩
        · rintro ⟨h, hu⟩
          have hi : i₁ = i₂ := Fin.castSucc_inj.mp h
          subst hi
          have hrfl : h = rfl := Subsingleton.elim _ _
          subst hrfl
          exact ⟨rfl, hu⟩

@[simp] theorem sigmaLexFinSuccOrderIso_apply_castSucc {k : ℕ} (E : Fin (k + 1) → Type*)
    [∀ j, LE (E j)] (i : Fin k) (u : E i.castSucc) :
    sigmaLexFinSuccOrderIso E (toLex ⟨i.castSucc, u⟩) = toLex (Sum.inl (toLex ⟨i, u⟩)) := by
  simp [sigmaLexFinSuccOrderIso]

@[simp] theorem sigmaLexFinSuccOrderIso_apply_last {k : ℕ} (E : Fin (k + 1) → Type*)
    [∀ j, LE (E j)] (u : E (Fin.last k)) :
    sigmaLexFinSuccOrderIso E (toLex ⟨Fin.last k, u⟩) = toLex (Sum.inr u) := by
  simp [sigmaLexFinSuccOrderIso]

/-- Canonical reindexing of a finite linearly ordered index type `ι` to `Fin (Fintype.card ι)` via
`Finset.univ.orderIsoOfFin rfl` inside an iterated ordinal sum `Σₗ i : ι, E i`. -/
def sigmaLexLinearOrderIsoFin (ι : Type*) [Fintype ι] [LinearOrder ι] (E : ι → Type*)
    [∀ i, LE (E i)] :
    (Σₗ i : ι, E i) ≃o
      (Σₗ j : Fin (Fintype.card ι), E ((Finset.univ.orderIsoOfFin rfl) j)) :=
  (sigmaLexCongrOrderIso (Fintype.orderIsoFinOfCardEq ι rfl) fun _ ↦ OrderIso.refl _).symm

end OrdinalSumOrderIso

/-! ### Quotient poset and total-quotient decomposition -/

section TotalQuotient

/-- Canonical `LinearOrder` structure on the quotient poset `Antisymmetrization E (· ≤ ·)` of a
total preorder `(E, ≤)`, extending `instPartialOrderAntisymmetrization` without requiring
decidable relations on `E`. -/
@[instance_reducible]
noncomputable def antisymmetrizationLinearOrder (E : Type*) [Preorder E]
    [Std.Total (· ≤ · : E → E → Prop)] : LinearOrder (Antisymmetrization E (· ≤ ·)) where
  __ := instPartialOrderAntisymmetrization
  le_total a b := Quotient.inductionOn₂' a b (total_of (· ≤ ·))
  toDecidableLE := Classical.decRel _
  toDecidableLT := Classical.decRel _
  toDecidableEq := Classical.decEq _

/-- The equivalence-class fiber `{x : E // toAntisymmetrization (· ≤ ·) x = c}` over a class `c` in
the quotient poset `Antisymmetrization E (· ≤ ·)`. -/
abbrev EquivClassFiber.{u} (E : Type u) [Preorder E]
    (c : Antisymmetrization E (· ≤ ·)) : Type u :=
  {x : E // toAntisymmetrization (· ≤ ·) x = c}

/-- Every pair of elements in the same equivalence-class fiber `Order.EquivClassFiber E c` satisfy
`u ≤ v`, so each fiber carries the single-equivalence-class preorder. -/
theorem forall_le_equivClassFiber {E : Type*} [Preorder E]
    (c : Antisymmetrization E (· ≤ ·)) (u v : EquivClassFiber E c) : u ≤ v :=
  ((toAntisymmetrization_eq (· ≤ ·) u.1 v.1).mp (u.2.trans v.2.symm)).1

/-- For any finite preorder `E` and any equivalence class `c : Antisymmetrization E (· ≤ ·)`, the
polar preorder polytope of `Order.EquivClassFiber E c` has rational Ehrhart series. -/
theorem hasEhrhartRationalSeries_polarPreorderPolytope_equivClassFiber {E : Type*} [Preorder E]
    [Finite E] (c : Antisymmetrization E (· ≤ ·)) :
    LatticePolytope.HasEhrhartRationalSeries (polarPreorderPolytope (EquivClassFiber E c)) :=
  hasEhrhartRationalSeries_polarPreorderPolytope_of_forall_le (forall_le_equivClassFiber c)

/-- Explicit $h^*$-polynomial $1 + X + \cdots + X^{d_c}$ (`d_c = Nat.card (EquivClassFiber E c)`)
of the polar preorder polytope of an equivalence-class fiber of a finite preorder `E` (requiring
no `DecidableEq` assumption). -/
theorem hStarPoly_polarPreorderPolytope_equivClassFiber {E : Type*} [Preorder E] [Finite E]
    (c : Antisymmetrization E (· ≤ ·)) :
    LatticePolytope.hStarPoly (polarPreorderPolytope (EquivClassFiber E c)) =
      ∑ k ∈ Finset.range (Nat.card (EquivClassFiber E c) + 1), Polynomial.X ^ k :=
  hStarPoly_polarPreorderPolytope_of_forall_le_finite (forall_le_equivClassFiber c)

/-- `Fintype.card` version of `Order.hStarPoly_polarPreorderPolytope_equivClassFiber` when a
`Fintype` instance on `Order.EquivClassFiber E c` is present. -/
theorem hStarPoly_polarPreorderPolytope_equivClassFiber_fintype {E : Type*} [Preorder E]
    (c : Antisymmetrization E (· ≤ ·)) [Fintype (EquivClassFiber E c)] :
    LatticePolytope.hStarPoly (polarPreorderPolytope (EquivClassFiber E c)) =
      ∑ k ∈ Finset.range (Fintype.card (EquivClassFiber E c) + 1), Polynomial.X ^ k :=
  hStarPoly_polarPreorderPolytope_of_forall_le (forall_le_equivClassFiber c)

/-- Normalized volume `d_c + 1` of the polar preorder polytope of an equivalence-class fiber. -/
theorem normalizedVolume_polarPreorderPolytope_equivClassFiber {E : Type*} [Preorder E]
    (c : Antisymmetrization E (· ≤ ·)) [Fintype (EquivClassFiber E c)] :
    LatticePolytope.normalizedVolume (polarPreorderPolytope (EquivClassFiber E c)) =
      (Fintype.card (EquivClassFiber E c) : ℝ) + 1 :=
  normalizedVolume_polarPreorderPolytope_of_forall_le (forall_le_equivClassFiber c)

/-- Every equivalence-class fiber `Order.EquivClassFiber E c` is symmetric and therefore
unconditionally satisfies `Order.PolarPreorderOppositeConjectureFor`. -/
theorem polarPreorderOppositeConjectureFor_equivClassFiber {E : Type*} [Preorder E]
    (c : Antisymmetrization E (· ≤ ·)) :
    PolarPreorderOppositeConjectureFor (EquivClassFiber E c) :=
  polarPreorderOppositeConjectureFor_of_symm fun u v _ ↦ forall_le_equivClassFiber c v u

/-- Canonical lexicographic decomposition of a total preorder `(E, ≤)` as the iterated ordinal sum
of its equivalence-class fibers over `Antisymmetrization E (· ≤ ·)`. -/
def totalQuotientSigmaLexOrderIso (E : Type*) [Preorder E]
    [Std.Total (· ≤ · : E → E → Prop)] :
    E ≃o (Σₗ c : Antisymmetrization E (· ≤ ·), EquivClassFiber E c) where
  toFun x := toLex ⟨toAntisymmetrization (· ≤ ·) x, ⟨x, rfl⟩⟩
  invFun p := (ofLex p).2.1
  left_inv := fun _ ↦ rfl
  right_inv p := by
    cases p with | h sp =>
    rcases sp with ⟨c, ⟨x, hx⟩⟩
    subst hx; rfl
  map_rel_iff' := @fun x y ↦ by
    change Sigma.Lex (· < ·) (fun _ ↦ (· ≤ ·))
        (⟨toAntisymmetrization (· ≤ ·) x, ⟨x, rfl⟩⟩ :
          Σ c : Antisymmetrization E (· ≤ ·), EquivClassFiber E c)
        ⟨toAntisymmetrization (· ≤ ·) y, ⟨y, rfl⟩⟩ ↔ x ≤ y
    rw [Sigma.lex_iff, toAntisymmetrization_lt_toAntisymmetrization_iff]
    refine ⟨?_, fun hxy ↦ ?_⟩
    · rintro (hlt | ⟨heq, _⟩)
      · exact hlt.le
      · exact ((toAntisymmetrization_eq (· ≤ ·) x y).mp heq).1
    · rcases total_of (· ≤ ·) y x with hyx | _
      · have heq : toAntisymmetrization (· ≤ ·) x = toAntisymmetrization (· ≤ ·) y :=
          (toAntisymmetrization_eq (· ≤ ·) x y).mpr ⟨hxy, hyx⟩
        exact Or.inr ⟨heq, forall_le_equivClassFiber _ _ _⟩
      · by_cases hyx' : y ≤ x
        · have heq : toAntisymmetrization (· ≤ ·) x = toAntisymmetrization (· ≤ ·) y :=
            (toAntisymmetrization_eq (· ≤ ·) x y).mpr ⟨hxy, hyx'⟩
          exact Or.inr ⟨heq, forall_le_equivClassFiber _ _ _⟩
        · exact Or.inl (lt_iff_le_not_ge.mpr ⟨hxy, hyx'⟩)

@[simp] theorem totalQuotientSigmaLexOrderIso_apply (E : Type*) [Preorder E]
    [Std.Total (· ≤ · : E → E → Prop)] (x : E) :
    totalQuotientSigmaLexOrderIso E x = toLex ⟨toAntisymmetrization (· ≤ ·) x, ⟨x, rfl⟩⟩ := rfl

@[simp] theorem totalQuotientSigmaLexOrderIso_symm_apply (E : Type*) [Preorder E]
    [Std.Total (· ≤ · : E → E → Prop)] (c : Antisymmetrization E (· ≤ ·))
    (u : EquivClassFiber E c) :
    (totalQuotientSigmaLexOrderIso E).symm (toLex ⟨c, u⟩) = u.1 := rfl

end TotalQuotient

/-! ### Combinatorial statistic model for totally ordered equivalence classes -/

section CombinatorialModel

/-- Combinatorial word space $\mathcal{W} = \prod_{j \in \iota} \{0, 1, \dots, d_j\}$ for a family
of equivalence-class sizes $d : \iota \to \mathbb{N}$. -/
abbrev TotalQuotientWord.{u} {ι : Type u} (d : ι → ℕ) : Type u := ∀ j : ι, Fin (d j + 1)

/-- Combinatorial statistic $\mathrm{stat}(w) = \sum_{j \in \iota} w_j$ on
`Order.TotalQuotientWord d`. -/
def totalQuotientStat {ι : Type*} [Fintype ι] {d : ι → ℕ} (w : TotalQuotientWord d) : ℕ :=
  ∑ j : ι, (w j).val

/-- Definitional characterization of `Order.totalQuotientStat`. -/
theorem totalQuotientStat_def {ι : Type*} [Fintype ι] {d : ι → ℕ} (w : TotalQuotientWord d) :
    totalQuotientStat w = ∑ j : ι, (w j).val := rfl

/-- Upper bound $\mathrm{stat}(w) \le \sum_{j \in \iota} d_j$ for every
`w : Order.TotalQuotientWord d`. -/
theorem totalQuotientStat_le_sum {ι : Type*} [Fintype ι] {d : ι → ℕ} (w : TotalQuotientWord d) :
    totalQuotientStat w ≤ ∑ j : ι, d j := by
  rw [totalQuotientStat_def]
  exact Finset.sum_le_sum fun j _ ↦ Nat.le_of_lt_succ (w j).isLt

/-- Generating-function factorization of `Order.totalQuotientStat`:
$\sum_{w \in \mathcal{W}} X^{\mathrm{stat}(w)} = \prod_{j \in \iota} \sum_{r=0}^{d_j} X^r$. -/
theorem sum_X_pow_totalQuotientStat {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) :
    (∑ w : TotalQuotientWord d, (Polynomial.X : ℝ[X]) ^ totalQuotientStat w) =
      ∏ j : ι, ∑ r ∈ Finset.range (d j + 1), (Polynomial.X : ℝ[X]) ^ r := by
  have hprod : (∏ j : ι, ∑ a : Fin (d j + 1), (Polynomial.X : ℝ[X]) ^ a.val) =
      ∑ w : TotalQuotientWord d, ∏ j : ι, (Polynomial.X : ℝ[X]) ^ (w j).val := by
    simpa only [Fintype.piFinset_univ] using
      Finset.prod_univ_sum (fun j : ι ↦ (Finset.univ : Finset (Fin (d j + 1))))
        fun j (a : Fin (d j + 1)) ↦ (Polynomial.X : ℝ[X]) ^ a.val
  have hlhs : (∑ w : TotalQuotientWord d, (Polynomial.X : ℝ[X]) ^ totalQuotientStat w) =
      ∑ w : TotalQuotientWord d, ∏ j : ι, (Polynomial.X : ℝ[X]) ^ (w j).val :=
    Finset.sum_congr rfl fun w _ ↦ by rw [totalQuotientStat_def, ← Finset.prod_pow_eq_pow_sum]
  rw [hlhs, ← hprod]
  exact Finset.prod_congr rfl fun j _ ↦
    Fin.sum_univ_eq_sum_range (fun r ↦ (Polynomial.X : ℝ[X]) ^ r) (d j + 1)

/-- Natural Cartesian-product splitting of `Order.TotalQuotientWord` across a disjoint union
`ι ⊕ κ` of index sets. -/
def totalQuotientWordSumEquiv {ι κ : Type*} (d₁ : ι → ℕ) (d₂ : κ → ℕ) :
    TotalQuotientWord (Sum.elim d₁ d₂) ≃ TotalQuotientWord d₁ × TotalQuotientWord d₂ where
  toFun w := (fun i ↦ w (Sum.inl i), fun k ↦ w (Sum.inr k))
  invFun p s := match s with
    | Sum.inl i => p.1 i
    | Sum.inr k => p.2 k
  left_inv w := funext fun s ↦ by cases s <;> rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

@[simp] theorem totalQuotientWordSumEquiv_fst {ι κ : Type*} (d₁ : ι → ℕ) (d₂ : κ → ℕ)
    (w : TotalQuotientWord (Sum.elim d₁ d₂)) (i : ι) :
    (totalQuotientWordSumEquiv d₁ d₂ w).1 i = w (Sum.inl i) := rfl

@[simp] theorem totalQuotientWordSumEquiv_snd {ι κ : Type*} (d₁ : ι → ℕ) (d₂ : κ → ℕ)
    (w : TotalQuotientWord (Sum.elim d₁ d₂)) (k : κ) :
    (totalQuotientWordSumEquiv d₁ d₂ w).2 k = w (Sum.inr k) := rfl

/-- Under `Order.totalQuotientWordSumEquiv`, `Order.totalQuotientStat` is the sum of the statistics
on the two factor words. -/
theorem totalQuotientStat_sumEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {d₁ : ι → ℕ} {d₂ : κ → ℕ} (w : TotalQuotientWord (Sum.elim d₁ d₂)) :
    totalQuotientStat w =
      totalQuotientStat (totalQuotientWordSumEquiv d₁ d₂ w).1 +
        totalQuotientStat (totalQuotientWordSumEquiv d₁ d₂ w).2 := by
  rw [totalQuotientStat_def, totalQuotientStat_def, totalQuotientStat_def, Fintype.sum_sum_type]
  rfl

/-- Coordinatewise complement involution $(a_j)_j \mapsto (d_j - a_j)_j$ on
`Order.TotalQuotientWord d`. -/
def totalQuotientComplement {ι : Type*} {d : ι → ℕ} :
    TotalQuotientWord d ≃ TotalQuotientWord d where
  toFun w j := Fin.rev (w j)
  invFun w j := Fin.rev (w j)
  left_inv w := funext fun j ↦ Fin.rev_rev (w j)
  right_inv w := funext fun j ↦ Fin.rev_rev (w j)

@[simp, grind =] lemma totalQuotientComplement_apply {ι : Type*} {d : ι → ℕ}
    (w : TotalQuotientWord d) (j : ι) : totalQuotientComplement w j = Fin.rev (w j) := rfl

@[simp] theorem totalQuotientComplement_symm {ι : Type*} {d : ι → ℕ} :
    (totalQuotientComplement (ι := ι) (d := d)).symm = totalQuotientComplement := rfl

/-- Complement statistic identity: $\mathrm{stat}(\overline{w}) + \mathrm{stat}(w) =
\sum_{j \in \iota} d_j$ for every $w \in \mathcal{W}$. -/
theorem totalQuotientStat_complement_add {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (w : TotalQuotientWord d) :
    totalQuotientStat (totalQuotientComplement w) + totalQuotientStat w = ∑ j : ι, d j := by
  rw [totalQuotientStat_def, totalQuotientStat_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [totalQuotientComplement_apply, Fin.val_rev]; have := (w j).isLt; omega

/-- Reindexing equivalence on `Order.TotalQuotientWord` along any bijection $e : \iota \simeq
\kappa$ (including block order-reversal for opposite preorders). -/
def totalQuotientWordReindexEquiv {ι κ : Type*} (e : ι ≃ κ) (d : κ → ℕ) :
    TotalQuotientWord (d ∘ e) ≃ TotalQuotientWord d where
  toFun w k := ⟨(w (e.symm k)).val, by simpa [Function.comp_apply] using (w (e.symm k)).isLt⟩
  invFun w i := ⟨(w (e i)).val, (w (e i)).isLt⟩
  left_inv w := funext fun i ↦ Fin.ext <| by
    have hval : ∀ {a b : ι}, a = b → (w a).val = (w b).val := fun h ↦ by cases h; rfl
    exact hval (e.symm_apply_apply i)
  right_inv w := funext fun k ↦ Fin.ext <| by
    have hval : ∀ {a b : κ}, a = b → (w a).val = (w b).val := fun h ↦ by cases h; rfl
    exact hval (e.apply_symm_apply k)

/-- Reindexing `Order.TotalQuotientWord` along $e : \iota \simeq \kappa$ preserves
`Order.totalQuotientStat`. -/
theorem totalQuotientStat_reindexEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (d : κ → ℕ) (w : TotalQuotientWord (d ∘ e)) :
    totalQuotientStat (totalQuotientWordReindexEquiv e d w) = totalQuotientStat w := by
  have hval : ∀ {a b : ι}, a = b → (w a).val = (w b).val := fun hab ↦ by cases hab; rfl
  rw [totalQuotientStat_def, totalQuotientStat_def, ← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun i _ ↦ hval (e.symm_apply_apply i)

end CombinatorialModel

end Papers.arxiv_2609_28507
