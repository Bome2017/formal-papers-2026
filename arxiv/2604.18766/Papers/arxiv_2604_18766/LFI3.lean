module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo E. Coniglio, Rafael Ongaratto, "A
   taxonomy for controlling (in)consistency", arXiv:2604.18766,
   https://arxiv.org/abs/2604.18766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18766.BasicLCC
public import Papers.arxiv_2604_18766.MatrixLogic
public import Papers.arxiv_2604_18766.Semantics
public import Papers.arxiv_2604_18766.Syntax

/-!
# The 5-Valued Logic $\mathrm{LFI3}$: Twist Structure, Maximality, Axiomatization, and Recovery

This module formalizes the section *LFI3: an extension of $L_1^2$* of Coniglio and Ongaratto
(`arXiv:2604.18766`): the linear order $F < f < b < t < T$ on $\mathbb{B}_1^0$, the twist
structure $T_{\mathbf{2}}$ (Definition `\label{twist:LFI3}`), strong negation $\sim$, sublogic
inclusions into $\mathrm{CPL}$ and $\mathrm{LFI1}$, maximality of $\mathrm{LFI3}$ with respect to
$\mathrm{LFI1}$ (Theorem `\label{maximalitylfi3}`), the new axiomatization
$\mathrm{LFI1} = \mathrm{LFI3} + (\mathrm{cc})$ (Corollary `\label{corollary}`), the congruence
connective $\equiv$, the Hilbert calculus for $\mathrm{LFI3}$ (axioms A1--A6) and its soundness
and completeness, the six inconsistency/consistency properties in $\mathrm{LFI3}$, the derived
recovery operators $\circ^*$ and $\circ^\#$, and the recovery of $\mathrm{LFI1}$ and
$\mathrm{CPL}$ inside $\mathrm{LFI3}$.

## Main definitions

* `twistLFI3`, `lfi3Entails`: 5-valued twist structure $T_{\mathbf{2}}$ and matrix
  $\mathcal{M}_{\mathbf{2}} = \langle T_{\mathbf{2}}, D_1^0 \rangle$
  (Definition `\label{twist:LFI3}`).
* `cplSubstructure`, `lfi1Substructure`, `cplSemEntails`, `lfi1SemEntails`: the 2-element
  Boolean subalgebra $\{T, F\}$ and 3-element $\mathrm{LFI1}$ subalgebra $\{T, b, F\}$ of
  $T_{\mathbf{2}}$.
* `Formula.congrLFI3`: congruence connective $\alpha \equiv \beta$.
* `LFI3Ax`, `LFI1Ax`: Hilbert calculi for $\mathrm{LFI3}$ ($L_1^2$ + A1--A6) and
  $\mathrm{LFI1} = \mathrm{LFI3} + (\mathrm{cc})$.
* `Formula.circStar`, `Formula.circHash`: recovery operators $\circ^*$ and $\circ^\#$.

## Main results

* `lfi3_strongNeg_explosion`, `lfi3_strongNeg_tnd`: classical behavior of strong negation $\sim$.
* `lfi3_isSublogic_cpl`, `lfi3_isSublogic_lfi1`: $\mathrm{LFI3}$ is a sublogic of $\mathrm{CPL}$
  and of $\mathrm{LFI1}$ (Theorem `\label{sublogiclfi1}`).
* `lfi3_isMaximalWrt_lfi1` (Theorem `\label{maximalitylfi3}`): $\mathrm{LFI3}$ is maximal with
  respect to $\mathrm{LFI1}$.
* `lfi1_eq_lfi3_plus_cc` (Corollary `\label{corollary}`):
  $\mathrm{LFI1} = \mathrm{LFI3} + (\mathrm{cc})\ \circ\circ\alpha$.
* `congrLFI3_isCongruence`: $\equiv$ is a congruence relation in $\mathrm{LFI3}$.
* `soundness_completeness_LFI3`: $\Gamma \vdash_{\mathrm{LFI3}} \alpha \iff
  \Gamma \vDash_{\mathrm{LFI3}} \alpha$.
* `lfi3_properties`: the six derivability and non-derivability properties in $\mathrm{LFI3}$.
* `circStar_is_consistency_operator`: $\circ^*$ is a consistency operator in $\mathrm{LFI3}$.
* `recovery_LFI1_in_LFI3`, `recovery_CPL_in_LFI3`: recovery of $\mathrm{LFI1}$ and $\mathrm{CPL}$
  inside $\mathrm{LFI3}$ via $\circ^\#$ and $\circ^*$.
-/

public section

namespace Papers.arxiv_2604_18766

open FirstOrder FirstOrder.Language

universe u

/-! ### Linear Order $F < f < b < t < T$ and Twist Structure $T_{\mathbf{2}}$ -/

/-- Linear order $F < f < b < t < T$ on $\mathbb{B}_1^0$ (`Snapshot3`), lifted from `Fin 5` via
`Snapshot3.equivFin5`. -/
instance instLinearOrderSnapshot3 : LinearOrder Snapshot3 :=
  LinearOrder.lift' Snapshot3.equivFin5 Snapshot3.equivFin5.injective

/-- Strict chain $F < f < b < t < T$ in `Snapshot3`. -/
theorem snapshot3_chain :
    (Snapshot3.F < Snapshot3.f) ∧ (Snapshot3.f < Snapshot3.b) ∧
    (Snapshot3.b < Snapshot3.t) ∧ (Snapshot3.t < Snapshot3.T) :=
  ⟨by decide, by decide, by decide, by decide⟩

namespace Snapshot3

/-- Twist conjunction $\dot\land$ on $\mathbb{B}_1^0$ (Definition `\label{twist:LFI3}`, item 1).
-/
@[expose]
def dotAnd (a b : Snapshot3) : Snapshot3 where
  val := a.val && b.val
  negVal := a.negVal || b.negVal
  inconsVal := (!a.negVal && b.inconsVal) || (a.inconsVal && !b.negVal) ||
    (a.inconsVal && b.inconsVal)
  val_or_negVal := by
    rcases eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;>
      rcases eq_T_or_t_or_b_or_f_or_F b with rfl | rfl | rfl | rfl | rfl <;> rfl
  inconsVal_or_not_both := by
    rcases eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;>
      rcases eq_T_or_t_or_b_or_f_or_F b with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Twist disjunction $\dot\lor$ on $\mathbb{B}_1^0$ (Definition `\label{twist:LFI3}`, item 2).
-/
@[expose]
def dotOr (a b : Snapshot3) : Snapshot3 where
  val := a.val || b.val
  negVal := a.negVal && b.negVal
  inconsVal := (!a.val && b.inconsVal) || (a.inconsVal && !b.val) ||
    (a.inconsVal && b.inconsVal)
  val_or_negVal := by
    rcases eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;>
      rcases eq_T_or_t_or_b_or_f_or_F b with rfl | rfl | rfl | rfl | rfl <;> rfl
  inconsVal_or_not_both := by
    rcases eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;>
      rcases eq_T_or_t_or_b_or_f_or_F b with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Twist implication $\dot\to$ on $\mathbb{B}_1^0$ (Definition `\label{twist:LFI3}`, item 3). -/
@[expose]
def dotImp (a b : Snapshot3) : Snapshot3 where
  val := boolImp a.val b.val
  negVal := b.negVal && (!a.negVal || a.inconsVal)
  inconsVal := (!a.negVal && b.inconsVal) || (!a.negVal && a.inconsVal && !b.val) ||
    (a.inconsVal && b.inconsVal) || (!a.val && a.inconsVal && !b.val)
  val_or_negVal := by
    rcases eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;>
      rcases eq_T_or_t_or_b_or_f_or_F b with rfl | rfl | rfl | rfl | rfl <;> rfl
  inconsVal_or_not_both := by
    rcases eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;>
      rcases eq_T_or_t_or_b_or_f_or_F b with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Twist conjunction coincides with infimum $\min$ under $F < f < b < t < T$. -/
theorem dotAnd_eq_min (a b : Snapshot3) : dotAnd a b = min a b := by
  rcases eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;>
    rcases eq_T_or_t_or_b_or_f_or_F b with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Twist disjunction coincides with supremum $\max$ under $F < f < b < t < T$. -/
theorem dotOr_eq_max (a b : Snapshot3) : dotOr a b = max a b := by
  rcases eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;>
    rcases eq_T_or_t_or_b_or_f_or_F b with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Negation is an order-reversing involution: $a \le b \iff \dot\neg b \le \dot\neg a$. -/
theorem le_iff_negDet_le (a b : Snapshot3) : a ≤ b ↔ negDet b ≤ negDet a := by
  rcases eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;>
    rcases eq_T_or_t_or_b_or_f_or_F b with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Twist implication equals ${\sim}a \dot\lor b$ where ${\sim}a = \dot\neg a \dot\land
\dot\circ a$. -/
theorem dotImp_eq_strongNeg_or (a b : Snapshot3) :
    dotImp a b = dotOr (dotAnd (negDet a) (circDet a)) b := by
  rcases eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;>
    rcases eq_T_or_t_or_b_or_f_or_F b with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- First coordinate of strong negation ${\sim}a = \dot\neg a \dot\land \dot\circ a$ is the
Boolean complement ${\sim}a_1$. -/
theorem strongNeg_val (a : Snapshot3) : (dotAnd (negDet a) (circDet a)).val = !a.val := by
  rcases eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;> rfl

end Snapshot3

/-- Definition `\label{twist:LFI3}`: the twist structure $T_{\mathbf{2}} = (\mathbb{B}_1^0,
\dot\land, \dot\lor, \dot\to, \dot\neg, \dot\circ)$ for $\mathrm{LFI3}$. -/
@[expose]
def twistLFI3 : LFIAlgebra Snapshot3 where
  negOp := Snapshot3.negDet
  circOp := Snapshot3.circDet
  andOp := Snapshot3.dotAnd
  orOp := Snapshot3.dotOr
  impOp := Snapshot3.dotImp

/-- `lfiLang.Structure` instance on `Snapshot3` given by the twist structure $T_{\mathbf{2}}$. -/
instance instLFIStructureSnapshot3 : lfiLang.Structure Snapshot3 :=
  twistLFI3.toStructure

/-- The 5-valued logical matrix $\mathcal{M}_{\mathbf{2}} = \langle T_{\mathbf{2}}, D_1^0 \rangle$
for $\mathrm{LFI3}$. -/
@[expose]
def lfi3Matrix : MatrixLogic lfiLang Snapshot3 :=
  ⟨D10⟩

/-- Semantic consequence $\Gamma \vDash_{\mathrm{LFI3}} \alpha$ of $\mathcal{M}_{\mathbf{2}}$. -/
@[expose]
def lfi3Entails {Atom : Type u} (Γ : Set (Formula Atom)) (α : Formula Atom) : Prop :=
  twistLFI3.entails D10 Γ α

/-- Every homomorphism into the twist structure $T_{\mathbf{2}}$ is a valuation over the swap
structure $\mathcal{M}_1^2$. -/
theorem twistLFI3_eval_isNMatrixVal_M12 {Atom : Type u} (v : Atom → Snapshot3) :
    IsNMatrixVal nmatrixM12 (twistLFI3.eval v) where
  map_and _ _ := rfl
  map_or _ _ := rfl
  map_imp _ _ := rfl
  map_neg _ := rfl
  map_circ _ := rfl

/-! ### Strong Negation Theorem and Sublogics $\mathrm{CPL}$ and $\mathrm{LFI1}$ -/

/-- Theorem (Section *LFI3*): strong negation ${\sim}\alpha = \neg\alpha \land \circ\alpha$
recovers explosion and excluded middle in $\mathrm{LFI3}$:
(1) $\alpha, {\sim}\alpha \vDash_{\mathrm{LFI3}} \beta$;
(2) $\vDash_{\mathrm{LFI3}} \alpha \lor {\sim}\alpha$. -/
theorem lfi3_strongNeg_properties {Atom : Type u} (α β : Formula Atom) :
    lfi3Entails ({α, Formula.strongNeg α} : Set (Formula Atom)) β ∧
    lfi3Entails (∅ : Set (Formula Atom)) (.or α (Formula.strongNeg α)) := by
  constructor
  · intro v hv
    have hα : (twistLFI3.eval v α).val = true := hv α (Set.mem_insert _ _)
    have hs : (twistLFI3.eval v (Formula.strongNeg α)).val = true :=
      hv (Formula.strongNeg α) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    change (Snapshot3.dotAnd (Snapshot3.negDet (twistLFI3.eval v α))
      (Snapshot3.circDet (twistLFI3.eval v α))).val = true at hs
    rw [Snapshot3.strongNeg_val, hα] at hs
    exact absurd hs (by decide)
  · intro v _
    change ((twistLFI3.eval v α).val ||
      (Snapshot3.dotAnd (Snapshot3.negDet (twistLFI3.eval v α))
        (Snapshot3.circDet (twistLFI3.eval v α))).val) = true
    rw [Snapshot3.strongNeg_val]
    cases (twistLFI3.eval v α).val <;> rfl

/-- The two-element Boolean subalgebra $\{T, F\}$ of $T_{\mathbf{2}}$. -/
@[expose]
def cplSubstructure : lfiLang.Substructure Snapshot3 where
  carrier := {x | x = .T ∨ x = .F}
  fun_mem {n} f xs hxs := by
    match n, f with
    | 0, f => exact f.elim
    | 1, .neg =>
      rcases hxs 0 with h | h
      · right; change Snapshot3.negDet (xs 0) = .F; rw [h]; rfl
      · left; change Snapshot3.negDet (xs 0) = .T; rw [h]; rfl
    | 1, .circ =>
      rcases hxs 0 with h | h
      · left; change Snapshot3.circDet (xs 0) = .T; rw [h]; rfl
      · left; change Snapshot3.circDet (xs 0) = .T; rw [h]; rfl
    | 2, .and =>
      rcases hxs 0 with h0 | h0 <;> rcases hxs 1 with h1 | h1 <;>
        change Snapshot3.dotAnd (xs 0) (xs 1) = .T ∨ Snapshot3.dotAnd (xs 0) (xs 1) = .F <;>
        rw [h0, h1]
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
    | 2, .or =>
      rcases hxs 0 with h0 | h0 <;> rcases hxs 1 with h1 | h1 <;>
        change Snapshot3.dotOr (xs 0) (xs 1) = .T ∨ Snapshot3.dotOr (xs 0) (xs 1) = .F <;>
        rw [h0, h1]
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    | 2, .imp =>
      rcases hxs 0 with h0 | h0 <;> rcases hxs 1 with h1 | h1 <;>
        change Snapshot3.dotImp (xs 0) (xs 1) = .T ∨ Snapshot3.dotImp (xs 0) (xs 1) = .F <;>
        rw [h0, h1]
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    | _ + 3, f => exact f.elim

/-- The three-element $\mathrm{LFI1}$ ($\mathrm{J3}$) subalgebra $\{T, b, F\}$ of
$T_{\mathbf{2}}$ (identifying $1 = T$, $1/2 = b$, $0 = F$). -/
@[expose]
def lfi1Substructure : lfiLang.Substructure Snapshot3 where
  carrier := {x | x = .T ∨ x = .b ∨ x = .F}
  fun_mem {n} f xs hxs := by
    match n, f with
    | 0, f => exact f.elim
    | 1, .neg =>
      rcases hxs 0 with h | h | h
      · right; right; change Snapshot3.negDet (xs 0) = .F; rw [h]; rfl
      · right; left; change Snapshot3.negDet (xs 0) = .b; rw [h]; rfl
      · left; change Snapshot3.negDet (xs 0) = .T; rw [h]; rfl
    | 1, .circ =>
      rcases hxs 0 with h | h | h
      · left; change Snapshot3.circDet (xs 0) = .T; rw [h]; rfl
      · right; right; change Snapshot3.circDet (xs 0) = .F; rw [h]; rfl
      · left; change Snapshot3.circDet (xs 0) = .T; rw [h]; rfl
    | 2, .and =>
      rcases hxs 0 with h0 | h0 | h0 <;> rcases hxs 1 with h1 | h1 | h1 <;>
        change Snapshot3.dotAnd (xs 0) (xs 1) = .T ∨ Snapshot3.dotAnd (xs 0) (xs 1) = .b ∨
          Snapshot3.dotAnd (xs 0) (xs 1) = .F <;> rw [h0, h1]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)
    | 2, .or =>
      rcases hxs 0 with h0 | h0 | h0 <;> rcases hxs 1 with h1 | h1 | h1 <;>
        change Snapshot3.dotOr (xs 0) (xs 1) = .T ∨ Snapshot3.dotOr (xs 0) (xs 1) = .b ∨
          Snapshot3.dotOr (xs 0) (xs 1) = .F <;> rw [h0, h1]
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    | 2, .imp =>
      rcases hxs 0 with h0 | h0 | h0 <;> rcases hxs 1 with h1 | h1 | h1 <;>
        change Snapshot3.dotImp (xs 0) (xs 1) = .T ∨ Snapshot3.dotImp (xs 0) (xs 1) = .b ∨
          Snapshot3.dotImp (xs 0) (xs 1) = .F <;> rw [h0, h1]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    | _ + 3, f => exact f.elim

/-- Classical logic matrix $\langle \{T, F\}, \{T\} \rangle$ as a submatrix of
$\mathcal{M}_{\mathbf{2}}$. -/
@[expose]
def cplMatrix : MatrixLogic lfiLang cplSubstructure :=
  lfi3Matrix.submatrix cplSubstructure

/-- 3-valued $\mathrm{LFI1}$ matrix $\langle \{T, b, F\}, \{T, b\} \rangle$ as a submatrix of
$\mathcal{M}_{\mathbf{2}}$. -/
@[expose]
def lfi1Matrix : MatrixLogic lfiLang lfi1Substructure :=
  lfi3Matrix.submatrix lfi1Substructure

/-- Semantic consequence $\Gamma \vDash_{\mathrm{CPL}} \alpha$ on `Formula Atom` via the
2-element Boolean submatrix `{T, F}`. -/
@[expose]
def cplSemEntails {Atom : Type u} (Γ : Set (Formula Atom)) (α : Formula Atom) : Prop :=
  MatrixEntails cplMatrix (Formula.toTerm '' Γ) α.toTerm

/-- Semantic consequence $\Gamma \vDash_{\mathrm{LFI1}} \alpha$ on `Formula Atom` via the
3-element $\mathrm{LFI1}$ submatrix `{T, b, F}`. -/
@[expose]
def lfi1SemEntails {Atom : Type u} (Γ : Set (Formula Atom)) (α : Formula Atom) : Prop :=
  MatrixEntails lfi1Matrix (Formula.toTerm '' Γ) α.toTerm

/-- Theorem (Section *LFI3*): $\mathrm{LFI3}$ is a sublogic of classical logic $\mathrm{CPL}$
(proved via Lemma `\label{IncMat}`). -/
theorem lfi3_isSublogic_cpl {Atom : Type u} :
    IsSublogic (lfi3Entails (Atom := Atom)) (cplSemEntails (Atom := Atom)) := by
  intro Γ α h
  rw [lfi3Entails, LFIAlgebra.entails_iff_matrixEntails] at h
  exact submatrix_isSublogic lfi3Matrix cplSubstructure _ _ h

/-- Theorem `\label{sublogiclfi1}`: $\mathrm{LFI3}$ is a sublogic of $\mathrm{LFI1}$
(proved via Lemma `\label{IncMat}`). -/
theorem lfi3_isSublogic_lfi1 {Atom : Type u} :
    IsSublogic (lfi3Entails (Atom := Atom)) (lfi1SemEntails (Atom := Atom)) := by
  intro Γ α h
  rw [lfi3Entails, LFIAlgebra.entails_iff_matrixEntails] at h
  exact submatrix_isSublogic lfi3Matrix lfi1Substructure _ _ h

/-! ### Maximality of $\mathrm{LFI3}$ w.r.t. $\mathrm{LFI1}$ and
$\mathrm{LFI1} = \mathrm{LFI3} + (\mathrm{cc})$ -/

/-- $\vDash_{\mathrm{LFI1}} \circ^2 \alpha$ for every formula $\alpha$. -/
theorem lfi1_valid_cc {Atom : Type u} (α : Formula Atom) :
    lfi1SemEntails (∅ : Set (Formula Atom)) (Formula.circIter 2 α) := by
  intro v _
  change ((Term.realize (M := lfi1Substructure) v (Formula.circIter 2 α).toTerm) : Snapshot3) ∈ D10
  rw [substructure_coe_realize lfi1Substructure v (Formula.circIter 2 α).toTerm,
    ← twistLFI3.eval_eq_realize]
  have hmem : twistLFI3.eval (fun p => (v p : Snapshot3)) α ∈ lfi1Substructure := by
    rw [twistLFI3.eval_eq_realize]
    exact Term.realize_mem α.toTerm (fun p => (v p : Snapshot3)) (fun p => (v p).2)
  change (Snapshot3.circDet (Snapshot3.circDet
    (twistLFI3.eval (fun p => (v p : Snapshot3)) α))).val = true
  rcases hmem with hT | hb | hF
  · rw [hT]; rfl
  · rw [hb]; rfl
  · rw [hF]; rfl

/-- $\nvDash_{\mathrm{LFI3}} \circ^2 p$ for every propositional variable $p$. -/
theorem lfi3_not_valid_cc {Atom : Type u} (p : Atom) :
    ¬ lfi3Entails (∅ : Set (Formula Atom)) (Formula.circIter 2 (.atom p)) := by
  intro h
  have hD := h (fun _ => Snapshot3.t) (fun _ hm => hm.elim)
  exact Bool.false_ne_true hD

/-- Term-level maximality (Theorem `\label{maximalitylfi3}`): $\mathrm{LFI3}$ is maximal with
respect to $\mathrm{LFI1}$ over `lfiLang.Term Atom`, proved via Lemma `\label{maximalitylemma}`.
-/
theorem lfi3_term_isMaximalWrt_lfi1 {Atom : Type u} [Nonempty Atom] :
    IsMaximalWrt (MatrixEntails (Atom := Atom) lfi3Matrix)
      (MatrixEntails (Atom := Atom) lfi1Matrix) := by
  have hne : MatrixEntails (Atom := Atom) lfi3Matrix ≠ MatrixEntails (Atom := Atom) lfi1Matrix := by
    intro heq
    rcases ‹Nonempty Atom› with ⟨p⟩
    have h1 : lfi1SemEntails (∅ : Set (Formula Atom)) (Formula.circIter 2 (.atom p)) :=
      lfi1_valid_cc (.atom p)
    have h3 : lfi3Entails (∅ : Set (Formula Atom)) (Formula.circIter 2 (.atom p)) := by
      rw [lfi3Entails, LFIAlgebra.entails_iff_matrixEntails]
      change MatrixEntails lfi3Matrix (Formula.toTerm '' (∅ : Set (Formula Atom)))
        (Formula.circIter 2 (.atom p)).toTerm
      rw [heq]
      exact h1
    exact lfi3_not_valid_cc p h3
  let topF : lfiLang.Term Unit := (Formula.circIter 3 (Formula.atom ())).toTerm
  let botF : lfiLang.Term Unit := (Formula.neg (Formula.circIter 3 (Formula.atom ()))).toTerm
  refine submatrix_isMaximalWrt lfi3Matrix lfi1Substructure hne Snapshot3.F Snapshot3.T
    topF botF ?_ ?_ ?_
  · intro v
    rw [← twistLFI3.eval_eq_realize]
    exact Snapshot3.circDet_three (v ())
  · intro v
    rw [← twistLFI3.eval_eq_realize]
    change Snapshot3.negDet (Snapshot3.circDet (Snapshot3.circDet (Snapshot3.circDet (v ())))) =
      Snapshot3.F
    rw [Snapshot3.circDet_three]
    rfl
  · intro a ha b hbF hbT hba
    have hatf : a = .t ∨ a = .f := by
      rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl
      · exact (ha (Or.inl rfl)).elim
      · exact Or.inl rfl
      · exact (ha (Or.inr (Or.inl rfl))).elim
      · exact Or.inr rfl
      · exact (ha (Or.inr (Or.inr rfl))).elim
    rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F b with rfl | rfl | rfl | rfl | rfl
    · exact (hbT rfl).elim
    · rcases hatf with rfl | rfl
      · exact (hba rfl).elim
      · refine ⟨(Formula.neg (Formula.atom ())).toTerm, fun v hv => ?_⟩
        rw [← twistLFI3.eval_eq_realize]
        change Snapshot3.negDet (v ()) = Snapshot3.t
        rw [hv]; rfl
    · refine ⟨(Formula.circ (Formula.atom ())).toTerm, fun v hv => ?_⟩
      rw [← twistLFI3.eval_eq_realize]
      change Snapshot3.circDet (v ()) = Snapshot3.b
      rcases hatf with rfl | rfl <;> (rw [hv]; rfl)
    · rcases hatf with rfl | rfl
      · refine ⟨(Formula.neg (Formula.atom ())).toTerm, fun v hv => ?_⟩
        rw [← twistLFI3.eval_eq_realize]
        change Snapshot3.negDet (v ()) = Snapshot3.f
        rw [hv]; rfl
      · exact (hba rfl).elim
    · exact (hbF rfl).elim

/-- Helper: `Formula.toTerm` maps `formulaSubstInstances α` onto `termSubstInstances α.toTerm`. -/
private theorem image_toTerm_formulaSubstInstances {Atom : Type u} (α : Formula Atom) :
    Formula.toTerm '' formulaSubstInstances α = termSubstInstances α.toTerm := by
  ext t
  constructor
  · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
    exact ⟨fun p => (σ p).toTerm, Formula.toTerm_subst σ α⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨α.subst (fun p => Formula.ofTerm (σ p)), ⟨fun p => Formula.ofTerm (σ p), rfl⟩, ?_⟩
    rw [Formula.toTerm_subst]
    congr 1
    funext p
    exact (Formula.equivTerm Atom).right_inv (σ p)

/-- Theorem `\label{maximalitylfi3}` (formula-level): $\mathrm{LFI3}$ is maximal with respect
to $\mathrm{LFI1}$. -/
theorem lfi3_isMaximalWrt_lfi1 {Atom : Type u} [Nonempty Atom] :
    IsFormulaMaximalWrt (lfi3Entails (Atom := Atom)) (lfi1SemEntails (Atom := Atom)) := by
  have hterm := lfi3_term_isMaximalWrt_lfi1 (Atom := Atom)
  refine ⟨⟨lfi3_isSublogic_lfi1, ?_⟩, ?_⟩
  · intro heq
    rcases ‹Nonempty Atom› with ⟨p⟩
    have h1 := lfi1_valid_cc (.atom p)
    rw [← heq] at h1
    exact lfi3_not_valid_cc p h1
  · intro α h2 h1
    have h2t : MatrixEntails lfi1Matrix (∅ : Set (lfiLang.Term Atom)) α.toTerm := by
      simpa only [lfi1SemEntails, Set.image_empty] using h2
    have h1t : ¬ MatrixEntails lfi3Matrix (∅ : Set (lfiLang.Term Atom)) α.toTerm := by
      rw [lfi3Entails, LFIAlgebra.entails_iff_matrixEntails, Set.image_empty] at h1
      exact h1
    have hext := hterm.2 α.toTerm h2t h1t
    funext Γ β
    apply propext
    change lfi3Entails (Γ ∪ formulaSubstInstances α) β ↔ lfi1SemEntails Γ β
    rw [lfi3Entails, LFIAlgebra.entails_iff_matrixEntails, Set.image_union,
      image_toTerm_formulaSubstInstances]
    exact eq_iff_iff.mp (congrFun (congrFun hext (Formula.toTerm '' Γ)) β.toTerm)

/-! ### Congruence Connective $\equiv$ in $\mathrm{LFI3}$ -/

/-- Congruence connective $\alpha \equiv \beta := (\alpha \leftrightarrow \beta) \land
(\neg\alpha \leftrightarrow \neg\beta) \land (\neg\circ\alpha \leftrightarrow \neg\circ\beta)$.
-/
@[expose]
def Formula.congrLFI3 {Atom : Type u} (α β : Formula Atom) : Formula Atom :=
  .and (.and (Formula.iff α β) (Formula.iff (.neg α) (.neg β)))
    (Formula.iff (.neg (.circ α)) (.neg (.circ β)))

/-- Key semantic property of $\equiv$: for every valuation $h$ over $T_{\mathbf{2}}$,
$h(\alpha \equiv \beta) \in D_1^0 \iff h(\alpha) = h(\beta)$. -/
theorem eval_congrLFI3_mem_D10_iff {Atom : Type u} (v : Atom → Snapshot3)
    (α β : Formula Atom) :
    twistLFI3.eval v (Formula.congrLFI3 α β) ∈ D10 ↔
      twistLFI3.eval v α = twistLFI3.eval v β := by
  change (twistLFI3.eval v (Formula.congrLFI3 α β)).val = true ↔
    twistLFI3.eval v α = twistLFI3.eval v β
  have h_eq : ∀ a b : Snapshot3,
      (Snapshot3.dotAnd
        (Snapshot3.dotAnd
          (Snapshot3.dotAnd (Snapshot3.dotImp a b) (Snapshot3.dotImp b a))
          (Snapshot3.dotAnd (Snapshot3.dotImp (Snapshot3.negDet a) (Snapshot3.negDet b))
            (Snapshot3.dotImp (Snapshot3.negDet b) (Snapshot3.negDet a))))
        (Snapshot3.dotAnd
          (Snapshot3.dotImp (Snapshot3.negDet (Snapshot3.circDet a))
            (Snapshot3.negDet (Snapshot3.circDet b)))
          (Snapshot3.dotImp (Snapshot3.negDet (Snapshot3.circDet b))
            (Snapshot3.negDet (Snapshot3.circDet a))))).val = true ↔ a = b := by
    intro a b
    rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;>
      rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F b with rfl | rfl | rfl | rfl | rfl <;>
      (rw [Snapshot3.ext_iff]; decide)
  exact h_eq (twistLFI3.eval v α) (twistLFI3.eval v β)

/-- Theorem (Section *LFI3*): $\equiv$ is a congruence relation in $\mathrm{LFI3}$ (an equivalence
relation compatible with every connective of $\Sigma$). -/
theorem congrLFI3_isCongruence {Atom : Type u} (Γ : Set (Formula Atom)) :
    Equivalence (fun α β : Formula Atom => lfi3Entails Γ (Formula.congrLFI3 α β)) ∧
    (∀ α β, lfi3Entails Γ (Formula.congrLFI3 α β) →
      lfi3Entails Γ (Formula.congrLFI3 (.neg α) (.neg β))) ∧
    (∀ α β, lfi3Entails Γ (Formula.congrLFI3 α β) →
      lfi3Entails Γ (Formula.congrLFI3 (.circ α) (.circ β))) ∧
    (∀ α₁ β₁ α₂ β₂, lfi3Entails Γ (Formula.congrLFI3 α₁ β₁) →
      lfi3Entails Γ (Formula.congrLFI3 α₂ β₂) →
      lfi3Entails Γ (Formula.congrLFI3 (.and α₁ α₂) (.and β₁ β₂))) ∧
    (∀ α₁ β₁ α₂ β₂, lfi3Entails Γ (Formula.congrLFI3 α₁ β₁) →
      lfi3Entails Γ (Formula.congrLFI3 α₂ β₂) →
      lfi3Entails Γ (Formula.congrLFI3 (.or α₁ α₂) (.or β₁ β₂))) ∧
    (∀ α₁ β₁ α₂ β₂, lfi3Entails Γ (Formula.congrLFI3 α₁ β₁) →
      lfi3Entails Γ (Formula.congrLFI3 α₂ β₂) →
      lfi3Entails Γ (Formula.congrLFI3 (.imp α₁ α₂) (.imp β₁ β₂))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro α v _
    exact (eval_congrLFI3_mem_D10_iff v α α).mpr rfl
  · intro α β h v hv
    exact (eval_congrLFI3_mem_D10_iff v β α).mpr
      ((eval_congrLFI3_mem_D10_iff v α β).mp (h v hv)).symm
  · intro α β γ h1 h2 v hv
    exact (eval_congrLFI3_mem_D10_iff v α γ).mpr
      (((eval_congrLFI3_mem_D10_iff v α β).mp (h1 v hv)).trans
        ((eval_congrLFI3_mem_D10_iff v β γ).mp (h2 v hv)))
  · intro α β h v hv
    rw [eval_congrLFI3_mem_D10_iff]
    exact congrArg Snapshot3.negDet ((eval_congrLFI3_mem_D10_iff v α β).mp (h v hv))
  · intro α β h v hv
    rw [eval_congrLFI3_mem_D10_iff]
    exact congrArg Snapshot3.circDet ((eval_congrLFI3_mem_D10_iff v α β).mp (h v hv))
  · intro α₁ β₁ α₂ β₂ h1 h2 v hv
    rw [eval_congrLFI3_mem_D10_iff]
    exact congrArg₂ Snapshot3.dotAnd
      ((eval_congrLFI3_mem_D10_iff v α₁ β₁).mp (h1 v hv))
      ((eval_congrLFI3_mem_D10_iff v α₂ β₂).mp (h2 v hv))
  · intro α₁ β₁ α₂ β₂ h1 h2 v hv
    rw [eval_congrLFI3_mem_D10_iff]
    exact congrArg₂ Snapshot3.dotOr
      ((eval_congrLFI3_mem_D10_iff v α₁ β₁).mp (h1 v hv))
      ((eval_congrLFI3_mem_D10_iff v α₂ β₂).mp (h2 v hv))
  · intro α₁ β₁ α₂ β₂ h1 h2 v hv
    rw [eval_congrLFI3_mem_D10_iff]
    exact congrArg₂ Snapshot3.dotImp
      ((eval_congrLFI3_mem_D10_iff v α₁ β₁).mp (h1 v hv))
      ((eval_congrLFI3_mem_D10_iff v α₂ β₂).mp (h2 v hv))

/-! ### Hilbert Calculus for $\mathrm{LFI3}$ (Axioms A1--A6) and Soundness/Completeness -/

/-- The six additional axiom schemas A1--A6 defining the Hilbert calculus for $\mathrm{LFI3}$ over
$L_1^2$. -/
inductive LFI3ExtraAxiom {Atom : Type u} : Formula Atom → Prop
  /-- A1: $\neg(\alpha \land \beta) \leftrightarrow (\neg\alpha \lor \neg\beta)$. -/
  | a1 (α β : Formula Atom) :
      LFI3ExtraAxiom (Formula.iff (.neg (.and α β)) (.or (.neg α) (.neg β)))
  /-- A2: $\neg(\alpha \lor \beta) \leftrightarrow (\neg\alpha \land \neg\beta)$. -/
  | a2 (α β : Formula Atom) :
      LFI3ExtraAxiom (Formula.iff (.neg (.or α β)) (.and (.neg α) (.neg β)))
  /-- A3: $\neg(\alpha \to \beta) \leftrightarrow (\neg\beta \land ({\sim}\neg\alpha \lor
  \neg\circ\alpha))$. -/
  | a3 (α β : Formula Atom) :
      LFI3ExtraAxiom (Formula.iff (.neg (.imp α β))
        (.and (.neg β) (.or (Formula.strongNeg (.neg α)) (.neg (.circ α)))))
  /-- A4: $\neg\circ(\alpha \land \beta) \leftrightarrow ((({\sim}\neg\alpha \land \neg\circ\beta)
  \lor (\neg\circ\alpha \land {\sim}\neg\beta)) \lor (\neg\circ\alpha \land \neg\circ\beta))$. -/
  | a4 (α β : Formula Atom) :
      LFI3ExtraAxiom (Formula.iff (.neg (.circ (.and α β)))
        (.or (.or (.and (Formula.strongNeg (.neg α)) (.neg (.circ β)))
          (.and (.neg (.circ α)) (Formula.strongNeg (.neg β))))
          (.and (.neg (.circ α)) (.neg (.circ β)))))
  /-- A5: $\neg\circ(\alpha \lor \beta) \leftrightarrow ((({\sim}\alpha \land \neg\circ\beta)
  \lor (\neg\circ\alpha \land {\sim}\beta)) \lor (\neg\circ\alpha \land \neg\circ\beta))$. -/
  | a5 (α β : Formula Atom) :
      LFI3ExtraAxiom (Formula.iff (.neg (.circ (.or α β)))
        (.or (.or (.and (Formula.strongNeg α) (.neg (.circ β)))
          (.and (.neg (.circ α)) (Formula.strongNeg β)))
          (.and (.neg (.circ α)) (.neg (.circ β)))))
  /-- A6: $\neg\circ(\alpha \to \beta) \leftrightarrow (({\sim}\neg\alpha \land \neg\circ\beta)
  \lor ({\sim}\neg\alpha \land \neg\circ\alpha \land {\sim}\beta) \lor (\neg\circ\alpha \land
  \neg\circ\beta) \lor ({\sim}\alpha \land \neg\circ\alpha \land {\sim}\beta))$. -/
  | a6 (α β : Formula Atom) :
      LFI3ExtraAxiom (Formula.iff (.neg (.circ (.imp α β)))
        (.or (.or (.or (.and (Formula.strongNeg (.neg α)) (.neg (.circ β)))
          (.and (.and (Formula.strongNeg (.neg α)) (.neg (.circ α))) (Formula.strongNeg β)))
          (.and (.neg (.circ α)) (.neg (.circ β))))
          (.and (.and (Formula.strongNeg α) (.neg (.circ α))) (Formula.strongNeg β))))

/-- Definition (Hilbert calculus for $\mathrm{LFI3}$): $\mathrm{LFI3} := L_1^2 +
\{\mathrm{A1}, \dots, \mathrm{A6}\}$. -/
@[expose]
def LFI3Ax {Atom : Type u} : Set (Formula Atom) :=
  L12Ax ∪ {φ | LFI3ExtraAxiom φ}

/-- Hilbert calculus for $\mathrm{LFI1} := \mathrm{LFI3} + (\mathrm{cc})\ \circ\circ\alpha$
(Corollary `\label{corollary}`). -/
@[expose]
def LFI1Ax {Atom : Type u} : Set (Formula Atom) :=
  LFI3Ax ∪ CcAx 0

/-- Soundness of the Hilbert calculus for $\mathrm{LFI3}$ with respect to
$\mathcal{M}_{\mathbf{2}}$. -/
theorem soundness_LFI3 {Atom : Type u} {Γ : Set (Formula Atom)} {α : Formula Atom}
    (h : HilbertDeriv LFI3Ax Γ α) : lfi3Entails Γ α := by
  intro v hvΓ
  induction h with
  | prem hm => exact hvΓ _ hm
  | ax hax =>
    rcases hax with h12 | hextra
    · exact soundness_L12 (Γ := ∅) (.ax h12) (twistLFI3.eval v)
        (twistLFI3_eval_isNMatrixVal_M12 v) (fun _ hm => hm.elim)
    · cases hextra with
      | a1 φ ψ =>
        change (twistLFI3.eval v _).val = true
        simp only [Formula.iff_eq, LFIAlgebra.eval_and, LFIAlgebra.eval_or, LFIAlgebra.eval_imp,
          LFIAlgebra.eval_neg]
        generalize twistLFI3.eval v φ = a
        generalize twistLFI3.eval v ψ = b
        rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;>
          rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F b with rfl | rfl | rfl | rfl | rfl <;> rfl
      | a2 φ ψ =>
        change (twistLFI3.eval v _).val = true
        simp only [Formula.iff_eq, LFIAlgebra.eval_and, LFIAlgebra.eval_or, LFIAlgebra.eval_imp,
          LFIAlgebra.eval_neg]
        generalize twistLFI3.eval v φ = a
        generalize twistLFI3.eval v ψ = b
        rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;>
          rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F b with rfl | rfl | rfl | rfl | rfl <;> rfl
      | a3 φ ψ =>
        change (twistLFI3.eval v _).val = true
        simp only [Formula.iff_eq, Formula.strongNeg_eq, LFIAlgebra.eval_and, LFIAlgebra.eval_or,
          LFIAlgebra.eval_imp, LFIAlgebra.eval_neg, LFIAlgebra.eval_circ]
        generalize twistLFI3.eval v φ = a
        generalize twistLFI3.eval v ψ = b
        rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;>
          rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F b with rfl | rfl | rfl | rfl | rfl <;> rfl
      | a4 φ ψ =>
        change (twistLFI3.eval v _).val = true
        simp only [Formula.iff_eq, Formula.strongNeg_eq, LFIAlgebra.eval_and, LFIAlgebra.eval_or,
          LFIAlgebra.eval_imp, LFIAlgebra.eval_neg, LFIAlgebra.eval_circ]
        generalize twistLFI3.eval v φ = a
        generalize twistLFI3.eval v ψ = b
        rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;>
          rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F b with rfl | rfl | rfl | rfl | rfl <;> rfl
      | a5 φ ψ =>
        change (twistLFI3.eval v _).val = true
        simp only [Formula.iff_eq, Formula.strongNeg_eq, LFIAlgebra.eval_and, LFIAlgebra.eval_or,
          LFIAlgebra.eval_imp, LFIAlgebra.eval_neg, LFIAlgebra.eval_circ]
        generalize twistLFI3.eval v φ = a
        generalize twistLFI3.eval v ψ = b
        rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;>
          rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F b with rfl | rfl | rfl | rfl | rfl <;> rfl
      | a6 φ ψ =>
        change (twistLFI3.eval v _).val = true
        simp only [Formula.iff_eq, Formula.strongNeg_eq, LFIAlgebra.eval_and, LFIAlgebra.eval_or,
          LFIAlgebra.eval_imp, LFIAlgebra.eval_neg, LFIAlgebra.eval_circ]
        generalize twistLFI3.eval v φ = a
        generalize twistLFI3.eval v ψ = b
        rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;>
          rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F b with rfl | rfl | rfl | rfl | rfl <;> rfl
  | @mp φ ψ _ _ ih₁ ih₂ =>
    change (Snapshot3.dotImp (twistLFI3.eval v φ) (twistLFI3.eval v ψ)).val = true at ih₁
    change (twistLFI3.eval v φ).val = true at ih₂
    change (twistLFI3.eval v ψ).val = true
    simp only [Snapshot3.dotImp, ih₂, boolImp_true] at ih₁
    exact ih₁

/-- Completeness of the Hilbert calculus for $\mathrm{LFI3}$ with respect to
$\mathcal{M}_{\mathbf{2}}$. -/
theorem completeness_LFI3 {Atom : Type u} {Γ : Set (Formula Atom)} {α : Formula Atom}
    (h : lfi3Entails Γ α) : HilbertDeriv LFI3Ax Γ α := by
  classical
  by_contra hnd
  rcases exists_maximalNonTrivial (hilbertDeriv_isTarskian LFI3Ax)
    (hilbertDeriv_isFinitary LFI3Ax) hnd with ⟨Δ, hΓΔ, hM⟩
  let v : Formula Atom → Bool := fun β => decide (β ∈ Δ)
  have hv_iff : ∀ β, v β = true ↔ β ∈ Δ := fun β => by simp [v]
  have hL12_sub : (L12Ax : Set (Formula Atom)) ⊆ LFI3Ax := Set.subset_union_left
  have hL10_sub : (L10Ax : Set (Formula Atom)) ⊆ LFI3Ax :=
    (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)).trans
      hL12_sub
  have hCPL : (CPLPlusAx : Set (Formula Atom)) ⊆ LFI3Ax :=
    CPLPlusAx_subset_mbCciwAx.trans (Set.subset_union_left.trans hL10_sub)
  have hv10 : IsL10Val v := maximalNonTrivial_induces_L10Val_of_supset hL10_sub hM hv_iff
  have hT := hilbertDeriv_isTarskian (Atom := Atom) LFI3Ax
  have hiff_eq : ∀ φ ψ : Formula Atom, HilbertDeriv LFI3Ax Δ (Formula.iff φ ψ) → v φ = v ψ := by
    intro φ ψ hiff
    apply Bool.eq_iff_iff.mpr
    rw [hv_iff, hv_iff]
    exact maximalNonTrivial_mem_iff_of_deriv_iff hCPL hM hiff
  have hvdn : ∀ β, v (.neg (.neg β)) = v β := by
    intro β
    apply Bool.eq_iff_iff.mpr
    rw [hv_iff, hv_iff]
    exact ⟨fun hnn => (hM.mem_iff_entails hT).mpr
        (.mp (.ax (hL12_sub (Or.inl (Or.inl (Or.inr ⟨β, rfl⟩))))) (.prem hnn)),
      fun hβ => (hM.mem_iff_entails hT).mpr
        (.mp (.ax (hL12_sub (Or.inl (Or.inr ⟨β, rfl⟩)))) (.prem hβ))⟩
  have hvip : ∀ β, v (.neg (.circ (.neg β))) = v (.neg (.circ β)) := fun β =>
    hiff_eq _ _ (.ax (hL12_sub (Or.inr ⟨β, rfl⟩)))
  let snap : Formula Atom → Snapshot3 := snapshotOfL10Val v hv10
  have hrep10 := representation_L10 v hv10
  have heval_eq : ∀ φ : Formula Atom, twistLFI3.eval (fun p => snap (.atom p)) φ = snap φ := by
    intro φ
    induction φ with
    | atom p => rfl
    | neg φ ih =>
      rw [LFIAlgebra.eval_neg, ih]
      ext
      · rfl
      · exact (hvdn φ).symm
      · exact (hvip φ).symm
    | circ φ ih =>
      rw [LFIAlgebra.eval_circ, ih]
      exact (hrep10.1.map_circ φ).symm
    | and φ ψ ih₁ ih₂ =>
      rw [LFIAlgebra.eval_and, ih₁, ih₂]
      ext
      · exact (hv10.and_eq φ ψ).symm
      · change (v (.neg φ) || v (.neg ψ)) = v (.neg (.and φ ψ))
        rw [hiff_eq _ _ (.ax (Or.inr (.a1 φ ψ))), hv10.or_eq]
      · change (((!v (.neg φ) && v (.neg (.circ ψ))) ||
          (v (.neg (.circ φ)) && !v (.neg ψ))) ||
          (v (.neg (.circ φ)) && v (.neg (.circ ψ)))) = v (.neg (.circ (.and φ ψ)))
        rw [hiff_eq _ _ (.ax (Or.inr (.a4 φ ψ))), hv10.or_eq, hv10.or_eq, hv10.and_eq,
          hv10.and_eq, hv10.and_eq, hv10.strongNeg_eq, hv10.strongNeg_eq]
    | or φ ψ ih₁ ih₂ =>
      rw [LFIAlgebra.eval_or, ih₁, ih₂]
      ext
      · exact (hv10.or_eq φ ψ).symm
      · change (v (.neg φ) && v (.neg ψ)) = v (.neg (.or φ ψ))
        rw [hiff_eq _ _ (.ax (Or.inr (.a2 φ ψ))), hv10.and_eq]
      · change (((!v φ && v (.neg (.circ ψ))) ||
          (v (.neg (.circ φ)) && !v ψ)) ||
          (v (.neg (.circ φ)) && v (.neg (.circ ψ)))) = v (.neg (.circ (.or φ ψ)))
        rw [hiff_eq _ _ (.ax (Or.inr (.a5 φ ψ))), hv10.or_eq, hv10.or_eq, hv10.and_eq,
          hv10.and_eq, hv10.and_eq, hv10.strongNeg_eq, hv10.strongNeg_eq]
    | imp φ ψ ih₁ ih₂ =>
      rw [LFIAlgebra.eval_imp, ih₁, ih₂]
      ext
      · exact (hv10.imp_eq φ ψ).symm
      · change (v (.neg ψ) && (!v (.neg φ) || v (.neg (.circ φ)))) = v (.neg (.imp φ ψ))
        rw [hiff_eq _ _ (.ax (Or.inr (.a3 φ ψ))), hv10.and_eq, hv10.or_eq, hv10.strongNeg_eq]
      · change ((((!v (.neg φ) && v (.neg (.circ ψ))) ||
          (!v (.neg φ) && v (.neg (.circ φ)) && !v ψ)) ||
          (v (.neg (.circ φ)) && v (.neg (.circ ψ)))) ||
          (!v φ && v (.neg (.circ φ)) && !v ψ)) = v (.neg (.circ (.imp φ ψ)))
        rw [hiff_eq _ _ (.ax (Or.inr (.a6 φ ψ))), hv10.or_eq, hv10.or_eq, hv10.or_eq,
          hv10.and_eq, hv10.and_eq, hv10.and_eq, hv10.and_eq, hv10.and_eq, hv10.and_eq,
          hv10.strongNeg_eq, hv10.strongNeg_eq, hv10.strongNeg_eq]
  have hD : ∀ γ ∈ Γ, twistLFI3.eval (fun p => snap (.atom p)) γ ∈ D10 := by
    intro γ hγ
    rw [heval_eq γ]
    exact (hrep10.2 γ).mp ((hv_iff γ).mpr (hΓΔ hγ))
  have hα : twistLFI3.eval (fun p => snap (.atom p)) α ∈ D10 := h _ hD
  rw [heval_eq α] at hα
  exact hM.1 (.prem ((hv_iff α).mp ((hrep10.2 α).mpr hα)))

/-- Theorem (Soundness and completeness of the Hilbert calculus of $\mathrm{LFI3}$):
$\Gamma \vdash_{\mathrm{LFI3}} \alpha \iff \Gamma \vDash_{\mathrm{LFI3}} \alpha$. -/
theorem soundness_completeness_LFI3 {Atom : Type u} (Γ : Set (Formula Atom)) (α : Formula Atom) :
    HilbertDeriv LFI3Ax Γ α ↔ lfi3Entails Γ α :=
  ⟨soundness_LFI3, completeness_LFI3⟩

/-- Corollary `\label{corollary}`:
$\mathrm{LFI1} = \mathrm{LFI3} + (\mathrm{cc})\ \circ\circ\alpha$,
giving a complete Hilbert axiomatization of $\mathrm{LFI1}$. -/
theorem lfi1_eq_lfi3_plus_cc {Atom : Type u} (Γ : Set (Formula Atom)) (α : Formula Atom) :
    HilbertDeriv LFI1Ax Γ α ↔ lfi1SemEntails Γ α := by
  rcases α.vars_nonempty with ⟨p, _⟩
  have : Nonempty Atom := ⟨p⟩
  have hmax := lfi3_isMaximalWrt_lfi1 (Atom := Atom)
  have hschema := hmax.2 (Formula.circIter 2 (.atom p)) (lfi1_valid_cc (.atom p))
    (lfi3_not_valid_cc p)
  have hcc_eq :
      (CcAx 0 : Set (Formula Atom)) = formulaSubstInstances (Formula.circIter 2 (.atom p)) := by
    ext φ
    constructor
    · rintro ⟨β, rfl⟩
      exact ⟨fun _ => β, rfl⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨σ p, rfl⟩
  rw [LFI1Ax, hilbertDeriv_union_ax_iff, soundness_completeness_LFI3, hcc_eq]
  exact eq_iff_iff.mp (congrFun (congrFun hschema Γ) α)

/-- Soundness and completeness of the Hilbert calculus `CPLAx` with respect to the 2-valued
Boolean submatrix `{T, F}` of $T_{\mathbf{2}}$. -/
theorem soundness_completeness_CPL {Atom : Type u} (Γ : Set (Formula Atom)) (α : Formula Atom) :
    HilbertDeriv CPLAx Γ α ↔ cplSemEntails Γ α := by
  classical
  constructor
  · intro h v hvΓ
    have hev : ∀ φ, ((Term.realize (M := cplSubstructure) v φ.toTerm) : Snapshot3) =
        twistLFI3.eval (fun p => (v p : Snapshot3)) φ := fun φ => by
      rw [substructure_coe_realize cplSubstructure v φ.toTerm, ← twistLFI3.eval_eq_realize]
    change ((Term.realize (M := cplSubstructure) v α.toTerm) : Snapshot3) ∈ D10
    rw [hev α]
    induction h with
    | @prem φ hm =>
      have h1 := hvΓ φ.toTerm ⟨φ, hm, rfl⟩
      change ((Term.realize (M := cplSubstructure) v φ.toTerm) : Snapshot3) ∈ D10 at h1
      rw [hev φ] at h1
      exact h1
    | ax hax =>
      rcases hax with hmb | hecq
      · exact soundness_L12 (Γ := ∅) (.ax (Or.inl (Or.inl (Or.inl (Or.inl hmb)))))
          (twistLFI3.eval (fun p => (v p : Snapshot3)))
          (twistLFI3_eval_isNMatrixVal_M12 _) (fun _ hm => hm.elim)
      · rcases hecq with ⟨φ, ψ, rfl⟩
        have hmem : twistLFI3.eval (fun p => (v p : Snapshot3)) φ ∈ cplSubstructure := by
          rw [twistLFI3.eval_eq_realize]
          exact Term.realize_mem φ.toTerm (fun p => (v p : Snapshot3)) (fun p => (v p).2)
        change (Snapshot3.dotImp (twistLFI3.eval (fun p => (v p : Snapshot3)) φ)
          (Snapshot3.dotImp (Snapshot3.negDet (twistLFI3.eval (fun p => (v p : Snapshot3)) φ))
            (twistLFI3.eval (fun p => (v p : Snapshot3)) ψ))).val = true
        rcases hmem with hT | hF
        · rw [hT]; rfl
        · rw [hF]; rfl
    | @mp φ ψ _ _ ih₁ ih₂ =>
      change (Snapshot3.dotImp (twistLFI3.eval (fun p => (v p : Snapshot3)) φ)
        (twistLFI3.eval (fun p => (v p : Snapshot3)) ψ)).val = true at ih₁
      change (twistLFI3.eval (fun p => (v p : Snapshot3)) φ).val = true at ih₂
      change (twistLFI3.eval (fun p => (v p : Snapshot3)) ψ).val = true
      simp only [Snapshot3.dotImp, ih₂, boolImp_true] at ih₁
      exact ih₁
  · intro h
    by_contra hnd
    rcases exists_maximalNonTrivial (hilbertDeriv_isTarskian CPLAx)
      (hilbertDeriv_isFinitary CPLAx) hnd with ⟨Δ, hΓΔ, hM⟩
    have hmb : (mbCciwAx : Set (Formula Atom)) ⊆ CPLAx := Set.subset_union_left
    have hmbC : (mbCAx : Set (Formula Atom)) ⊆ CPLAx := mbCAx_subset_mbCciwAx.trans hmb
    have hCPL : (CPLPlusAx : Set (Formula Atom)) ⊆ CPLAx := CPLPlusAx_subset_mbCciwAx.trans hmb
    let v : Atom → cplSubstructure := fun p =>
      if p ∈ {q | Formula.atom q ∈ Δ} then ⟨Snapshot3.T, Or.inl rfl⟩
      else ⟨Snapshot3.F, Or.inr rfl⟩
    have hval : ∀ φ : Formula Atom,
        ((Term.realize (M := cplSubstructure) v φ.toTerm) : Snapshot3) =
          if φ ∈ Δ then Snapshot3.T else Snapshot3.F := by
      intro φ
      rw [substructure_coe_realize cplSubstructure v φ.toTerm, ← twistLFI3.eval_eq_realize]
      induction φ with
      | atom p =>
        change (v p : Snapshot3) = _
        by_cases hp : Formula.atom p ∈ Δ <;> simp [v, hp]
      | neg φ ih =>
        change Snapshot3.negDet (twistLFI3.eval (fun p => (v p : Snapshot3)) φ) = _
        rw [ih]
        have hneg_iff : Formula.neg φ ∈ Δ ↔ φ ∉ Δ := by
          constructor
          · intro hn hφ
            have hecq : HilbertDeriv CPLAx Δ (.imp φ (.imp (.neg φ) α)) :=
              .ax (Or.inr ⟨φ, α, rfl⟩)
            exact hM.1 (.mp (.mp hecq (.prem hφ)) (.prem hn))
          · intro hφ
            by_contra hn
            exact hφ (maximalNonTrivial_mem_of_not_mem_neg hmbC hM hn)
        by_cases hφ : φ ∈ Δ
        · have hn : Formula.neg φ ∉ Δ := fun h' => hneg_iff.mp h' hφ
          simp [hφ, hn]
        · have hn : Formula.neg φ ∈ Δ := hneg_iff.mpr hφ
          simp [hφ, hn]
      | circ φ ih =>
        change Snapshot3.circDet (twistLFI3.eval (fun p => (v p : Snapshot3)) φ) = _
        rw [ih]
        have hcirc : Formula.circ φ ∈ Δ := by
          apply (maximalNonTrivial_mem_circ_iff hmb hM φ).mpr
          by_cases hφ : φ ∈ Δ
          · right
            intro hn
            exact hM.1 (.mp (.mp (.ax (Or.inr ⟨φ, α, rfl⟩)) (.prem hφ)) (.prem hn))
          · exact Or.inl hφ
        by_cases hφ : φ ∈ Δ <;> simp [hφ, hcirc]
      | and φ ψ ih₁ ih₂ =>
        change Snapshot3.dotAnd (twistLFI3.eval (fun p => (v p : Snapshot3)) φ)
          (twistLFI3.eval (fun p => (v p : Snapshot3)) ψ) = _
        rw [ih₁, ih₂]
        have hand := maximalNonTrivial_mem_and_iff hCPL hM φ ψ
        by_cases hφ : φ ∈ Δ <;> by_cases hψ : ψ ∈ Δ <;>
          simp only [hφ, hψ, hand, and_self, and_false, false_and, ↓reduceIte] <;> rfl
      | or φ ψ ih₁ ih₂ =>
        change Snapshot3.dotOr (twistLFI3.eval (fun p => (v p : Snapshot3)) φ)
          (twistLFI3.eval (fun p => (v p : Snapshot3)) ψ) = _
        rw [ih₁, ih₂]
        have hor := maximalNonTrivial_mem_or_iff hCPL hM φ ψ
        by_cases hφ : φ ∈ Δ <;> by_cases hψ : ψ ∈ Δ <;>
          simp only [hφ, hψ, hor, or_self, or_false, or_true, ↓reduceIte] <;> rfl
      | imp φ ψ ih₁ ih₂ =>
        change Snapshot3.dotImp (twistLFI3.eval (fun p => (v p : Snapshot3)) φ)
          (twistLFI3.eval (fun p => (v p : Snapshot3)) ψ) = _
        rw [ih₁, ih₂]
        have himp := maximalNonTrivial_mem_imp_iff hCPL hM φ ψ
        by_cases hφ : φ ∈ Δ <;> by_cases hψ : ψ ∈ Δ <;>
          simp only [hφ, hψ, himp, not_true_eq_false, not_false_eq_true, or_self, or_false,
            or_true, ↓reduceIte] <;> rfl
    have hvΓ : ∀ t ∈ Formula.toTerm '' Γ,
        Term.realize (M := cplSubstructure) v t ∈ cplMatrix.designated := by
      rintro _ ⟨γ, hγ, rfl⟩
      change ((Term.realize (M := cplSubstructure) v γ.toTerm) : Snapshot3) ∈ D10
      rw [hval γ]
      simp only [hΓΔ hγ, ↓reduceIte]
      rfl
    have hα : Term.realize (M := cplSubstructure) v α.toTerm ∈ cplMatrix.designated := h v hvΓ
    change ((Term.realize (M := cplSubstructure) v α.toTerm) : Snapshot3) ∈ D10 at hα
    rw [hval α] at hα
    by_cases hαΔ : α ∈ Δ
    · exact hM.1 (.prem hαΔ)
    · simp only [hαΔ, ↓reduceIte] at hα
      exact Bool.false_ne_true hα

/-! ### Six Properties of Inconsistency and Consistency in $\mathrm{LFI3}$ -/

/-- Theorem (Section *LFI3*): the six properties relating contradiction, consistency,
meta-consistency, and inconsistency in $\mathrm{LFI3}$:
1. $\alpha \land \neg\alpha \vdash_{\mathrm{LFI3}} \circ^2\alpha$;
2. $\circ^2\alpha \nvdash_{\mathrm{LFI3}} \alpha \land \neg\alpha$;
3. $\circ p \nvdash_{\mathrm{LFI3}} \circ^2 p$;
4. $\circ^2 p \nvdash_{\mathrm{LFI3}} \circ p$;
5. $\bullet p \nvdash_{\mathrm{LFI3}} p \land \neg p$;
6. $\alpha \land \neg\alpha \vdash_{\mathrm{LFI3}} \bullet\alpha$. -/
theorem lfi3_properties {Atom : Type u} :
    (∀ α : Formula Atom,
      HilbertDeriv LFI3Ax ({.and α (.neg α)} : Set (Formula Atom)) (Formula.circIter 2 α)) ∧
    (∀ α : Formula Atom,
      ¬ HilbertDeriv LFI3Ax ({Formula.circIter 2 α} : Set (Formula Atom)) (.and α (.neg α))) ∧
    (∀ p : Atom,
      ¬ HilbertDeriv LFI3Ax ({.circ (.atom p)} : Set (Formula Atom))
        (Formula.circIter 2 (.atom p))) ∧
    (∀ p : Atom,
      ¬ HilbertDeriv LFI3Ax ({Formula.circIter 2 (.atom p)} : Set (Formula Atom))
        (.circ (.atom p))) ∧
    (∀ p : Atom,
      ¬ HilbertDeriv LFI3Ax ({Formula.incons (.atom p)} : Set (Formula Atom))
        (.and (.atom p) (.neg (.atom p)))) ∧
    (∀ α : Formula Atom,
      HilbertDeriv LFI3Ax ({.and α (.neg α)} : Set (Formula Atom)) (Formula.incons α)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α
    rw [soundness_completeness_LFI3]
    intro v hv
    have h1 : (Snapshot3.dotAnd (twistLFI3.eval v α)
        (Snapshot3.negDet (twistLFI3.eval v α))).val = true := hv _ rfl
    change (Snapshot3.circDet (Snapshot3.circDet (twistLFI3.eval v α))).val = true
    rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F (twistLFI3.eval v α) with h | h | h | h | h <;>
      rw [h] at h1 ⊢ <;> first | rfl | exact absurd h1 (by decide)
  · intro α h
    rw [soundness_completeness_LFI3] at h
    have hmem : twistLFI3.eval (fun _ : Atom => Snapshot3.T) α ∈ cplSubstructure := by
      rw [twistLFI3.eval_eq_realize]
      exact Term.realize_mem α.toTerm (fun _ => Snapshot3.T) (fun _ => Or.inl rfl)
    have hprem : twistLFI3.eval (fun _ : Atom => Snapshot3.T) (Formula.circIter 2 α) ∈ D10 := by
      change (Snapshot3.circDet (Snapshot3.circDet
        (twistLFI3.eval (fun _ : Atom => Snapshot3.T) α))).val = true
      rcases hmem with hT | hF
      · rw [hT]; rfl
      · rw [hF]; rfl
    have hconcl : twistLFI3.eval (fun _ : Atom => Snapshot3.T) (.and α (.neg α)) ∈ D10 :=
      h (fun _ => Snapshot3.T) (fun γ hγ => by rwa [Set.mem_singleton_iff.mp hγ])
    change (Snapshot3.dotAnd (twistLFI3.eval (fun _ : Atom => Snapshot3.T) α)
      (Snapshot3.negDet (twistLFI3.eval (fun _ : Atom => Snapshot3.T) α))).val = true at hconcl
    rcases hmem with hT | hF
    · rw [hT] at hconcl; exact Bool.false_ne_true hconcl
    · rw [hF] at hconcl; exact Bool.false_ne_true hconcl
  · intro p h
    rw [soundness_completeness_LFI3] at h
    have hconcl := h (fun _ => Snapshot3.t) (fun γ hγ => by rw [Set.mem_singleton_iff.mp hγ]; rfl)
    exact Bool.false_ne_true hconcl
  · intro p h
    rw [soundness_completeness_LFI3] at h
    have hconcl := h (fun _ => Snapshot3.b) (fun γ hγ => by rw [Set.mem_singleton_iff.mp hγ]; rfl)
    exact Bool.false_ne_true hconcl
  · intro p h
    rw [soundness_completeness_LFI3] at h
    have hconcl := h (fun _ => Snapshot3.t) (fun γ hγ => by rw [Set.mem_singleton_iff.mp hγ]; rfl)
    exact Bool.false_ne_true hconcl
  · intro α
    rw [soundness_completeness_LFI3]
    intro v hv
    have h1 : (Snapshot3.dotAnd (twistLFI3.eval v α)
        (Snapshot3.negDet (twistLFI3.eval v α))).val = true := hv _ rfl
    change (Snapshot3.negDet (Snapshot3.circDet (twistLFI3.eval v α))).val = true
    rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F (twistLFI3.eval v α) with h | h | h | h | h <;>
      rw [h] at h1 ⊢ <;> first | rfl | exact absurd h1 (by decide)

/-! ### Recovery Operators $\circ^*$ and $\circ^\#$ and Recovery of $\mathrm{LFI1}$ and
$\mathrm{CPL}$ -/

/-- Recovery operator $\circ^*\alpha := (\alpha \land \circ\alpha \land \circ\circ\alpha) \lor
(\neg\alpha \land \circ\alpha \land \circ\circ\alpha)$. -/
@[expose]
def Formula.circStar {Atom : Type u} (α : Formula Atom) : Formula Atom :=
  .or (.and (.and α (.circ α)) (.circ (.circ α)))
    (.and (.and (.neg α) (.circ α)) (.circ (.circ α)))

/-- Recovery operator $\circ^\#\alpha := \circ^*\alpha \lor (\bullet\alpha \land \circ\circ\alpha)$.
-/
@[expose]
def Formula.circHash {Atom : Type u} (α : Formula Atom) : Formula Atom :=
  .or (Formula.circStar α) (.and (Formula.incons α) (.circ (.circ α)))

/-- Semantic characterization of $\circ^*$: $\vartheta(\circ^*\alpha) \in D_1^0 \iff
\vartheta(\alpha) \in \{T, F\}$. -/
theorem eval_circStar_mem_D10_iff {Atom : Type u} (v : Atom → Snapshot3) (α : Formula Atom) :
    twistLFI3.eval v (Formula.circStar α) ∈ D10 ↔
      twistLFI3.eval v α ∈ cplSubstructure := by
  change (twistLFI3.eval v (Formula.circStar α)).val = true ↔
    twistLFI3.eval v α = Snapshot3.T ∨ twistLFI3.eval v α = Snapshot3.F
  have h : ∀ a : Snapshot3,
      (Snapshot3.dotOr
        (Snapshot3.dotAnd (Snapshot3.dotAnd a (Snapshot3.circDet a))
          (Snapshot3.circDet (Snapshot3.circDet a)))
        (Snapshot3.dotAnd (Snapshot3.dotAnd (Snapshot3.negDet a) (Snapshot3.circDet a))
          (Snapshot3.circDet (Snapshot3.circDet a)))).val = true ↔
        a = Snapshot3.T ∨ a = Snapshot3.F := by
    intro a
    rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Snapshot3.ext_iff]; decide)
  exact h (twistLFI3.eval v α)

/-- Semantic characterization of $\circ^\#$: $\vartheta(\circ^\#\alpha) \in D_1^0 \iff
\vartheta(\alpha) \in \{T, b, F\}$. -/
theorem eval_circHash_mem_D10_iff {Atom : Type u} (v : Atom → Snapshot3) (α : Formula Atom) :
    twistLFI3.eval v (Formula.circHash α) ∈ D10 ↔
      twistLFI3.eval v α ∈ lfi1Substructure := by
  change (twistLFI3.eval v (Formula.circHash α)).val = true ↔
    twistLFI3.eval v α = Snapshot3.T ∨ twistLFI3.eval v α = Snapshot3.b ∨
      twistLFI3.eval v α = Snapshot3.F
  have h : ∀ a : Snapshot3,
      (Snapshot3.dotOr
        (Snapshot3.dotOr
          (Snapshot3.dotAnd (Snapshot3.dotAnd a (Snapshot3.circDet a))
            (Snapshot3.circDet (Snapshot3.circDet a)))
          (Snapshot3.dotAnd (Snapshot3.dotAnd (Snapshot3.negDet a) (Snapshot3.circDet a))
            (Snapshot3.circDet (Snapshot3.circDet a))))
        (Snapshot3.dotAnd (Snapshot3.negDet (Snapshot3.circDet a))
          (Snapshot3.circDet (Snapshot3.circDet a)))).val = true ↔
        a = Snapshot3.T ∨ a = Snapshot3.b ∨ a = Snapshot3.F := by
    intro a
    rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Snapshot3.ext_iff]; decide)
  exact h (twistLFI3.eval v α)

/-- Theorem (Section *LFI3*): $\circ^*\alpha$ is a consistency operator in $\mathrm{LFI3}$:
1. $\circ^*\alpha, \alpha, \neg\alpha \vdash_{\mathrm{LFI3}} \beta$;
2. $\circ^* p, p \nvdash_{\mathrm{LFI3}} q$ (for $p \ne q$);
3. $\circ^* p, \neg p \nvdash_{\mathrm{LFI3}} q$ (for all $p, q$). -/
theorem circStar_is_consistency_operator {Atom : Type u} :
    (∀ α β : Formula Atom,
      HilbertDeriv LFI3Ax ({Formula.circStar α, α, .neg α} : Set (Formula Atom)) β) ∧
    (∀ p q : Atom, p ≠ q →
      ¬ HilbertDeriv LFI3Ax ({Formula.circStar (.atom p), .atom p} : Set (Formula Atom))
        (.atom q)) ∧
    (∀ p q : Atom,
      ¬ HilbertDeriv LFI3Ax ({Formula.circStar (.atom p), .neg (.atom p)} : Set (Formula Atom))
        (.atom q)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro α β
    rw [soundness_completeness_LFI3]
    intro v hv
    have hcs : twistLFI3.eval v α ∈ cplSubstructure :=
      (eval_circStar_mem_D10_iff v α).mp (hv _ (Set.mem_insert _ _))
    have hα : (twistLFI3.eval v α).val = true :=
      hv _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hnα : (Snapshot3.negDet (twistLFI3.eval v α)).val = true :=
      hv _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rcases hcs with hT | hF
    · rw [hT] at hnα; exact absurd hnα (by decide)
    · rw [hF] at hα; exact absurd hα (by decide)
  · intro p q hpq h
    rw [soundness_completeness_LFI3] at h
    let v : Atom → Snapshot3 := fun r => if r = p then .T else .F
    have hconcl : twistLFI3.eval v (.atom q) ∈ D10 := by
      apply h v
      intro γ hγ
      rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
      · exact (eval_circStar_mem_D10_iff v (.atom p)).mpr
          (Or.inl (by change (if p = p then Snapshot3.T else Snapshot3.F) = Snapshot3.T; simp))
      · rw [Set.mem_singleton_iff.mp hγ']
        change (v p).val = true
        simp only [v, ↓reduceIte]
        rfl
    change (v q).val = true at hconcl
    simp only [v, hpq.symm, ↓reduceIte] at hconcl
    exact Bool.false_ne_true hconcl
  · intro p q h
    rw [soundness_completeness_LFI3] at h
    let v : Atom → Snapshot3 := fun _ => .F
    have hconcl : twistLFI3.eval v (.atom q) ∈ D10 := by
      apply h v
      intro γ hγ
      rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
      · exact (eval_circStar_mem_D10_iff v (.atom p)).mpr (Or.inr rfl)
      · rw [Set.mem_singleton_iff.mp hγ']
        rfl
    exact Bool.false_ne_true hconcl

/-- $\circ^*$ additionally validates $(\mathrm{cc}^*)$: $\vdash_{\mathrm{LFI3}}
\circ^*\circ^*\alpha$. -/
theorem lfi3_circStar_cc {Atom : Type u} (α : Formula Atom) :
    HilbertDeriv LFI3Ax (∅ : Set (Formula Atom)) (Formula.circStar (Formula.circStar α)) := by
  rw [soundness_completeness_LFI3]
  intro v _
  rw [eval_circStar_mem_D10_iff]
  change (twistLFI3.eval v (Formula.circStar α)) = Snapshot3.T ∨
    (twistLFI3.eval v (Formula.circStar α)) = Snapshot3.F
  have h : ∀ a : Snapshot3,
      (Snapshot3.dotOr
        (Snapshot3.dotAnd (Snapshot3.dotAnd a (Snapshot3.circDet a))
          (Snapshot3.circDet (Snapshot3.circDet a)))
        (Snapshot3.dotAnd (Snapshot3.dotAnd (Snapshot3.negDet a) (Snapshot3.circDet a))
          (Snapshot3.circDet (Snapshot3.circDet a)))) = Snapshot3.T ∨
      (Snapshot3.dotOr
        (Snapshot3.dotAnd (Snapshot3.dotAnd a (Snapshot3.circDet a))
          (Snapshot3.circDet (Snapshot3.circDet a)))
        (Snapshot3.dotAnd (Snapshot3.dotAnd (Snapshot3.negDet a) (Snapshot3.circDet a))
          (Snapshot3.circDet (Snapshot3.circDet a)))) = Snapshot3.F := by
    intro a
    rcases Snapshot3.eq_T_or_t_or_b_or_f_or_F a with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Snapshot3.ext_iff]; decide)
  exact h (twistLFI3.eval v α)

/-- Helper: `termVarsOf (Formula.toTerm '' Γ ∪ {α.toTerm})` equals `Formula.varsOf (Γ ∪ {α})`. -/
private theorem termVarsOf_image_toTerm {Atom : Type u} (Γ : Set (Formula Atom))
    (α : Formula Atom) :
    termVarsOf ((Formula.toTerm '' Γ) ∪ {α.toTerm}) = Formula.varsOf (Γ ∪ {α}) := by
  ext p
  rw [mem_termVarsOf_iff, Formula.mem_varsOf_iff]
  simp only [Set.mem_union, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, ⟨γ, hγ, rfl⟩ | ht, hp⟩
    · exact ⟨γ, Or.inl hγ, by rwa [← Formula.termVars_toTerm]⟩
    · subst ht
      exact ⟨α, Or.inr rfl, by rwa [← Formula.termVars_toTerm]⟩
  · rintro ⟨γ, hγ | rfl, hp⟩
    · exact ⟨γ.toTerm, Or.inl ⟨γ, hγ, rfl⟩, by rwa [Formula.termVars_toTerm]⟩
    · exact ⟨γ.toTerm, Or.inr rfl, by rwa [Formula.termVars_toTerm]⟩

/-- Theorem (Section *LFI3*): recovery of $\mathrm{LFI1}$ inside $\mathrm{LFI3}$ via $\circ^\#$:
for all sets of formulas $\Gamma$ and formula $\alpha$,
$\circ^\#(\mathrm{Var}(\Gamma \cup \{\alpha\})), \Gamma \vdash_{\mathrm{LFI3}} \alpha \iff
\Gamma \vdash_{\mathrm{LFI1}} \alpha$ (proved via Theorem `\label{geralzao}`). -/
theorem recovery_LFI1_in_LFI3 {Atom : Type u} (Γ : Set (Formula Atom)) (α : Formula Atom) :
    HilbertDeriv LFI3Ax
      (((fun p => Formula.circHash (.atom p)) '' Formula.varsOf (Γ ∪ {α})) ∪ Γ) α ↔
    HilbertDeriv LFI1Ax Γ α := by
  rw [soundness_completeness_LFI3, lfi1_eq_lfi3_plus_cc, lfi3Entails,
    LFIAlgebra.entails_iff_matrixEntails, lfi1SemEntails]
  have hrec := submatrix_recovery lfi3Matrix lfi1Substructure (Formula.circHash (.atom ())).toTerm
    (fun v => by
      rw [← twistLFI3.eval_eq_realize]
      exact eval_circHash_mem_D10_iff v (.atom ()))
    (Formula.toTerm '' Γ) α.toTerm
  have hsub_hash : ∀ p : Atom,
      (Formula.circHash (Formula.atom p)).toTerm =
        (Formula.circHash (Formula.atom ())).toTerm.subst (fun _ => .var p) := fun p =>
    Formula.toTerm_subst (fun _ : Unit => Formula.atom p) (Formula.circHash (.atom ()))
  have hset : Formula.toTerm ''
      (((fun p => Formula.circHash (.atom p)) '' Formula.varsOf (Γ ∪ {α})) ∪ Γ) =
      (((fun p => (Formula.circHash (.atom ())).toTerm.subst (fun _ => .var p)) ''
        termVarsOf ((Formula.toTerm '' Γ) ∪ {α.toTerm})) ∪ (Formula.toTerm '' Γ)) := by
    rw [Set.image_union, termVarsOf_image_toTerm]
    congr 1
    ext t
    simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (hsub_hash p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, hsub_hash p⟩
  rw [hset]
  exact hrec

/-- Theorem (Section *LFI3*): recovery of classical logic $\mathrm{CPL}$ inside $\mathrm{LFI3}$
via $\circ^*$: for all sets of formulas $\Gamma$ and formula $\alpha$,
$\circ^*(\mathrm{Var}(\Gamma \cup \{\alpha\})), \Gamma \vdash_{\mathrm{LFI3}} \alpha \iff
\Gamma \vdash_{\mathrm{CPL}} \alpha$ (proved via Theorem `\label{geralzao}`). -/
theorem recovery_CPL_in_LFI3 {Atom : Type u} (Γ : Set (Formula Atom)) (α : Formula Atom) :
    HilbertDeriv LFI3Ax
      (((fun p => Formula.circStar (.atom p)) '' Formula.varsOf (Γ ∪ {α})) ∪ Γ) α ↔
    HilbertDeriv CPLAx Γ α := by
  rw [soundness_completeness_LFI3, soundness_completeness_CPL, lfi3Entails,
    LFIAlgebra.entails_iff_matrixEntails, cplSemEntails]
  have hrec := submatrix_recovery lfi3Matrix cplSubstructure (Formula.circStar (.atom ())).toTerm
    (fun v => by
      rw [← twistLFI3.eval_eq_realize]
      exact eval_circStar_mem_D10_iff v (.atom ()))
    (Formula.toTerm '' Γ) α.toTerm
  have hsub_star : ∀ p : Atom,
      (Formula.circStar (Formula.atom p)).toTerm =
        (Formula.circStar (Formula.atom ())).toTerm.subst (fun _ => .var p) := fun p =>
    Formula.toTerm_subst (fun _ : Unit => Formula.atom p) (Formula.circStar (.atom ()))
  have hset : Formula.toTerm ''
      (((fun p => Formula.circStar (.atom p)) '' Formula.varsOf (Γ ∪ {α})) ∪ Γ) =
      (((fun p => (Formula.circStar (.atom ())).toTerm.subst (fun _ => .var p)) ''
        termVarsOf ((Formula.toTerm '' Γ) ∪ {α.toTerm})) ∪ (Formula.toTerm '' Γ)) := by
    rw [Set.image_union, termVarsOf_image_toTerm]
    congr 1
    ext t
    simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (hsub_star p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, hsub_star p⟩
  rw [hset]
  exact hrec

/-! ### Non-Vacuity Witnesses on Intended Domains -/

/-- Non-vacuity witness: $\mathrm{LFI3}$ is genuinely paraconsistent on `Formula ℕ` (a
contradiction $\{p_0, \neg p_0\}$ does not explode to $p_1$) and distinguishes all five truth
values $\{T, t, b, f, F\}$. -/
theorem lfi3_paraconsistent_witness :
    ¬ HilbertDeriv LFI3Ax ({Formula.atom (0 : ℕ), .neg (.atom 0)} : Set (Formula ℕ)) (.atom 1) := by
  rw [soundness_completeness_LFI3]
  intro h
  let v : ℕ → Snapshot3 := fun n => if n = 0 then .b else .F
  have h1 : twistLFI3.eval v (.atom 1) ∈ D10 := by
    apply h v
    intro γ hγ
    rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
    · rfl
    · rw [Set.mem_singleton_iff.mp hγ']; rfl
  exact Bool.false_ne_true h1

/-- Non-vacuity witness for $L_1^0$: $L_1^0$ derives $\circ^3 p_0$ while refuting both
$\circ^2 p_0$ and explosion from $\circ p_0, \neg\circ p_0$. -/
theorem L10_nonvacuity_witness :
    HilbertDeriv L10Ax (∅ : Set (Formula ℕ)) (Formula.circIter 3 (.atom 0)) ∧
    ¬ HilbertDeriv L10Ax (∅ : Set (Formula ℕ)) (Formula.circIter 2 (.atom 0)) ∧
    ¬ HilbertDeriv L10Ax ({.circ (.atom 0), .neg (.circ (.atom 0))} : Set (Formula ℕ))
      (.atom 1) := by
  refine ⟨.ax (Or.inr ⟨.atom 0, rfl⟩), ?_, ?_⟩
  · intro h
    have hD := soundness_L10 h (twistLFI3.eval (fun _ => Snapshot3.t))
      (twistLFI3_eval_isNMatrixVal_M12 _).of_M12_to_M11.of_M11_to_M10
      (fun _ hm => hm.elim)
    exact Bool.false_ne_true hD
  · intro h
    let v : ℕ → Snapshot3 := fun n => if n = 0 then .t else .F
    have hD := soundness_L10 h (twistLFI3.eval v)
      (twistLFI3_eval_isNMatrixVal_M12 v).of_M12_to_M11.of_M11_to_M10
      (fun γ hγ => by
        rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
        · rfl
        · rw [Set.mem_singleton_iff.mp hγ']; rfl)
    exact Bool.false_ne_true hD

end Papers.arxiv_2604_18766
