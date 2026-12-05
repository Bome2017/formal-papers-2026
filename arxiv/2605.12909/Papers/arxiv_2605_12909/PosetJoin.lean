module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vuong Bui, Hamid Reza Daneshpajouh, Roman
   Karasev, "The mapping index through the lens of the cross-index", arXiv:2605.12909,
   https://arxiv.org/abs/2605.12909. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Sum.Order
public import Papers.arxiv_2605_12909.Defs

/-!
# Poset Joins, Cross-Index Additivity, and Simplicial/Topological Join Bounds (`arXiv:2605.12909`)

This module formalizes Section 3.1 (Definition 3.1, Proposition 3.2, and Equation (3.1)) together
with the iterated poset join and cover-to-join simplicial bridges for Vuong Bui, Hamid Reza
Daneshpajouh, and Roman Karasev, *"The mapping index through the lens of the cross-index"*
(`arXiv:2605.12909`), proved under standard Lean axioms.

## Main declarations

* Scoped `G`-action and covariance instances on `P ⊕ₗ Q` (`instSMulSumLex`, `instMulActionSumLex`,
  `instCovariantLESumLex`), `isFreeAction_sumLex`, `EquivariantOrderIso.refl`,
  `EquivariantOrderHom.inlSumLex`, `EquivariantOrderHom.inrSumLex`,
  `EquivariantOrderHom.sumLexMap`, `EquivariantOrderIso.sumLexCongr`, `crossTargetSumLexIso`,
  `sumLexSubMulAction`, `sumLexSubMulActionIso`, and `sumLexSubMulAction_sup_eq_top`.
* Additivity of the cross-index under joins: `xind_sumLex_le` and `xind_sumLex`.
* Iterated poset join `IteratedPosetJoin P k` (`P^{*(k+1)}`) with instances, freeness,
  `SubMulAction` covers, and `xind_iteratedPosetJoin`.
* Subadditivity on joins and covers: `EquivariantSimplicialMap.sumLexMap`,
  `sind_orderComplex_sumLex_le`, `sind_orderComplex_iteratedPosetJoin_le`,
  `topInd_orderComplex_sumLex_le`, `topInd_orderComplex_iteratedPosetJoin_le`,
  `orderComplexCoverToSumLex`, `sind_orderComplex_le_of_cover`, `topInd_orderComplex_le_of_cover`.

## Source correspondence

* `stabilmain.tex` Section 3.1, Definition 3.1 (lines 495–497): `P ⊕ₗ Q` with scoped `G`-action.
* `stabilmain.tex` Section 3.1, Proposition 3.2 (`prop: join`, lines 499–508): `xind_sumLex_le`,
  `xind_sumLex`.
* `stabilmain.tex` Equation (3.1) and applications (lines 489–491, 664–668, 1133–1159):
  `IteratedPosetJoin`, `xind_iteratedPosetJoin`, `topInd_orderComplex_sumLex_le`,
  `topInd_orderComplex_iteratedPosetJoin_le`, `sind_orderComplex_sumLex_le`,
  `sind_orderComplex_iteratedPosetJoin_le`, `orderComplexCoverToSumLex`,
  `sind_orderComplex_le_of_cover`, `topInd_orderComplex_le_of_cover`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_12909

open Convexity
open TauCeti.SetLike (Face)
open TauCeti.AbstractSimplicialComplex (orderComplex)

universe u v w

/-! ### Poset join `P ⊕ₗ Q` and equivariant order-homomorphism API -/

private lemma sumLex_eq_inl_or_inr {P Q : Type*} (z : P ⊕ₗ Q) :
    (∃ p, z = Sum.inlₗ p) ∨ (∃ q, z = Sum.inrₗ q) := by
  obtain ⟨p | q, rfl⟩ := toLex.surjective z
  · exact Or.inl ⟨p, rfl⟩
  · exact Or.inr ⟨q, rfl⟩

/-- Scoped diagonal scalar action of `G` on the poset join `P ⊕ₗ Q`. -/
scoped instance instSMulSumLex {G P Q : Type*} [SMul G P] [SMul G Q] : SMul G (P ⊕ₗ Q) where
  smul g z := toLex (Sum.map (g • ·) (g • ·) (ofLex z))

/-- Scalar multiplication on a left summand of `P ⊕ₗ Q`. -/
@[simp]
theorem smul_inlₗ {G P Q : Type*} [SMul G P] [SMul G Q] (g : G) (p : P) :
    g • (Sum.inlₗ p : P ⊕ₗ Q) = Sum.inlₗ (g • p) := by
  rw [HSMul.hSMul, instHSMul, SMul.smul]; dsimp [instSMulSumLex]

/-- Scalar multiplication on a right summand of `P ⊕ₗ Q`. -/
@[simp]
theorem smul_inrₗ {G P Q : Type*} [SMul G P] [SMul G Q] (g : G) (q : Q) :
    g • (Sum.inrₗ q : P ⊕ₗ Q) = Sum.inrₗ (g • q) := by
  rw [HSMul.hSMul, instHSMul, SMul.smul]; dsimp [instSMulSumLex]

/-- Scoped diagonal `MulAction` of `G` on the poset join `P ⊕ₗ Q`. -/
scoped instance instMulActionSumLex {G P Q : Type*} [Monoid G] [MulAction G P] [MulAction G Q] :
    MulAction G (P ⊕ₗ Q) where
  one_smul z := by
    rcases sumLex_eq_inl_or_inr z with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · exact (smul_inlₗ 1 p).trans (congrArg Sum.inlₗ (one_smul G p))
    · exact (smul_inrₗ 1 q).trans (congrArg Sum.inrₗ (one_smul G q))
  mul_smul g h z := by
    rcases sumLex_eq_inl_or_inr z with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · simp only [smul_inlₗ, mul_smul]
    · simp only [smul_inrₗ, mul_smul]

/-- Scoped order covariance of the diagonal `G`-action on `P ⊕ₗ Q`. -/
scoped instance instCovariantLESumLex {G P Q : Type*} [LE P] [LE Q] [SMul G P] [SMul G Q]
    [CovariantClass G P (· • ·) (· ≤ ·)] [CovariantClass G Q (· • ·) (· ≤ ·)] :
    CovariantClass G (P ⊕ₗ Q) (· • ·) (· ≤ ·) where
  elim g x y hxy := by
    rcases sumLex_eq_inl_or_inr x with ⟨p₁, rfl⟩ | ⟨q₁, rfl⟩ <;>
      rcases sumLex_eq_inl_or_inr y with ⟨p₂, rfl⟩ | ⟨q₂, rfl⟩
    · simp only [smul_inlₗ, Sum.Lex.inl_le_inl_iff] at hxy ⊢; exact CovariantClass.elim g hxy
    · simp only [smul_inlₗ, smul_inrₗ]; exact Sum.Lex.inl_le_inr _ _
    · exact False.elim (Sum.Lex.not_inr_le_inl hxy)
    · simp only [smul_inrₗ, Sum.Lex.inr_le_inr_iff] at hxy ⊢; exact CovariantClass.elim g hxy

/-- Freeness of the diagonal `G`-action on `P ⊕ₗ Q` from freeness on `P` and `Q`. -/
theorem isFreeAction_sumLex {G P Q : Type*} [Group G] [MulAction G P] [MulAction G Q]
    (hP : IsFreeAction G P) (hQ : IsFreeAction G Q) : IsFreeAction G (P ⊕ₗ Q) := by
  intro g z hgz
  rcases sumLex_eq_inl_or_inr z with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · exact hP (Sum.inl.inj (ofLex.injective ((smul_inlₗ g p).symm.trans hgz)))
  · exact hQ (Sum.inr.inj (ofLex.injective ((smul_inrₗ g q).symm.trans hgz)))

/-- Identity `G`-equivariant order isomorphism. -/
def EquivariantOrderIso.refl (G P : Type*) [Preorder P] [SMul G P] :
    EquivariantOrderIso G P P where
  toOrderIso := OrderIso.refl P
  map_smul' _ _ := rfl

@[simp]
theorem EquivariantOrderIso.refl_apply (G P : Type*) [Preorder P] [SMul G P] (p : P) :
    EquivariantOrderIso.refl G P p = p := by
  rw [← EquivariantOrderIso.coe_toOrderIso, EquivariantOrderIso.refl]; rfl

/-- Left inclusion `P →_G P ⊕ₗ Q` as a `G`-equivariant order homomorphism. -/
def EquivariantOrderHom.inlSumLex (G P Q : Type*) [Preorder P] [Preorder Q] [SMul G P]
    [SMul G Q] : EquivariantOrderHom G P (P ⊕ₗ Q) where
  toOrderHom := ⟨Sum.inlₗ, Sum.Lex.inl_mono⟩
  map_smul' g p := (smul_inlₗ g p).symm

@[simp]
theorem EquivariantOrderHom.inlSumLex_apply (G P Q : Type*) [Preorder P] [Preorder Q] [SMul G P]
    [SMul G Q] (p : P) : EquivariantOrderHom.inlSumLex G P Q p = Sum.inlₗ p := by
  rw [← EquivariantOrderHom.coe_toOrderHom, EquivariantOrderHom.inlSumLex]; rfl

/-- Right inclusion `Q →_G P ⊕ₗ Q` as a `G`-equivariant order homomorphism. -/
def EquivariantOrderHom.inrSumLex (G P Q : Type*) [Preorder P] [Preorder Q] [SMul G P]
    [SMul G Q] : EquivariantOrderHom G Q (P ⊕ₗ Q) where
  toOrderHom := ⟨Sum.inrₗ, Sum.Lex.inr_mono⟩
  map_smul' g q := (smul_inrₗ g q).symm

@[simp]
theorem EquivariantOrderHom.inrSumLex_apply (G P Q : Type*) [Preorder P] [Preorder Q] [SMul G P]
    [SMul G Q] (q : Q) : EquivariantOrderHom.inrSumLex G P Q q = Sum.inrₗ q := by
  rw [← EquivariantOrderHom.coe_toOrderHom, EquivariantOrderHom.inrSumLex]; rfl

/-- Functorial action of `⊕ₗ` on `EquivariantOrderHom`. -/
def EquivariantOrderHom.sumLexMap {G P P' Q Q' : Type*} [Preorder P] [Preorder P'] [Preorder Q]
    [Preorder Q'] [SMul G P] [SMul G P'] [SMul G Q] [SMul G Q']
    (f : EquivariantOrderHom G P P') (h : EquivariantOrderHom G Q Q') :
    EquivariantOrderHom G (P ⊕ₗ Q) (P' ⊕ₗ Q') where
  toOrderHom :=
    { toFun := fun z ↦ toLex (Sum.map f h (ofLex z))
      monotone' := fun a b hab ↦ by
        rcases sumLex_eq_inl_or_inr a with ⟨p₁, rfl⟩ | ⟨q₁, rfl⟩ <;>
          rcases sumLex_eq_inl_or_inr b with ⟨p₂, rfl⟩ | ⟨q₂, rfl⟩
        · exact Sum.Lex.inl_le_inl_iff.mpr (f.monotone (Sum.Lex.inl_le_inl_iff.mp hab))
        · exact Sum.Lex.inl_le_inr (f p₁) (h q₂)
        · exact False.elim (Sum.Lex.not_inr_le_inl hab)
        · exact Sum.Lex.inr_le_inr_iff.mpr (h.monotone (Sum.Lex.inr_le_inr_iff.mp hab)) }
  map_smul' g z := by
    rcases sumLex_eq_inl_or_inr z with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · rw [smul_inlₗ]; change Sum.inlₗ (f (g • p)) = g • Sum.inlₗ (f p); rw [f.map_smul, smul_inlₗ]
    · rw [smul_inrₗ]; change Sum.inrₗ (h (g • q)) = g • Sum.inrₗ (h q); rw [h.map_smul, smul_inrₗ]

@[simp]
theorem EquivariantOrderHom.sumLexMap_inl {G P P' Q Q' : Type*} [Preorder P] [Preorder P']
    [Preorder Q] [Preorder Q'] [SMul G P] [SMul G P'] [SMul G Q] [SMul G Q']
    (f : EquivariantOrderHom G P P') (h : EquivariantOrderHom G Q Q') (p : P) :
    EquivariantOrderHom.sumLexMap f h (Sum.inlₗ p) = Sum.inlₗ (f p) := by
  rw [← EquivariantOrderHom.coe_toOrderHom, EquivariantOrderHom.sumLexMap]; rfl

@[simp]
theorem EquivariantOrderHom.sumLexMap_inr {G P P' Q Q' : Type*} [Preorder P] [Preorder P']
    [Preorder Q] [Preorder Q'] [SMul G P] [SMul G P'] [SMul G Q] [SMul G Q']
    (f : EquivariantOrderHom G P P') (h : EquivariantOrderHom G Q Q') (q : Q) :
    EquivariantOrderHom.sumLexMap f h (Sum.inrₗ q) = Sum.inrₗ (h q) := by
  rw [← EquivariantOrderHom.coe_toOrderHom, EquivariantOrderHom.sumLexMap]; rfl

/-- Functorial congruence of `⊕ₗ` on `EquivariantOrderIso`. -/
def EquivariantOrderIso.sumLexCongr {G P P' Q Q' : Type*} [Preorder P] [Preorder P'] [Preorder Q]
    [Preorder Q'] [SMul G P] [SMul G P'] [SMul G Q] [SMul G Q']
    (e₁ : EquivariantOrderIso G P P') (e₂ : EquivariantOrderIso G Q Q') :
    EquivariantOrderIso G (P ⊕ₗ Q) (P' ⊕ₗ Q') where
  toOrderIso := e₁.toOrderIso.sumLexCongr e₂.toOrderIso
  map_smul' g z := by
    rcases sumLex_eq_inl_or_inr z with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · rw [smul_inlₗ]; change Sum.inlₗ (e₁ (g • p)) = g • Sum.inlₗ (e₁ p)
      rw [e₁.map_smul, smul_inlₗ]
    · rw [smul_inrₗ]; change Sum.inrₗ (e₂ (g • q)) = g • Sum.inrₗ (e₂ q)
      rw [e₂.map_smul, smul_inrₗ]

@[simp]
theorem EquivariantOrderIso.sumLexCongr_inl {G P P' Q Q' : Type*} [Preorder P] [Preorder P']
    [Preorder Q] [Preorder Q'] [SMul G P] [SMul G P'] [SMul G Q] [SMul G Q']
    (e₁ : EquivariantOrderIso G P P') (e₂ : EquivariantOrderIso G Q Q') (p : P) :
    EquivariantOrderIso.sumLexCongr e₁ e₂ (Sum.inlₗ p) = Sum.inlₗ (e₁ p) := by
  rw [← EquivariantOrderIso.coe_toOrderIso, EquivariantOrderIso.sumLexCongr]; rfl

@[simp]
theorem EquivariantOrderIso.sumLexCongr_inr {G P P' Q Q' : Type*} [Preorder P] [Preorder P']
    [Preorder Q] [Preorder Q'] [SMul G P] [SMul G P'] [SMul G Q] [SMul G Q']
    (e₁ : EquivariantOrderIso G P P') (e₂ : EquivariantOrderIso G Q Q') (q : Q) :
    EquivariantOrderIso.sumLexCongr e₁ e₂ (Sum.inrₗ q) = Sum.inrₗ (e₂ q) := by
  rw [← EquivariantOrderIso.coe_toOrderIso, EquivariantOrderIso.sumLexCongr]; rfl

private def crossTargetSumLexEquiv (G : Type*) (m n : ℕ) :
    (CrossTarget G m ⊕ₗ CrossTarget G n) ≃ CrossTarget G (m + n + 1) where
  toFun z :=
    match ofLex z with
    | Sum.inl x => ⟨x.sign, ⟨x.val.1, by omega⟩⟩
    | Sum.inr y => ⟨y.sign, ⟨m + 1 + y.val.1, by omega⟩⟩
  invFun w :=
    if h : w.val.1 < m + 1 then Sum.inlₗ ⟨w.sign, ⟨w.val.1, h⟩⟩
    else Sum.inrₗ ⟨w.sign, ⟨w.val.1 - (m + 1), by omega⟩⟩
  left_inv z := by
    rcases sumLex_eq_inl_or_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · simp [x.val.isLt]
    · simp [show ¬ m + 1 + y.val.1 < m + 1 by omega]
  right_inv w := by
    by_cases h : w.val.1 < m + 1
    · ext <;> simp [h]
    · ext <;> simp [h]; omega

/-- Canonical `G`-equivariant order isomorphism `Q_m G ⊕ₗ Q_n G ≃o_G Q_{m+n+1} G`. -/
def crossTargetSumLexIso (G : Type*) [SMul G G] (m n : ℕ) :
    EquivariantOrderIso G (CrossTarget G m ⊕ₗ CrossTarget G n) (CrossTarget G (m + n + 1)) where
  toOrderIso :=
    { toEquiv := crossTargetSumLexEquiv G m n
      map_rel_iff' := fun {a b} ↦ by
        rcases sumLex_eq_inl_or_inr a with ⟨x₁, rfl⟩ | ⟨y₁, rfl⟩ <;>
          rcases sumLex_eq_inl_or_inr b with ⟨x₂, rfl⟩ | ⟨y₂, rfl⟩
        · change (⟨x₁.sign, ⟨x₁.val.1, _⟩⟩ : CrossTarget G (m + n + 1)) ≤
            ⟨x₂.sign, ⟨x₂.val.1, _⟩⟩ ↔ Sum.inlₗ x₁ ≤ Sum.inlₗ x₂
          rw [Sum.Lex.inl_le_inl_iff, CrossTarget.le_iff, CrossTarget.le_iff]
          refine ⟨fun h ↦ h.imp (fun heq ↦ CrossTarget.ext
              (congrArg (CrossTarget.sign (G := G) (n := m + n + 1)) heq)
              (Fin.ext (congrArg (fun u : CrossTarget G (m + n + 1) ↦ u.val.1) heq)))
              (fun hlt ↦ Fin.lt_def.mpr (Fin.lt_def.mp hlt)),
            fun h ↦ h.imp (fun h' : x₁ = x₂ ↦ by subst h'; rfl)
              (fun hlt ↦ Fin.lt_def.mpr (Fin.lt_def.mp hlt))⟩
        · change (⟨x₁.sign, ⟨x₁.val.1, _⟩⟩ : CrossTarget G (m + n + 1)) ≤
            ⟨y₂.sign, ⟨m + 1 + y₂.val.1, _⟩⟩ ↔ Sum.inlₗ x₁ ≤ Sum.inrₗ y₂
          exact ⟨fun _ ↦ Sum.Lex.inl_le_inr _ _, fun _ ↦ Or.inr (Fin.mk_lt_mk.mpr (by omega))⟩
        · change (⟨y₁.sign, ⟨m + 1 + y₁.val.1, _⟩⟩ : CrossTarget G (m + n + 1)) ≤
            ⟨x₂.sign, ⟨x₂.val.1, _⟩⟩ ↔ Sum.inrₗ y₁ ≤ Sum.inlₗ x₂
          refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim (Sum.Lex.not_inr_le_inl h)⟩
          rcases h with heq | hlt
          · have hv := congrArg (fun u : CrossTarget G (m + n + 1) ↦ u.val.1) heq
            dsimp at hv; omega
          · have hv : m + 1 + y₁.val.1 < x₂.val.1 := Fin.lt_def.mp hlt; omega
        · change (⟨y₁.sign, ⟨m + 1 + y₁.val.1, _⟩⟩ : CrossTarget G (m + n + 1)) ≤
            ⟨y₂.sign, ⟨m + 1 + y₂.val.1, _⟩⟩ ↔ Sum.inrₗ y₁ ≤ Sum.inrₗ y₂
          rw [Sum.Lex.inr_le_inr_iff, CrossTarget.le_iff, CrossTarget.le_iff]
          constructor
          · rintro (heq | hlt)
            · refine Or.inl (CrossTarget.ext
                (congrArg (CrossTarget.sign (G := G) (n := m + n + 1)) heq) (Fin.ext ?_))
              have hv := congrArg (fun u : CrossTarget G (m + n + 1) ↦ u.val.1) heq
              dsimp at hv; omega
            · have hv : m + 1 + y₁.val.1 < m + 1 + y₂.val.1 := Fin.lt_def.mp hlt
              exact Or.inr (Fin.lt_def.mpr (by omega))
          · rintro (rfl | hlt)
            · exact Or.inl rfl
            · have hv : y₁.val.1 < y₂.val.1 := Fin.lt_def.mp hlt
              exact Or.inr (Fin.mk_lt_mk.mpr (by omega)) }
  map_smul' g z := by
    rcases sumLex_eq_inl_or_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [smul_inlₗ]; rfl
    · rw [smul_inrₗ]; rfl

@[simp]
theorem crossTargetSumLexIso_inl (G : Type*) [SMul G G] (m n : ℕ) (x : CrossTarget G m) :
    crossTargetSumLexIso G m n (Sum.inlₗ x) = ⟨x.sign, ⟨x.val.1, by omega⟩⟩ := by
  rw [← EquivariantOrderIso.coe_toOrderIso, crossTargetSumLexIso]; rfl

@[simp]
theorem crossTargetSumLexIso_inr (G : Type*) [SMul G G] (m n : ℕ) (y : CrossTarget G n) :
    crossTargetSumLexIso G m n (Sum.inrₗ y) = ⟨y.sign, ⟨m + 1 + y.val.1, by omega⟩⟩ := by
  rw [← EquivariantOrderIso.coe_toOrderIso, crossTargetSumLexIso]; rfl

/-- `G`-invariant subset of `P ⊕ₗ Q` determined by `A : SubMulAction G P` and
`B : SubMulAction G Q`. -/
def sumLexSubMulAction {G P Q : Type*} [SMul G P] [SMul G Q]
    (A : SubMulAction G P) (B : SubMulAction G Q) : SubMulAction G (P ⊕ₗ Q) where
  carrier := { z | match ofLex z with | Sum.inl p => p ∈ A | Sum.inr q => q ∈ B }
  smul_mem' g z hz := by
    rcases sumLex_eq_inl_or_inr z with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · rw [smul_inlₗ]; exact A.smul_mem g hz
    · rw [smul_inrₗ]; exact B.smul_mem g hz

@[simp]
theorem mem_sumLexSubMulAction_inl {G P Q : Type*} [SMul G P] [SMul G Q]
    (A : SubMulAction G P) (B : SubMulAction G Q) (p : P) :
    (Sum.inlₗ p : P ⊕ₗ Q) ∈ sumLexSubMulAction A B ↔ p ∈ A := by
  change (Sum.inlₗ p : P ⊕ₗ Q) ∈ (sumLexSubMulAction A B).carrier ↔ p ∈ A
  rw [sumLexSubMulAction]; rfl

@[simp]
theorem mem_sumLexSubMulAction_inr {G P Q : Type*} [SMul G P] [SMul G Q]
    (A : SubMulAction G P) (B : SubMulAction G Q) (q : Q) :
    (Sum.inrₗ q : P ⊕ₗ Q) ∈ sumLexSubMulAction A B ↔ q ∈ B := by
  change (Sum.inrₗ q : P ⊕ₗ Q) ∈ (sumLexSubMulAction A B).carrier ↔ q ∈ B
  rw [sumLexSubMulAction]; rfl

private def sumLexSubMulActionEquiv {G P Q : Type*} [SMul G P] [SMul G Q]
    (A : SubMulAction G P) (B : SubMulAction G Q) :
    sumLexSubMulAction A B ≃ (A ⊕ₗ B) where
  toFun z :=
    match h : ofLex z.1 with
    | Sum.inl p => Sum.inlₗ ⟨p, by
        have hz := z.2; have hz' : z.1 = Sum.inlₗ p := ofLex.injective h
        rwa [hz', mem_sumLexSubMulAction_inl] at hz⟩
    | Sum.inr q => Sum.inrₗ ⟨q, by
        have hz := z.2; have hz' : z.1 = Sum.inrₗ q := ofLex.injective h
        rwa [hz', mem_sumLexSubMulAction_inr] at hz⟩
  invFun w :=
    match ofLex w with
    | Sum.inl a => ⟨Sum.inlₗ a.1, (mem_sumLexSubMulAction_inl A B a.1).mpr a.2⟩
    | Sum.inr b => ⟨Sum.inrₗ b.1, (mem_sumLexSubMulAction_inr A B b.1).mpr b.2⟩
  left_inv := fun ⟨x, _⟩ ↦ by rcases sumLex_eq_inl_or_inr x with ⟨p, rfl⟩ | ⟨q, rfl⟩ <;> simp
  right_inv w := by rcases sumLex_eq_inl_or_inr w with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rfl

/-- Canonical `G`-equivariant order isomorphism `sumLexSubMulAction A B ≃o_G A ⊕ₗ B`. -/
def sumLexSubMulActionIso {G P Q : Type*} [Preorder P] [Preorder Q] [SMul G P] [SMul G Q]
    (A : SubMulAction G P) (B : SubMulAction G Q) :
    EquivariantOrderIso G (sumLexSubMulAction A B) (A ⊕ₗ B) where
  toOrderIso :=
    { toEquiv := sumLexSubMulActionEquiv A B
      map_rel_iff' := fun {z₁ z₂} ↦ by
        obtain ⟨x₁, hx₁⟩ := z₁; obtain ⟨x₂, hx₂⟩ := z₂
        rcases sumLex_eq_inl_or_inr x₁ with ⟨p₁, rfl⟩ | ⟨q₁, rfl⟩ <;>
          rcases sumLex_eq_inl_or_inr x₂ with ⟨p₂, rfl⟩ | ⟨q₂, rfl⟩ <;>
          dsimp [sumLexSubMulActionEquiv]
        · rw [Subtype.mk_le_mk, Sum.Lex.inl_le_inl_iff, Sum.Lex.inl_le_inl_iff]; rfl
        · rw [Subtype.mk_le_mk]
          exact ⟨fun _ ↦ Sum.Lex.inl_le_inr _ _, fun _ ↦ Sum.Lex.inl_le_inr _ _⟩
        · rw [Subtype.mk_le_mk]
          exact ⟨fun h ↦ False.elim (Sum.Lex.not_inr_le_inl h),
            fun h ↦ False.elim (Sum.Lex.not_inr_le_inl h)⟩
        · rw [Subtype.mk_le_mk, Sum.Lex.inr_le_inr_iff, Sum.Lex.inr_le_inr_iff]; rfl }
  map_smul' g z := by
    apply (sumLexSubMulActionEquiv A B).symm.injective
    change (sumLexSubMulActionEquiv A B).symm (sumLexSubMulActionEquiv A B (g • z)) =
      (sumLexSubMulActionEquiv A B).symm (g • sumLexSubMulActionEquiv A B z)
    rw [Equiv.symm_apply_apply]
    obtain ⟨w, rfl⟩ := (sumLexSubMulActionEquiv A B).symm.surjective z
    rw [Equiv.apply_symm_apply]
    rcases sumLex_eq_inl_or_inr w with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [smul_inlₗ]; exact Subtype.ext (smul_inlₗ g a.1)
    · rw [smul_inrₗ]; exact Subtype.ext (smul_inrₗ g b.1)

@[simp]
theorem sumLexSubMulActionIso_symm_inl {G P Q : Type*} [Preorder P] [Preorder Q] [SMul G P]
    [SMul G Q] (A : SubMulAction G P) (B : SubMulAction G Q) (a : A) :
    ((sumLexSubMulActionIso A B).symm (Sum.inlₗ a) : P ⊕ₗ Q) = Sum.inlₗ a.1 := by
  have he : sumLexSubMulActionIso A B ((sumLexSubMulActionIso A B).symm (Sum.inlₗ a)) =
      sumLexSubMulActionIso A B ⟨Sum.inlₗ a.1, (mem_sumLexSubMulAction_inl A B a.1).mpr a.2⟩ := by
    rw [EquivariantOrderIso.apply_symm_apply, ← EquivariantOrderIso.coe_toOrderIso,
      sumLexSubMulActionIso]; rfl
  exact congrArg Subtype.val ((sumLexSubMulActionIso A B).toOrderIso.injective he)

@[simp]
theorem sumLexSubMulActionIso_symm_inr {G P Q : Type*} [Preorder P] [Preorder Q] [SMul G P]
    [SMul G Q] (A : SubMulAction G P) (B : SubMulAction G Q) (b : B) :
    ((sumLexSubMulActionIso A B).symm (Sum.inrₗ b) : P ⊕ₗ Q) = Sum.inrₗ b.1 := by
  have he : sumLexSubMulActionIso A B ((sumLexSubMulActionIso A B).symm (Sum.inrₗ b)) =
      sumLexSubMulActionIso A B ⟨Sum.inrₗ b.1, (mem_sumLexSubMulAction_inr A B b.1).mpr b.2⟩ := by
    rw [EquivariantOrderIso.apply_symm_apply, ← EquivariantOrderIso.coe_toOrderIso,
      sumLexSubMulActionIso]; rfl
  exact congrArg Subtype.val ((sumLexSubMulActionIso A B).toOrderIso.injective he)

/-- Covering preservation for `sumLexSubMulAction`: covers on `P` and `Q` yield a cover on
`P ⊕ₗ Q`. -/
theorem sumLexSubMulAction_sup_eq_top {G P Q : Type*} [SMul G P] [SMul G Q]
    {A₁ A₂ : SubMulAction G P} {B₁ B₂ : SubMulAction G Q}
    (hA : A₁ ⊔ A₂ = ⊤) (hB : B₁ ⊔ B₂ = ⊤) :
    sumLexSubMulAction A₁ B₁ ⊔ sumLexSubMulAction A₂ B₂ = ⊤ := by
  ext z; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  rcases sumLex_eq_inl_or_inr z with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · exact (show p ∈ A₁ ⊔ A₂ from hA ▸ trivial).imp
      (mem_sumLexSubMulAction_inl A₁ B₁ p).mpr (mem_sumLexSubMulAction_inl A₂ B₂ p).mpr
  · exact (show q ∈ B₁ ⊔ B₂ from hB ▸ trivial).imp
      (mem_sumLexSubMulAction_inr A₁ B₁ q).mpr (mem_sumLexSubMulAction_inr A₂ B₂ q).mpr

/-! ### Proposition 3.2: Additivity of `xind` on poset joins -/

/-- Subadditivity of `xind` on a poset join `P ⊕ₗ Q`: `xind G (P ⊕ₗ Q) ≤ xind G P + xind G Q + 1`.
-/
theorem xind_sumLex_le {G P Q : Type*} [Preorder P] [Preorder Q] [SMul G G] [SMul G P]
    [SMul G Q] : xind G (P ⊕ₗ Q) ≤ xind G P + xind G Q + 1 := by
  rcases eq_top_or_lt_top (xind G P) with hP | hP
  · simp [hP]
  rcases eq_top_or_lt_top (xind G Q) with hQ | hQ
  · simp [hQ]
  lift xind G P to ℕ using hP.ne with m hm
  lift xind G Q to ℕ using hQ.ne with n hn
  obtain ⟨f⟩ := (xind_le_natCast_iff m).mp hm.symm.le
  obtain ⟨g⟩ := (xind_le_natCast_iff n).mp hn.symm.le
  have hcast : (m : ℕ∞) + (n : ℕ∞) + 1 = ((m + n + 1 : ℕ) : ℕ∞) := by norm_cast
  rw [hcast, xind_le_natCast_iff]
  exact ⟨(crossTargetSumLexIso G m n).toEquivariantOrderHom.comp
    (EquivariantOrderHom.sumLexMap f g)⟩

/-- Additivity of the cross-index under the poset join `P ⊕ₗ Q` for nonempty `G`-posets over a
nontrivial group `G`. -/
theorem xind_sumLex {G P Q : Type*} [Preorder P] [Preorder Q] [Nonempty P] [Nonempty Q]
    [Group G] [Nontrivial G] [SMul G P] [SMul G Q] :
    xind G (P ⊕ₗ Q) = xind G P + xind G Q + 1 := by
  refine le_antisymm xind_sumLex_le ?_
  rcases eq_top_or_lt_top (xind G (P ⊕ₗ Q)) with htop | hlt
  · simp [htop]
  lift xind G (P ⊕ₗ Q) to ℕ using hlt.ne with t ht
  obtain ⟨ψ⟩ := (xind_le_natCast_iff t).mp ht.symm.le
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hstrict : ∀ (p : P) (q : Q), (ψ (Sum.inlₗ p)).val < (ψ (Sum.inrₗ q)).val := fun p q ↦ by
    have hle : ψ (Sum.inlₗ p) ≤ ψ (Sum.inrₗ q) := ψ.monotone (Sum.Lex.inl_le_inr p q)
    refine lt_of_le_of_ne (CrossTarget.val_mono hle) fun hval ↦ ?_
    have heq : ψ (Sum.inlₗ p) = ψ (Sum.inrₗ q) := CrossTarget.eq_of_le_of_val_eq hle hval
    have hsmul := (ψ.map_smul g (Sum.inlₗ p)).symm.trans (congrArg ψ (smul_inlₗ g p))
    have hgle : g • ψ (Sum.inlₗ p) ≤ ψ (Sum.inlₗ p) := by
      rw [hsmul, heq]; exact ψ.monotone (Sum.Lex.inl_le_inr (g • p) q)
    exact hg (isFreeAction_crossTarget G t (CrossTarget.eq_of_le_of_val_eq hgle rfl))
  let S : Set ℕ := Set.range fun p : P ↦ ((ψ (Sum.inlₗ p)).val : ℕ)
  have hS_bdd : BddAbove S := ⟨t, by
    rintro _ ⟨p, rfl⟩; exact Nat.le_of_lt_succ (ψ (Sum.inlₗ p)).val.isLt⟩
  let a : ℕ := sSup S
  obtain ⟨p₀, hp₀⟩ : a ∈ S := Nat.sSup_mem (Set.range_nonempty _) hS_bdd
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  have ha_lt_q : ∀ q : Q, a < ((ψ (Sum.inrₗ q)).val : ℕ) := fun q ↦ hp₀ ▸ hstrict p₀ q
  have ha_succ_le : a + 1 ≤ t := by
    have h1 := ha_lt_q q₀
    have h2 := Nat.le_of_lt_succ (ψ (Sum.inrₗ q₀)).val.isLt; omega
  let ψP : EquivariantOrderHom G P (CrossTarget G a) :=
    { toOrderHom :=
        { toFun := fun p ↦ ⟨(ψ (Sum.inlₗ p)).sign,
            ⟨(ψ (Sum.inlₗ p)).val, Nat.lt_succ_of_le (le_csSup hS_bdd ⟨p, rfl⟩)⟩⟩
          monotone' := fun p₁ p₂ hp ↦
            (ψ.monotone (Sum.Lex.inl_le_inl_iff.mpr hp)).imp (fun heq ↦ by ext <;> simp [heq]) id }
      map_smul' := fun h p ↦ by
        have hsmul := ψ.map_smul h (Sum.inlₗ p); rw [smul_inlₗ] at hsmul; ext <;> simp [hsmul] }
  let ψQ : EquivariantOrderHom G Q (CrossTarget G (t - (a + 1))) :=
    { toOrderHom :=
        { toFun := fun q ↦ ⟨(ψ (Sum.inrₗ q)).sign, ⟨((ψ (Sum.inrₗ q)).val : ℕ) - (a + 1), by
            have hlt_t := (ψ (Sum.inrₗ q)).val.isLt; omega⟩⟩
          monotone' := fun q₁ q₂ hq ↦ by
            rcases ψ.monotone (Sum.Lex.inr_le_inr_iff.mpr hq) with heq | hlt_val
            · exact Or.inl (by ext <;> simp [heq])
            · change (ψ (Sum.inrₗ q₁)).val < (ψ (Sum.inrₗ q₂)).val at hlt_val
              have ha₁ := ha_lt_q q₁; have ha₂ := ha_lt_q q₂
              exact Or.inr (Fin.mk_lt_mk.mpr (by omega)) }
      map_smul' := fun h q ↦ by
        have hsmul := ψ.map_smul h (Sum.inrₗ q); rw [smul_inrₗ] at hsmul; ext <;> simp [hsmul] }
  have hxP : xind G P ≤ (a : ℕ∞) := (xind_le_natCast_iff a).mpr ⟨ψP⟩
  have hxQ : xind G Q ≤ ((t - (a + 1) : ℕ) : ℕ∞) := (xind_le_natCast_iff _).mpr ⟨ψQ⟩
  calc xind G P + xind G Q + 1
      ≤ (a : ℕ∞) + ((t - (a + 1) : ℕ) : ℕ∞) + 1 := by gcongr
    _ = (t : ℕ∞) := by norm_cast; omega

/-! ### Iterated poset join `IteratedPosetJoin P k` (`P^{*(k+1)}`) -/

/-- The `(k + 1)`-fold iterated poset join `P^{*(k+1)}`, defined by `IteratedPosetJoin P 0 = P`
and `IteratedPosetJoin P (k + 1) = IteratedPosetJoin P k ⊕ₗ P`. -/
@[expose] def IteratedPosetJoin (P : Type u) (k : ℕ) : Type u :=
  Nat.rec P (fun _ R ↦ R ⊕ₗ P) k

/-- Partial order on `IteratedPosetJoin P k`. -/
instance instPartialOrderIteratedPosetJoin (P : Type u) [instP : PartialOrder P] (k : ℕ) :
    PartialOrder (IteratedPosetJoin P k) :=
  Nat.rec (motive := fun n ↦ PartialOrder (IteratedPosetJoin P n)) instP
    (fun _ ih ↦ @Sum.Lex.partialOrder _ _ ih instP) k

/-- Scalar action of `G` on `IteratedPosetJoin P k`. -/
instance instSMulIteratedPosetJoin {G : Type*} (P : Type u) [instP : SMul G P] (k : ℕ) :
    SMul G (IteratedPosetJoin P k) :=
  Nat.rec (motive := fun n ↦ SMul G (IteratedPosetJoin P n)) instP
    (fun _ ih ↦ @instSMulSumLex G _ P ih instP) k

/-- `MulAction` of `G` on `IteratedPosetJoin P k`. -/
instance instMulActionIteratedPosetJoin {G : Type*} [Monoid G] (P : Type u)
    [instP : MulAction G P] (k : ℕ) : MulAction G (IteratedPosetJoin P k) where
  toSMul := @instSMulIteratedPosetJoin G P instP.toSMul k
  one_smul := by
    induction k with
    | zero => exact instP.one_smul
    | succ n ih =>
        intro z; rcases sumLex_eq_inl_or_inr z with ⟨x, rfl⟩ | ⟨p, rfl⟩
        · exact (@smul_inlₗ G (IteratedPosetJoin P n) P
            (@instSMulIteratedPosetJoin G P instP.toSMul n) instP.toSMul 1 x).trans
            (congrArg Sum.inlₗ (ih x))
        · exact (@smul_inrₗ G (IteratedPosetJoin P n) P
            (@instSMulIteratedPosetJoin G P instP.toSMul n) instP.toSMul 1 p).trans
            (congrArg Sum.inrₗ (instP.one_smul p))
  mul_smul := by
    induction k with
    | zero => exact instP.mul_smul
    | succ n ih =>
        let instN := @instSMulIteratedPosetJoin G P instP.toSMul n
        let instN1 := @instSMulSumLex G (IteratedPosetJoin P n) P instN instP.toSMul
        intro g h z; rcases sumLex_eq_inl_or_inr z with ⟨x, rfl⟩ | ⟨p, rfl⟩
        · exact (@smul_inlₗ G _ P instN instP.toSMul (g * h) x).trans
            ((congrArg Sum.inlₗ (ih g h x)).trans
              ((@smul_inlₗ G _ P instN instP.toSMul g (@SMul.smul G _ instN h x)).symm.trans
                (congrArg (@SMul.smul G _ instN1 g)
                  (@smul_inlₗ G _ P instN instP.toSMul h x).symm)))
        · exact (@smul_inrₗ G _ P instN instP.toSMul (g * h) p).trans
            ((congrArg Sum.inrₗ (instP.mul_smul g h p)).trans
              ((@smul_inrₗ G _ P instN instP.toSMul g (h • p)).symm.trans
                (congrArg (@SMul.smul G _ instN1 g)
                  (@smul_inrₗ G _ P instN instP.toSMul h p).symm)))

/-- Order covariance of `G` acting on `IteratedPosetJoin P k`. -/
instance instCovariantLEIteratedPosetJoin {G : Type*} (P : Type u)
    [instPO : PartialOrder P] [instS : SMul G P] [instC : CovariantClass G P (· • ·) (· ≤ ·)]
    (k : ℕ) : CovariantClass G (IteratedPosetJoin P k) (· • ·) (· ≤ ·) := by
  induction k with
  | zero => exact instC
  | succ n ih =>
      exact @instCovariantLESumLex G (IteratedPosetJoin P n) P
        (instPartialOrderIteratedPosetJoin P n).toLE instPO.toLE
        (@instSMulIteratedPosetJoin G P instS n) instS ih instC

/-- Nonemptiness of `IteratedPosetJoin P k` when `P` is nonempty. -/
instance instNonemptyIteratedPosetJoin (P : Type u) [Nonempty P] (k : ℕ) :
    Nonempty (IteratedPosetJoin P k) := by
  induction k with
  | zero => exact ‹Nonempty P›
  | succ _ _ => exact ⟨Sum.inrₗ (Classical.arbitrary P)⟩

/-- Finiteness of `IteratedPosetJoin P k` when `P` is finite. -/
instance instFiniteIteratedPosetJoin (P : Type u) [Finite P] (k : ℕ) :
    Finite (IteratedPosetJoin P k) := by
  induction k with
  | zero => exact ‹Finite P›
  | succ n ih =>
      let _ := ih
      exact Finite.of_equiv _ (toLex : IteratedPosetJoin P n ⊕ P ≃ IteratedPosetJoin P n ⊕ₗ P)

/-- Canonical `G`-equivariant order isomorphism `IteratedPosetJoin P 0 ≃o_G P`. -/
def iteratedPosetJoinZeroIso (G : Type*) (P : Type u) [PartialOrder P] [SMul G P] :
    EquivariantOrderIso G (IteratedPosetJoin P 0) P :=
  EquivariantOrderIso.refl G P

/-- Canonical `G`-equivariant order isomorphism
`IteratedPosetJoin P (k + 1) ≃o_G IteratedPosetJoin P k ⊕ₗ P`. -/
def iteratedPosetJoinSuccIso (G : Type*) (P : Type u) [PartialOrder P] [SMul G P] (k : ℕ) :
    EquivariantOrderIso G (IteratedPosetJoin P (k + 1)) (IteratedPosetJoin P k ⊕ₗ P) :=
  EquivariantOrderIso.refl G (IteratedPosetJoin P k ⊕ₗ P)

/-- Freeness of the `G`-action on `IteratedPosetJoin P k` from freeness on `P`. -/
theorem isFreeAction_iteratedPosetJoin {G : Type*} {P : Type u} [Group G] [MulAction G P]
    (hP : IsFreeAction G P) (k : ℕ) : IsFreeAction G (IteratedPosetJoin P k) := by
  induction k with
  | zero => exact hP
  | succ n ih => exact isFreeAction_sumLex (P := IteratedPosetJoin P n) (Q := P) ih hP

/-- The `G`-invariant subposet of `IteratedPosetJoin P k` induced by `A : SubMulAction G P`. -/
@[expose] def iteratedPosetJoinSubMulAction {G : Type*} {P : Type u} [SMul G P]
    (A : SubMulAction G P) (k : ℕ) : SubMulAction G (IteratedPosetJoin P k) :=
  Nat.rec (motive := fun n ↦ SubMulAction G (IteratedPosetJoin P n)) A
    (fun n ih ↦ @sumLexSubMulAction G (IteratedPosetJoin P n) P
      (instSMulIteratedPosetJoin P n) _ ih A) k

/-- Canonical `G`-equivariant order isomorphism between `iteratedPosetJoinSubMulAction A k` and
`IteratedPosetJoin A k`. -/
def iteratedPosetJoinSubMulActionIso {G : Type*} {P : Type u} [PartialOrder P] [SMul G P]
    (A : SubMulAction G P) (k : ℕ) :
    EquivariantOrderIso G (iteratedPosetJoinSubMulAction A k) (IteratedPosetJoin A k) :=
  Nat.rec (motive := fun n ↦
      EquivariantOrderIso G (iteratedPosetJoinSubMulAction A n) (IteratedPosetJoin A n))
    (EquivariantOrderIso.refl G A)
    (fun n ih ↦ (@sumLexSubMulActionIso G (IteratedPosetJoin P n) P
        (instPartialOrderIteratedPosetJoin P n).toPreorder _
        (instSMulIteratedPosetJoin P n) _ (iteratedPosetJoinSubMulAction A n) A).trans
      (@EquivariantOrderIso.sumLexCongr G _ _ _ _ _ _ _ _ _
        (instSMulIteratedPosetJoin A n) _ _ ih (EquivariantOrderIso.refl G A))) k

/-- Cover preservation for `iteratedPosetJoinSubMulAction`: a cover `A ⊔ B = ⊤` on `P` induces
a cover of `IteratedPosetJoin P k`. -/
theorem iteratedPosetJoinSubMulAction_sup_eq_top {G : Type*} {P : Type u} [SMul G P]
    {A B : SubMulAction G P} (hcov : A ⊔ B = ⊤) (k : ℕ) :
    iteratedPosetJoinSubMulAction A k ⊔ iteratedPosetJoinSubMulAction B k = ⊤ := by
  induction k with
  | zero => exact hcov
  | succ n ih =>
      exact @sumLexSubMulAction_sup_eq_top G (IteratedPosetJoin P n) P
        (instSMulIteratedPosetJoin P n) _ _ _ _ _ ih hcov

private lemma enat_iterated_join_step (k : ℕ) (x : ℕ∞) :
    ((k + 1 : ℕ∞) * x + (k : ℕ∞)) + x + 1 = ((k + 1 + 1 : ℕ∞) * x + (k + 1 : ℕ∞)) := by
  cases x with
  | top =>
      have h1 : (k + 1 : ℕ∞) ≠ 0 := by simp
      have h2 : (k + 1 + 1 : ℕ∞) ≠ 0 := by simp
      simp [ENat.mul_top h1, ENat.mul_top h2]
  | coe m => norm_cast; ring

/-- Upper bound `xind G (IteratedPosetJoin P k) ≤ (k + 1) * xind G P + k` without nonemptiness
or nontriviality assumptions. -/
theorem xind_iteratedPosetJoin_le {G : Type*} {P : Type u} [PartialOrder P] [SMul G G]
    [SMul G P] (k : ℕ) :
    xind G (IteratedPosetJoin P k) ≤ (k + 1 : ℕ∞) * xind G P + (k : ℕ∞) := by
  induction k with
  | zero => simp only [CharP.cast_eq_zero, zero_add, one_mul, add_zero]; exact le_rfl
  | succ k ih =>
      refine (@xind_sumLex_le G (IteratedPosetJoin P k) P
        (instPartialOrderIteratedPosetJoin P k).toPreorder _ _
        (instSMulIteratedPosetJoin P k) _).trans ?_
      have hle : xind G (IteratedPosetJoin P k) + xind G P + 1 ≤
          ((k + 1 : ℕ∞) * xind G P + (k : ℕ∞)) + xind G P + 1 := by gcongr
      simpa [enat_iterated_join_step k (xind G P), Nat.cast_add] using hle

/-- Additivity of the cross-index on the `(k + 1)`-fold iterated poset join `IteratedPosetJoin P k`
for a nonempty `G`-poset `P` over a nontrivial group `G`. -/
theorem xind_iteratedPosetJoin {G : Type*} {P : Type u} [PartialOrder P] [Nonempty P]
    [Group G] [Nontrivial G] [SMul G P] (k : ℕ) :
    xind G (IteratedPosetJoin P k) = (k + 1 : ℕ∞) * xind G P + (k : ℕ∞) := by
  induction k with
  | zero => simp only [CharP.cast_eq_zero, zero_add, one_mul, add_zero]; rfl
  | succ k ih =>
      have hstep : xind G (IteratedPosetJoin P (k + 1)) =
          xind G (IteratedPosetJoin P k) + xind G P + 1 :=
        @xind_sumLex G (IteratedPosetJoin P k) P
          (instPartialOrderIteratedPosetJoin P k).toPreorder _
          (instNonemptyIteratedPosetJoin P k) _ _ _ (instSMulIteratedPosetJoin P k) _
      rw [hstep, ih]
      simpa [Nat.cast_add] using enat_iterated_join_step k (xind G P)

/-! ### Simplicial subadditivity on joins -/

private def inlEmb (P Q : Type*) : P ↪ P ⊕ₗ Q :=
  ⟨Sum.inlₗ, fun _ _ h ↦ Sum.inl.inj (ofLex.injective h)⟩

private def inrEmb (P Q : Type*) : Q ↪ P ⊕ₗ Q :=
  ⟨Sum.inrₗ, fun _ _ h ↦ Sum.inr.inj (ofLex.injective h)⟩

private lemma preimage_inlEmb_mem_orderComplex {P Q : Type*} [Preorder P] [Preorder Q]
    {σ : Finset (P ⊕ₗ Q)} (hσ : σ ∈ orderComplex (P ⊕ₗ Q))
    (hne : (σ.preimage (inlEmb P Q) (inlEmb P Q).injective.injOn).Nonempty) :
    σ.preimage (inlEmb P Q) (inlEmb P Q).injective.injOn ∈ orderComplex P := by
  rw [TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff']
  refine ⟨hne, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  rw [Finset.mem_preimage] at hp₁ hp₂
  exact (TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex hσ hp₁ hp₂).imp
    Sum.Lex.inl_le_inl_iff.mp Sum.Lex.inl_le_inl_iff.mp

private lemma preimage_inrEmb_mem_orderComplex {P Q : Type*} [Preorder P] [Preorder Q]
    {σ : Finset (P ⊕ₗ Q)} (hσ : σ ∈ orderComplex (P ⊕ₗ Q))
    (hne : (σ.preimage (inrEmb P Q) (inrEmb P Q).injective.injOn).Nonempty) :
    σ.preimage (inrEmb P Q) (inrEmb P Q).injective.injOn ∈ orderComplex Q := by
  rw [TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff']
  refine ⟨hne, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  rw [Finset.mem_preimage] at hq₁ hq₂
  exact (TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex hσ hq₁ hq₂).imp
    Sum.Lex.inr_le_inr_iff.mp Sum.Lex.inr_le_inr_iff.mp

/-- Functorial join of `G`-equivariant simplicial maps between order complexes. -/
noncomputable def EquivariantSimplicialMap.sumLexMap {G P P' Q Q' : Type*} [Preorder P]
    [Preorder P'] [Preorder Q] [Preorder Q'] [SMul G P] [SMul G P'] [SMul G Q] [SMul G Q']
    (Φ : EquivariantSimplicialMap G (orderComplex P) (orderComplex P'))
    (Ψ : EquivariantSimplicialMap G (orderComplex Q) (orderComplex Q')) :
    EquivariantSimplicialMap G (orderComplex (P ⊕ₗ Q)) (orderComplex (P' ⊕ₗ Q')) := by
  let _ := Classical.decEq P; let _ := Classical.decEq Q
  let _ := Classical.decEq P'; let _ := Classical.decEq Q'
  let _ := Classical.decEq (P' ⊕ₗ Q')
  let f : P ⊕ₗ Q → P' ⊕ₗ Q' := fun z ↦
    match ofLex z with | Sum.inl p => Sum.inlₗ (Φ p) | Sum.inr q => Sum.inrₗ (Ψ q)
  refine { toFun := f, map_face' := fun σ hσ ↦ ?_, map_smul' := fun g z ↦ ?_ }
  · have heq : @Finset.image (P ⊕ₗ Q) (P' ⊕ₗ Q') (Classical.decEq (P' ⊕ₗ Q')) f σ = σ.image f := by
      ext w; simp [@Finset.mem_image (P ⊕ₗ Q) (P' ⊕ₗ Q') (Classical.decEq (P' ⊕ₗ Q'))]
    rw [heq, TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff']
    refine ⟨(TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff.mp hσ).1.image f, ?_⟩
    intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    rcases sumLex_eq_inl_or_inr x with ⟨p₁, rfl⟩ | ⟨q₁, rfl⟩ <;>
      rcases sumLex_eq_inl_or_inr y with ⟨p₂, rfl⟩ | ⟨q₂, rfl⟩
    · have himg := Φ.image_mem
        (preimage_inlEmb_mem_orderComplex hσ ⟨p₁, Finset.mem_preimage.mpr hx⟩)
      exact (TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex himg
        (Finset.mem_image_of_mem _ (Finset.mem_preimage.mpr hx))
        (Finset.mem_image_of_mem _ (Finset.mem_preimage.mpr hy))).imp
        (fun h ↦ Sum.Lex.inl_mono h) (fun h ↦ Sum.Lex.inl_mono h)
    · exact Or.inl (Sum.Lex.inl_le_inr _ _)
    · exact Or.inr (Sum.Lex.inl_le_inr _ _)
    · have himg := Ψ.image_mem
        (preimage_inrEmb_mem_orderComplex hσ ⟨q₁, Finset.mem_preimage.mpr hx⟩)
      exact (TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex himg
        (Finset.mem_image_of_mem _ (Finset.mem_preimage.mpr hx))
        (Finset.mem_image_of_mem _ (Finset.mem_preimage.mpr hy))).imp
        (fun h ↦ Sum.Lex.inr_mono h) (fun h ↦ Sum.Lex.inr_mono h)
  · rcases sumLex_eq_inl_or_inr z with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · rw [smul_inlₗ]; exact (congrArg Sum.inlₗ (Φ.map_smul g p)).trans (smul_inlₗ g (Φ p)).symm
    · rw [smul_inrₗ]; exact (congrArg Sum.inrₗ (Ψ.map_smul g q)).trans (smul_inrₗ g (Ψ q)).symm

/-- Simplicial subadditivity on order complexes of poset joins:
`sind G (orderComplex (P ⊕ₗ Q)) ≤ sind G (orderComplex P) + sind G (orderComplex Q) + 1`. -/
theorem sind_orderComplex_sumLex_le {G P Q : Type*} [Preorder P] [Preorder Q] [SMul G G]
    [SMul G P] [SMul G Q] :
    sind G (orderComplex (P ⊕ₗ Q)) ≤ sind G (orderComplex P) + sind G (orderComplex Q) + 1 := by
  rcases eq_top_or_lt_top (sind G (orderComplex P)) with hP | hP
  · simp [hP]
  rcases eq_top_or_lt_top (sind G (orderComplex Q)) with hQ | hQ
  · simp [hQ]
  lift sind G (orderComplex P) to ℕ using hP.ne with m hm
  lift sind G (orderComplex Q) to ℕ using hQ.ne with n hn
  obtain ⟨Φ⟩ := (sind_le_natCast_iff m).mp hm.symm.le
  obtain ⟨Ψ⟩ := (sind_le_natCast_iff n).mp hn.symm.le
  have hcast : (m : ℕ∞) + (n : ℕ∞) + 1 = ((m + n + 1 : ℕ) : ℕ∞) := by norm_cast
  rw [hcast, sind_le_natCast_iff]
  exact ⟨(EquivariantSimplicialMap.ofOrderHom
    (crossTargetSumLexIso G m n).toEquivariantOrderHom).comp
      (EquivariantSimplicialMap.sumLexMap Φ Ψ)⟩

/-- Simplicial subadditivity on order complexes of iterated poset joins:
`sind G (orderComplex (IteratedPosetJoin P k)) ≤ (k + 1) * sind G (orderComplex P) + k`. -/
theorem sind_orderComplex_iteratedPosetJoin_le {G : Type*} {P : Type u} [PartialOrder P]
    [SMul G G] [SMul G P] (k : ℕ) :
    sind G (orderComplex (IteratedPosetJoin P k)) ≤
      (k + 1 : ℕ∞) * sind G (orderComplex P) + (k : ℕ∞) := by
  induction k with
  | zero => simp only [CharP.cast_eq_zero, zero_add, one_mul, add_zero]; exact le_rfl
  | succ k ih =>
      refine (@sind_orderComplex_sumLex_le G (IteratedPosetJoin P k) P
        (instPartialOrderIteratedPosetJoin P k).toPreorder _ _
        (instSMulIteratedPosetJoin P k) _).trans ?_
      have hle : sind G (orderComplex (IteratedPosetJoin P k)) + sind G (orderComplex P) + 1 ≤
          ((k + 1 : ℕ∞) * sind G (orderComplex P) + (k : ℕ∞)) + sind G (orderComplex P) + 1 := by
        gcongr
      simpa [enat_iterated_join_step k (sind G (orderComplex P)), Nat.cast_add] using hle

/-! ### Topological subadditivity on order complexes of poset joins -/

private lemma support_comapDomain' {α β M : Type*} [Zero M] (f : α ↪ β) (l : β →₀ M) :
    (l.comapDomain f f.injective.injOn).support = l.support.preimage f f.injective.injOn := by
  ext a; simp [Finsupp.mem_support_iff]

private lemma sum_comapDomain_inl_add_inr {P Q : Type*} (f : (P ⊕ₗ Q) →₀ ℝ) :
    (f.comapDomain (inlEmb P Q) (inlEmb P Q).injective.injOn).sum (fun _ r ↦ r) +
      (f.comapDomain (inrEmb P Q) (inrEmb P Q).injective.injOn).sum (fun _ r ↦ r) =
      f.sum (fun _ r ↦ r) := by
  classical
  let sL := f.support.preimage (inlEmb P Q) (inlEmb P Q).injective.injOn
  let sR := f.support.preimage (inrEmb P Q) (inrEmb P Q).injective.injOn
  have hdisj : Disjoint (sL.map (inlEmb P Q)) (sR.map (inrEmb P Q)) := by
    rw [Finset.disjoint_left]; rintro _ hzL hzR
    obtain ⟨p, -, rfl⟩ := Finset.mem_map.mp hzL
    obtain ⟨q, -, h⟩ := Finset.mem_map.mp hzR; cases ofLex.injective h
  have hunion : sL.map (inlEmb P Q) ∪ sR.map (inrEmb P Q) = f.support := by
    ext z; rcases sumLex_eq_inl_or_inr z with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · simp only [Finset.mem_union, Finset.mem_map, Finset.mem_preimage, sL, sR, inlEmb, inrEmb]
      refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨p, h, rfl⟩⟩
      rcases h with ⟨p', hp', hp⟩ | ⟨_, _, hq⟩
      · exact (Sum.inl.inj (ofLex.injective hp)) ▸ hp'
      · cases ofLex.injective hq
    · simp only [Finset.mem_union, Finset.mem_map, Finset.mem_preimage, sL, sR, inlEmb, inrEmb]
      refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨q, h, rfl⟩⟩
      rcases h with ⟨_, _, hp⟩ | ⟨q', hq', hq⟩
      · cases ofLex.injective hp
      · exact (Sum.inr.inj (ofLex.injective hq)) ▸ hq'
  have hl : (f.comapDomain (inlEmb P Q) (inlEmb P Q).injective.injOn).sum (fun _ r ↦ r) =
      ∑ z ∈ sL.map (inlEmb P Q), f z := by
    rw [Finsupp.sum, support_comapDomain', Finset.sum_map]
    exact Finset.sum_congr rfl fun _ _ ↦ Finsupp.comapDomain_apply _ _ _ _
  have hr : (f.comapDomain (inrEmb P Q) (inrEmb P Q).injective.injOn).sum (fun _ r ↦ r) =
      ∑ z ∈ sR.map (inrEmb P Q), f z := by
    rw [Finsupp.sum, support_comapDomain', Finset.sum_map]
    exact Finset.sum_congr rfl fun _ _ ↦ Finsupp.comapDomain_apply _ _ _ _
  rw [hl, hr, ← Finset.sum_union hdisj, hunion, Finsupp.sum]

private noncomputable def leftWeights {P Q : Type*} [Preorder P] [Preorder Q]
    (x : (orderComplex (P ⊕ₗ Q)).Realization) : P →₀ ℝ :=
  x.1.comapDomain (inlEmb P Q) (inlEmb P Q).injective.injOn

private noncomputable def rightWeights {P Q : Type*} [Preorder P] [Preorder Q]
    (x : (orderComplex (P ⊕ₗ Q)).Realization) : Q →₀ ℝ :=
  x.1.comapDomain (inrEmb P Q) (inrEmb P Q).injective.injOn

private noncomputable def leftMass {P Q : Type*} [Preorder P] [Preorder Q]
    (x : (orderComplex (P ⊕ₗ Q)).Realization) : ℝ := (leftWeights x).sum (fun _ r ↦ r)

private noncomputable def rightMass {P Q : Type*} [Preorder P] [Preorder Q]
    (x : (orderComplex (P ⊕ₗ Q)).Realization) : ℝ := (rightWeights x).sum (fun _ r ↦ r)

private lemma leftMass_nonneg {P Q : Type*} [Preorder P] [Preorder Q]
    (x : (orderComplex (P ⊕ₗ Q)).Realization) : 0 ≤ leftMass x :=
  Finsupp.sum_nonneg fun p _ ↦ AbstractSimplicialComplex.Realization.nonneg _ x (Sum.inlₗ p)

private lemma rightMass_nonneg {P Q : Type*} [Preorder P] [Preorder Q]
    (x : (orderComplex (P ⊕ₗ Q)).Realization) : 0 ≤ rightMass x :=
  Finsupp.sum_nonneg fun q _ ↦ AbstractSimplicialComplex.Realization.nonneg _ x (Sum.inrₗ q)

private lemma leftMass_add_rightMass {P Q : Type*} [Preorder P] [Preorder Q]
    (x : (orderComplex (P ⊕ₗ Q)).Realization) : leftMass x + rightMass x = 1 :=
  (sum_comapDomain_inl_add_inr x.1).trans (AbstractSimplicialComplex.Realization.sum_eq_one _ x)

private noncomputable def rightMassUnit {P Q : Type*} [Preorder P] [Preorder Q]
    (x : (orderComplex (P ⊕ₗ Q)).Realization) : unitInterval :=
  ⟨rightMass x, rightMass_nonneg x, by linarith [leftMass_nonneg x, leftMass_add_rightMass x]⟩

private noncomputable def projP {P Q : Type*} [Preorder P] [Preorder Q]
    (x : (orderComplex (P ⊕ₗ Q)).Realization) (hx : 0 < leftMass x) :
    (orderComplex P).Realization := by
  let _ := Classical.decEq P
  have hne : (x.1.support.preimage (inlEmb P Q) (inlEmb P Q).injective.injOn).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hx.ne' (by rw [leftMass, leftWeights, Finsupp.sum, support_comapDomain', hempty,
      Finset.sum_empty])
  refine ⟨(leftMass x)⁻¹ • leftWeights x, AbstractSimplicialComplex.mem_realization_iff.mpr
    ⟨_, preimage_inlEmb_mem_orderComplex (AbstractSimplicialComplex.support_mem _ x) hne, ?_⟩⟩
  rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
  refine ⟨fun p ↦ mul_nonneg (inv_nonneg.mpr hx.le)
    (AbstractSimplicialComplex.Realization.nonneg _ x (Sum.inlₗ p)), ?_, ?_⟩
  · rw [Finsupp.sum, Finsupp.support_smul_eq (inv_ne_zero hx.ne')]
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hx.ne'
  · rw [Finsupp.support_smul_eq (inv_ne_zero hx.ne'), leftWeights, support_comapDomain']

private noncomputable def projQ {P Q : Type*} [Preorder P] [Preorder Q]
    (x : (orderComplex (P ⊕ₗ Q)).Realization) (hx : 0 < rightMass x) :
    (orderComplex Q).Realization := by
  let _ := Classical.decEq Q
  have hne : (x.1.support.preimage (inrEmb P Q) (inrEmb P Q).injective.injOn).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hx.ne' (by rw [rightMass, rightWeights, Finsupp.sum, support_comapDomain', hempty,
      Finset.sum_empty])
  refine ⟨(rightMass x)⁻¹ • rightWeights x, AbstractSimplicialComplex.mem_realization_iff.mpr
    ⟨_, preimage_inrEmb_mem_orderComplex (AbstractSimplicialComplex.support_mem _ x) hne, ?_⟩⟩
  rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
  refine ⟨fun q ↦ mul_nonneg (inv_nonneg.mpr hx.le)
    (AbstractSimplicialComplex.Realization.nonneg _ x (Sum.inrₗ q)), ?_, ?_⟩
  · rw [Finsupp.sum, Finsupp.support_smul_eq (inv_ne_zero hx.ne')]
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hx.ne'
  · rw [Finsupp.support_smul_eq (inv_ne_zero hx.ne'), rightWeights, support_comapDomain']

private lemma mapDomain_smul_apply' {V G : Type*} [Group G] [MulAction G V] (g : G) (f : V →₀ ℝ)
    (v : V) : Finsupp.mapDomain (g • ·) f v = f (g⁻¹ • v) := by
  conv_lhs => rw [← smul_inv_smul g v]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) f (g⁻¹ • v)

private lemma leftWeights_smul {G P Q : Type*} [Group G] [Preorder P] [Preorder Q]
    [MulAction G P] [MulAction G Q] [CovariantClass G P (· • ·) (· ≤ ·)]
    [CovariantClass G Q (· • ·) (· ≤ ·)] (g : G) (x : (orderComplex (P ⊕ₗ Q)).Realization) :
    leftWeights (g • x) = Finsupp.mapDomain (g • ·) (leftWeights x) := by
  ext p; rw [leftWeights, Finsupp.comapDomain_apply, smul_realization_val, mapDomain_smul_apply',
    mapDomain_smul_apply']
  change x.1 (g⁻¹ • Sum.inlₗ p) = leftWeights x (g⁻¹ • p)
  rw [smul_inlₗ, leftWeights, Finsupp.comapDomain_apply]; rfl

private lemma rightWeights_smul {G P Q : Type*} [Group G] [Preorder P] [Preorder Q]
    [MulAction G P] [MulAction G Q] [CovariantClass G P (· • ·) (· ≤ ·)]
    [CovariantClass G Q (· • ·) (· ≤ ·)] (g : G) (x : (orderComplex (P ⊕ₗ Q)).Realization) :
    rightWeights (g • x) = Finsupp.mapDomain (g • ·) (rightWeights x) := by
  ext q; rw [rightWeights, Finsupp.comapDomain_apply, smul_realization_val, mapDomain_smul_apply',
    mapDomain_smul_apply']
  change x.1 (g⁻¹ • Sum.inrₗ q) = rightWeights x (g⁻¹ • q)
  rw [smul_inrₗ, rightWeights, Finsupp.comapDomain_apply]; rfl

private lemma leftMass_smul {G P Q : Type*} [Group G] [Preorder P] [Preorder Q]
    [MulAction G P] [MulAction G Q] [CovariantClass G P (· • ·) (· ≤ ·)]
    [CovariantClass G Q (· • ·) (· ≤ ·)] (g : G) (x : (orderComplex (P ⊕ₗ Q)).Realization) :
    leftMass (g • x) = leftMass x := by
  rw [leftMass, leftWeights_smul, Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; rfl

private lemma rightMass_smul {G P Q : Type*} [Group G] [Preorder P] [Preorder Q]
    [MulAction G P] [MulAction G Q] [CovariantClass G P (· • ·) (· ≤ ·)]
    [CovariantClass G Q (· • ·) (· ≤ ·)] (g : G) (x : (orderComplex (P ⊕ₗ Q)).Realization) :
    rightMass (g • x) = rightMass x := by
  rw [rightMass, rightWeights_smul, Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  rfl

private lemma projP_smul {G P Q : Type*} [Group G] [Preorder P] [Preorder Q]
    [MulAction G P] [MulAction G Q] [CovariantClass G P (· • ·) (· ≤ ·)]
    [CovariantClass G Q (· • ·) (· ≤ ·)] (g : G) (x : (orderComplex (P ⊕ₗ Q)).Realization)
    (hx : 0 < leftMass x) :
    projP (g • x) (by simpa [leftMass_smul] using hx) = g • projP x hx := by
  apply Subtype.ext; rw [smul_realization_val]
  change (leftMass (g • x))⁻¹ • leftWeights (g • x) =
    Finsupp.mapDomain (g • ·) ((leftMass x)⁻¹ • leftWeights x)
  rw [leftMass_smul, leftWeights_smul, Finsupp.mapDomain_smul]

private lemma projQ_smul {G P Q : Type*} [Group G] [Preorder P] [Preorder Q]
    [MulAction G P] [MulAction G Q] [CovariantClass G P (· • ·) (· ≤ ·)]
    [CovariantClass G Q (· • ·) (· ≤ ·)] (g : G) (x : (orderComplex (P ⊕ₗ Q)).Realization)
    (hx : 0 < rightMass x) :
    projQ (g • x) (by simpa [rightMass_smul] using hx) = g • projQ x hx := by
  apply Subtype.ext; rw [smul_realization_val]
  change (rightMass (g • x))⁻¹ • rightWeights (g • x) =
    Finsupp.mapDomain (g • ·) ((rightMass x)⁻¹ • rightWeights x)
  rw [rightMass_smul, rightWeights_smul, Finsupp.mapDomain_smul]

private noncomputable def joinRealizationFun {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {P : Type v} {Q : Type w} [PartialOrder P] [PartialOrder Q]
    [MulAction G P] [MulAction G Q] [CovariantClass G P (· • ·) (· ≤ ·)]
    [CovariantClass G Q (· • ·) (· ≤ ·)] {m n : ℕ}
    (fP : EquivariantMap G (orderComplex P).Realization (TopJoin.iteratedJoin m G))
    (fQ : EquivariantMap G (orderComplex Q).Realization (TopJoin.iteratedJoin n G))
    (x : (orderComplex (P ⊕ₗ Q)).Realization) : TopJoin.iteratedJoin (m + n + 1) G :=
  let _ := Classical.propDecidable
  if hL : leftMass x = 0 then
    TopJoin.joinInrEquivariant G G m n (fQ (projQ x (by linarith [leftMass_add_rightMass x])))
  else if hR : rightMass x = 0 then
    TopJoin.joinInlEquivariant G G m n
      (fP (projP x (lt_of_le_of_ne (leftMass_nonneg x) (Ne.symm hL))))
  else
    TopJoin.joinSeg m n (rightMassUnit x)
      (fP (projP x (lt_of_le_of_ne (leftMass_nonneg x) (Ne.symm hL))))
      (fQ (projQ x (lt_of_le_of_ne (rightMass_nonneg x) (Ne.symm hR))))

private lemma joinRealizationFun_smul {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {P : Type v} {Q : Type w} [PartialOrder P] [PartialOrder Q]
    [MulAction G P] [MulAction G Q] [CovariantClass G P (· • ·) (· ≤ ·)]
    [CovariantClass G Q (· • ·) (· ≤ ·)] {m n : ℕ}
    (fP : EquivariantMap G (orderComplex P).Realization (TopJoin.iteratedJoin m G))
    (fQ : EquivariantMap G (orderComplex Q).Realization (TopJoin.iteratedJoin n G))
    (g : G) (x : (orderComplex (P ⊕ₗ Q)).Realization) :
    joinRealizationFun fP fQ (g • x) = g • joinRealizationFun fP fQ x := by
  classical
  dsimp only [joinRealizationFun]
  have hL_eq := leftMass_smul g x; have hR_eq := rightMass_smul g x
  have hunit : rightMassUnit (g • x) = rightMassUnit x := Subtype.ext hR_eq
  by_cases hL : leftMass x = 0
  · simp only [hL, hL_eq.trans hL, ↓reduceDIte]
    rw [projQ_smul, fQ.map_smul, (TopJoin.joinInrEquivariant G G m n).map_smul]
  · have hLg : leftMass (g • x) ≠ 0 := fun h ↦ hL (hL_eq.symm.trans h)
    by_cases hR : rightMass x = 0
    · simp only [hL, hLg, hR, hR_eq.trans hR, ↓reduceDIte]
      rw [projP_smul, fP.map_smul, (TopJoin.joinInlEquivariant G G m n).map_smul]
    · simp only [hL, hLg, hR, show rightMass (g • x) ≠ 0 from fun h ↦ hR (hR_eq.symm.trans h),
        ↓reduceDIte, hunit]
      rw [projP_smul, projQ_smul, fP.map_smul, fQ.map_smul, TopJoin.joinSeg_smul]

private noncomputable def stdSimplexPreimage {α β : Type*} (e : α ↪ β) {σ : Finset β}
    (hcov : ∀ z ∈ σ, z ∈ Set.range e) (y : AbstractSimplicialComplex.StandardSimplex σ) :
    AbstractSimplicialComplex.StandardSimplex (σ.preimage e e.injective.injOn) := by
  let _ := Classical.decEq α
  refine ⟨y.1.comapDomain e e.injective.injOn, ?_⟩
  rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
  refine ⟨fun a ↦ AbstractSimplicialComplex.StandardSimplex.nonneg y (e a), ?_, ?_⟩
  · rw [Finsupp.sum, support_comapDomain']
    calc ∑ a ∈ y.1.support.preimage e e.injective.injOn,
          y.1.comapDomain e e.injective.injOn a
        = ∑ b ∈ y.1.support, y.1 b := by
          refine Finset.sum_bij (fun a _ ↦ e a) (fun _ ha ↦ Finset.mem_preimage.mp ha)
            (fun _ _ _ _ h ↦ e.injective h) ?_ (fun _ _ ↦ Finsupp.comapDomain_apply _ _ _ _)
          intro b hb
          obtain ⟨a, rfl⟩ := hcov b (AbstractSimplicialComplex.StandardSimplex.support_subset y hb)
          exact ⟨a, Finset.mem_preimage.mpr hb, rfl⟩
      _ = 1 := AbstractSimplicialComplex.StandardSimplex.sum_eq_one y
  · rw [support_comapDomain']
    exact fun _ h ↦ Finset.mem_preimage.mpr
      (AbstractSimplicialComplex.StandardSimplex.support_subset y (Finset.mem_preimage.mp h))

private lemma continuous_stdSimplexPreimage {α β : Type*} (e : α ↪ β) {σ : Finset β}
    (hcov : ∀ z ∈ σ, z ∈ Set.range e) : Continuous (stdSimplexPreimage e hcov) := by
  let τ := σ.preimage e e.injective.injOn
  rw [← (Finset.standardSimplexHomeomorph τ).comp_continuous_iff,
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ τ).continuous_iff, continuous_pi_iff]
  intro a
  have hEq : (fun y : AbstractSimplicialComplex.StandardSimplex σ ↦
      (Finset.standardSimplexHomeomorph τ (stdSimplexPreimage e hcov y)).weights a) =
      fun y ↦
        (Finset.standardSimplexHomeomorph σ y).weights ⟨e a.1, Finset.mem_preimage.mp a.2⟩ := by
    ext y
    rw [Finset.standardSimplexHomeomorph_weights, Finset.standardSimplexHomeomorph_weights]
    exact Finsupp.comapDomain_apply _ _ _ _
  change Continuous fun y ↦
    (Finset.standardSimplexHomeomorph τ (stdSimplexPreimage e hcov y)).weights a
  rw [hEq]
  exact (StdSimplex.continuous_weights_apply ℝ ⟨e a.1, Finset.mem_preimage.mp a.2⟩).comp
    (Finset.standardSimplexHomeomorph σ).continuous

private noncomputable def joinStandardSimplexMap {P Q : Type*} {σ : Finset (P ⊕ₗ Q)}
    (p : unitInterval ×
      AbstractSimplicialComplex.StandardSimplex
        (σ.preimage (inlEmb P Q) (inlEmb P Q).injective.injOn) ×
      AbstractSimplicialComplex.StandardSimplex
        (σ.preimage (inrEmb P Q) (inrEmb P Q).injective.injOn)) :
    AbstractSimplicialComplex.StandardSimplex σ := by
  let _ := Classical.decEq (P ⊕ₗ Q)
  let s := p.1; let u := p.2.1; let v := p.2.2
  let w : (P ⊕ₗ Q) →₀ ℝ :=
    (1 - (s : ℝ)) • u.1.mapDomain (inlEmb P Q) + (s : ℝ) • v.1.mapDomain (inrEmb P Q)
  refine ⟨w, ?_⟩
  rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
  refine ⟨fun z ↦ add_nonneg
      (mul_nonneg (sub_nonneg.mpr s.2.2)
        (Finsupp.mapDomain_nonneg (AbstractSimplicialComplex.StandardSimplex.nonneg u) z))
      (mul_nonneg s.2.1
        (Finsupp.mapDomain_nonneg (AbstractSimplicialComplex.StandardSimplex.nonneg v) z)), ?_, ?_⟩
  · dsimp only [w]
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.sum_smul_index' (fun _ ↦ by simp)]
    simp only [smul_eq_mul, ← Finsupp.mul_sum]
    have hu_sum : (u.1.mapDomain (inlEmb P Q)).sum (fun _ c ↦ c) = 1 :=
      (Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).trans
        (AbstractSimplicialComplex.StandardSimplex.sum_eq_one u)
    have hv_sum : (v.1.mapDomain (inrEmb P Q)).sum (fun _ c ↦ c) = 1 :=
      (Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).trans
        (AbstractSimplicialComplex.StandardSimplex.sum_eq_one v)
    rw [hu_sum, hv_sum, mul_one, mul_one, sub_add_cancel]
  · intro z hz
    rw [Finsupp.mem_support_iff] at hz; dsimp only [w] at hz
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hz
    by_contra hnotin
    have hL0 : (u.1.mapDomain (inlEmb P Q)) z = 0 := by
      by_contra hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp
        (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne))
      exact hnotin (Finset.mem_preimage.mp
        (AbstractSimplicialComplex.StandardSimplex.support_subset u ha))
    have hR0 : (v.1.mapDomain (inrEmb P Q)) z = 0 := by
      by_contra hne
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp
        (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne))
      exact hnotin (Finset.mem_preimage.mp
        (AbstractSimplicialComplex.StandardSimplex.support_subset v hb))
    simp [hL0, hR0] at hz

private lemma joinStandardSimplexMap_apply_inl {P Q : Type*} {σ : Finset (P ⊕ₗ Q)}
    (s : unitInterval)
    (u : AbstractSimplicialComplex.StandardSimplex
      (σ.preimage (inlEmb P Q) (inlEmb P Q).injective.injOn))
    (v : AbstractSimplicialComplex.StandardSimplex
      (σ.preimage (inrEmb P Q) (inrEmb P Q).injective.injOn))
    (a : P) : (joinStandardSimplexMap (s, u, v)).1 (Sum.inlₗ a) = (1 - (s : ℝ)) * u.1 a := by
  have h1 : (u.1.mapDomain (inlEmb P Q)) (Sum.inlₗ a) = u.1 a :=
    Finsupp.mapDomain_apply_of_injective (inlEmb P Q).injective u.1 a
  have h2 : (v.1.mapDomain (inrEmb P Q)) (Sum.inlₗ a) = 0 := by
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_; rintro ⟨b, hb⟩; cases ofLex.injective hb
  change ((1 - (s : ℝ)) • u.1.mapDomain (inlEmb P Q) +
    (s : ℝ) • v.1.mapDomain (inrEmb P Q)) (Sum.inlₗ a) = _
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, h1, h2, smul_eq_mul,
    smul_eq_mul, mul_zero, add_zero]

private lemma joinStandardSimplexMap_apply_inr {P Q : Type*} {σ : Finset (P ⊕ₗ Q)}
    (s : unitInterval)
    (u : AbstractSimplicialComplex.StandardSimplex
      (σ.preimage (inlEmb P Q) (inlEmb P Q).injective.injOn))
    (v : AbstractSimplicialComplex.StandardSimplex
      (σ.preimage (inrEmb P Q) (inrEmb P Q).injective.injOn))
    (b : Q) : (joinStandardSimplexMap (s, u, v)).1 (Sum.inrₗ b) = (s : ℝ) * v.1 b := by
  have h1 : (u.1.mapDomain (inlEmb P Q)) (Sum.inrₗ b) = 0 := by
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_; rintro ⟨a, ha⟩; cases ofLex.injective ha
  have h2 : (v.1.mapDomain (inrEmb P Q)) (Sum.inrₗ b) = v.1 b :=
    Finsupp.mapDomain_apply_of_injective (inrEmb P Q).injective v.1 b
  change ((1 - (s : ℝ)) • u.1.mapDomain (inlEmb P Q) +
    (s : ℝ) • v.1.mapDomain (inrEmb P Q)) (Sum.inrₗ b) = _
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, h1, h2, smul_eq_mul,
    smul_eq_mul, mul_zero, zero_add]

private lemma continuous_joinStandardSimplexMap {P Q : Type*} (σ : Finset (P ⊕ₗ Q)) :
    Continuous (joinStandardSimplexMap (σ := σ)) := by
  let σP := σ.preimage (inlEmb P Q) (inlEmb P Q).injective.injOn
  let σQ := σ.preimage (inrEmb P Q) (inrEmb P Q).injective.injOn
  rw [← (Finset.standardSimplexHomeomorph σ).comp_continuous_iff,
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ σ).continuous_iff, continuous_pi_iff]
  rintro ⟨zval, hzmem⟩
  rcases sumLex_eq_inl_or_inr zval with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · have ha : a ∈ σP := Finset.mem_preimage.mpr hzmem
    have hEq : (fun p : unitInterval × AbstractSimplicialComplex.StandardSimplex σP ×
          AbstractSimplicialComplex.StandardSimplex σQ ↦
        (Finset.standardSimplexHomeomorph σ (joinStandardSimplexMap p)).weights
          ⟨Sum.inlₗ a, hzmem⟩) =
        fun p ↦ (1 - (p.1 : ℝ)) *
          (Finset.standardSimplexHomeomorph σP p.2.1).weights ⟨a, ha⟩ := by
      ext ⟨s, u, v⟩
      rw [Finset.standardSimplexHomeomorph_weights, Finset.standardSimplexHomeomorph_weights]
      exact joinStandardSimplexMap_apply_inl s u v a
    change Continuous fun p ↦
      (Finset.standardSimplexHomeomorph σ (joinStandardSimplexMap p)).weights ⟨Sum.inlₗ a, hzmem⟩
    rw [hEq]
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((StdSimplex.continuous_weights_apply ℝ ⟨a, ha⟩).comp
        ((Finset.standardSimplexHomeomorph σP).continuous.comp
          (continuous_fst.comp continuous_snd)))
  · have hb : b ∈ σQ := Finset.mem_preimage.mpr hzmem
    have hEq : (fun p : unitInterval × AbstractSimplicialComplex.StandardSimplex σP ×
          AbstractSimplicialComplex.StandardSimplex σQ ↦
        (Finset.standardSimplexHomeomorph σ (joinStandardSimplexMap p)).weights
          ⟨Sum.inrₗ b, hzmem⟩) =
        fun p ↦ (p.1 : ℝ) *
          (Finset.standardSimplexHomeomorph σQ p.2.2).weights ⟨b, hb⟩ := by
      ext ⟨s, u, v⟩
      rw [Finset.standardSimplexHomeomorph_weights, Finset.standardSimplexHomeomorph_weights]
      exact joinStandardSimplexMap_apply_inr s u v b
    change Continuous fun p ↦
      (Finset.standardSimplexHomeomorph σ (joinStandardSimplexMap p)).weights ⟨Sum.inrₗ b, hzmem⟩
    rw [hEq]
    exact (continuous_subtype_val.comp continuous_fst).mul
      ((StdSimplex.continuous_weights_apply ℝ ⟨b, hb⟩).comp
        ((Finset.standardSimplexHomeomorph σQ).continuous.comp
          (continuous_snd.comp continuous_snd)))

private noncomputable def stdSimplexRescaled {α β : Type*} (e : α ↪ β) {σ : Finset β}
    (a₀ : α) (ha₀ : a₀ ∈ σ.preimage e e.injective.injOn)
    (y : AbstractSimplicialComplex.StandardSimplex σ) :
    AbstractSimplicialComplex.StandardSimplex (σ.preimage e e.injective.injOn) :=
  @dite _ ((y.1.comapDomain e e.injective.injOn).sum (fun _ r ↦ r) = 0)
    (Classical.propDecidable _)
    (fun _ ↦ ⟨Finsupp.single a₀ 1, by
      classical
      rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
      refine ⟨fun a ↦ ?_, by simp, by simp [ha₀]⟩
      by_cases h : a = a₀ <;> simp [h]⟩)
    (fun hm0 ↦ ⟨((y.1.comapDomain e e.injective.injOn).sum (fun _ r ↦ r))⁻¹ •
      y.1.comapDomain e e.injective.injOn, by
      classical
      have hm0' : 0 ≤ (y.1.comapDomain e e.injective.injOn).sum (fun _ r ↦ r) :=
        Finsupp.sum_nonneg fun a _ ↦ AbstractSimplicialComplex.StandardSimplex.nonneg y (e a)
      rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
      refine ⟨fun a ↦ mul_nonneg (inv_nonneg.mpr hm0')
        (AbstractSimplicialComplex.StandardSimplex.nonneg y (e a)), ?_, ?_⟩
      · rw [Finsupp.sum, Finsupp.support_smul_eq (inv_ne_zero hm0)]
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        exact inv_mul_cancel₀ hm0
      · rw [Finsupp.support_smul_eq (inv_ne_zero hm0), support_comapDomain']
        exact fun _ h ↦ Finset.mem_preimage.mpr
          (AbstractSimplicialComplex.StandardSimplex.support_subset y (Finset.mem_preimage.mp h))⟩)

private lemma stdSimplexRescaled_apply_of_ne_zero {α β : Type*} (e : α ↪ β) {σ : Finset β}
    (a₀ : α) (ha₀ : a₀ ∈ σ.preimage e e.injective.injOn)
    (y : AbstractSimplicialComplex.StandardSimplex σ)
    (hm : (y.1.comapDomain e e.injective.injOn).sum (fun _ r ↦ r) ≠ 0) (a : α) :
    (stdSimplexRescaled e a₀ ha₀ y).1 a =
      ((y.1.comapDomain e e.injective.injOn).sum (fun _ r ↦ r))⁻¹ * y.1 (e a) := by
  classical
  dsimp only [stdSimplexRescaled]
  simp only [hm, ↓reduceDIte, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.comapDomain_apply]

private lemma surjective_joinStandardSimplexMap {P Q : Type*} {σ : Finset (P ⊕ₗ Q)}
    (hP_ne : (σ.preimage (inlEmb P Q) (inlEmb P Q).injective.injOn).Nonempty)
    (hQ_ne : (σ.preimage (inrEmb P Q) (inrEmb P Q).injective.injOn).Nonempty) :
    Function.Surjective (joinStandardSimplexMap (σ := σ)) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hP_ne; obtain ⟨q₀, hq₀⟩ := hQ_ne
  intro y
  let wL := y.1.comapDomain (inlEmb P Q) (inlEmb P Q).injective.injOn
  let wR := y.1.comapDomain (inrEmb P Q) (inrEmb P Q).injective.injOn
  let mL := wL.sum (fun _ r ↦ r); let mR := wR.sum (fun _ r ↦ r)
  have hmL0 : 0 ≤ mL :=
    Finsupp.sum_nonneg fun p _ ↦ AbstractSimplicialComplex.StandardSimplex.nonneg y (Sum.inlₗ p)
  have hmR0 : 0 ≤ mR :=
    Finsupp.sum_nonneg fun q _ ↦ AbstractSimplicialComplex.StandardSimplex.nonneg y (Sum.inrₗ q)
  have hm_sum : mL + mR = 1 :=
    (sum_comapDomain_inl_add_inr y.1).trans (AbstractSimplicialComplex.StandardSimplex.sum_eq_one y)
  let s : unitInterval := ⟨mR, hmR0, by linarith⟩
  refine ⟨(s, stdSimplexRescaled (inlEmb P Q) p₀ hp₀ y, stdSimplexRescaled (inrEmb P Q) q₀ hq₀ y),
    Subtype.ext (Finsupp.ext fun z ↦ ?_)⟩
  rcases sumLex_eq_inl_or_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [joinStandardSimplexMap_apply_inl, show 1 - (s : ℝ) = mL by change 1 - mR = mL; linarith]
    by_cases hmL : mL = 0
    · have ha0 : y.1 (Sum.inlₗ a) = 0 := by
        by_contra hne
        have hpos : 0 < wL a :=
          (AbstractSimplicialComplex.StandardSimplex.nonneg y (Sum.inlₗ a)).lt_of_ne' hne
        have hle : wL a ≤ mL := Finset.single_le_sum (fun p _ ↦
          AbstractSimplicialComplex.StandardSimplex.nonneg y (Sum.inlₗ p))
          (Finsupp.mem_support_iff.mpr hne)
        linarith
      simp [hmL, ha0]
    · rw [stdSimplexRescaled_apply_of_ne_zero (inlEmb P Q) p₀ hp₀ y hmL a]
      change mL * (mL⁻¹ * y.1 (Sum.inlₗ a)) = y.1 (Sum.inlₗ a)
      rw [← mul_assoc, mul_inv_cancel₀ hmL, one_mul]
  · rw [joinStandardSimplexMap_apply_inr]
    change mR * (stdSimplexRescaled (inrEmb P Q) q₀ hq₀ y).1 b = y.1 (Sum.inrₗ b)
    by_cases hmR : mR = 0
    · have hb0 : y.1 (Sum.inrₗ b) = 0 := by
        by_contra hne
        have hpos : 0 < wR b :=
          (AbstractSimplicialComplex.StandardSimplex.nonneg y (Sum.inrₗ b)).lt_of_ne' hne
        have hle : wR b ≤ mR := Finset.single_le_sum (fun q _ ↦
          AbstractSimplicialComplex.StandardSimplex.nonneg y (Sum.inrₗ q))
          (Finsupp.mem_support_iff.mpr hne)
        linarith
      simp [hmR, hb0]
    · rw [stdSimplexRescaled_apply_of_ne_zero (inrEmb P Q) q₀ hq₀ y hmR b]
      change mR * (mR⁻¹ * y.1 (Sum.inrₗ b)) = y.1 (Sum.inrₗ b)
      rw [← mul_assoc, mul_inv_cancel₀ hmR, one_mul]

private lemma continuous_joinRealizationFun {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {P : Type v} {Q : Type w} [PartialOrder P] [PartialOrder Q]
    [MulAction G P] [MulAction G Q] [CovariantClass G P (· • ·) (· ≤ ·)]
    [CovariantClass G Q (· • ·) (· ≤ ·)] {m n : ℕ}
    (fP : EquivariantMap G (orderComplex P).Realization (TopJoin.iteratedJoin m G))
    (fQ : EquivariantMap G (orderComplex Q).Realization (TopJoin.iteratedJoin n G)) :
    Continuous (joinRealizationFun fP fQ) := by
  classical
  rw [AbstractSimplicialComplex.continuous_iff_faceInclusion]
  intro σ
  let σP := σ.1.preimage (inlEmb P Q) (inlEmb P Q).injective.injOn
  let σQ := σ.1.preimage (inrEmb P Q) (inrEmb P Q).injective.injOn
  by_cases hQ_ne : σQ.Nonempty
  · let fσQ : Face (orderComplex Q) := ⟨σQ, preimage_inrEmb_mem_orderComplex σ.2 hQ_ne⟩
    by_cases hP_ne : σP.Nonempty
    · let fσP : Face (orderComplex P) := ⟨σP, preimage_inlEmb_mem_orderComplex σ.2 hP_ne⟩
      refine (Topology.IsQuotientMap.of_surjective_continuous
        (surjective_joinStandardSimplexMap hP_ne hQ_ne)
        (continuous_joinStandardSimplexMap σ.1)).continuous_iff.mpr ?_
      let K₁ := ULift.{w, v} (AbstractSimplicialComplex.StandardSimplex σP)
      let K₂ := ULift.{v, w} (AbstractSimplicialComplex.StandardSimplex σQ)
      let _ : CompactSpace K₁ := Homeomorph.ulift.symm.compactSpace
      let _ : CompactSpace K₂ := Homeomorph.ulift.symm.compactSpace
      let φ₁ : C(K₁, TopJoin.iteratedJoin m G) := fP.toContinuousMap.comp
        ⟨fun x ↦ AbstractSimplicialComplex.faceInclusion _ fσP x.down,
          (AbstractSimplicialComplex.continuous_faceInclusion _ fσP).comp continuous_uliftDown⟩
      let φ₂ : C(K₂, TopJoin.iteratedJoin n G) := fQ.toContinuousMap.comp
        ⟨fun x ↦ AbstractSimplicialComplex.faceInclusion _ fσQ x.down,
          (AbstractSimplicialComplex.continuous_faceInclusion _ fσQ).comp continuous_uliftDown⟩
      have hseg : Continuous (fun p : unitInterval ×
          AbstractSimplicialComplex.StandardSimplex σP ×
          AbstractSimplicialComplex.StandardSimplex σQ ↦
          TopJoin.joinSeg m n p.1
            (fP (AbstractSimplicialComplex.faceInclusion _ fσP p.2.1))
            (fQ (AbstractSimplicialComplex.faceInclusion _ fσQ p.2.2))) :=
        (TopJoin.continuous_joinIterated_seg_of_compact m n φ₁ φ₂).comp
          (continuous_fst.prodMk
            ((continuous_uliftUp.comp (continuous_fst.comp continuous_snd)).prodMk
              (continuous_uliftUp.comp (continuous_snd.comp continuous_snd))))
      refine hseg.congr fun ⟨s, u, v⟩ ↦ ?_
      let x := AbstractSimplicialComplex.faceInclusion _ σ (joinStandardSimplexMap (s, u, v))
      have hL_eq : leftWeights x = (1 - (s : ℝ)) • u.1 := by
        ext a; dsimp only [leftWeights, x]
        rw [Finsupp.comapDomain_apply, AbstractSimplicialComplex.faceInclusion_val]
        exact joinStandardSimplexMap_apply_inl s u v a
      have hR_eq : rightWeights x = (s : ℝ) • v.1 := by
        ext b; dsimp only [rightWeights, x]
        rw [Finsupp.comapDomain_apply, AbstractSimplicialComplex.faceInclusion_val]
        exact joinStandardSimplexMap_apply_inr s u v b
      have hmL : leftMass x = 1 - (s : ℝ) := by
        rw [leftMass, hL_eq, Finsupp.sum_smul_index' (fun _ ↦ by simp)]
        simp only [smul_eq_mul, ← Finsupp.mul_sum,
          AbstractSimplicialComplex.StandardSimplex.sum_eq_one u, mul_one]
      have hmR : rightMass x = (s : ℝ) := by
        rw [rightMass, hR_eq, Finsupp.sum_smul_index' (fun _ ↦ by simp)]
        simp only [smul_eq_mul, ← Finsupp.mul_sum,
          AbstractSimplicialComplex.StandardSimplex.sum_eq_one v, mul_one]
      have hunit : rightMassUnit x = s := Subtype.ext hmR
      change TopJoin.joinSeg m n s (fP (AbstractSimplicialComplex.faceInclusion _ fσP u))
        (fQ (AbstractSimplicialComplex.faceInclusion _ fσQ v)) = joinRealizationFun fP fQ x
      dsimp only [joinRealizationFun]
      by_cases hL : leftMass x = 0
      · have hs1 : (s : ℝ) = 1 := by linarith
        have hs1' : s = 1 := Subtype.ext hs1
        have hxQ : projQ x (by linarith [leftMass_add_rightMass x]) =
            AbstractSimplicialComplex.faceInclusion _ fσQ v := by
          apply Subtype.ext; rw [AbstractSimplicialComplex.faceInclusion_val]
          dsimp only [projQ]; rw [hmR, hR_eq, hs1, inv_one, one_smul, one_smul]
        simp only [hL, ↓reduceDIte, hxQ]; subst hs1'
        exact TopJoin.joinSeg_one_eq_joinInrEquivariant G m n _ _
      · by_cases hR : rightMass x = 0
        · have hs0 : (s : ℝ) = 0 := by linarith
          have hs0' : s = 0 := Subtype.ext hs0
          have hxP : projP x (lt_of_le_of_ne (leftMass_nonneg x) (Ne.symm hL)) =
              AbstractSimplicialComplex.faceInclusion _ fσP u := by
            apply Subtype.ext; rw [AbstractSimplicialComplex.faceInclusion_val]
            dsimp only [projP]; rw [hmL, hL_eq, hs0, sub_zero, inv_one, one_smul, one_smul]
          simp only [hL, hR, ↓reduceDIte, hxP]; subst hs0'
          exact TopJoin.joinSeg_zero_eq_joinInlEquivariant G m n _ _
        · have hxP : projP x (lt_of_le_of_ne (leftMass_nonneg x) (Ne.symm hL)) =
              AbstractSimplicialComplex.faceInclusion _ fσP u := by
            apply Subtype.ext; rw [AbstractSimplicialComplex.faceInclusion_val]
            dsimp only [projP]
            rw [hmL, hL_eq, smul_smul, inv_mul_cancel₀ (by rwa [← hmL]), one_smul]
          have hxQ : projQ x (lt_of_le_of_ne (rightMass_nonneg x) (Ne.symm hR)) =
              AbstractSimplicialComplex.faceInclusion _ fσQ v := by
            apply Subtype.ext; rw [AbstractSimplicialComplex.faceInclusion_val]
            dsimp only [projQ]
            rw [hmR, hR_eq, smul_smul, inv_mul_cancel₀ (by rwa [← hmR]), one_smul]
          simp only [hL, hR, ↓reduceDIte, hunit, hxP, hxQ]
    · rw [Finset.not_nonempty_iff_eq_empty] at hP_ne
      have hcov : ∀ z ∈ σ.1, z ∈ Set.range (inrEmb P Q) := fun z hz ↦ by
        rcases sumLex_eq_inl_or_inr z with ⟨p, rfl⟩ | ⟨q, rfl⟩
        · have hm : p ∈ σP := Finset.mem_preimage.mpr hz
          rw [hP_ne] at hm; exact False.elim (Finset.notMem_empty p hm)
        · exact ⟨q, rfl⟩
      have hcomp : (joinRealizationFun fP fQ ∘ AbstractSimplicialComplex.faceInclusion _ σ) =
          fun y ↦ TopJoin.joinInrEquivariant G G m n (fQ (AbstractSimplicialComplex.faceInclusion _
            fσQ (stdSimplexPreimage (inrEmb P Q) hcov y))) := by
        ext y
        let x := AbstractSimplicialComplex.faceInclusion _ σ y
        have hL0 : leftMass x = 0 := by
          rw [leftMass, leftWeights, Finsupp.sum, support_comapDomain', Finset.sum_eq_zero]
          intro p hp
          have hmem_x : inlEmb P Q p ∈ x.1.support := Finset.mem_preimage.mp hp
          rw [AbstractSimplicialComplex.faceInclusion_val] at hmem_x
          have hm : p ∈ σP := Finset.mem_preimage.mpr
            (AbstractSimplicialComplex.StandardSimplex.support_subset y hmem_x)
          rw [hP_ne] at hm; exact False.elim (Finset.notMem_empty p hm)
        have hR1 : rightMass x = 1 := by linarith [leftMass_add_rightMass x]
        have hxQ : projQ x (by linarith) = AbstractSimplicialComplex.faceInclusion _ fσQ
            (stdSimplexPreimage (inrEmb P Q) hcov y) := by
          apply Subtype.ext; ext q; rw [AbstractSimplicialComplex.faceInclusion_val]
          dsimp only [projQ, stdSimplexPreimage, rightWeights, x]
          rw [hR1, inv_one, one_smul, Finsupp.comapDomain_apply, Finsupp.comapDomain_apply,
            AbstractSimplicialComplex.faceInclusion_val]
        change joinRealizationFun fP fQ x = _
        dsimp only [joinRealizationFun]; simp only [hL0, ↓reduceDIte, hxQ]
      rw [hcomp]
      exact (TopJoin.joinInrEquivariant G G m n).continuous.comp
        (fQ.continuous.comp ((AbstractSimplicialComplex.continuous_faceInclusion _ fσQ).comp
          (continuous_stdSimplexPreimage (inrEmb P Q) hcov)))
  · rw [Finset.not_nonempty_iff_eq_empty] at hQ_ne
    have hcov : ∀ z ∈ σ.1, z ∈ Set.range (inlEmb P Q) := fun z hz ↦ by
      rcases sumLex_eq_inl_or_inr z with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨p, rfl⟩
      · have hm : q ∈ σQ := Finset.mem_preimage.mpr hz
        rw [hQ_ne] at hm; exact False.elim (Finset.notMem_empty q hm)
    have hP_ne : σP.Nonempty := by
      obtain ⟨z, hz⟩ := (TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff.mp σ.2).1
      obtain ⟨p, rfl⟩ := hcov z hz
      exact ⟨p, Finset.mem_preimage.mpr hz⟩
    let fσP : Face (orderComplex P) := ⟨σP, preimage_inlEmb_mem_orderComplex σ.2 hP_ne⟩
    have hcomp : (joinRealizationFun fP fQ ∘ AbstractSimplicialComplex.faceInclusion _ σ) =
        fun y ↦ TopJoin.joinInlEquivariant G G m n (fP (AbstractSimplicialComplex.faceInclusion _
          fσP (stdSimplexPreimage (inlEmb P Q) hcov y))) := by
      ext y
      let x := AbstractSimplicialComplex.faceInclusion _ σ y
      have hR0 : rightMass x = 0 := by
        rw [rightMass, rightWeights, Finsupp.sum, support_comapDomain', Finset.sum_eq_zero]
        intro q hq
        have hmem_x : inrEmb P Q q ∈ x.1.support := Finset.mem_preimage.mp hq
        rw [AbstractSimplicialComplex.faceInclusion_val] at hmem_x
        have hm : q ∈ σQ := Finset.mem_preimage.mpr
          (AbstractSimplicialComplex.StandardSimplex.support_subset y hmem_x)
        rw [hQ_ne] at hm; exact False.elim (Finset.notMem_empty q hm)
      have hL1 : leftMass x = 1 := by linarith [leftMass_add_rightMass x]
      have hL_ne : leftMass x ≠ 0 := by linarith
      have hxP : projP x (lt_of_le_of_ne (leftMass_nonneg x) (Ne.symm hL_ne)) =
          AbstractSimplicialComplex.faceInclusion _ fσP
            (stdSimplexPreimage (inlEmb P Q) hcov y) := by
        apply Subtype.ext; ext p; rw [AbstractSimplicialComplex.faceInclusion_val]
        dsimp only [projP, stdSimplexPreimage, leftWeights, x]
        rw [hL1, inv_one, one_smul, Finsupp.comapDomain_apply, Finsupp.comapDomain_apply,
          AbstractSimplicialComplex.faceInclusion_val]
      change joinRealizationFun fP fQ x = _
      dsimp only [joinRealizationFun]; simp only [hL_ne, hR0, ↓reduceDIte, hxP]
    rw [hcomp]
    exact (TopJoin.joinInlEquivariant G G m n).continuous.comp
      (fP.continuous.comp ((AbstractSimplicialComplex.continuous_faceInclusion _ fσP).comp
        (continuous_stdSimplexPreimage (inlEmb P Q) hcov)))

/-- Topological subadditivity on order complexes of poset joins:
`topInd G (orderComplex (P ⊕ₗ Q)) ≤ topInd G (orderComplex P) + topInd G (orderComplex Q) + 1`. -/
theorem topInd_orderComplex_sumLex_le {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {P : Type v} {Q : Type w} [PartialOrder P] [PartialOrder Q]
    [MulAction G P] [MulAction G Q] [CovariantClass G P (· • ·) (· ≤ ·)]
    [CovariantClass G Q (· • ·) (· ≤ ·)] :
    topInd G (orderComplex (P ⊕ₗ Q)) ≤
      topInd G (orderComplex P) + topInd G (orderComplex Q) + 1 := by
  rcases eq_top_or_lt_top (topInd G (orderComplex P)) with hP | hP
  · simp [hP]
  rcases eq_top_or_lt_top (topInd G (orderComplex Q)) with hQ | hQ
  · simp [hQ]
  lift topInd G (orderComplex P) to ℕ using hP.ne with m hm
  lift topInd G (orderComplex Q) to ℕ using hQ.ne with n hn
  obtain ⟨fP⟩ := (topInd_le_natCast_iff m).mp hm.symm.le
  obtain ⟨fQ⟩ := (topInd_le_natCast_iff n).mp hn.symm.le
  have hcast : (m : ℕ∞) + (n : ℕ∞) + 1 = ((m + n + 1 : ℕ) : ℕ∞) := by norm_cast
  rw [hcast, topInd_le_natCast_iff]
  exact ⟨{
    toContinuousMap := ⟨joinRealizationFun fP fQ, continuous_joinRealizationFun fP fQ⟩
    map_smul' := joinRealizationFun_smul fP fQ }⟩

/-- Topological subadditivity on order complexes of iterated poset joins:
`topInd G (orderComplex (IteratedPosetJoin P k)) ≤ (k + 1) * topInd G (orderComplex P) + k`. -/
theorem topInd_orderComplex_iteratedPosetJoin_le {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {P : Type v} [PartialOrder P] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] (k : ℕ) :
    topInd G (orderComplex (IteratedPosetJoin P k)) ≤
      (k + 1 : ℕ∞) * topInd G (orderComplex P) + (k : ℕ∞) := by
  induction k with
  | zero => simp only [CharP.cast_eq_zero, zero_add, one_mul, add_zero]; exact le_rfl
  | succ k ih =>
      refine (@topInd_orderComplex_sumLex_le G _ _ _ (IteratedPosetJoin P k) P
        (instPartialOrderIteratedPosetJoin P k) _ (instMulActionIteratedPosetJoin P k) _
        (@instCovariantLEIteratedPosetJoin G P _ _ _ k) _).trans ?_
      have hle : topInd G (orderComplex (IteratedPosetJoin P k)) + topInd G (orderComplex P) + 1 ≤
          ((k + 1 : ℕ∞) * topInd G (orderComplex P) + (k : ℕ∞)) +
            topInd G (orderComplex P) + 1 := by gcongr
      simpa [enat_iterated_join_step k (topInd G (orderComplex P)), Nat.cast_add] using hle

/-! ### Cover-to-join simplicial bridge -/

/-- Canonical `G`-equivariant simplicial map `Δ P →_G Δ(A ⊕ₗ B)` associated to a cover
`A ⊔ B = ⊤` of a `G`-poset `P`. -/
noncomputable def orderComplexCoverToSumLex {G P : Type*} [Preorder P] [Group G] [MulAction G P]
    {A B : SubMulAction G P} (hcov : A ⊔ B = ⊤) :
    EquivariantSimplicialMap G (orderComplex P) (orderComplex (A ⊕ₗ B)) := by
  let _ := Classical.propDecidable
  let _ := Classical.decEq (A ⊕ₗ B)
  let f : P → A ⊕ₗ B := fun p ↦
    if hp : p ∈ A then Sum.inlₗ ⟨p, hp⟩
    else Sum.inrₗ ⟨p, (show p ∈ A ⊔ B from hcov ▸ trivial).resolve_left hp⟩
  refine { toFun := f, map_face' := fun σ hσ ↦ ?_, map_smul' := fun g p ↦ ?_ }
  · have heq : @Finset.image P (A ⊕ₗ B) (Classical.decEq (A ⊕ₗ B)) f σ = σ.image f := by
      ext w; simp [@Finset.mem_image P (A ⊕ₗ B) (Classical.decEq (A ⊕ₗ B))]
    rw [heq, TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff']
    refine ⟨(TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff.mp hσ).1.image f, ?_⟩
    intro u hu v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
    by_cases hpA : p ∈ A <;> by_cases hqA : q ∈ A
    · simp only [f, hpA, hqA, ↓reduceDIte]
      exact (TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex hσ hp hq).imp
        (fun h ↦ Sum.Lex.inl_le_inl_iff.mpr h) (fun h ↦ Sum.Lex.inl_le_inl_iff.mpr h)
    · simp only [f, hpA, hqA, ↓reduceDIte]; exact Or.inl (Sum.Lex.inl_le_inr _ _)
    · simp only [f, hpA, hqA, ↓reduceDIte]; exact Or.inr (Sum.Lex.inl_le_inr _ _)
    · simp only [f, hpA, hqA, ↓reduceDIte]
      exact (TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex hσ hp hq).imp
        (fun h ↦ Sum.Lex.inr_le_inr_iff.mpr h) (fun h ↦ Sum.Lex.inr_le_inr_iff.mpr h)
  · by_cases hpA : p ∈ A
    · have hgpA : g • p ∈ A := A.smul_mem g hpA
      simp only [f, hpA, hgpA, ↓reduceDIte]
      exact (@smul_inlₗ G A B _ _ g ⟨p, hpA⟩).symm
    · have hgpA : g • p ∉ A := fun h ↦ hpA (by simpa using A.smul_mem g⁻¹ h)
      have hpB : p ∈ B := (show p ∈ A ⊔ B from hcov ▸ trivial).resolve_left hpA
      simp only [f, hpA, hgpA, ↓reduceDIte]
      exact (@smul_inrₗ G A B _ _ g ⟨p, hpB⟩).symm

/-- Simplicial subadditivity for a cover `A ⊔ B = ⊤` of a `G`-poset `P`:
`sind G (orderComplex P) ≤ sind G (orderComplex A) + sind G (orderComplex B) + 1`. -/
theorem sind_orderComplex_le_of_cover {G P : Type*} [Preorder P] [Group G] [MulAction G P]
    {A B : SubMulAction G P} (hcov : A ⊔ B = ⊤) :
    sind G (orderComplex P) ≤ sind G (orderComplex A) + sind G (orderComplex B) + 1 :=
  (sind_mono (orderComplexCoverToSumLex hcov)).trans sind_orderComplex_sumLex_le

/-- Topological subadditivity for a cover `A ⊔ B = ⊤` of a `G`-poset `P`:
`topInd G (orderComplex P) ≤ topInd G (orderComplex A) + topInd G (orderComplex B) + 1`. -/
theorem topInd_orderComplex_le_of_cover {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {P : Type*} [PartialOrder P] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] {A B : SubMulAction G P} (hcov : A ⊔ B = ⊤) :
    topInd G (orderComplex P) ≤ topInd G (orderComplex A) + topInd G (orderComplex B) + 1 :=
  (topInd_mono (orderComplexCoverToSumLex hcov)).trans topInd_orderComplex_sumLex_le

end Papers.arxiv_2605_12909
