module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Luo, Hao Hu, "Reconstruction and
   Symmetry of Two-Token Graphs", arXiv:2610.14135, https://arxiv.org/abs/2610.14135v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14135.PointwiseStabilizer
public import Papers.arxiv_2610_14135.TwinSwitch
public import PaperLib.Combinatorics.SimpleGraph.BoxPrimeFactorization
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pi.Torsion
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Finset.NoncommProd
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases

/-!
# Coordinate Exchanges and Twins in Cartesian Products

Formalization under standard Lean axioms of the first two parts of Section 8
("Cartesian structure and the pointwise stabilizer") of Yuanming Luo and Hao Hu,
*Reconstruction and Symmetry of Two-Token Graphs* (`arXiv:2610.14135v1`,
`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`).

## Main declarations

- **Coordinate exchanges**:
  `boxProdCoordExchange`, `coordExchange`, `piBoxProdCoordExchangeHom`, `piBoxProdCoordExchange`,
  `primeCoordExchangeHom`, `primeCoordExchange`, and their conjugation and involution properties.
- **Twins in Cartesian products**:
  `cycleGraph_four_of_boxProd_isTwins`, `not_isTwins_of_boxProd_of_five_le_card`,
  `twinTwoCuts_eq_empty_of_not_isCartesianPrime`, `isCartesianPrime_of_twinTwoCuts_nonempty`,
  `cycleGraph_four_isTwins_zero_two`.
-/

public section

namespace Papers.arxiv_2610_14135

open SimpleGraph Finset Function

universe u

/-! ### 1. Coordinate Exchanges -/

section CoordinateExchanges

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  match a with
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr rfl
  | ⟨n + 2, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 n))

private lemma twoToken_tokenPair {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : G ≃g H) {x y : V} (hxy : x ≠ y) :
    σ.twoToken (tokenPair hxy) = tokenPair (σ.injective.ne hxy) :=
  tokenGraph_two_apply_tokenPair σ hxy

private lemma twoToken_symm_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : G ≃g H) : σ.twoToken.symm = σ.symm.twoToken :=
  (Iso.tokenGraph_symm σ 2).symm

private lemma twoToken_symm_trans {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} (σ : G ≃g H) (φ : G ≃g K) :
    Iso.twoToken (σ.symm.trans φ) = σ.twoToken.symm.trans φ.twoToken := by
  change Iso.tokenGraph (σ.symm.trans φ) 2 = (σ.tokenGraph 2).symm.trans (φ.tokenGraph 2)
  rw [Iso.tokenGraph_trans, Iso.tokenGraph_symm]

private lemma twoToken_trans {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} (σ : G ≃g H) (τ : H ≃g K) :
    Iso.twoToken (σ.trans τ) = σ.twoToken.trans τ.twoToken :=
  Iso.tokenGraph_trans σ τ 2

private def sym2OffDiagInvolCore {α : Type*} (f : α → α → Sym2 α)
    (hf_symm : ∀ x y, f x y = f y x) (hf_diag : ∀ x y, (f x y).IsDiag ↔ x = y)
    (hf_idem : ∀ x y, Sym2.lift ⟨f, hf_symm⟩ (f x y) = s(x, y)) :
    {z : Sym2 α // ¬ z.IsDiag} ≃ {z : Sym2 α // ¬ z.IsDiag} where
  toFun z := ⟨Sym2.lift ⟨f, hf_symm⟩ z.1, by
    rcases z with ⟨zval, hz⟩
    induction zval using Sym2.ind with | _ x y =>
    simpa only [Sym2.lift_mk, hf_diag, Sym2.mk_isDiag_iff] using hz⟩
  invFun z := ⟨Sym2.lift ⟨f, hf_symm⟩ z.1, by
    rcases z with ⟨zval, hz⟩
    induction zval using Sym2.ind with | _ x y =>
    simpa only [Sym2.lift_mk, hf_diag, Sym2.mk_isDiag_iff] using hz⟩
  left_inv z := by
    rcases z with ⟨zval, hz⟩
    refine Subtype.ext ?_
    induction zval using Sym2.ind with | _ x y =>
    simp [hf_idem]
  right_inv z := by
    rcases z with ⟨zval, hz⟩
    refine Subtype.ext ?_
    induction zval using Sym2.ind with | _ x y =>
    simp [hf_idem]

private def sym2OffDiagInvolEquiv {α : Type*} (f : α → α → Sym2 α)
    (hf_symm : ∀ x y, f x y = f y x) (hf_diag : ∀ x y, (f x y).IsDiag ↔ x = y)
    (hf_idem : ∀ x y, Sym2.lift ⟨f, hf_symm⟩ (f x y) = s(x, y)) :
    {s : Finset α // s.card = 2} ≃ {s : Finset α // s.card = 2} :=
  (offDiagSym2EquivTokenTwo α).symm.trans
    ((sym2OffDiagInvolCore f hf_symm hf_diag hf_idem).trans (offDiagSym2EquivTokenTwo α))

private lemma sym2OffDiagInvolEquiv_tokenPair {α : Type*} {f : α → α → Sym2 α}
    {hf_symm : ∀ x y, f x y = f y x} {hf_diag : ∀ x y, (f x y).IsDiag ↔ x = y}
    {hf_idem : ∀ x y, Sym2.lift ⟨f, hf_symm⟩ (f x y) = s(x, y)}
    {x y u v : α} (hxy : x ≠ y) (huv : u ≠ v) (h : f x y = s(u, v)) :
    sym2OffDiagInvolEquiv f hf_symm hf_diag hf_idem (tokenPair hxy) = tokenPair huv := by
  dsimp only [sym2OffDiagInvolEquiv, Equiv.trans_apply]
  rw [offDiagSym2EquivTokenTwo_symm_apply_tokenPair]
  have hsub : sym2OffDiagInvolCore f hf_symm hf_diag hf_idem
      ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ =
      ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ :=
    Subtype.ext (by dsimp [sym2OffDiagInvolCore]; exact h)
  rw [hsub, offDiagSym2EquivTokenTwo_apply_mk]

private lemma sym2OffDiagInvolEquiv_involutive {α : Type*} (f : α → α → Sym2 α)
    (hf_symm : ∀ x y, f x y = f y x) (hf_diag : ∀ x y, (f x y).IsDiag ↔ x = y)
    (hf_idem : ∀ x y, Sym2.lift ⟨f, hf_symm⟩ (f x y) = s(x, y)) :
    Function.Involutive (sym2OffDiagInvolEquiv f hf_symm hf_diag hf_idem) := fun P ↦ by
  dsimp only [sym2OffDiagInvolEquiv, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  have hinv : ∀ z : {z : Sym2 α // ¬ z.IsDiag},
      sym2OffDiagInvolCore f hf_symm hf_diag hf_idem
        (sym2OffDiagInvolCore f hf_symm hf_diag hf_idem z) = z :=
    (sym2OffDiagInvolCore f hf_symm hf_diag hf_idem).left_inv
  rw [hinv, Equiv.apply_symm_apply]

private def boxProdSwapFun {A B : Type*} (p q : A × B) : Sym2 (A × B) :=
  s((p.1, q.2), (q.1, p.2))

private lemma boxProdSwapFun_symm {A B : Type*} (p q : A × B) :
    boxProdSwapFun p q = boxProdSwapFun q p := by
  dsimp only [boxProdSwapFun]
  exact Sym2.eq_swap

private lemma boxProdSwapFun_diag {A B : Type*} (p q : A × B) :
    (boxProdSwapFun p q).IsDiag ↔ p = q := by
  simp only [boxProdSwapFun, Sym2.mk_isDiag_iff, Prod.ext_iff]
  tauto

private lemma boxProdSwapFun_idem {A B : Type*} (p q : A × B) :
    Sym2.lift ⟨boxProdSwapFun, boxProdSwapFun_symm⟩ (boxProdSwapFun p q) = s(p, q) := by
  simp [boxProdSwapFun]

private def boxProdSwapTokenEquiv (A B : Type*) :
    {s : Finset (A × B) // s.card = 2} ≃ {s : Finset (A × B) // s.card = 2} :=
  sym2OffDiagInvolEquiv boxProdSwapFun boxProdSwapFun_symm boxProdSwapFun_diag boxProdSwapFun_idem

private lemma boxProdSwapTokenEquiv_adj_imp {A B : Type*}
    (GA : SimpleGraph A) (GB : SimpleGraph B)
    {P Q : {s : Finset (A × B) // s.card = 2}} (hadj : (GA □ GB).twoTokenGraph.Adj P Q) :
    (GA □ GB).twoTokenGraph.Adj (boxProdSwapTokenEquiv A B P) (boxProdSwapTokenEquiv A B Q) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl, rfl⟩ := (twoTokenGraph_adj_iff (GA □ GB)).mp hadj
  have hxy_sw : (x.1, y.2) ≠ (y.1, x.2) := fun h ↦
    hxy (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2.symm)
  have hxz_sw : (x.1, z.2) ≠ (z.1, x.2) := fun h ↦
    hxz (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2.symm)
  dsimp only [boxProdSwapTokenEquiv]
  rw [sym2OffDiagInvolEquiv_tokenPair hxy hxy_sw rfl,
    sym2OffDiagInvolEquiv_tokenPair hxz hxz_sw rfl]
  rcases boxProd_adj.mp hyz with ⟨hGA, h₂⟩ | ⟨hGB, h₁⟩
  · have hxz' : (x.1, y.2) ≠ (z.1, x.2) := fun h ↦ hxz_sw (by rw [← h₂, h])
    rw [(tokenPair_eq_iff hxz_sw hxz').mpr (.inl ⟨Prod.ext rfl h₂.symm, rfl⟩)]
    exact (tokenGraph_two_adj_tokenPair_left (GA □ GB) hxy_sw hxz').mpr
      (boxProd_adj.mpr (.inl ⟨hGA, rfl⟩))
  · have hxz' : (y.1, x.2) ≠ (x.1, z.2) := fun h ↦ hxz_sw (by rw [← h₁, ← h])
    have hxz'' : tokenPair hxz_sw = tokenPair hxz' :=
      (tokenPair_comm hxz_sw).trans
        ((tokenPair_eq_iff _ hxz').mpr (.inl ⟨Prod.ext h₁.symm rfl, rfl⟩))
    rw [tokenPair_comm hxy_sw, hxz'']
    exact (tokenGraph_two_adj_tokenPair_left (GA □ GB) hxy_sw.symm hxz').mpr
      (boxProd_adj.mpr (.inr ⟨hGB, rfl⟩))

/-- Coordinate exchange on a binary Cartesian product `(GA □ GB).twoTokenGraph`: maps
`{(a₁, b₁), (a₂, b₂)}` to `{(a₁, b₂), (a₂, b₁)}`. -/
def boxProdCoordExchange {A B : Type*} (GA : SimpleGraph A) (GB : SimpleGraph B) :
    (GA □ GB).twoTokenGraph ≃g (GA □ GB).twoTokenGraph where
  toEquiv := boxProdSwapTokenEquiv A B
  map_rel_iff' {P Q} := ⟨fun h ↦ by
    have h' := boxProdSwapTokenEquiv_adj_imp GA GB h
    have hi := sym2OffDiagInvolEquiv_involutive (α := A × B) boxProdSwapFun
      boxProdSwapFun_symm boxProdSwapFun_diag boxProdSwapFun_idem
    dsimp only [boxProdSwapTokenEquiv] at h'
    rwa [hi P, hi Q] at h',
    boxProdSwapTokenEquiv_adj_imp GA GB⟩

/-- Evaluation of `boxProdCoordExchange GA GB` on `tokenPair` of explicit pairs `(a₁, b₁)` and
`(a₂, b₂)`. -/
@[simp] theorem boxProdCoordExchange_tokenPair {A B : Type*} (GA : SimpleGraph A)
    (GB : SimpleGraph B) {a₁ a₂ : A} {b₁ b₂ : B} (h : (a₁, b₁) ≠ (a₂, b₂)) :
    boxProdCoordExchange GA GB (tokenPair h) =
      tokenPair (show (a₁, b₂) ≠ (a₂, b₁) from
        fun heq ↦ h (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj heq).2.symm)) :=
  sym2OffDiagInvolEquiv_tokenPair h _ rfl

/-- Evaluation of `boxProdCoordExchange GA GB` on `tokenPair` of arbitrary pairs `p₁, p₂ : A × B`.
-/
theorem boxProdCoordExchange_apply_tokenPair {A B : Type*} (GA : SimpleGraph A)
    (GB : SimpleGraph B) {p₁ p₂ : A × B} (h : p₁ ≠ p₂) :
    boxProdCoordExchange GA GB (tokenPair h) =
      tokenPair (show (p₁.1, p₂.2) ≠ (p₂.1, p₁.2) from
        fun heq ↦ h (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj heq).2.symm)) :=
  sym2OffDiagInvolEquiv_tokenPair h _ rfl

/-- `boxProdCoordExchange GA GB` is an involution. -/
theorem boxProdCoordExchange_involutive {A B : Type*} (GA : SimpleGraph A) (GB : SimpleGraph B) :
    Function.Involutive (boxProdCoordExchange GA GB) :=
  sym2OffDiagInvolEquiv_involutive boxProdSwapFun boxProdSwapFun_symm
    boxProdSwapFun_diag boxProdSwapFun_idem

@[simp] theorem boxProdCoordExchange_apply_apply {A B : Type*} (GA : SimpleGraph A)
    (GB : SimpleGraph B) (P : {s : Finset (A × B) // s.card = 2}) :
    boxProdCoordExchange GA GB (boxProdCoordExchange GA GB P) = P :=
  boxProdCoordExchange_involutive GA GB P

@[simp] theorem boxProdCoordExchange_symm {A B : Type*} (GA : SimpleGraph A)
    (GB : SimpleGraph B) :
    (boxProdCoordExchange GA GB).symm = boxProdCoordExchange GA GB :=
  RelIso.ext fun P ↦
    (boxProdCoordExchange GA GB).symm_apply_eq.mpr
      (boxProdCoordExchange_apply_apply GA GB P).symm

@[simp] theorem boxProdCoordExchange_inv {A B : Type*} (GA : SimpleGraph A)
    (GB : SimpleGraph B) :
    (boxProdCoordExchange GA GB)⁻¹ = boxProdCoordExchange GA GB :=
  boxProdCoordExchange_symm GA GB

@[simp] theorem boxProdCoordExchange_sq_eq_one {A B : Type*} (GA : SimpleGraph A)
    (GB : SimpleGraph B) :
    boxProdCoordExchange GA GB * boxProdCoordExchange GA GB = 1 :=
  RelIso.ext fun P ↦ by simp [RelIso.mul_apply]

/-- A binary coordinate exchange fixes every base edge of `GA □ GB`.
-/
theorem boxProdCoordExchange_mem_edgeStateKernel {A B : Type*} (GA : SimpleGraph A)
    (GB : SimpleGraph B) : boxProdCoordExchange GA GB ∈ edgeStateKernel (GA □ GB) := by
  rw [mem_edgeStateKernel_iff]
  rintro P ⟨p₁, p₂, hadj, rfl⟩
  rw [boxProdCoordExchange_apply_tokenPair GA GB hadj.ne, tokenPair_eq_iff]
  rcases boxProd_adj.mp hadj with ⟨_, h₂⟩ | ⟨_, h₁⟩
  · exact .inl ⟨Prod.ext rfl h₂.symm, Prod.ext rfl h₂⟩
  · exact .inr ⟨Prod.ext h₁ rfl, Prod.ext h₁.symm rfl⟩

/-- Transported coordinate exchange associated to an isomorphism `φ : G ≃g GA □ GB`. -/
def coordExchange {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (φ : G ≃g GA □ GB) : G.twoTokenGraph ≃g G.twoTokenGraph :=
  φ.twoToken.trans ((boxProdCoordExchange GA GB).trans φ.twoToken.symm)

/-- Definitional characterization of `coordExchange`. -/
theorem coordExchange_def {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (φ : G ≃g GA □ GB) :
    coordExchange φ = φ.twoToken.trans ((boxProdCoordExchange GA GB).trans φ.twoToken.symm) := by
  dsimp [coordExchange]

/-- Pointwise evaluation of `coordExchange`. -/
theorem coordExchange_apply {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (φ : G ≃g GA □ GB) (P : {s : Finset V // s.card = 2}) :
    coordExchange φ P = φ.twoToken.symm (boxProdCoordExchange GA GB (φ.twoToken P)) := by
  dsimp [coordExchange]

/-- `coordExchange φ` is an involution. -/
theorem coordExchange_involutive {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (φ : G ≃g GA □ GB) : Function.Involutive (coordExchange φ) := fun P ↦ by
  simp [coordExchange_apply]

@[simp] theorem coordExchange_apply_apply {V A B : Type*} {G : SimpleGraph V}
    {GA : SimpleGraph A} {GB : SimpleGraph B} (φ : G ≃g GA □ GB)
    (P : {s : Finset V // s.card = 2}) :
    coordExchange φ (coordExchange φ P) = P :=
  coordExchange_involutive φ P

@[simp] theorem coordExchange_symm {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (φ : G ≃g GA □ GB) :
    (coordExchange φ).symm = coordExchange φ :=
  RelIso.ext fun P ↦
    (coordExchange φ).symm_apply_eq.mpr (coordExchange_apply_apply φ P).symm

@[simp] theorem coordExchange_inv {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (φ : G ≃g GA □ GB) :
    (coordExchange φ)⁻¹ = coordExchange φ :=
  coordExchange_symm φ

@[simp] theorem coordExchange_sq_eq_one {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (φ : G ≃g GA □ GB) :
    coordExchange φ * coordExchange φ = 1 :=
  RelIso.ext fun P ↦ by simp [RelIso.mul_apply]

/-- Every coordinate exchange belongs to `edgeStateKernel G`. -/
theorem coordExchange_mem_edgeStateKernel {V A B : Type*} {G : SimpleGraph V}
    {GA : SimpleGraph A} {GB : SimpleGraph B} (φ : G ≃g GA □ GB) :
    coordExchange φ ∈ edgeStateKernel G := by
  rw [mem_edgeStateKernel_iff]
  rintro P ⟨u, v, huv, rfl⟩
  rw [coordExchange_apply, twoToken_tokenPair]
  have hmem : tokenPair (φ.injective.ne huv.ne) ∈ (GA □ GB).tokenEdgeSet :=
    (tokenPair_mem_tokenEdgeSet_iff (GA □ GB) _).mpr (φ.map_adj_iff.mpr huv)
  rw [mem_edgeStateKernel_iff.mp (boxProdCoordExchange_mem_edgeStateKernel GA GB) _ hmem]
  exact φ.twoToken.symm_apply_apply (tokenPair huv.ne)

/-- Conjugation of `coordExchange` by a graph isomorphism `σ : G ≃g H`. -/
theorem coordExchange_conj {V W A B : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {GA : SimpleGraph A} {GB : SimpleGraph B} (σ : G ≃g H) (φ : G ≃g GA □ GB) :
    σ.twoToken.symm.trans ((coordExchange φ).trans σ.twoToken) =
      coordExchange (σ.symm.trans φ) := by
  refine RelIso.ext fun P ↦ ?_
  let ψ : H ≃g GA □ GB := σ.symm.trans φ
  have h1 : ψ.twoToken P = φ.twoToken (σ.twoToken.symm P) := by
    rw [show ψ = σ.symm.trans φ from rfl, twoToken_symm_trans, RelIso.trans_apply]
  have h2 : ∀ Q, ψ.twoToken.symm Q = σ.twoToken (φ.twoToken.symm Q) := by
    intro Q
    rw [twoToken_symm_eq]
    have hs : ψ.symm = φ.symm.trans σ := RelIso.ext fun _ ↦ rfl
    rw [hs, twoToken_trans, RelIso.trans_apply, ← twoToken_symm_eq]
  change σ.twoToken (φ.twoToken.symm (boxProdCoordExchange GA GB
      (φ.twoToken (σ.twoToken.symm P)))) =
    ψ.twoToken.symm (boxProdCoordExchange GA GB (ψ.twoToken P))
  rw [h1, h2]

/-- Multiplicative form of `coordExchange` conjugation for `σ : G ≃g G`. -/
theorem coordExchange_mul_conj {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (σ : G ≃g G) (φ : G ≃g GA □ GB) :
    σ.twoToken * coordExchange φ * (σ.twoToken)⁻¹ = coordExchange (σ.symm.trans φ) := by
  rw [RelIso.mul_def, RelIso.mul_def]
  exact coordExchange_conj σ φ

private def piSwapLeft {ι : Type*} {V : ι → Type*} (ε : ι → ZMod 2)
    (x y : ∀ i, V i) : ∀ i, V i :=
  fun i ↦ if ε i = 1 then y i else x i

private def piSwapRight {ι : Type*} {V : ι → Type*} (ε : ι → ZMod 2)
    (x y : ∀ i, V i) : ∀ i, V i :=
  fun i ↦ if ε i = 1 then x i else y i

private lemma piSwapLeft_zero {ι : Type*} {V : ι → Type*} (x y : ∀ i, V i) :
    piSwapLeft (0 : ι → ZMod 2) x y = x := by
  ext i; simp [piSwapLeft]

private lemma piSwapRight_zero {ι : Type*} {V : ι → Type*} (x y : ∀ i, V i) :
    piSwapRight (0 : ι → ZMod 2) x y = y := by
  ext i; simp [piSwapRight]

private lemma piSwap_comp {ι : Type*} {V : ι → Type*} (ε₁ ε₂ : ι → ZMod 2)
    (x y : ∀ i, V i) :
    piSwapLeft ε₁ (piSwapLeft ε₂ x y) (piSwapRight ε₂ x y) = piSwapLeft (ε₁ + ε₂) x y ∧
      piSwapRight ε₁ (piSwapLeft ε₂ x y) (piSwapRight ε₂ x y) = piSwapRight (ε₁ + ε₂) x y := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  constructor <;> ext i <;> dsimp only [piSwapLeft, piSwapRight, Pi.add_apply] <;>
    rcases zmod2_eq_zero_or_one (ε₁ i) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (ε₂ i) with h2 | h2 <;>
    simp [h1, h2, h11, h01]

private lemma piSwapLeft_eq_piSwapRight_iff {ι : Type*} {V : ι → Type*} (ε : ι → ZMod 2)
    (x y : ∀ i, V i) : piSwapLeft ε x y = piSwapRight ε x y ↔ x = y := by
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    dsimp only [piSwapLeft, piSwapRight] at hi
    split_ifs at hi
    · exact hi.symm
    · exact hi
  · rintro rfl; rfl

private def piSwapSym2Fun {ι : Type*} {V : ι → Type*} (ε : ι → ZMod 2)
    (x y : ∀ i, V i) : Sym2 (∀ i, V i) :=
  s(piSwapLeft ε x y, piSwapRight ε x y)

private lemma piSwapSym2Fun_symm {ι : Type*} {V : ι → Type*} (ε : ι → ZMod 2)
    (x y : ∀ i, V i) : piSwapSym2Fun ε x y = piSwapSym2Fun ε y x := by
  dsimp only [piSwapSym2Fun, piSwapLeft, piSwapRight]
  exact Sym2.eq_swap

private lemma piSwapSym2Fun_diag {ι : Type*} {V : ι → Type*} (ε : ι → ZMod 2)
    (x y : ∀ i, V i) : (piSwapSym2Fun ε x y).IsDiag ↔ x = y := by
  simp only [piSwapSym2Fun, Sym2.mk_isDiag_iff, piSwapLeft_eq_piSwapRight_iff]

private lemma piSwapSym2Fun_idem {ι : Type*} {V : ι → Type*} (ε : ι → ZMod 2)
    (x y : ∀ i, V i) :
    Sym2.lift ⟨piSwapSym2Fun ε, piSwapSym2Fun_symm ε⟩ (piSwapSym2Fun ε x y) = s(x, y) := by
  have hcomp := piSwap_comp ε ε x y
  have h2 : ε + ε = 0 := funext fun i ↦ by
    change ε i + ε i = 0
    rcases zmod2_eq_zero_or_one (ε i) with h | h <;> rw [h] <;> decide
  rw [h2, piSwapLeft_zero, piSwapRight_zero] at hcomp
  simp [piSwapSym2Fun, hcomp.1, hcomp.2]

private def piSwapTokenEquiv {ι : Type*} {V : ι → Type*} (ε : ι → ZMod 2) :
    {s : Finset (∀ i, V i) // s.card = 2} ≃ {s : Finset (∀ i, V i) // s.card = 2} :=
  sym2OffDiagInvolEquiv (piSwapSym2Fun ε) (piSwapSym2Fun_symm ε)
    (piSwapSym2Fun_diag ε) (piSwapSym2Fun_idem ε)

private lemma piSwapTokenEquiv_adj_imp {ι : Type*} {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (ε : ι → ZMod 2)
    {P Q : {s : Finset (∀ i, V i) // s.card = 2}} (hadj : (piBoxProd G).twoTokenGraph.Adj P Q) :
    (piBoxProd G).twoTokenGraph.Adj (piSwapTokenEquiv ε P) (piSwapTokenEquiv ε Q) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl, rfl⟩ := (twoTokenGraph_adj_iff (piBoxProd G)).mp hadj
  have hxy_sw := (piSwapLeft_eq_piSwapRight_iff ε x y).not.mpr hxy
  have hxz_sw := (piSwapLeft_eq_piSwapRight_iff ε x z).not.mpr hxz
  dsimp only [piSwapTokenEquiv]
  rw [sym2OffDiagInvolEquiv_tokenPair hxy hxy_sw rfl,
    sym2OffDiagInvolEquiv_tokenPair hxz hxz_sw rfl]
  obtain ⟨k, hGk, heq⟩ := piBoxProd_adj.mp hyz
  by_cases hk : ε k = 1
  · have hR_eq : piSwapRight ε x y = piSwapRight ε x z := funext fun i ↦ by
      dsimp only [piSwapRight]; split_ifs with hi
      · rfl
      · exact heq i (fun h ↦ hi (h ▸ hk))
    have hadjL : (piBoxProd G).Adj (piSwapLeft ε x y) (piSwapLeft ε x z) := by
      rw [piBoxProd_adj]
      refine ⟨k, ?_, fun j hj ↦ ?_⟩
      · dsimp only [piSwapLeft]; simp [hk, hGk]
      · dsimp only [piSwapLeft]; split_ifs
        · exact heq j hj
        · rfl
    have hxz' : piSwapRight ε x y ≠ piSwapLeft ε x z := fun h ↦ hxz_sw (by rw [← hR_eq, h])
    rw [tokenPair_comm hxy_sw,
      (tokenPair_comm hxz_sw).trans ((tokenPair_eq_iff _ hxz').mpr (.inl ⟨hR_eq.symm, rfl⟩))]
    exact (tokenGraph_two_adj_tokenPair_left (piBoxProd G) (Ne.symm hxy_sw) hxz').mpr hadjL
  · have hL_eq : piSwapLeft ε x y = piSwapLeft ε x z := funext fun i ↦ by
      dsimp only [piSwapLeft]; split_ifs with hi
      · exact heq i (fun h ↦ hk (h ▸ hi))
      · rfl
    have hadjR : (piBoxProd G).Adj (piSwapRight ε x y) (piSwapRight ε x z) := by
      rw [piBoxProd_adj]
      refine ⟨k, ?_, fun j hj ↦ ?_⟩
      · dsimp only [piSwapRight]; simp [hk, hGk]
      · dsimp only [piSwapRight]; split_ifs
        · rfl
        · exact heq j hj
    have hxz' : piSwapLeft ε x y ≠ piSwapRight ε x z := fun h ↦ hxz_sw (by rw [← hL_eq, h])
    rw [(tokenPair_eq_iff _ hxz').mpr (.inl ⟨hL_eq.symm, rfl⟩)]
    exact (tokenGraph_two_adj_tokenPair_left (piBoxProd G) hxy_sw hxz').mpr hadjR

private def piBoxProdCoordExchangeIso {ι : Type*} {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (ε : ι → ZMod 2) :
    (piBoxProd G).twoTokenGraph ≃g (piBoxProd G).twoTokenGraph where
  toEquiv := piSwapTokenEquiv ε
  map_rel_iff' {P Q} := ⟨fun h ↦ by
    have h' := piSwapTokenEquiv_adj_imp G ε h
    have hi := sym2OffDiagInvolEquiv_involutive (α := ∀ i, V i) (piSwapSym2Fun ε)
      (piSwapSym2Fun_symm ε) (piSwapSym2Fun_diag ε) (piSwapSym2Fun_idem ε)
    dsimp only [piSwapTokenEquiv] at h'
    rwa [hi P, hi Q] at h',
    piSwapTokenEquiv_adj_imp G ε⟩

/-- Coordinate-exchange homomorphism
`Multiplicative (ι → ZMod 2) →* ((piBoxProd G).twoTokenGraph ≃g (piBoxProd G).twoTokenGraph)`
mapping `Multiplicative.ofAdd ε` to the exchange swapping coordinates `i` where `ε i = 1`. -/
def piBoxProdCoordExchangeHom {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i)) :
    Multiplicative (ι → ZMod 2) →* ((piBoxProd G).twoTokenGraph ≃g (piBoxProd G).twoTokenGraph)
    where
  toFun x := piBoxProdCoordExchangeIso G x.toAdd
  map_one' := RelIso.ext fun P ↦ by
    obtain ⟨x, y, hxy, rfl⟩ := exists_tokenPair_eq P
    change piSwapTokenEquiv (0 : ι → ZMod 2) (tokenPair hxy) = tokenPair hxy
    dsimp only [piSwapTokenEquiv]
    rw [sym2OffDiagInvolEquiv_tokenPair (f := piSwapSym2Fun (0 : ι → ZMod 2)) hxy
      ((piSwapLeft_eq_piSwapRight_iff (0 : ι → ZMod 2) x y).not.mpr hxy) rfl, tokenPair_eq_iff]
    exact .inl ⟨piSwapLeft_zero x y, piSwapRight_zero x y⟩
  map_mul' x y := RelIso.ext fun P ↦ by
    obtain ⟨a, b, hab, rfl⟩ := exists_tokenPair_eq P
    change piSwapTokenEquiv (x.toAdd + y.toAdd) (tokenPair hab) =
      piSwapTokenEquiv x.toAdd (piSwapTokenEquiv y.toAdd (tokenPair hab))
    have hab1 := (piSwapLeft_eq_piSwapRight_iff (x.toAdd + y.toAdd) a b).not.mpr hab
    have hab2 := (piSwapLeft_eq_piSwapRight_iff y.toAdd a b).not.mpr hab
    have hab3 := (piSwapLeft_eq_piSwapRight_iff x.toAdd
      (piSwapLeft y.toAdd a b) (piSwapRight y.toAdd a b)).not.mpr hab2
    dsimp only [piSwapTokenEquiv]
    rw [sym2OffDiagInvolEquiv_tokenPair hab hab1 rfl,
      sym2OffDiagInvolEquiv_tokenPair hab hab2 rfl,
      sym2OffDiagInvolEquiv_tokenPair hab2 hab3 rfl, tokenPair_eq_iff]
    have hcomp := piSwap_comp x.toAdd y.toAdd a b
    exact .inl ⟨hcomp.1.symm, hcomp.2.symm⟩

/-- Evaluation of `piBoxProdCoordExchangeHom G (Multiplicative.ofAdd ε)` on `tokenPair hxy`. -/
theorem piBoxProdCoordExchangeHom_apply_tokenPair {ι : Type*} {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (ε : ι → ZMod 2) {x y : ∀ i, V i} (hxy : x ≠ y) :
    piBoxProdCoordExchangeHom G (Multiplicative.ofAdd ε) (tokenPair hxy) =
      tokenPair (show (fun i ↦ if ε i = 1 then y i else x i) ≠
          (fun i ↦ if ε i = 1 then x i else y i) from
        fun h ↦ hxy (funext fun i ↦ by
          have hi := congrFun h i
          split_ifs at hi
          · exact hi.symm
          · exact hi)) := by
  change piSwapTokenEquiv ε (tokenPair hxy) = _
  exact sym2OffDiagInvolEquiv_tokenPair hxy _ rfl

/-- Every `piBoxProdCoordExchangeHom G x` is an involution. -/
theorem piBoxProdCoordExchangeHom_involutive {ι : Type*} {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (x : Multiplicative (ι → ZMod 2)) :
    Function.Involutive (piBoxProdCoordExchangeHom G x) :=
  sym2OffDiagInvolEquiv_involutive (piSwapSym2Fun x.toAdd) (piSwapSym2Fun_symm x.toAdd)
    (piSwapSym2Fun_diag x.toAdd) (piSwapSym2Fun_idem x.toAdd)

@[simp] theorem piBoxProdCoordExchangeHom_sq_eq_one {ι : Type*} {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (x : Multiplicative (ι → ZMod 2)) :
    piBoxProdCoordExchangeHom G x * piBoxProdCoordExchangeHom G x = 1 :=
  RelIso.ext fun P ↦ by
    simp [RelIso.mul_apply, piBoxProdCoordExchangeHom_involutive G x P]

/-- Every `piBoxProdCoordExchangeHom G x` fixes `(piBoxProd G).tokenEdgeSet` pointwise. -/
theorem piBoxProdCoordExchangeHom_mem_edgeStateKernel {ι : Type*} {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (x : Multiplicative (ι → ZMod 2)) :
    piBoxProdCoordExchangeHom G x ∈ edgeStateKernel (piBoxProd G) := by
  rw [mem_edgeStateKernel_iff]
  rintro P ⟨u, v, huv, rfl⟩
  change piBoxProdCoordExchangeHom G (Multiplicative.ofAdd x.toAdd) (tokenPair huv.ne) =
    tokenPair huv.ne
  rw [piBoxProdCoordExchangeHom_apply_tokenPair, tokenPair_eq_iff]
  obtain ⟨k, _, heq⟩ := piBoxProd_adj.mp huv
  by_cases hk : x.toAdd k = 1
  · refine .inr ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;> split_ifs with hi
    · rfl
    · exact heq i (fun h ↦ hi (h ▸ hk))
    · rfl
    · exact (heq i (fun h ↦ hi (h ▸ hk))).symm
  · refine .inl ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;> split_ifs with hi
    · exact (heq i (fun h ↦ hk (h ▸ hi))).symm
    · rfl
    · exact heq i (fun h ↦ hk (h ▸ hi))
    · rfl

/-- Coordinate exchange on `piBoxProd G` swapping coordinates in `J : Set ι`. -/
noncomputable def piBoxProdCoordExchange {ι : Type*} {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (J : Set ι) :
    (piBoxProd G).twoTokenGraph ≃g (piBoxProd G).twoTokenGraph :=
  piBoxProdCoordExchangeHom G (Multiplicative.ofAdd (Set.indicator J (fun _ ↦ 1)))

/-- Characterization of `piBoxProdCoordExchange G J` via `piBoxProdCoordExchangeHom`. -/
theorem piBoxProdCoordExchange_def {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i))
    (J : Set ι) :
    piBoxProdCoordExchange G J =
      piBoxProdCoordExchangeHom G (Multiplicative.ofAdd (Set.indicator J (fun _ ↦ 1))) := by
  dsimp [piBoxProdCoordExchange]

/-- Transported prime coordinate-exchange homomorphism associated to `φ : G ≃g piBoxProd F`. -/
def primeCoordExchangeHom {V ι : Type*} {W : ι → Type*} {G : SimpleGraph V}
    {F : ∀ i, SimpleGraph (W i)} (φ : G ≃g piBoxProd F) :
    Multiplicative (ι → ZMod 2) →* (G.twoTokenGraph ≃g G.twoTokenGraph) where
  toFun x := φ.twoToken.trans ((piBoxProdCoordExchangeHom F x).trans φ.twoToken.symm)
  map_one' := RelIso.ext fun P ↦ by simp
  map_mul' x y := RelIso.ext fun P ↦ by simp [RelIso.mul_apply]

/-- Definitional evaluation of `primeCoordExchangeHom`. -/
theorem primeCoordExchangeHom_apply {V ι : Type*} {W : ι → Type*} {G : SimpleGraph V}
    {F : ∀ i, SimpleGraph (W i)} (φ : G ≃g piBoxProd F) (x : Multiplicative (ι → ZMod 2)) :
    primeCoordExchangeHom φ x =
      φ.twoToken.trans ((piBoxProdCoordExchangeHom F x).trans φ.twoToken.symm) := by
  dsimp [primeCoordExchangeHom]

/-- Transported coordinate exchange `\xi_J` swapping coordinates in `J : Set ι` along
`φ : G ≃g piBoxProd F`. -/
noncomputable def primeCoordExchange {V ι : Type*} {W : ι → Type*} {G : SimpleGraph V}
    {F : ∀ i, SimpleGraph (W i)} (φ : G ≃g piBoxProd F) (J : Set ι) :
    G.twoTokenGraph ≃g G.twoTokenGraph :=
  primeCoordExchangeHom φ (Multiplicative.ofAdd (Set.indicator J (fun _ ↦ 1)))

/-- Characterization of `primeCoordExchange φ J` via `primeCoordExchangeHom`. -/
theorem primeCoordExchange_def {V ι : Type*} {W : ι → Type*} {G : SimpleGraph V}
    {F : ∀ i, SimpleGraph (W i)} (φ : G ≃g piBoxProd F) (J : Set ι) :
    primeCoordExchange φ J =
      primeCoordExchangeHom φ (Multiplicative.ofAdd (Set.indicator J (fun _ ↦ 1))) := by
  dsimp [primeCoordExchange]

/-- Alternate characterization of `primeCoordExchange φ J` via `piBoxProdCoordExchange F J`. -/
theorem primeCoordExchange_eq_trans {V ι : Type*} {W : ι → Type*} {G : SimpleGraph V}
    {F : ∀ i, SimpleGraph (W i)} (φ : G ≃g piBoxProd F) (J : Set ι) :
    primeCoordExchange φ J =
      φ.twoToken.trans ((piBoxProdCoordExchange F J).trans φ.twoToken.symm) := by
  dsimp [primeCoordExchange, primeCoordExchangeHom, piBoxProdCoordExchange]

@[simp] theorem primeCoordExchange_sq_eq_one {V ι : Type*} {W : ι → Type*} {G : SimpleGraph V}
    {F : ∀ i, SimpleGraph (W i)} (φ : G ≃g piBoxProd F) (J : Set ι) :
    primeCoordExchange φ J * primeCoordExchange φ J = 1 := by
  rw [primeCoordExchange_def, ← map_mul]
  have h0 : Multiplicative.ofAdd (Set.indicator J (fun _ ↦ (1 : ZMod 2))) *
      Multiplicative.ofAdd (Set.indicator J (fun _ ↦ (1 : ZMod 2))) = 1 := by
    apply Multiplicative.toAdd.injective
    ext i
    simp only [toAdd_mul, toAdd_ofAdd, toAdd_one, Pi.add_apply, Pi.zero_apply]
    by_cases hi : i ∈ J <;> simp [hi, show (1 : ZMod 2) + 1 = 0 from by decide]
  rw [h0, map_one]

@[simp] theorem primeCoordExchange_symm {V ι : Type*} {W : ι → Type*} {G : SimpleGraph V}
    {F : ∀ i, SimpleGraph (W i)} (φ : G ≃g piBoxProd F) (J : Set ι) :
    (primeCoordExchange φ J).symm = primeCoordExchange φ J :=
  mul_eq_one_iff_inv_eq.mp (primeCoordExchange_sq_eq_one φ J)

end CoordinateExchanges

/-! ### 2. Twins in Cartesian Products -/

section ProductTwins

private lemma exists_adj_of_connected_nontrivial {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hnt : Nontrivial V) (v : V) : ∃ u : V, G.Adj v u := by
  obtain ⟨w, hvw⟩ := @exists_ne V hnt v
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact absurd rfl hvw
  | cons hadj _ => exact ⟨_, hadj⟩

private lemma isTwins_adj_iff {V : Type*} {G : SimpleGraph V} {a b z : V} (h : G.IsTwin a b)
    (hza : z ≠ a) (hzb : z ≠ b) : G.Adj a z ↔ G.Adj b z :=
  ((isTwin_iff_forall_adj_of_ne G a b).mp h).2 z hza hzb

private lemma iso_top_fin_two_of_only_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {a a' : V} (hne : a ≠ a') (hadj : G.Adj a a')
    (ha : ∀ x, G.Adj a x → x = a') (ha' : ∀ x, G.Adj a' x → x = a) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) := by
  have hmem : ∀ v : V, v = a ∨ v = a' := fun v ↦ by
    obtain ⟨w⟩ := hconn a v
    suffices h : ∀ {u y : V}, G.Walk u y → (u = a ∨ u = a') → (y = a ∨ y = a') from
      h w (.inl rfl)
    intro u y q hu
    induction q with
    | nil => exact hu
    | @cons _ m _ hum _ ih =>
      apply ih
      rcases hu with rfl | rfl
      · exact .inr (ha m hum)
      · exact .inl (ha' m hum)
  let f : Fin 2 → V | 0 => a | 1 => a'
  have hbij : Function.Bijective f :=
    ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hne
      · exact absurd hij.symm hne
      · rfl,
     fun v ↦ (hmem v).elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩
  refine ⟨RelIso.symm ⟨Equiv.ofBijective f hbij, fun {i j} ↦ ?_⟩⟩
  fin_cases i <;> fin_cases j <;> simp only [Equiv.ofBijective_apply, f, top_adj]
  · exact iff_of_false (G.loopless.irrefl a) (by decide)
  · exact iff_of_true hadj (by decide)
  · exact iff_of_true hadj.symm (by decide)
  · exact iff_of_false (G.loopless.irrefl a') (by decide)

/-- The only connected nontrivial binary Cartesian box product containing twin vertices is `C_4`. -/
theorem cycleGraph_four_of_boxProd_isTwins {A B : Type*} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (hGA : GA.Connected) (hA : Nontrivial A) (hGB : GB.Connected)
    (hB : Nontrivial B) {p₁ p₂ : A × B} (htw : (GA □ GB).IsTwin p₁ p₂) :
    Nonempty (GA □ GB ≃g cycleGraph 4) := by
  rcases p₁ with ⟨a, b⟩; rcases p₂ with ⟨a', b'⟩
  have hne : (a, b) ≠ (a', b') := htw.ne
  have ha_ne : a ≠ a' := by
    rintro rfl
    have hbb' : b ≠ b' := fun h ↦ hne (Prod.ext rfl h)
    obtain ⟨a₁, haa₁⟩ := exists_adj_of_connected_nontrivial hGA hA a
    have hadj₁ : (GA □ GB).Adj (a, b) (a₁, b) := boxProd_adj.mpr (.inl ⟨haa₁, rfl⟩)
    have hadj₂ : (GA □ GB).Adj (a, b') (a₁, b) :=
      (isTwins_adj_iff htw (fun h ↦ haa₁.ne (Prod.mk.inj h).1.symm)
        (fun h ↦ hbb' (Prod.mk.inj h).2)).mp hadj₁
    rcases boxProd_adj.mp hadj₂ with ⟨_, hb'b⟩ | ⟨_, haa₁'⟩
    · exact hbb' hb'b.symm
    · exact haa₁.ne haa₁'
  have hb_ne : b ≠ b' := by
    rintro rfl
    obtain ⟨b₁, hbb₁⟩ := exists_adj_of_connected_nontrivial hGB hB b
    have hadj₁ : (GA □ GB).Adj (a, b) (a, b₁) := boxProd_adj.mpr (.inr ⟨hbb₁, rfl⟩)
    have hadj₂ : (GA □ GB).Adj (a', b) (a, b₁) :=
      (isTwins_adj_iff htw (fun h ↦ hbb₁.ne (Prod.mk.inj h).2.symm)
        (fun h ↦ ha_ne (Prod.mk.inj h).1)).mp hadj₁
    rcases boxProd_adj.mp hadj₂ with ⟨_, hbb₁'⟩ | ⟨_, ha'a⟩
    · exact hbb₁.ne hbb₁'
    · exact ha_ne ha'a.symm
  have ha_nbr : ∀ x : A, GA.Adj a x → x = a' := fun x hax ↦ by
    have hadj := (isTwins_adj_iff htw (fun h ↦ hax.ne (Prod.mk.inj h).1.symm)
      (fun h ↦ hb_ne (Prod.mk.inj h).2)).mp (boxProd_adj.mpr (.inl ⟨hax, rfl⟩))
    rcases boxProd_adj.mp hadj with ⟨_, hbb'⟩ | ⟨_, hxa'⟩
    · exact (hb_ne hbb'.symm).elim
    · exact hxa'.symm
  have ha'_nbr : ∀ x : A, GA.Adj a' x → x = a := fun x ha'x ↦ by
    have hadj := (isTwins_adj_iff htw (fun h ↦ hb_ne (Prod.mk.inj h).2.symm)
      (fun h ↦ ha'x.ne (Prod.mk.inj h).1.symm)).mpr (boxProd_adj.mpr (.inl ⟨ha'x, rfl⟩))
    rcases boxProd_adj.mp hadj with ⟨_, hbb'⟩ | ⟨_, hxa⟩
    · exact (hb_ne hbb').elim
    · exact hxa.symm
  have hb_nbr : ∀ y : B, GB.Adj b y → y = b' := fun y hby ↦ by
    have hadj := (isTwins_adj_iff htw (fun h ↦ hby.ne (Prod.mk.inj h).2.symm)
      (fun h ↦ ha_ne (Prod.mk.inj h).1)).mp (boxProd_adj.mpr (.inr ⟨hby, rfl⟩))
    rcases boxProd_adj.mp hadj with ⟨_, hyb'⟩ | ⟨_, haa'⟩
    · exact hyb'.symm
    · exact (ha_ne haa'.symm).elim
  have hb'_nbr : ∀ y : B, GB.Adj b' y → y = b := fun y hb'y ↦ by
    have hadj := (isTwins_adj_iff htw (fun h ↦ ha_ne (Prod.mk.inj h).1.symm)
      (fun h ↦ hb'y.ne (Prod.mk.inj h).2.symm)).mpr (boxProd_adj.mpr (.inr ⟨hb'y, rfl⟩))
    rcases boxProd_adj.mp hadj with ⟨_, hyb⟩ | ⟨_, ha'a⟩
    · exact hyb.symm
    · exact (ha_ne ha'a).elim
  obtain ⟨a₁, haa₁⟩ := exists_adj_of_connected_nontrivial hGA hA a
  obtain ⟨b₁, hbb₁⟩ := exists_adj_of_connected_nontrivial hGB hB b
  obtain ⟨eA⟩ := iso_top_fin_two_of_only_adj hGA ha_ne ((ha_nbr a₁ haa₁) ▸ haa₁) ha_nbr ha'_nbr
  obtain ⟨eB⟩ := iso_top_fin_two_of_only_adj hGB hb_ne ((hb_nbr b₁ hbb₁) ▸ hbb₁) hb_nbr hb'_nbr
  exact ⟨(Iso.boxProdCongr eA eB).trans cycleGraphFourIsoBoxProdTopFinTwo.symm⟩

/-- No connected nontrivial binary Cartesian product of order at least `5` contains twin
vertices. -/
theorem not_isTwins_of_boxProd_of_five_le_card {A B : Type*} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (hcard : 5 ≤ Nat.card (A × B)) (hGA : GA.Connected) (hA : Nontrivial A)
    (hGB : GB.Connected) (hB : Nontrivial B) (p₁ p₂ : A × B) :
    ¬ (GA □ GB).IsTwin p₁ p₂ := by
  intro htw
  obtain ⟨e⟩ := cycleGraph_four_of_boxProd_isTwins hGA hA hGB hB htw
  have hc4 : Nat.card (A × B) = 4 := (Nat.card_congr e.toEquiv).trans (Nat.card_fin 4)
  omega

/-- Any connected non-prime graph of order at least `5` has no twin `2`-cuts. -/
theorem twinTwoCuts_eq_empty_of_not_isCartesianPrime {V : Type*} {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) (hnp : ¬ G.IsCartesianPrime) :
    twinTwoCuts G = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun S hS ↦ ?_
  have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hnot : ¬ ∀ {A B : Type _} (GA : SimpleGraph A) (GB : SimpleGraph B),
      Nonempty (G ≃g GA □ GB) → Subsingleton A ∨ Subsingleton B :=
    fun hall ↦ hnp (isCartesianPrime_iff.mpr ⟨inferInstance, hall⟩)
  push Not at hnot
  obtain ⟨A, B, GA, GB, ⟨φ⟩, hA, hB⟩ := hnot
  have ⟨hGA, hGB⟩ := connected_boxProd.mp (φ.connected_iff.mp hG)
  have hcardAB : 5 ≤ Nat.card (A × B) := by rwa [← Nat.card_congr φ.toEquiv]
  obtain ⟨a, b, _, _, htw⟩ := ((mem_twinTwoCuts_iff G S).mp hS).exists_tokenPair_eq
  have htw_prod : (GA □ GB).IsTwin (φ a) (φ b) := (φ.isTwin_iff a b).mpr htw
  exact not_isTwins_of_boxProd_of_five_le_card hcardAB hGA hA hGB hB (φ a) (φ b) htw_prod

/-- A connected graph of order at least `5` with at least one twin `2`-cut is Cartesian-prime. -/
theorem isCartesianPrime_of_twinTwoCuts_nonempty {V : Type*} {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) (hne : (twinTwoCuts G).Nonempty) :
    G.IsCartesianPrime := by
  by_contra hnp
  rw [twinTwoCuts_eq_empty_of_not_isCartesianPrime hG hcard hnp] at hne
  exact Set.not_nonempty_empty hne

/-- Opposite vertices `0` and `2` of `cycleGraph 4` are twins. -/
theorem cycleGraph_four_isTwins_zero_two : (cycleGraph 4).IsTwin 0 2 := by
  rw [isTwin_iff_neighborSet_sdiff_eq]
  refine ⟨by decide, Set.ext fun x ↦ ?_⟩
  fin_cases x <;> decide

end ProductTwins

end Papers.arxiv_2610_14135
