module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "Hilbert functions over the
   exterior algebra and f-vectors in higher rank II: Generalizing Linusson's count to sumsets of
   f-vectors", arXiv:2610.14985, https://arxiv.org/abs/2610.14985. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14985.Basic
public import Papers.arxiv_2610_14985.DualityInverse
public import Papers.arxiv_2610_14985.KruskalShadow
public import PaperLib.LinearAlgebra.ExteriorAlgebra.InitialSubmodule
public import PaperLib.LinearAlgebra.ExteriorAlgebra.MonomialIdeal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Pi
public import TauCeti.LinearAlgebra.ExteriorAlgebra.IntegerGrading

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Exterior Algebra Dictionary, Lex Submodules, Chaining, and Properness

Exterior-algebraic bridge and chaining theorems for Jan Snellman's *"Hilbert functions over the
exterior algebra and $f$-vectors in higher rank II"* (`arXiv:2610.14985`), polymorphically over any
field `k` and basis `b : Module.Basis (Fin p) k V`: face-ideal dictionary (`lem-dictionary`),
graded/monomial/initial submodules (`eq:FF-in-lex`), lex ideals & submodules
(`AramovaHerzogHibi1997` Thm 4.1, `AmataCrupi2020KK` Defs 2.6–2.7 & Thm 4.2), truncation
(`thm-poly-p`), properness (`lem-lexproper`), and chaining bijections (`thm-chaining`, `thm-proper`,
`thm-poly-p`, `thm-asymptotics-p-proper`). Source:
`exterior-convex_article2_arxiv.tex` (Sections 3, 6, 7, 8).
-/

public section
namespace Papers.arxiv_2610_14985
open scoped ExteriorAlgebra

/-! ### Section 1: Exterior Algebra Setup, Face-Ideal Dictionary, and `lem-dictionary` -/

/-- Degree-`j` homogeneous component of `ExteriorAlgebra k V` (`⋀[k]^m V` for `j = m`, `⊥` for
`j < 0`). -/
abbrev extComp (k : Type*) [Field k] {V : Type*} [AddCommGroup V] [Module k V] (j : ℤ) :
    Submodule k (ExteriorAlgebra k V) := TauCeti.ExteriorAlgebra.integerGrading k V j
lemma extComp_def (k : Type*) [Field k] {V : Type*} [AddCommGroup V] [Module k V] (j : ℤ) :
    extComp k (V := V) j = TauCeti.ExteriorAlgebra.integerGrading k V j := by rfl

section ExteriorSetup
variable {p : ℕ} {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
local notation "Λ" => ExteriorAlgebra k V
local notation "IdealΛ" => Submodule (ExteriorAlgebra k V) (ExteriorAlgebra k V)

private lemma mem_span_extBasis_iff (b : Module.Basis (Fin p) k V) (S : Set (Finset (Fin p)))
    (x : Λ) : x ∈ Submodule.span k (b.ExteriorAlgebra '' S) ↔
      ∀ σ : Finset (Fin p), b.ExteriorAlgebra.repr x σ ≠ 0 → σ ∈ S := by
  refine ⟨fun hx ↦ Submodule.span_induction ?_ (fun _ h ↦ by simp at h)
    (fun a c _ _ ha hc σ hne ↦ by
      rw [map_add, Finsupp.add_apply] at hne
      by_cases h1 : b.ExteriorAlgebra.repr a σ = 0; · exact hc σ (by rwa [h1, zero_add] at hne)
      · exact ha σ h1)
    (fun _ _ _ ha σ hne ↦ ha σ (right_ne_zero_of_mul (by simpa [Finsupp.smul_apply] using hne)))
    hx, fun hsupp ↦ by
      rw [← b.ExteriorAlgebra.sum_repr x]; refine Submodule.sum_mem _ fun σ _ ↦ ?_
      by_cases h0 : b.ExteriorAlgebra.repr x σ = 0; · simp [h0]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, hsupp σ h0, rfl⟩)⟩
  rintro _ ⟨σ, hσ, rfl⟩ τ hne; rw [b.ExteriorAlgebra.repr_self, Finsupp.single_apply] at hne
  by_cases h : σ = τ; · exact h ▸ hσ
  · exact absurd (by simp [h]) hne
private lemma extBasis_mem_span_iff (b : Module.Basis (Fin p) k V) (S : Set (Finset (Fin p)))
    (σ : Finset (Fin p)) :
    b.ExteriorAlgebra σ ∈ Submodule.span k (b.ExteriorAlgebra '' S) ↔ σ ∈ S := by
  rw [mem_span_extBasis_iff]; refine ⟨fun h ↦ h σ (by simp), fun hσ τ hne ↦ ?_⟩
  rw [b.ExteriorAlgebra.repr_self, Finsupp.single_apply] at hne
  by_cases h : σ = τ; · exact h ▸ hσ
  · exact absurd (by simp [h]) hne
private lemma extComp_natCast_eq_span (b : Module.Basis (Fin p) k V) (m : ℕ) :
    extComp k (V := V) (m : ℤ) =
      Submodule.span k (b.ExteriorAlgebra '' {σ : Finset (Fin p) | σ.card = m}) := by
  rw [extComp_def, TauCeti.ExteriorAlgebra.integerGrading_natCast]
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr fun _ ⟨σ, hσ, hEq⟩ ↦ hEq ▸
    (ExteriorAlgebra.basis_eq_coe_basis b (⟨σ, hσ⟩ : Set.powersetCard (Fin p) m)).symm ▸
      (b.exteriorPower m ⟨σ, hσ⟩).prop)
  have hmap : x ∈ (Submodule.span k (Set.range (b.exteriorPower m))).map (⋀[k]^m V).subtype :=
    ⟨⟨x, hx⟩, by rw [(b.exteriorPower m).span_eq]; trivial, rfl⟩
  rw [Submodule.map_span] at hmap
  exact Submodule.span_mono (by rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨s.val, s.prop,
    ExteriorAlgebra.basis_eq_coe_basis b s⟩) hmap
private lemma finrank_span_extBasis (b : Module.Basis (Fin p) k V) (S : Finset (Finset (Fin p))) :
    Module.finrank k (Submodule.span k (b.ExteriorAlgebra '' (S : Set (Finset (Fin p))))) =
      S.card := by
  rw [show b.ExteriorAlgebra '' (S : Set (Finset (Fin p))) =
      Set.range (b.ExteriorAlgebra ∘ (Subtype.val : S → Finset (Fin p))) from by
        ext; simp [Set.mem_image, Set.mem_range],
    finrank_span_eq_card (b.ExteriorAlgebra.linearIndependent.comp
      (Subtype.val : S → Finset (Fin p)) Subtype.val_injective), Fintype.card_coe]
/-- Dimension of `extComp k V j` equals `binomZ p j`. -/
lemma finrank_extComp (b : Module.Basis (Fin p) k V) (j : ℤ) :
    (Module.finrank k (extComp k (V := V) j) : ℤ) = binomZ p j := by
  by_cases hj : 0 ≤ j
  · set m : ℕ := j.toNat; have hm : (m : ℤ) = j := Int.toNat_of_nonneg hj
    rw [← hm, binomZ_natCast, extComp_natCast_eq_span b m,
      show ({σ : Finset (Fin p) | σ.card = m} : Set (Finset (Fin p))) =
        (((Finset.univ : Finset (Fin p)).powersetCard m : Finset (Finset (Fin p))) : Set _) from
        by ext σ; simp [Finset.mem_powersetCard],
      finrank_span_extBasis, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · rw [binomZ_of_neg p (by omega), extComp_def,
      TauCeti.ExteriorAlgebra.integerGrading_of_neg (by omega), finrank_bot, Nat.cast_zero]
private lemma extComp_eq_bot_of_gt (b : Module.Basis (Fin p) k V) {j : ℤ} (hj : (p : ℤ) < j) :
    extComp k (V := V) j = ⊥ := by
  have : Module.Finite k Λ := Module.Finite.of_basis b.ExteriorAlgebra
  rw [← Submodule.finrank_eq_zero]; have h := finrank_extComp b j
  rw [binomZ_of_gt p hj] at h; omega
private lemma mul_mem_span_of_upper (b : Module.Basis (Fin p) k V) {U : Set (Finset (Fin p))}
    (hU : ∀ σ ∈ U, ∀ τ : Finset (Fin p), σ ⊆ τ → τ ∈ U) (a : Λ) {x : Λ}
    (hx : x ∈ Submodule.span k (b.ExteriorAlgebra '' U)) :
    a * x ∈ Submodule.span k (b.ExteriorAlgebra '' U) ∧
      x * a ∈ Submodule.span k (b.ExteriorAlgebra '' U) := by
  set M := Submodule.span k (b.ExteriorAlgebra '' U)
  have hmul : ∀ ρ σ : Finset (Fin p), ρ ∈ U ∨ σ ∈ U →
      b.ExteriorAlgebra ρ * b.ExteriorAlgebra σ ∈ M := fun ρ σ h ↦ by
    by_cases hd : Disjoint ρ σ
    · obtain ⟨u, hu⟩ := ExteriorAlgebra.exists_unit_basis_mul_of_disjoint b hd
      rw [hu, Units.smul_def, ← Int.cast_smul_eq_zsmul k]
      exact M.smul_mem _ (Submodule.subset_span ⟨ρ ∪ σ, h.elim
        (fun hρ ↦ hU ρ hρ _ Finset.subset_union_left)
        (fun hσ ↦ hU σ hσ _ Finset.subset_union_right), rfl⟩)
    · rw [ExteriorAlgebra.basis_mul_of_not_disjoint b ⟨ρ, rfl⟩ ⟨σ, rfl⟩ hd]; exact M.zero_mem
  have hha : a ∈ Submodule.span k (Set.range b.ExteriorAlgebra) := by
    rw [b.ExteriorAlgebra.span_eq]; trivial
  refine Submodule.span_induction (p := fun a _ ↦ a * x ∈ M ∧ x * a ∈ M) ?_ ⟨by simp, by simp⟩
    (fun _ _ _ _ y z ↦ ⟨by rw [add_mul]; exact M.add_mem y.1 z.1,
      by rw [mul_add]; exact M.add_mem y.2 z.2⟩)
    (fun r _ _ y ↦ ⟨by rw [smul_mul_assoc]; exact M.smul_mem r y.1,
      by rw [mul_smul_comm]; exact M.smul_mem r y.2⟩) hha
  rintro _ ⟨ρ, rfl⟩
  refine Submodule.span_induction (p := fun x _ ↦ b.ExteriorAlgebra ρ * x ∈ M ∧
      x * b.ExteriorAlgebra ρ ∈ M) ?_ ⟨by simp, by simp⟩
    (fun _ _ _ _ y z ↦ ⟨by rw [mul_add]; exact M.add_mem y.1 z.1,
      by rw [add_mul]; exact M.add_mem y.2 z.2⟩)
    (fun r _ _ y ↦ ⟨by rw [mul_smul_comm]; exact M.smul_mem r y.1,
      by rw [smul_mul_assoc]; exact M.smul_mem r y.2⟩) hx
  rintro _ ⟨σ, hσ, rfl⟩; exact ⟨hmul ρ σ (Or.inr hσ), hmul σ ρ (Or.inl hσ)⟩

/-- The `t`-th power $\mathfrak{m}^t$ of the maximal ideal $\mathfrak{m} = (e_1, \dots, e_p)$. -/
noncomputable def maxIdealPow (b : Module.Basis (Fin p) k V) (t : ℕ) : Submodule k Λ :=
  Submodule.span k (b.ExteriorAlgebra '' {σ : Finset (Fin p) | t ≤ σ.card})
lemma maxIdealPow_def (b : Module.Basis (Fin p) k V) (t : ℕ) :
    maxIdealPow b t = Submodule.span k (b.ExteriorAlgebra '' {σ | t ≤ σ.card}) := by rfl
@[simp] lemma mem_maxIdealPow_basis_iff (b : Module.Basis (Fin p) k V) (t : ℕ)
    (σ : Finset (Fin p)) :
    b.ExteriorAlgebra σ ∈ maxIdealPow b t ↔ t ≤ σ.card := extBasis_mem_span_iff b {σ | t ≤ σ.card} σ
@[simp] lemma maxIdealPow_zero (b : Module.Basis (Fin p) k V) : maxIdealPow b 0 = ⊤ := by
  rw [maxIdealPow_def, eq_top_iff, ← b.ExteriorAlgebra.span_eq]
  exact Submodule.span_mono fun _ ⟨σ, h⟩ ↦ ⟨σ, Nat.zero_le _, h⟩
lemma maxIdealPow_of_gt (b : Module.Basis (Fin p) k V) {t : ℕ} (ht : p < t) :
    maxIdealPow b t = ⊥ := by
  rw [maxIdealPow_def, Submodule.span_eq_bot]; rintro _ ⟨σ, hσ, rfl⟩
  have h2 : σ.card ≤ p := by simpa using Finset.card_le_univ σ
  exact absurd (le_trans hσ h2) (not_le.mpr ht)
lemma mul_mem_maxIdealPow_left (b : Module.Basis (Fin p) k V) (t : ℕ) (a : Λ) {x : Λ}
    (hx : x ∈ maxIdealPow b t) : a * x ∈ maxIdealPow b t :=
  (mul_mem_span_of_upper b (U := {σ | t ≤ σ.card})
    (fun _ hσ _ hsub ↦ le_trans hσ (Finset.card_le_card hsub)) a hx).1
lemma mul_mem_maxIdealPow_right (b : Module.Basis (Fin p) k V) (t : ℕ) {x : Λ}
    (hx : x ∈ maxIdealPow b t) (a : Λ) : x * a ∈ maxIdealPow b t :=
  (mul_mem_span_of_upper b (U := {σ | t ≤ σ.card})
    (fun _ hσ _ hsub ↦ le_trans hσ (Finset.card_le_card hsub)) a hx).2
/-- `maxIdealPow b t` is the ideal generated by `⋀[k]^t V` (`t`-fold products of generators). -/
lemma maxIdealPow_eq_span_exteriorPower (b : Module.Basis (Fin p) k V) (t : ℕ) :
    maxIdealPow b t = (Submodule.span Λ (⋀[k]^t V : Set Λ)).restrictScalars k := by
  let J : IdealΛ :=
    ⟨(maxIdealPow b t).toAddSubmonoid, fun a _ hx ↦ mul_mem_maxIdealPow_left b t a hx⟩
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [maxIdealPow_def, Submodule.span_le]; rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨τ, hτσ, hτc⟩ := Finset.exists_subset_card_eq hσ
    exact ExteriorAlgebra.basis_mem_of_subset_of_mem b hτσ (Submodule.subset_span
      ((ExteriorAlgebra.basis_eq_coe_basis b (⟨τ, hτc⟩ : Set.powersetCard (Fin p) t)).symm ▸
        (b.exteriorPower t ⟨τ, hτc⟩).prop))
  · refine (Submodule.span_le (R := Λ) (p := J)).mpr (fun y hy ↦ ?_) hx
    have hy' : y ∈ extComp k (V := V) (t : ℤ) := by
      rwa [extComp_def, TauCeti.ExteriorAlgebra.integerGrading_natCast]
    rw [extComp_natCast_eq_span b t] at hy'
    exact Submodule.span_mono (Set.image_mono (s := {σ : Finset (Fin p) | σ.card = t})
      (t := {σ | t ≤ σ.card}) (fun _ h ↦ h.ge)) hy'

/-- A monomial ideal of `ExteriorAlgebra k V` is generated by basis monomials (`def-setup`). -/
abbrev IsMonomialIdeal (b : Module.Basis (Fin p) k V) (I : IdealΛ) : Prop :=
  ExteriorAlgebra.IsMonomialIdeal b I
lemma isMonomialIdeal_def (b : Module.Basis (Fin p) k V) (I : IdealΛ) :
    IsMonomialIdeal b I ↔ ∃ S, I = Submodule.span Λ (b.ExteriorAlgebra '' S) :=
  ExteriorAlgebra.isMonomialIdeal_iff_exists_span b
/-- Exterior face ideal $I_\Delta = (e_\sigma : \sigma \notin \Delta)$ (`eq:exterior-face-ideal`).
-/
noncomputable abbrev exteriorFaceIdeal (b : Module.Basis (Fin p) k V)
    (Δ : LowerSet (Finset (Fin p))) : IdealΛ :=
  ExteriorAlgebra.stanleyReisnerIdeal b Δ
lemma exteriorFaceIdeal_def (b : Module.Basis (Fin p) k V) (Δ : LowerSet (Finset (Fin p))) :
    exteriorFaceIdeal b Δ = Submodule.span Λ (b.ExteriorAlgebra '' {σ | σ ∉ Δ}) := by rfl
lemma isMonomialIdeal_exteriorFaceIdeal (b : Module.Basis (Fin p) k V)
    (Δ : LowerSet (Finset (Fin p))) : IsMonomialIdeal b (exteriorFaceIdeal b Δ) :=
  ExteriorAlgebra.isMonomialIdeal_stanleyReisnerIdeal b Δ
lemma mem_exteriorFaceIdeal_basis_iff (b : Module.Basis (Fin p) k V)
    (Δ : LowerSet (Finset (Fin p))) (σ : Finset (Fin p)) :
    b.ExteriorAlgebra σ ∈ exteriorFaceIdeal b Δ ↔ σ ∉ Δ :=
  ExteriorAlgebra.basis_mem_stanleyReisnerIdeal_iff b
/-- The order ideal $\Delta(I) = \{\sigma \subseteq [p] : e_\sigma \notin I\}$ (`eq:dictionary`). -/
abbrev orderIdealOfIdeal (b : Module.Basis (Fin p) k V) (I : IdealΛ) :
    LowerSet (Finset (Fin p)) :=
  ExteriorAlgebra.stanleyReisnerComplex b I
lemma mem_orderIdealOfIdeal_iff (b : Module.Basis (Fin p) k V) (I : IdealΛ)
    (σ : Finset (Fin p)) : σ ∈ orderIdealOfIdeal b I ↔ b.ExteriorAlgebra σ ∉ I := by rfl
theorem orderIdealOfIdeal_exteriorFaceIdeal (b : Module.Basis (Fin p) k V)
    (Δ : LowerSet (Finset (Fin p))) : orderIdealOfIdeal b (exteriorFaceIdeal b Δ) = Δ :=
  ExteriorAlgebra.stanleyReisnerComplex_stanleyReisnerIdeal b Δ
theorem exteriorFaceIdeal_orderIdealOfIdeal (b : Module.Basis (Fin p) k V) {I : IdealΛ}
    (hI : IsMonomialIdeal b I) : exteriorFaceIdeal b (orderIdealOfIdeal b I) = I :=
  ExteriorAlgebra.stanleyReisnerIdeal_stanleyReisnerComplex_eq_self b hI
lemma isMonomialIdeal_iff_eq_exteriorFaceIdeal (b : Module.Basis (Fin p) k V) (I : IdealΛ) :
    IsMonomialIdeal b I ↔ I = exteriorFaceIdeal b (orderIdealOfIdeal b I) :=
  (ExteriorAlgebra.isMonomialIdeal_iff_stanleyReisnerIdeal_eq b).trans eq_comm
/-- Degree-`j` homogeneous component $I_j = I \cap \wedge^j V$ of an ideal $I$. -/
def idealComp (I : IdealΛ) (j : ℤ) : Submodule k Λ :=
  I.restrictScalars k ⊓ TauCeti.ExteriorAlgebra.integerGrading k V j
lemma idealComp_def (I : IdealΛ) (j : ℤ) : idealComp (k := k) I j =
    I.restrictScalars k ⊓ TauCeti.ExteriorAlgebra.integerGrading k V j := by rfl
private lemma finrank_idealComp_exteriorFaceIdeal (b : Module.Basis (Fin p) k V)
    (Δ : LowerSet (Finset (Fin p))) (m : ℕ) :
    Module.finrank k (idealComp (k := k) (exteriorFaceIdeal b Δ) (m : ℤ)) =
      p.choose m - Δ.faceCount m := by
  classical
  let S := ((Finset.univ : Finset (Fin p)).powersetCard m).filter (fun σ ↦ ¬σ ∈ Δ)
  rw [show idealComp (k := k) (exteriorFaceIdeal b Δ) (m : ℤ) =
        Submodule.span k (b.ExteriorAlgebra '' (S : Set (Finset (Fin p)))) from by
      ext x
      simp only [idealComp_def, Submodule.mem_inf, ← extComp_def, extComp_natCast_eq_span b m,
        mem_span_extBasis_iff, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      change (x ∈ ExteriorAlgebra.stanleyReisnerIdeal b Δ ∧
        ∀ σ, b.ExteriorAlgebra.repr x σ ≠ 0 → σ.card = m) ↔
        ∀ σ, b.ExteriorAlgebra.repr x σ ≠ 0 → σ.card = m ∧ σ ∉ Δ
      rw [ExteriorAlgebra.mem_stanleyReisnerIdeal_iff]
      simp only [Finsupp.mem_support_iff, ne_eq]
      exact ⟨fun ⟨h1, h2⟩ σ hne ↦ ⟨h2 σ hne, h1 σ hne⟩,
        fun h ↦ ⟨fun σ hne ↦ (h σ hne).2, fun σ hne ↦ (h σ hne).1⟩⟩, finrank_span_extBasis]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin p)).powersetCard m) (p := fun σ ↦ σ ∈ Δ)
  rw [show ((Finset.univ : Finset (Fin p)).powersetCard m).filter (fun σ ↦ σ ∈ Δ) =
        Δ.facesOfCard m from by
      ext σ; simp [Finset.mem_powersetCard, LowerSet.mem_facesOfCard, and_comm],
    ← LowerSet.faceCount_def, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    at hsplit; dsimp only [S]; omega
/-- The Hilbert function $\mathrm{HF}((\wedge V)/I) \in \mathbb{Z}^{(\mathbb{Z})}$. -/
noncomputable def hilbertFuncIdeal (b : Module.Basis (Fin p) k V) (I : IdealΛ) : ℤ →₀ ℤ :=
  Finsupp.onFinset ((Finset.range (p + 1)).image (Nat.cast : ℕ → ℤ))
    (fun j ↦ (Module.finrank k (extComp k (V := V) j) : ℤ) -
      (Module.finrank k (idealComp (k := k) I j) : ℤ)) (fun j hj ↦ by
      simp only [Finset.mem_image, Finset.mem_range]
      by_cases hr : 0 ≤ j ∧ j ≤ (p : ℤ)
      · exact ⟨j.toNat, by omega, Int.toNat_of_nonneg hr.1⟩
      · have hbot : extComp k (V := V) j = ⊥ := (show j < 0 ∨ (p : ℤ) < j by omega).elim
          (fun h ↦ by rw [extComp_def, TauCeti.ExteriorAlgebra.integerGrading_of_neg h])
          (extComp_eq_bot_of_gt b)
        exact (hj (by rw [idealComp_def, ← extComp_def, hbot, inf_bot_eq, finrank_bot,
          sub_self])).elim)
lemma hilbertFuncIdeal_apply (b : Module.Basis (Fin p) k V) (I : IdealΛ) (j : ℤ) :
    hilbertFuncIdeal b I j = (Module.finrank k (extComp k (V := V) j) : ℤ) -
      (Module.finrank k (idealComp (k := k) I j) : ℤ) := by rfl
lemma hilbertFuncIdeal_eq_finrank_quotient (b : Module.Basis (Fin p) k V) (I : IdealΛ) (j : ℤ) :
    hilbertFuncIdeal b I j = (Module.finrank k (extComp k (V := V) j ⧸
      (idealComp (k := k) I j).comap (extComp k (V := V) j).subtype) : ℤ) := by
  have : Module.Finite k Λ := Module.Finite.of_basis b.ExteriorAlgebra
  have := Submodule.finrank_quotient_add_finrank
    ((idealComp (k := k) I j).comap (extComp k (V := V) j).subtype)
  have heq : Module.finrank k ((idealComp (k := k) I j).comap (extComp k (V := V) j).subtype) =
      Module.finrank k (idealComp (k := k) I j) := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (extComp k (V := V) j).subtype
      (Submodule.subtype_injective _) _),
      Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact inf_le_right)]
  rw [hilbertFuncIdeal_apply]; omega
/-- For any monomial ideal $I$, $\mathrm{HF}((\wedge V)/I) = \mathrm{fVec}(\Delta(I))$
(`eq:dictionary`). -/
theorem hilbertFuncIdeal_eq_fVec (b : Module.Basis (Fin p) k V) {I : IdealΛ}
    (hI : IsMonomialIdeal b I) : hilbertFuncIdeal b I = fVec (orderIdealOfIdeal b I) := by
  ext j; rw [hilbertFuncIdeal_apply, finrank_extComp b j]
  by_cases hj : 0 ≤ j
  · set m : ℕ := j.toNat; have hm : (m : ℤ) = j := Int.toNat_of_nonneg hj
    have hfin : Module.finrank k (idealComp (k := k) I (m : ℤ)) =
        p.choose m - (orderIdealOfIdeal b I).faceCount m := by
      conv_lhs => rw [← exteriorFaceIdeal_orderIdealOfIdeal b hI]
      exact finrank_idealComp_exteriorFaceIdeal b _ m
    have : (orderIdealOfIdeal b I).faceCount m ≤ p.choose m := by
      simpa using LowerSet.faceCount_mono (le_top : orderIdealOfIdeal b I ≤ ⊤) m
    rw [← hm, binomZ_natCast, fVec_apply_natCast, hfin]; omega
  · have hneg : j < 0 := by omega
    rw [binomZ_of_neg p hneg, fVec_apply_of_neg _ hneg, idealComp_def,
      TauCeti.ExteriorAlgebra.integerGrading_of_neg hneg, inf_bot_eq, finrank_bot]; simp
/-- Bridge relating `hilbertFuncIdeal b (exteriorFaceIdeal b Δ) (j : ℤ)` to the canonical
`TauCeti.GradedAlgebra.quotientPiece` dimension of `ExteriorAlgebra.stanleyReisnerIdeal b Δ`. -/
theorem hilbertFuncIdeal_exteriorFaceIdeal_eq_finrank_quotientPiece
    (b : Module.Basis (Fin p) k V) (Δ : LowerSet (Finset (Fin p))) (j : ℕ) :
    hilbertFuncIdeal b (exteriorFaceIdeal b Δ) (j : ℤ) =
      (Module.finrank k (TauCeti.GradedAlgebra.quotientPiece (fun n : ℕ ↦ ⋀[k]^n V)
        (ExteriorAlgebra.stanleyReisnerIdeal b Δ) j) : ℤ) := by
  rw [hilbertFuncIdeal_eq_fVec b (isMonomialIdeal_exteriorFaceIdeal b Δ),
    orderIdealOfIdeal_exteriorFaceIdeal, fVec_apply_natCast,
    ExteriorAlgebra.finrank_quotientPiece_stanleyReisnerIdeal]
lemma hilbertFuncIdeal_mem_FSet (b : Module.Basis (Fin p) k V) {I : IdealΛ}
    (hI : IsMonomialIdeal b I) : hilbertFuncIdeal b I ∈ FSet p :=
  mem_FSet_iff.mpr ⟨orderIdealOfIdeal b I, (hilbertFuncIdeal_eq_fVec b hI).symm⟩
/-- Initial degree $\mathrm{indeg}(I) = \min\{j : I_j \neq 0\}$ (`eq:indeg-ideal`), with
$\mathrm{indeg}(0) = \dim V + 1$. -/
noncomputable def indegIdeal (I : IdealΛ) : ℕ := by
  classical
  exact if h : ∃ j ∈ Finset.range (Module.finrank k V + 1),
      idealComp (k := k) I (j : ℤ) ≠ ⊥ then
    ((Finset.range (Module.finrank k V + 1)).filter
      (fun j : ℕ ↦ idealComp (k := k) I (j : ℤ) ≠ ⊥)).min'
      (let ⟨j, hj1, hj2⟩ := h; ⟨j, Finset.mem_filter.mpr ⟨hj1, hj2⟩⟩) else
    Module.finrank k V + 1
lemma indegIdeal_bot (b : Module.Basis (Fin p) k V) :
    indegIdeal (k := k) (⊥ : IdealΛ) = p + 1 := by
  have hdim : Module.finrank k V = p := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  rw [indegIdeal]; split_ifs with h
  · obtain ⟨j, _, hne⟩ := h; exact absurd (by rw [idealComp_def]; simp) hne
  · omega
/-- **Lemma `lem-dictionary` (1)**: $\mathfrak{m}^t \subseteq I \iff
\mathrm{top}(\mathrm{HF}((\wedge V)/I)) < t$. -/
theorem maxIdealPow_le_iff_topStat_lt (b : Module.Basis (Fin p) k V) {I : IdealΛ}
    (hI : IsMonomialIdeal b I) {t : ℕ} :
    maxIdealPow b t ≤ I.restrictScalars k ↔ topStat (hilbertFuncIdeal b I) < (t : ℤ) := by
  have hsF := hilbertFuncIdeal_mem_FSet b hI; have hf := hilbertFuncIdeal_eq_fVec b hI
  rw [show topStat (hilbertFuncIdeal b I) < (t : ℤ) ↔ topStat (hilbertFuncIdeal b I) ≤ (t : ℤ) - 1
    by omega, topStat_le_iff_of_mem_FSet hsF (by omega), maxIdealPow_def, Submodule.span_le]
  refine ⟨fun hle j hj ↦ ?_, fun hzero _ ⟨σ, hσ, hEq⟩ ↦ hEq ▸ ?_⟩
  · have hjt : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
    rw [hf, ← hjt, fVec_apply_natCast, Nat.cast_eq_zero, LowerSet.faceCount_def,
      Finset.card_eq_zero]
    ext σ; simp only [LowerSet.mem_facesOfCard, mem_orderIdealOfIdeal_iff, Finset.notMem_empty,
      iff_false, not_and]
    exact fun hnot hcard ↦ hnot (hle ⟨σ, show t ≤ σ.card by omega, rfl⟩)
  · have htle : t ≤ σ.card := hσ; by_contra hnot
    have : 0 < (orderIdealOfIdeal b I).faceCount σ.card := by
      rw [LowerSet.faceCount_def]
      exact Finset.card_pos.mpr ⟨σ, LowerSet.mem_facesOfCard.mpr ⟨hnot, rfl⟩⟩
    have hz := hzero (σ.card : ℤ) (by omega); rw [hf, fVec_apply_natCast] at hz; omega
/-- **Lemma `lem-dictionary` (2)**:
$\mathrm{indeg}(I) = \mathrm{indeg}_p(\mathrm{HF}((\wedge V)/I))$. -/
theorem indegIdeal_eq_indegStat (b : Module.Basis (Fin p) k V) (I : IdealΛ) :
    indegIdeal (k := k) I = indegStat p (hilbertFuncIdeal b I) := by
  have : Module.Finite k Λ := Module.Finite.of_basis b.ExteriorAlgebra
  have hdim : Module.finrank k V = p := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hpred : ∀ j : ℕ, idealComp (k := k) I (j : ℤ) ≠ ⊥ ↔
      hilbertFuncIdeal b I (j : ℤ) < (p.choose j : ℤ) := fun j ↦ by
    rw [hilbertFuncIdeal_apply, finrank_extComp b (j : ℤ), binomZ_natCast,
      ne_eq, ← Submodule.finrank_eq_zero (R := k) (S := idealComp (k := k) I (j : ℤ))]; omega
  rw [indegIdeal]; split_ifs with hex
  · set S := (Finset.range (Module.finrank k V + 1)).filter
      (fun j : ℕ ↦ idealComp (k := k) I (j : ℤ) ≠ ⊥)
    have hSne : S.Nonempty := let ⟨j, hj1, hj2⟩ := hex; ⟨j, Finset.mem_filter.mpr ⟨hj1, hj2⟩⟩
    have hm := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    have hm_le : S.min' hSne ≤ p := by have := Finset.mem_range.mp hm.1; omega
    symm; rw [indegStat_eq_iff hm_le]
    refine ⟨fun i hi ↦ by_contra fun hlt ↦ ?_, (hpred _).mp hm.2⟩
    have := Finset.min'_le S i (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), (hpred i).mpr (lt_of_not_ge hlt)⟩); omega
  · rw [hdim]; symm; rw [indegStat_eq_succ_iff]; intro j hj; by_contra hlt
    exact hex ⟨j, Finset.mem_range.mpr (by omega), (hpred j).mpr (lt_of_not_ge hlt)⟩
end ExteriorSetup

/-! ### Section 2: Graded Free Modules, Monomial Submodules, and Initial Submodules -/

/-- Degree-`j` component $F_j = \bigoplus_i \wedge^{j - d_i} V$ of
$F = \bigoplus_i (\wedge V) g_i$. -/
noncomputable abbrev freeComp (k : Type*) [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    {r : ℕ} (d : Fin r → ℤ) (j : ℤ) : Submodule k (Fin r → ExteriorAlgebra k V) :=
  (ExteriorAlgebra.freeGrading k V d).piece j
lemma freeComp_def (k : Type*) [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    {r : ℕ} (d : Fin r → ℤ) (j : ℤ) :
    freeComp k (V := V) d j = Submodule.pi Set.univ fun i ↦ extComp k (V := V) (j - d i) := by rfl

section ExteriorModulesSetup

variable {p : ℕ} {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
local notation "Λ" => ExteriorAlgebra k V
local notation "IdealΛ" => Submodule (ExteriorAlgebra k V) (ExteriorAlgebra k V)
local notation "ModΛ" r => Submodule (ExteriorAlgebra k V) (Fin r → ExteriorAlgebra k V)

/-- Degree-`j` component $M_j = M \cap F_j$ of a submodule $M \subseteq F$. -/
noncomputable def moduleComp {r : ℕ} (d : Fin r → ℤ) (M : ModΛ r) (j : ℤ) :
    Submodule k (Fin r → Λ) :=
  M.restrictScalars k ⊓ freeComp k (V := V) d j
lemma moduleComp_def {r : ℕ} (d : Fin r → ℤ) (M : ModΛ r) (j : ℤ) :
    moduleComp (k := k) d M j = M.restrictScalars k ⊓ freeComp k (V := V) d j := by rfl
private lemma finrank_submodule_pi_univ {r : ℕ} (W : Fin r → Submodule k Λ) [Module.Finite k Λ] :
    Module.finrank k (Submodule.pi (Set.univ : Set (Fin r)) W) =
      ∑ i : Fin r, Module.finrank k (W i) := by
  let e : (Submodule.pi (Set.univ : Set (Fin r)) W) ≃ₗ[k] (∀ i : Fin r, W i) :=
    { toFun := fun v i ↦ ⟨v.1 i, v.2 i (Set.mem_univ i)⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, invFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i _ ↦ (f i).2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype]
lemma finrank_freeComp (b : Module.Basis (Fin p) k V) {r : ℕ} (d : Fin r → ℤ) (j : ℤ) :
    (Module.finrank k (freeComp k (V := V) d j) : ℤ) = ∑ i : Fin r, binomZ p (j - d i) := by
  have : Module.Finite k Λ := Module.Finite.of_basis b.ExteriorAlgebra
  rw [freeComp_def, finrank_submodule_pi_univ, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ finrank_extComp b (j - d i)
/-- The Hilbert function $\mathrm{HF}(F/M) \in \mathbb{Z}^{(\mathbb{Z})}$ of any submodule $M$ of
$F = \bigoplus_{i=1}^r (\wedge V) g_i$. -/
noncomputable def hilbertFuncQuotient (b : Module.Basis (Fin p) k V) {r : ℕ} (d : Fin r → ℤ)
    (M : ModΛ r) : ℤ →₀ ℤ :=
  Finsupp.onFinset
    (Finset.univ.biUnion fun i : Fin r ↦ (Finset.range (p + 1)).image fun m : ℕ ↦ (m : ℤ) + d i)
    (fun j ↦ (Module.finrank k (freeComp k (V := V) d j) : ℤ) -
      (Module.finrank k (moduleComp (k := k) d M j) : ℤ)) (fun j hj ↦ by
      rw [Finset.mem_biUnion]; by_contra hnot; push Not at hnot
      have hbot : freeComp k (V := V) d j = ⊥ := by
        rw [freeComp_def, eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]; funext i
        have hout : j - d i < 0 ∨ (p : ℤ) < j - d i := by
          by_contra hin; exact hnot i (Finset.mem_univ i) (Finset.mem_image.mpr
            ⟨(j - d i).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
        have hc : extComp k (V := V) (j - d i) = ⊥ := hout.elim
          (fun h ↦ by rw [extComp_def, TauCeti.ExteriorAlgebra.integerGrading_of_neg h])
          (extComp_eq_bot_of_gt b)
        exact (Submodule.mem_bot k).mp (hc ▸ hv i (Set.mem_univ i))
      exact hj (by rw [moduleComp_def, hbot, inf_bot_eq, finrank_bot, sub_self]))
lemma hilbertFuncQuotient_apply (b : Module.Basis (Fin p) k V) {r : ℕ} (d : Fin r → ℤ)
    (M : ModΛ r) (j : ℤ) :
    hilbertFuncQuotient b d M j = (Module.finrank k (freeComp k (V := V) d j) : ℤ) -
      (Module.finrank k (moduleComp (k := k) d M j) : ℤ) := by rfl
/-- The submodule $\bigoplus_i I_i g_i$ of $F = \mathrm{Fin}\,r \to \wedge V$ (`def-setup`). -/
abbrev monomialSubmodule {r : ℕ} (I : Fin r → IdealΛ) : ModΛ r :=
  ExteriorAlgebra.directSumSubmodule I
lemma monomialSubmodule_def {r : ℕ} (I : Fin r → IdealΛ) :
    monomialSubmodule I = Submodule.pi Set.univ I := by rfl
lemma monomialSubmodule_injective {r : ℕ} :
    Function.Injective (monomialSubmodule (k := k) (V := V) (r := r)) := by
  intro I J hIJ; funext i; ext a
  have hmem : ∀ K : Fin r → IdealΛ, Pi.single i a ∈ monomialSubmodule K ↔ a ∈ K i := fun K ↦
    ⟨fun hm ↦ by simpa using hm i (Set.mem_univ i), fun ha j _ ↦ by
      by_cases hij : j = i; · subst hij; simpa using ha
      · simp [Pi.single_eq_of_ne hij]⟩
  exact iff_of_eq (by simpa only [hmem I, hmem J] using congrArg (fun M ↦ Pi.single i a ∈ M) hIJ)
/-- A submodule $M \subseteq F$ generated by monomials $e_\sigma g_i$ (`def-setup`). -/
abbrev IsMonomialSubmodule (b : Module.Basis (Fin p) k V) {r : ℕ} (M : ModΛ r) : Prop :=
  ExteriorAlgebra.IsMonomialSubmodule b M
/-- Amata–Crupi Def 2.1: $M$ is a monomial submodule iff $M = \bigoplus_i I_i g_i$ for monomial
ideals $I_i$. -/
theorem isMonomialSubmodule_iff_exists_monomialSubmodule (b : Module.Basis (Fin p) k V) {r : ℕ}
    (M : ModΛ r) : IsMonomialSubmodule b M ↔
      ∃ I : Fin r → IdealΛ, (∀ i, IsMonomialIdeal b (I i)) ∧ M = monomialSubmodule I := by
  refine ⟨fun hM ↦ ?_, fun ⟨I, hI, hM⟩ x hx i σ hσ ↦ ?_⟩
  · obtain ⟨hids, hslot⟩ := hM.isIdealDirectSum
    exact ⟨ExteriorAlgebra.slotIdeal M, hslot, hids⟩
  · subst hM
    rw [ExteriorAlgebra.freeBasis_apply, ExteriorAlgebra.mem_directSumSubmodule_iff]
    intro j; by_cases hij : j = i
    · subst hij; rw [Pi.single_eq_same]
      exact hI j ((ExteriorAlgebra.mem_directSumSubmodule_iff I x).mp hx j) σ hσ
    · rw [Pi.single_eq_of_ne hij]; exact Submodule.zero_mem _
/-- A tuple of monomial ideals is proper if every $I_i$ has initial degree $\ge 2$ (`def-setup`). -/
def IsProperMonomialSubmodule (b : Module.Basis (Fin p) k V) {r : ℕ} (I : Fin r → IdealΛ) : Prop :=
  (∀ i, IsMonomialIdeal b (I i)) ∧ ∀ i, 2 ≤ indegIdeal (k := k) (I i)
lemma isProperMonomialSubmodule_def (b : Module.Basis (Fin p) k V) {r : ℕ} (I : Fin r → IdealΛ) :
    IsProperMonomialSubmodule b I ↔
      (∀ i, IsMonomialIdeal b (I i)) ∧ ∀ i, 2 ≤ indegIdeal (k := k) (I i) := by rfl
/-- The Hilbert function of $F / \bigoplus_i I_i g_i$. -/
noncomputable def hilbertFuncModule (b : Module.Basis (Fin p) k V) {r : ℕ} (d : Fin r → ℤ)
    (I : Fin r → IdealΛ) : ℤ →₀ ℤ := ∑ i : Fin r, shift (d i) (hilbertFuncIdeal b (I i))
lemma hilbertFuncModule_def (b : Module.Basis (Fin p) k V) {r : ℕ} (d : Fin r → ℤ)
    (I : Fin r → IdealΛ) :
    hilbertFuncModule b d I = ∑ i : Fin r, shift (d i) (hilbertFuncIdeal b (I i)) := by rfl
lemma hilbertFuncModule_eq_sumsetMap (b : Module.Basis (Fin p) k V) {r : ℕ} (d : Fin r → ℤ)
    (I : Fin r → IdealΛ) :
    hilbertFuncModule b d I = sumsetMap d (fun i ↦ hilbertFuncIdeal b (I i)) := by
  rw [hilbertFuncModule_def, sumsetMap_def]
/-- Splitting of the Hilbert function of a quotient by a monomial submodule (`eq:auto-1`). -/
theorem hilbertFuncQuotient_monomialSubmodule (b : Module.Basis (Fin p) k V) {r : ℕ}
    (d : Fin r → ℤ) (I : Fin r → IdealΛ) :
    hilbertFuncQuotient b d (monomialSubmodule I) = hilbertFuncModule b d I := by
  have : Module.Finite k Λ := Module.Finite.of_basis b.ExteriorAlgebra
  ext j; rw [hilbertFuncQuotient_apply, hilbertFuncModule_eq_sumsetMap, sumsetMap_apply,
    show moduleComp (k := k) d (monomialSubmodule I) j =
      Submodule.pi Set.univ fun i : Fin r ↦ idealComp (k := k) (I i) (j - d i) from by
        ext v; simp [moduleComp_def, monomialSubmodule_def, freeComp_def, idealComp_def,
          extComp_def, forall_and],
    freeComp_def, finrank_submodule_pi_univ, finrank_submodule_pi_univ, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (hilbertFuncIdeal_apply b (I i) (j - d i)).symm
/-- A submodule $M \subseteq F$ is graded if it is generated by its homogeneous components. -/
def IsGradedSubmodule {r : ℕ} (d : Fin r → ℤ) (M : ModΛ r) : Prop :=
  M.restrictScalars k = ⨆ j : ℤ, moduleComp (k := k) d M j
lemma isGradedSubmodule_def {r : ℕ} (d : Fin r → ℤ) (M : ModΛ r) : IsGradedSubmodule (k := k) d M ↔
    M.restrictScalars k = ⨆ j : ℤ, moduleComp (k := k) d M j := by rfl
lemma isGradedSubmodule_monomialSubmodule (b : Module.Basis (Fin p) k V) {r : ℕ} (d : Fin r → ℤ)
    {I : Fin r → IdealΛ} (hI : ∀ i, IsMonomialIdeal b (I i)) :
    IsGradedSubmodule (k := k) d (monomialSubmodule I) := by
  rw [isGradedSubmodule_def]; refine le_antisymm (fun v hv ↦ ?_) (iSup_le fun _ ↦ inf_le_left)
  rw [show v = ∑ i : Fin r, Pi.single i (v i) by ext; simp [Finset.sum_apply, Pi.single_apply]]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hc ↦ by rw [Pi.single_add]; exact Submodule.add_mem _ ha hc)
    (fun c _ _ ha ↦ by rw [Pi.single_smul]; exact Submodule.smul_mem _ c ha)
    (show v i ∈ Submodule.span k (b.ExteriorAlgebra '' {σ | b.ExteriorAlgebra σ ∈ I i}) by
      rw [mem_span_extBasis_iff]; intro σ hne
      exact hI i (hv i (Set.mem_univ i)) σ (Finsupp.mem_support_iff.mpr hne))
  rintro _ ⟨σ, hσ, rfl⟩
  refine Submodule.mem_iSup_of_mem ((σ.card : ℤ) + d i) ⟨fun l _ ↦ ?_, fun l _ ↦ ?_⟩
  · by_cases hli : l = i
    · subst hli; simpa using hσ
    · simp [Pi.single_eq_of_ne hli]
  · by_cases hli : l = i
    · subst hli; simp only [Pi.single_eq_same, add_sub_cancel_right]
      change b.ExteriorAlgebra σ ∈ extComp k (V := V) (σ.card : ℤ)
      rw [extComp_natCast_eq_span b σ.card]; exact Submodule.subset_span ⟨σ, rfl, rfl⟩
    · simp [Pi.single_eq_of_ne hli]

/-! ### Index Reversal, POT-Lex Order, and Initial Submodule Reduction (`eq:FF-in-lex`) -/

/-- Index reversal on `Finset (Fin p)` identifying lex-initial segments with complements of
colex-initial segments. -/
def revFinset {p : ℕ} (σ : Finset (Fin p)) : Finset (Fin p) := σ.image Fin.rev
lemma revFinset_def {p : ℕ} (σ : Finset (Fin p)) : revFinset σ = σ.image Fin.rev := by rfl
@[simp] lemma revFinset_involutive {p : ℕ} (σ : Finset (Fin p)) : revFinset (revFinset σ) = σ := by
  ext x; simp [revFinset_def, Fin.rev_rev]
@[simp] lemma card_revFinset {p : ℕ} (σ : Finset (Fin p)) : (revFinset σ).card = σ.card :=
  Finset.card_image_of_injective σ Fin.rev_injective
lemma revFinset_injective (p : ℕ) : Function.Injective (revFinset (p := p)) :=
  Function.Involutive.injective revFinset_involutive
/-- Index-reversed order ideal on `Finset (Fin p)`. -/
def revOrderIdeal {p : ℕ} (Δ : LowerSet (Finset (Fin p))) : LowerSet (Finset (Fin p)) :=
  ⟨{σ : Finset (Fin p) | revFinset σ ∈ Δ},
    fun _ _ hsub hσ ↦ Δ.lower (Finset.image_subset_image hsub) hσ⟩
@[simp] lemma mem_revOrderIdeal_iff {p : ℕ} {Δ : LowerSet (Finset (Fin p))} {σ : Finset (Fin p)} :
    σ ∈ revOrderIdeal Δ ↔ revFinset σ ∈ Δ := by rfl
@[simp] lemma revOrderIdeal_involutive {p : ℕ} (Δ : LowerSet (Finset (Fin p))) :
    revOrderIdeal (revOrderIdeal Δ) = Δ := by ext σ; simp
@[simp] lemma fVec_revOrderIdeal {p : ℕ} (Δ : LowerSet (Finset (Fin p))) :
    fVec (revOrderIdeal Δ) = fVec Δ := by
  ext j; rw [fVec_apply, fVec_apply]; split_ifs
  · congr 1; rw [LowerSet.faceCount_def, LowerSet.faceCount_def]
    exact Finset.card_bij (fun σ _ ↦ revFinset σ)
      (fun σ hσ ↦ LowerSet.mem_facesOfCard.mpr ⟨(LowerSet.mem_facesOfCard.mp hσ).1,
        by rw [card_revFinset, (LowerSet.mem_facesOfCard.mp hσ).2]⟩)
      (fun _ _ _ _ h ↦ revFinset_injective p h)
      (fun τ hτ ↦ ⟨revFinset τ, LowerSet.mem_facesOfCard.mpr
        ⟨by simp [(LowerSet.mem_facesOfCard.mp hτ).1],
          by simp [(LowerSet.mem_facesOfCard.mp hτ).2]⟩, revFinset_involutive τ⟩)
  · rfl
/-- POT-lex comparison key `(i, σ) ↦ (toDual i, toColex (revFinset σ))` (Amata–Crupi Def 2.6). -/
def potKey {p r : ℕ} (x : Fin r × Finset (Fin p)) : (Fin r)ᵒᵈ ×ₗ Colex (Finset (Fin p)) :=
  toLex (OrderDual.toDual x.1, toColex (revFinset x.2))
lemma potKey_def {p r : ℕ} (x : Fin r × Finset (Fin p)) :
    potKey x = toLex (OrderDual.toDual x.1, toColex (revFinset x.2)) := by rfl
lemma potKey_injective (p r : ℕ) : Function.Injective (potKey (p := p) (r := r)) := by
  rintro ⟨i₁, σ₁⟩ ⟨i₂, σ₂⟩ h; have h' := congrArg ofLex h
  simp only [potKey_def, ofLex_toLex, Prod.mk.injEq] at h'
  exact Prod.ext (OrderDual.toDual.injective h'.1) (revFinset_injective p (toColex.injective h'.2))
lemma potKey_lt_iff {p r : ℕ} {i₁ i₂ : Fin r} {σ₁ σ₂ : Finset (Fin p)} :
    potKey (i₂, σ₂) < potKey (i₁, σ₁) ↔
      i₁ < i₂ ∨ (i₁ = i₂ ∧ toColex (revFinset σ₂) < toColex (revFinset σ₁)) := by
  rw [potKey_def, potKey_def, Prod.Lex.toLex_lt_toLex]
  simp only [OrderDual.toDual_lt_toDual, EmbeddingLike.apply_eq_iff_eq]
  exact or_congr_right (and_congr_left fun _ ↦ eq_comm)

private noncomputable def modSupp (b : Module.Basis (Fin p) k V) {r : ℕ} (v : Fin r → Λ) :
    Finset (Fin r × Finset (Fin p)) := by
  classical exact Finset.univ.filter fun x ↦ b.ExteriorAlgebra.repr (v x.1) x.2 ≠ 0
private lemma modSupp_nonempty (b : Module.Basis (Fin p) k V) {r : ℕ} {v : Fin r → Λ} (hv : v ≠ 0) :
    (modSupp b v).Nonempty := by
  classical
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hv; funext i; apply b.ExteriorAlgebra.repr.injective; ext σ
  have hn : (i, σ) ∉ modSupp b v := h ▸ Finset.notMem_empty _; simpa [modSupp] using hn
private noncomputable def leadMon (b : Module.Basis (Fin p) k V) {r : ℕ} (v : Fin r → Λ)
    (hv : v ≠ 0) : Fin r × Finset (Fin p) :=
  (Finset.mem_image.mp (Finset.max'_mem ((modSupp b v).image potKey)
    ((modSupp_nonempty b hv).image potKey))).choose
private lemma leadMon_spec (b : Module.Basis (Fin p) k V) {r : ℕ} {v : Fin r → Λ} (hv : v ≠ 0) :
    leadMon b v hv ∈ modSupp b v ∧ ∀ x ∈ modSupp b v, potKey x ≤ potKey (leadMon b v hv) := by
  have h := (Finset.mem_image.mp (Finset.max'_mem ((modSupp b v).image potKey)
    ((modSupp_nonempty b hv).image potKey))).choose_spec
  exact ⟨h.1, fun x hx ↦ h.2 ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem potKey hx)⟩
private noncomputable def leadSet (b : Module.Basis (Fin p) k V) {r : ℕ}
    (W : Submodule k (Fin r → Λ)) : Finset (Fin r × Finset (Fin p)) := by
  classical exact Finset.univ.filter fun x ↦ ∃ v ∈ W, ∃ hv : v ≠ 0, leadMon b v hv = x
private lemma card_leadSet_eq_finrank (b : Module.Basis (Fin p) k V) {r : ℕ}
    (W : Submodule k (Fin r → Λ)) : (leadSet b W).card = Module.finrank k W := by
  classical
  have : Module.Finite k Λ := Module.Finite.of_basis b.ExteriorAlgebra
  suffices ∀ n : ℕ, ∀ U : Submodule k (Fin r → Λ), Module.finrank k U = n →
      (leadSet b U).card = n from this _ W rfl
  intro n; induction n with
  | zero =>
    intro U hU; have hbot : U = ⊥ := (Submodule.finrank_eq_zero (R := k)).mp hU
    rw [Finset.card_eq_zero]; ext x; simp only [leadSet, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.notMem_empty, iff_false]
    rintro ⟨v, hvU, hv0, _⟩; exact hv0 (by rwa [hbot, Submodule.mem_bot] at hvU)
  | succ n ih =>
    intro U hU
    obtain ⟨v₁, hv₁U, hv₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show U ≠ ⊥ from fun h ↦ by rw [h, finrank_bot] at hU; omega)
    have hne : (leadSet b U).Nonempty :=
      ⟨leadMon b v₁ hv₁0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v₁, hv₁U, hv₁0, rfl⟩⟩
    obtain ⟨x₀, hx₀_mem, hx₀_key⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hne.image potKey))
    let φ : U →ₗ[k] k :=
      { toFun := fun u ↦ b.ExteriorAlgebra.repr (u.1 x₀.1) x₀.2
        map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    obtain ⟨v₀, hv₀U, hv₀0, hv₀_lm⟩ := (Finset.mem_filter.mp hx₀_mem).2
    have hφ_ne : φ ⟨v₀, hv₀U⟩ ≠ 0 :=
      (Finset.mem_filter.mp (hv₀_lm ▸ (leadMon_spec b hv₀0).1 : x₀ ∈ modSupp b v₀)).2
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [show LinearMap.range φ = ⊤ from eq_top_iff.mpr fun c _ ↦
        ⟨(c * (φ ⟨v₀, hv₀U⟩)⁻¹) • ⟨v₀, hv₀U⟩,
          by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hφ_ne, mul_one]⟩,
      finrank_top, Module.finrank_self, hU] at hrn
    let U' : Submodule k (Fin r → Λ) := (LinearMap.ker φ).map U.subtype
    have hU'_fin : Module.finrank k U' = n := by
      have := LinearEquiv.finrank_eq
        (Submodule.equivMapOfInjective U.subtype (Submodule.subtype_injective U) (LinearMap.ker φ))
      dsimp only [U']; omega
    have hlead : leadSet b U' = (leadSet b U).erase x₀ := by
      ext x; simp only [leadSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨v, hvU', hv0, hlm⟩ ↦ ?_, fun ⟨hne_x₀, v, hvU, hv0, hlm⟩ ↦ ?_⟩
      · obtain ⟨⟨v', hv'U⟩, hv'ker, rfl⟩ := Submodule.mem_map.mp hvU'
        exact ⟨fun heq ↦ (Finset.mem_filter.mp ((hlm.trans heq) ▸ (leadMon_spec b hv0).1 :
          x₀ ∈ modSupp b v')).2 (LinearMap.mem_ker.mp hv'ker), v', hv'U, hv0, hlm⟩
      · refine ⟨v, Submodule.mem_map.mpr ⟨⟨v, hvU⟩, LinearMap.mem_ker.mpr (by_contra fun hnz ↦ ?_),
          rfl⟩, hv0, hlm⟩
        exact hne_x₀ (hlm.symm.trans (potKey_injective p r (le_antisymm
          (hx₀_key ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem potKey
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, hvU, hv0, rfl⟩⟩)))
          ((leadMon_spec b hv0).2 x₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)))))
    have hcard := Finset.card_erase_add_one hx₀_mem
    rw [← hlead, ih U' hU'_fin] at hcard; exact hcard.symm
private lemma repr_singleton_mul_ne_zero_iff (b : Module.Basis (Fin p) k V) (u : Fin p) (x : Λ)
    (σ : Finset (Fin p)) :
    b.ExteriorAlgebra.repr (b.ExteriorAlgebra {u} * x) σ ≠ 0 ↔
      u ∈ σ ∧ b.ExteriorAlgebra.repr x (σ.erase u) ≠ 0 := by
  classical
  have hunit : ∀ s : ℤˣ, (((s : ℤ) : k)) ≠ 0 := fun s ↦ left_ne_zero_of_mul_eq_one
    (b := (((s⁻¹ : ℤˣ) : ℤ) : k)) (by rw [← Int.cast_mul, ← Units.val_mul]; simp)
  have hsum_apply : ∀ (s : Finset (Finset (Fin p))) (g : Finset (Fin p) → (Finset (Fin p) →₀ k)),
      (∑ τ ∈ s, g τ) σ = ∑ τ ∈ s, g τ σ := fun s g ↦
    Finset.induction_on s (by simp) fun _ _ ha ih ↦ by
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
  have hrepr : b.ExteriorAlgebra.repr (b.ExteriorAlgebra {u} * x) σ =
      ∑ τ : Finset (Fin p), b.ExteriorAlgebra.repr x τ *
        b.ExteriorAlgebra.repr (b.ExteriorAlgebra {u} * b.ExteriorAlgebra τ) σ := by
    rw [show b.ExteriorAlgebra {u} * x = ∑ τ : Finset (Fin p),
        (b.ExteriorAlgebra.repr x τ) • (b.ExteriorAlgebra {u} * b.ExteriorAlgebra τ) from by
        conv_lhs => rw [← b.ExteriorAlgebra.sum_repr x]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_smul_comm _ _ _,
      map_sum, hsum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hterm : ∀ τ : Finset (Fin p), (u ∈ τ ∨ insert u τ ≠ σ) →
      b.ExteriorAlgebra.repr (b.ExteriorAlgebra {u} * b.ExteriorAlgebra τ) σ = 0 := fun τ h ↦ by
    by_cases huτ : u ∈ τ
    · rw [ExteriorAlgebra.basis_mul_of_not_disjoint b ⟨{u}, rfl⟩ ⟨τ, rfl⟩
        (by simp [Finset.disjoint_singleton_left, huτ]), map_zero, Finsupp.zero_apply]
    · obtain ⟨s, hs⟩ := ExteriorAlgebra.exists_unit_basis_mul_of_disjoint b
        (Finset.disjoint_singleton_left.mpr huτ)
      rw [hs, Finset.singleton_union, Units.smul_def, ← Int.cast_smul_eq_zsmul k, map_smul,
        b.ExteriorAlgebra.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
        ite_eq_right_iff.mpr (fun heq ↦ absurd heq (h.resolve_left huτ)), mul_zero]
  rw [hrepr]; by_cases hu : u ∈ σ
  · rw [Finset.sum_eq_single (σ.erase u) (fun τ _ hne ↦ by
        rw [hterm τ (by by_cases huτ : u ∈ τ; · exact Or.inl huτ
                        · exact Or.inr fun h ↦ hne (by rw [← h, Finset.erase_insert huτ])),
          mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    obtain ⟨s, hs⟩ := ExteriorAlgebra.exists_unit_basis_mul_of_disjoint b
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u σ))
    rw [Finset.singleton_union, Finset.insert_erase hu] at hs
    rw [hs, Units.smul_def, ← Int.cast_smul_eq_zsmul k, map_smul, b.ExteriorAlgebra.repr_self,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]; simp [hu, hunit s]
  · simp only [hu, false_and, iff_false, not_not]
    exact Finset.sum_eq_zero fun τ _ ↦ by
      rw [hterm τ (Or.inr fun h ↦ hu (h ▸ Finset.mem_insert_self u τ)), mul_zero]
/-- **Initial-submodule Hilbert function theorem (`eq:FF-in-lex`)**: every submodule $M$ of the
graded free module $F$ has the same Hilbert function as a monomial submodule
$\bigoplus_i I_i g_i$. -/
theorem exists_monomialSubmodule_hilbertFuncQuotient_eq (b : Module.Basis (Fin p) k V) {r : ℕ}
    (d : Fin r → ℤ) (M : ModΛ r) :
    ∃ I : Fin r → IdealΛ, (∀ i, IsMonomialIdeal b (I i)) ∧
      hilbertFuncQuotient b d M = hilbertFuncModule b d I := by
  classical
  have hhom_deg : ∀ (j : ℤ) (v : Fin r → Λ),
      v ∈ freeComp k (V := V) d j → ∀ x ∈ modSupp b v, (x.2.card : ℤ) + d x.1 = j := by
    intro j v hv ⟨i, σ⟩ hx; have hvi : v i ∈ extComp k (V := V) (j - d i) := hv i (Set.mem_univ i)
    have hne : b.ExteriorAlgebra.repr (v i) σ ≠ 0 := (Finset.mem_filter.mp hx).2
    by_cases h0 : 0 ≤ j - d i
    · set m : ℕ := (j - d i).toNat; have hm : (m : ℤ) = j - d i := Int.toNat_of_nonneg h0
      rw [← hm, extComp_natCast_eq_span b m, mem_span_extBasis_iff] at hvi
      have hc : σ.card = m := hvi σ hne; dsimp only; omega
    · rw [extComp_def, TauCeti.ExteriorAlgebra.integerGrading_of_neg (by omega),
        Submodule.mem_bot] at hvi; simp [hvi] at hne
  let inSet : Set (Fin r × Finset (Fin p)) :=
    {x | x ∈ leadSet b (moduleComp (k := k) d M ((x.2.card : ℤ) + d x.1))}
  have hstep : ∀ (i : Fin r) (σ : Finset (Fin p)) (u : Fin p), u ∉ σ →
      (i, σ) ∈ inSet → (i, insert u σ) ∈ inSet := by
    intro i σ u hu hmem; obtain ⟨v, hv, hv0, hlm⟩ := (Finset.mem_filter.mp hmem).2
    set w : Fin r → Λ := b.ExteriorAlgebra {u} • v
    have hw_supp : ∀ (l : Fin r) (τ : Finset (Fin p)),
        (l, τ) ∈ modSupp b w ↔ u ∈ τ ∧ (l, τ.erase u) ∈ modSupp b v := fun l τ ↦ by
      simpa [modSupp, w] using repr_singleton_mul_ne_zero_iff b u (v l) τ
    have hins_supp : (i, insert u σ) ∈ modSupp b w := (hw_supp i (insert u σ)).mpr
      ⟨Finset.mem_insert_self u σ,
        by rw [Finset.erase_insert hu, ← hlm]; exact (leadMon_spec b hv0).1⟩
    have hw0 : w ≠ 0 := fun h0 ↦ by simp [modSupp, h0] at hins_supp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, ⟨M.smul_mem _ hv.1, fun l _ ↦ ?_⟩, hw0, ?_⟩
    · have hmul := SetLike.mul_mem_graded (by
          rw [← extComp_def, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, extComp_natCast_eq_span b 1]
          exact Submodule.subset_span ⟨{u}, Finset.card_singleton u, rfl⟩ :
          b.ExteriorAlgebra {u} ∈ TauCeti.ExteriorAlgebra.integerGrading k V 1)
        (hv.2 l (Set.mem_univ l) : v l ∈ TauCeti.ExteriorAlgebra.integerGrading k V _)
      have : ((insert u σ).card : ℤ) = (σ.card : ℤ) + 1 := by
        rw [Finset.card_insert_of_notMem hu, Nat.cast_add, Nat.cast_one]
      rwa [show 1 + ((σ.card : ℤ) + d i - d l) = ((insert u σ).card : ℤ) + d i - d l by omega]
        at hmul
    · refine potKey_injective p r (le_antisymm ?_ ((leadMon_spec b hw0).2 _ hins_supp))
      generalize hy_eq : leadMon b w hw0 = y; rcases y with ⟨l, τ⟩
      obtain ⟨huτ, hτ_v⟩ := (hw_supp l τ).mp (hy_eq ▸ (leadMon_spec b hw0).1)
      have hle := (leadMon_spec b hv0).2 _ hτ_v; rw [hlm] at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · obtain ⟨rfl, hτe⟩ := Prod.mk.inj (potKey_injective p r heq)
        rw [← hτe, Finset.insert_erase huτ]
      · refine le_of_lt (potKey_lt_iff.mpr ?_)
        rcases potKey_lt_iff.mp hlt with hil | ⟨rfl, hcolex⟩
        · exact Or.inl hil
        · refine Or.inr ⟨rfl, ?_⟩
          rw [revFinset_def, revFinset_def, ← Finset.Colex.toColex_sdiff_lt_toColex_sdiff
              (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem Fin.rev huτ))
              (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem Fin.rev
                (Finset.mem_insert_self u σ))),
            Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
            ← Finset.image_erase Fin.rev_injective, ← Finset.image_erase Fin.rev_injective,
            Finset.erase_insert hu]; exact hcolex
  have hupper : ∀ (i : Fin r) (σ τ : Finset (Fin p)), σ ⊆ τ → (i, σ) ∈ inSet → (i, τ) ∈ inSet := by
    intro i σ τ hsub hσ
    suffices ∀ m : ℕ, ∀ τ', σ ⊆ τ' → (τ' \ σ).card = m → (i, τ') ∈ inSet from this _ τ hsub rfl
    intro m; induction m with
    | zero => intro τ' hsub' hc; rwa [Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.card_eq_zero.mp hc)) hsub']
    | succ m ih =>
      intro τ' hsub' hc; obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (τ' \ σ).card by omega)
      obtain ⟨huτ', huσ⟩ := Finset.mem_sdiff.mp hu
      simpa [Finset.insert_erase huτ'] using hstep i (τ'.erase u) u (Finset.notMem_erase u τ')
        (ih (τ'.erase u) (Finset.subset_erase.mpr ⟨hsub', huσ⟩)
          (by rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hu, hc]; omega))
  let Δ : Fin r → LowerSet (Finset (Fin p)) :=
    fun i ↦ ⟨{σ | (i, σ) ∉ inSet}, fun _ _ hsub hσ hτ ↦ hσ (hupper i _ _ hsub hτ)⟩
  refine ⟨fun i ↦ exteriorFaceIdeal b (Δ i), fun i ↦ isMonomialIdeal_exteriorFaceIdeal b (Δ i), ?_⟩
  rw [← hilbertFuncQuotient_monomialSubmodule b d]; ext j
  rw [hilbertFuncQuotient_apply, hilbertFuncQuotient_apply]; congr 2
  rw [← card_leadSet_eq_finrank b (moduleComp (k := k) d M j)]
  have : Module.Finite k Λ := Module.Finite.of_basis b.ExteriorAlgebra
  rw [show moduleComp (k := k) d (monomialSubmodule fun i ↦ exteriorFaceIdeal b (Δ i)) j =
        Submodule.pi Set.univ fun i ↦ idealComp (k := k) (exteriorFaceIdeal b (Δ i)) (j - d i) by
        ext v; simp [moduleComp_def, monomialSubmodule_def, freeComp_def, idealComp_def,
          extComp_def, forall_and],
    finrank_submodule_pi_univ, Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (fun x _ ↦ Finset.mem_univ x.1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.card_bij (t := Finset.univ.filter fun σ : Finset (Fin p) ↦
        (σ.card : ℤ) + d i = j ∧ (i, σ) ∈ inSet) (fun x _ ↦ x.2)
      (fun ⟨l, σ⟩ hx ↦ by
        obtain ⟨hx_lead, rfl⟩ := Finset.mem_filter.mp hx
        obtain ⟨v, hv, hv0, hlm⟩ := (Finset.mem_filter.mp hx_lead).2
        have hdeg := hhom_deg j v hv.2 (l, σ) (hlm ▸ (leadMon_spec b hv0).1)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hdeg, by dsimp [inSet]; rwa [hdeg]⟩)
      (fun _ hx₁ _ hx₂ hσ ↦
        Prod.ext ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm) hσ)
      (fun σ hσ ↦ let ⟨_, hdeg, hin⟩ := Finset.mem_filter.mp hσ
        ⟨(i, σ), Finset.mem_filter.mpr ⟨by dsimp [inSet] at hin; rwa [hdeg] at hin, rfl⟩, rfl⟩)]
  by_cases h0 : 0 ≤ j - d i
  · set m : ℕ := (j - d i).toNat; have hm : (m : ℤ) = j - d i := Int.toNat_of_nonneg h0
    rw [← hm, finrank_idealComp_exteriorFaceIdeal b (Δ i) m]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin p)).powersetCard m) (p := fun σ ↦ (i, σ) ∈ inSet)
    rw [show ((Finset.univ : Finset (Fin p)).powersetCard m).filter (fun σ ↦ (i, σ) ∈ inSet) =
          Finset.univ.filter (fun σ : Finset (Fin p) ↦ (σ.card : ℤ) + d i = j ∧ (i, σ) ∈ inSet) by
          ext σ; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and, Finset.mem_univ]
          exact ⟨fun ⟨_, _⟩ ↦ ⟨by omega, ‹_›⟩, fun ⟨_, _⟩ ↦ ⟨by omega, ‹_›⟩⟩,
      show ((Finset.univ : Finset (Fin p)).powersetCard m).filter (fun σ ↦ (i, σ) ∉ inSet) =
          (Δ i).facesOfCard m by
          ext σ
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and, LowerSet.mem_facesOfCard, and_comm]
          exact Iff.rfl,
      ← LowerSet.faceCount_def, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      at hsplit; omega
  · rw [show idealComp (k := k) (exteriorFaceIdeal b (Δ i)) (j - d i) = ⊥ by
      rw [idealComp_def, TauCeti.ExteriorAlgebra.integerGrading_of_neg (by omega), inf_bot_eq],
      finrank_bot, Finset.card_eq_zero]; ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hdeg, _⟩; omega

/-! ### Section 3: Lex Ideals and Lex Submodules -/

/-- A monomial ideal $I \subseteq \wedge V$ is lex if its index-reversed order ideal is compressed
(`AramovaHerzogHibi1997` Thm 4.1). -/
def IsLexIdeal (b : Module.Basis (Fin p) k V) (I : IdealΛ) : Prop :=
  IsMonomialIdeal b I ∧ IsCompressed (revOrderIdeal (orderIdealOfIdeal b I))
lemma isLexIdeal_def (b : Module.Basis (Fin p) k V) (I : IdealΛ) : IsLexIdeal b I ↔
    IsMonomialIdeal b I ∧ IsCompressed (revOrderIdeal (orderIdealOfIdeal b I)) := by rfl
theorem isLexIdeal_iff_initSeg (b : Module.Basis (Fin p) k V) (I : IdealΛ) :
    IsLexIdeal b I ↔ IsMonomialIdeal b I ∧
      ∀ (l : ℕ) (σ τ : Finset (Fin p)), σ.card = l → τ.card = l →
        b.ExteriorAlgebra τ ∈ I → toColex (revFinset τ) < toColex (revFinset σ) →
        b.ExteriorAlgebra σ ∈ I := by
  rw [isLexIdeal_def, isCompressed_def]
  refine and_congr_right fun _ ↦ ⟨fun h l σ τ hσ hτ hτI hlt ↦ by_contra fun hσI ↦ ?_,
    fun h l ↦ ⟨fun _ hs ↦ (LowerSet.mem_facesOfCard.mp (Finset.mem_coe.mp hs)).2,
      fun s t hs ⟨hts, htcard⟩ ↦ by
        rw [LowerSet.mem_facesOfCard] at hs ⊢; refine ⟨?_, htcard⟩
        rw [mem_revOrderIdeal_iff, mem_orderIdealOfIdeal_iff]; intro htI
        exact (by simpa using hs.1 : b.ExteriorAlgebra (revFinset s) ∉ I)
          (h l (revFinset s) (revFinset t) (by rw [card_revFinset, hs.2])
            (by rw [card_revFinset, htcard]) htI (by simpa using hts))⟩⟩
  have hmem := (h l).2 (LowerSet.mem_facesOfCard.mpr ⟨by simpa using hσI,
    by rw [card_revFinset, hσ]⟩) ⟨hlt, by rw [card_revFinset, hτ]⟩
  exact (by simpa using (LowerSet.mem_facesOfCard.mp hmem).1 : b.ExteriorAlgebra τ ∉ I) hτI
/-- The canonical lex ideal realizing `s ∈ FSet p`. -/
noncomputable def lexIdealOfFVec (b : Module.Basis (Fin p) k V) (s : ℤ →₀ ℤ) : IdealΛ :=
  exteriorFaceIdeal b (revOrderIdeal (compressedIdeal p s))
lemma lexIdealOfFVec_def (b : Module.Basis (Fin p) k V) (s : ℤ →₀ ℤ) :
    lexIdealOfFVec b s = exteriorFaceIdeal b (revOrderIdeal (compressedIdeal p s)) := by rfl
lemma isLexIdeal_lexIdealOfFVec (b : Module.Basis (Fin p) k V) (s : ℤ →₀ ℤ) :
    IsLexIdeal b (lexIdealOfFVec b s) := by
  rw [isLexIdeal_def, lexIdealOfFVec_def]; refine ⟨isMonomialIdeal_exteriorFaceIdeal b _, ?_⟩
  rw [orderIdealOfIdeal_exteriorFaceIdeal, revOrderIdeal_involutive]
  exact isCompressed_compressedIdeal p s
@[simp] lemma hilbertFuncIdeal_lexIdealOfFVec (b : Module.Basis (Fin p) k V) {s : ℤ →₀ ℤ}
    (hs : s ∈ FSet p) : hilbertFuncIdeal b (lexIdealOfFVec b s) = s := by
  rw [hilbertFuncIdeal_eq_fVec b (isLexIdeal_lexIdealOfFVec b s).1, lexIdealOfFVec_def,
    orderIdealOfIdeal_exteriorFaceIdeal, fVec_revOrderIdeal, fVec_compressedIdeal hs]
/-- **Aramova–Herzog–Hibi Theorem 4.1 (`thm-chaining` step (b))**: lex ideals biject with
`FSet p`. -/
theorem existsUnique_lexIdeal_of_mem_FSet (b : Module.Basis (Fin p) k V) {s : ℤ →₀ ℤ}
    (hs : s ∈ FSet p) : ∃! I : IdealΛ, IsLexIdeal b I ∧ hilbertFuncIdeal b I = s := by
  refine ⟨lexIdealOfFVec b s, ⟨isLexIdeal_lexIdealOfFVec b s,
    hilbertFuncIdeal_lexIdealOfFVec b hs⟩, fun I ⟨hI, hhf⟩ ↦ ?_⟩
  have hf : fVec (revOrderIdeal (orderIdealOfIdeal b I)) = fVec (compressedIdeal p s) := by
    rw [fVec_revOrderIdeal, ← hilbertFuncIdeal_eq_fVec b hI.1, hhf, fVec_compressedIdeal hs]
  rw [← exteriorFaceIdeal_orderIdealOfIdeal b hI.1, lexIdealOfFVec_def,
    ← revOrderIdeal_involutive (orderIdealOfIdeal b I),
    eq_of_isCompressed_of_fVec_eq hI.2 (isCompressed_compressedIdeal p s) hf]
/-- **Amata–Crupi Definition 2.6** of a lex submodule: degreewise POT-lex initial segments. -/
def IsLexSubmoduleDef26 (b : Module.Basis (Fin p) k V) {r : ℕ} (d : Fin r → ℤ)
    (I : Fin r → IdealΛ) : Prop :=
  (∀ i, IsMonomialIdeal b (I i)) ∧ ∀ (j : ℤ) (i₁ i₂ : Fin r) (σ₁ σ₂ : Finset (Fin p)),
    (σ₁.card : ℤ) + d i₁ = j → (σ₂.card : ℤ) + d i₂ = j →
    b.ExteriorAlgebra σ₂ ∈ I i₂ → potKey (i₂, σ₂) < potKey (i₁, σ₁) →
    b.ExteriorAlgebra σ₁ ∈ I i₁
lemma isLexSubmoduleDef26_def (b : Module.Basis (Fin p) k V) {r : ℕ} (d : Fin r → ℤ)
    (I : Fin r → IdealΛ) :
    IsLexSubmoduleDef26 b d I ↔ (∀ i, IsMonomialIdeal b (I i)) ∧
      ∀ (j : ℤ) (i₁ i₂ : Fin r) (σ₁ σ₂ : Finset (Fin p)),
        (σ₁.card : ℤ) + d i₁ = j → (σ₂.card : ℤ) + d i₂ = j →
        b.ExteriorAlgebra σ₂ ∈ I i₂ → potKey (i₂, σ₂) < potKey (i₁, σ₁) →
        b.ExteriorAlgebra σ₁ ∈ I i₁ := by rfl
/-- **Amata–Crupi Definition 2.7** of a lex submodule: componentwise lex ideals with
$\mathfrak{m}^{\mathrm{indeg}(I_{i+1}) + d_{i+1} - d_i} \subseteq I_i$. -/
def IsLexSubmoduleDef27 (b : Module.Basis (Fin p) k V) {r : ℕ} (d : Fin r → ℤ)
    (I : Fin r → IdealΛ) : Prop :=
  (∀ i, IsLexIdeal b (I i)) ∧ ∀ (i : Fin r) (h : i.val + 1 < r),
    maxIdealPow b (((indegIdeal (k :=
      k) (I ⟨i.val + 1, h⟩) : ℤ) + (d ⟨i.val + 1, h⟩ - d i)).toNat) ≤
      (I i).restrictScalars k
lemma isLexSubmoduleDef27_def (b : Module.Basis (Fin p) k V) {r : ℕ} (d : Fin r → ℤ)
    (I : Fin r → IdealΛ) :
    IsLexSubmoduleDef27 b d I ↔ (∀ i, IsLexIdeal b (I i)) ∧ ∀ (i : Fin r) (h : i.val + 1 < r),
      maxIdealPow b (((indegIdeal (k :=
        k) (I ⟨i.val + 1, h⟩) : ℤ) + (d ⟨i.val + 1, h⟩ - d i)).toNat) ≤
        (I i).restrictScalars k := by rfl
/-- Under `Monotone d`, Amata–Crupi Definition 2.7 is equivalent to componentwise lex ideals
satisfying `IsChainedGen` (`thm-chaining` step (c)). -/
theorem isLexSubmoduleDef27_iff_isChainedGen (b : Module.Basis (Fin p) k V) {r : ℕ}
    {d : Fin r → ℤ} (hd : Monotone d) (I : Fin r → IdealΛ) :
    IsLexSubmoduleDef27 b d I ↔
      (∀ i, IsLexIdeal b (I i)) ∧ IsChainedGen p d (fun i ↦ hilbertFuncIdeal b (I i)) := by
  rw [isLexSubmoduleDef27_def, isChainedGen_iff_gap]
  refine and_congr_right fun hlex ↦ forall₂_congr fun i h ↦ ?_
  have hmono : d i ≤ d ⟨i.val + 1, h⟩ := hd (Fin.le_iff_val_le_val.mpr (Nat.le_succ i.val))
  rw [maxIdealPow_le_iff_topStat_lt b (hlex i).1, indegIdeal_eq_indegStat b (I ⟨i.val + 1, h⟩),
    Int.toNat_of_nonneg (by omega)]
/-- **Equivalence of Amata–Crupi Definitions 2.6 and 2.7** under `Monotone d`. -/
theorem isLexSubmoduleDef26_iff_def27 (b : Module.Basis (Fin p) k V) {r : ℕ}
    {d : Fin r → ℤ} (hd : Monotone d) (I : Fin r → IdealΛ) :
    IsLexSubmoduleDef26 b d I ↔ IsLexSubmoduleDef27 b d I := by
  refine ⟨fun h26 ↦ ?_, fun h27 ↦ ?_⟩
  · obtain ⟨hmon, hpot⟩ := (isLexSubmoduleDef26_def b d I).mp h26; rw [isLexSubmoduleDef27_def]
    refine ⟨fun i ↦ (isLexIdeal_iff_initSeg b (I i)).mpr ⟨hmon i, fun l σ τ hσ hτ hτI hlt ↦
        hpot ((l : ℤ) + d i) i i σ τ (by omega) (by omega) hτI
          (potKey_lt_iff.mpr (Or.inr ⟨rfl, hlt⟩))⟩, fun i h ↦ ?_⟩
    set i' : Fin r := ⟨i.val + 1, h⟩; have hii' : i < i' := Fin.lt_def.mpr (Nat.lt_succ_self i.val)
    have hdi : d i ≤ d i' := hd hii'.le; set ρ : ℕ := indegIdeal (k := k) (I i')
    set t : ℕ := ((ρ : ℤ) + (d i' - d i)).toNat
    have ht_eq : (t : ℤ) = (ρ : ℤ) + (d i' - d i) := Int.toNat_of_nonneg (by omega)
    rw [maxIdealPow_def, Submodule.span_le]; rintro _ ⟨σ, hσ, rfl⟩; have htle : t ≤ σ.card := hσ
    by_cases hρp : ρ ≤ p
    · have hlt_ρ := ((indegStat_eq_iff hρp).mp (indegIdeal_eq_indegStat b (I i')).symm).2
      have hne_all : ∃ τ : Finset (Fin p), τ.card = ρ ∧ b.ExteriorAlgebra τ ∈ I i' := by
        by_contra hnone; push Not at hnone
        rw [hilbertFuncIdeal_eq_fVec b (hmon i'), fVec_apply_natCast, LowerSet.faceCount_def,
          show (orderIdealOfIdeal b (I i')).facesOfCard ρ =
              (Finset.univ : Finset (Fin p)).powersetCard ρ by
            ext τ; simp only [LowerSet.mem_facesOfCard, mem_orderIdealOfIdeal_iff,
              Finset.mem_powersetCard, Finset.subset_univ, true_and]
            exact ⟨fun h ↦ h.2, fun hc ↦ ⟨hnone τ hc, hc⟩⟩,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hlt_ρ
        exact lt_irrefl _ hlt_ρ
      obtain ⟨τ, hτcard, hτI⟩ := hne_all
      obtain ⟨σ₀, hσ₀_sub, hσ₀_card⟩ := Finset.exists_subset_card_eq htle
      exact ExteriorAlgebra.basis_mem_of_subset_of_mem b hσ₀_sub (hpot ((ρ : ℤ) + d i') i i' σ₀ τ
        (by omega) (by omega) hτI (potKey_lt_iff.mpr (Or.inl hii')))
    · have : σ.card ≤ p := by simpa using Finset.card_le_univ σ
      omega
  · obtain ⟨hlex, hchain⟩ := (isLexSubmoduleDef27_iff_isChainedGen b hd I).mp h27
    rw [isLexSubmoduleDef26_def]
    refine ⟨fun i ↦ (hlex i).1, fun j i₁ i₂ σ₁ σ₂ hdeg₁ hdeg₂ hσ₂I hpot ↦ ?_⟩
    rcases potKey_lt_iff.mp hpot with hi12 | ⟨rfl, hcolex⟩
    · let s : Fin r → (ℤ →₀ ℤ) := fun i ↦ hilbertFuncIdeal b (I i)
      let ι : Fin r → ℤ := fun a ↦ (indegStat p (s a) : ℤ) + d a
      have hι_mono : ∀ {a c : Fin r}, a.val ≤ c.val → ι a ≤ ι c := fun {a c} hac ↦ by
        induction hc : c.val generalizing c with
        | zero => exact (Fin.ext (by omega) : a = c) ▸ le_rfl
        | succ m ih =>
          rcases eq_or_lt_of_le hac with heq | hlt; · exact (Fin.ext heq : a = c) ▸ le_rfl
          · have hm1 : m + 1 < r := by omega
            have h1 := indegStat_le_topStat_add_one
              (hilbertFuncIdeal_mem_FSet b (hlex ⟨m, by omega⟩).1)
            have h2 := (isChainedGen_def p d s).mp hchain ⟨m, by omega⟩ hm1
            exact (ih (c := ⟨m, by omega⟩) (by dsimp; omega) rfl).trans
              ((Fin.ext hc.symm : (⟨m + 1, hm1⟩ : Fin r) = c) ▸
                (show ι ⟨m, by omega⟩ ≤ ι ⟨m + 1, hm1⟩ by dsimp only [ι, s] at h2 ⊢; omega))
      have hσ₂_ge : indegStat p (s i₂) ≤ σ₂.card := by
        have hσ₂_le : σ₂.card ≤ p := by simpa using Finset.card_le_univ σ₂
        have hcard := Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun τ hτ ↦
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ τ,
            (LowerSet.mem_facesOfCard.mp hτ).2⟩).mpr
          ⟨σ₂, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ σ₂, rfl⟩, fun hm ↦
            (mem_orderIdealOfIdeal_iff b (I i₂) σ₂).mp (LowerSet.mem_facesOfCard.mp hm).1 hσ₂I⟩
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcard
        have hlt_s₂ : s i₂ (σ₂.card : ℤ) < (p.choose σ₂.card : ℤ) := by
          rw [show s i₂ = fVec (orderIdealOfIdeal b (I i₂)) from
            hilbertFuncIdeal_eq_fVec b (hlex i₂).1, fVec_apply_natCast, LowerSet.faceCount_def]
          exact_mod_cast hcard
        by_contra hgt
        have := (lt_indegStat_iff hσ₂_le).mp (Nat.lt_of_not_ge hgt) σ₂.card le_rfl; omega
      have hi1_succ : i₁.val + 1 < r := by have := Fin.lt_def.mp hi12; omega
      have h1 := (isChainedGen_def p d s).mp hchain i₁ hi1_succ
      have h2 := hι_mono (a := ⟨i₁.val + 1, hi1_succ⟩) (c := i₂) (Fin.lt_def.mp hi12)
      dsimp only [ι, s] at h1 h2 hσ₂_ge
      exact (maxIdealPow_le_iff_topStat_lt b (hlex i₁).1 (t := σ₁.card)).mpr (by omega)
        ((mem_maxIdealPow_basis_iff b σ₁.card σ₁).mpr le_rfl)
    · exact ((isLexIdeal_iff_initSeg b (I i₁)).mp (hlex i₁)).2 σ₂.card σ₁ σ₂
        (by omega) rfl hσ₂I hcolex

end ExteriorModulesSetup

/-! ### Section 4: Water-Filling Realizes `FSet`, Chaining, and Lex Submodules -/

section WaterFillingAndLexExistence

private lemma filter_ge_eq_insert_local {r : ℕ} (i : Fin r) :
    Finset.univ.filter (fun k : Fin r ↦ i.val ≤ k.val) =
      insert i (Finset.univ.filter (fun k : Fin r ↦ i.val + 1 ≤ k.val)) := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega
private lemma le_binomZ_of_mem_FSet {p : ℕ} {s : ℤ →₀ ℤ} (hs : s ∈ FSet p) (m : ℤ) :
    s m ≤ binomZ p m := by
  have hbox := isInBinomialBox_of_mem_FSet hs
  by_cases hm : 0 ≤ m ∧ m ≤ (p : ℤ)
  · rw [← Int.toNat_of_nonneg hm.1, binomZ_natCast]; exact le_choose_of_isInBinomialBox hbox _
  · rw [((isInBinomialBox_def p _).mp hbox).1 _ (by omega)]; exact binomZ_nonneg p _
/-- For every `x ∈ FFSet p d`, the water-filling tuple `waterFillPhi p d x` sums back to `x`. -/
theorem sumsetMap_waterFillPhi {p r : ℕ} {d : Fin r → ℤ} {x : ℤ →₀ ℤ} (hx : x ∈ FFSet p d) :
    sumsetMap d (waterFillPhi p d x) = x := by
  obtain ⟨s, hs, rfl⟩ := mem_FFSet_iff.mp hx; ext j; rw [sumsetMap_apply]
  have htele : ∀ (g : ℕ → ℤ) (m : ℕ), ∑ i : Fin m, (g (i.val + 1) - g i.val) = g m - g 0 := by
    intro g m; induction m with
    | zero => simp
    | succ m ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; omega
  rw [show ∑ i : Fin r, waterFillPhi p d (sumsetMap d s) i (j - d i) =
        ∑ i : Fin r, (waterFillQ p d (sumsetMap d s) (i.val + 1) j -
          waterFillQ p d (sumsetMap d s) i.val j) from
      Finset.sum_congr rfl fun i _ ↦ by rw [waterFillPhi_apply, sub_add_cancel],
    htele (fun m ↦ waterFillQ p d (sumsetMap d s) m j) r]
  have hnn : 0 ≤ sumsetMap d s j := sumsetMap_apply d s j ▸ Finset.sum_nonneg fun i _ ↦
    nonneg_of_isInBinomialBox (isInBinomialBox_of_mem_FSet (hs i)) _
  have hle : sumsetMap d s j ≤ ∑ i : Fin r, binomZ p (j - d i) := sumsetMap_apply d s j ▸
    Finset.sum_le_sum fun i _ ↦ le_binomZ_of_mem_FSet (hs i) (j - d i)
  rw [waterFillQ_def, waterFillQ_def,
    show Finset.univ.filter (fun k : Fin r ↦ r ≤ k.val) = ∅ from by ext; simp,
    show Finset.univ.filter (fun k : Fin r ↦ 0 ≤ k.val) = Finset.univ from by ext; simp,
    Finset.sum_empty, sub_zero, max_eq_right hnn, max_eq_left (by omega), sub_zero]
private lemma waterFillPhi_toNat_eq_min (p : ℕ) {r : ℕ} (d : Fin r → ℤ) {x : ℤ →₀ ℤ}
    (i : Fin r) (m : ℤ) (hx : 0 ≤ x (m + d i)) :
    (waterFillPhi p d x i m).toNat = min (binomZ p m).toNat ((x (m + d i)).toNat -
      ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ i.val + 1 ≤ k.val),
        (binomZ p (m + d i - d k)).toNat) := by
  rw [waterFillPhi_apply, waterFillQ_def, waterFillQ_def, filter_ge_eq_insert_local i,
    Finset.sum_insert (by simp), add_sub_cancel_right]
  have hcast : ((∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ i.val + 1 ≤ k.val),
        (binomZ p (m + d i - d k)).toNat : ℕ) : ℤ) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ i.val + 1 ≤ k.val), binomZ p (m + d i - d k) := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Int.toNat_of_nonneg (binomZ_nonneg p _)
  have := binomZ_nonneg p m; omega
/-- **Kruskal–Katona water-filling theorem**: for sorted `d` and any `x ∈ FFSet p d`, every
component of `waterFillPhi p d x` belongs to `FSet p` (via `kkShadow_sum_greedy_le`). -/
theorem waterFillPhi_mem_FSet {p r : ℕ} {d : Fin r → ℤ} (hd : Monotone d)
    {x : ℤ →₀ ℤ} (hx : x ∈ FFSet p d) (i : Fin r) : waterFillPhi p d x i ∈ FSet p := by
  classical
  obtain ⟨s, hs, rfl⟩ := mem_FFSet_iff.mp hx
  set x0 : ℤ →₀ ℤ := sumsetMap d s; let t : Fin r → (ℤ →₀ ℤ) := waterFillPhi p d x0
  rw [mem_FSet_iff_kkShadow]; refine ⟨waterFillPhi_isInBinomialBox p d x0 i, fun l hl hlp ↦ ?_⟩
  set j : ℤ := (l : ℤ) + d i
  have hsum_nat : ∀ j' : ℤ,
      ∑ a : Fin r, (s a.rev (j' - d a.rev)).toNat = (x0 j').toNat ∧ 0 ≤ x0 j' := fun j' ↦ by
    have hnn : 0 ≤ x0 j' := sumsetMap_apply d s j' ▸ Finset.sum_nonneg fun q _ ↦
      nonneg_of_isInBinomialBox (isInBinomialBox_of_mem_FSet (hs q)) _
    have hrev := Fintype.sum_equiv Fin.revPerm (fun a : Fin r ↦ (s a.rev (j' - d a.rev)).toNat)
      (fun q : Fin r ↦ (s q (j' - d q)).toNat) fun _ ↦ rfl
    have hcast : ((∑ q : Fin r, (s q (j' - d q)).toNat : ℕ) : ℤ) = x0 j' := by
      rw [Nat.cast_sum, sumsetMap_apply]; exact Finset.sum_congr rfl fun q _ ↦
        Int.toNat_of_nonneg (nonneg_of_isInBinomialBox (isInBinomialBox_of_mem_FSet (hs q)) _)
    exact ⟨by omega, hnn⟩
  by_cases ht0 : (t i (l : ℤ)).toNat = 0
  · change (kkShadow l (t i (l : ℤ)).toNat : ℤ) ≤ t i ((l - 1 : ℕ) : ℤ)
    rw [ht0, kkShadow_zero_right, Nat.cast_zero]
    exact nonneg_of_isInBinomialBox (waterFillPhi_isInBinomialBox p d x0 i) _
  · set R : Finset (Fin r) :=
      Finset.univ.filter fun a : Fin r ↦ 0 ≤ j - d a.rev ∧ j - d a.rev ≤ (p : ℤ)
    let e : Fin R.card ↪o Fin r := R.orderEmbOfFin rfl
    let lv : Fin R.card → ℕ := fun u ↦ (j - d (e u).rev).toNat
    let cv : Fin R.card → ℕ := fun u ↦ (s (e u).rev (j - d (e u).rev)).toNat
    have he_mem : ∀ u, e u ∈ R := Finset.orderEmbOfFin_mem R rfl
    have he_surj : ∀ {a}, a ∈ R → ∃ u, e u = a := fun ha ↦
      (Finset.range_orderEmbOfFin R rfl ▸ ha : _ ∈ Set.range (R.orderEmbOfFin rfl))
    have hsum_e : ∀ f : Fin r → ℕ, ∑ u : Fin R.card, f (e u) = ∑ a ∈ R, f a := fun f ↦
      Finset.sum_bij (fun u _ ↦ e u) (fun u _ ↦ he_mem u) (fun _ _ _ _ h ↦ e.injective h)
        (fun _ ha ↦ let ⟨u, hu⟩ := he_surj ha; ⟨u, Finset.mem_univ u, hu⟩) (fun _ _ ↦ rfl)
    have hlv_eq : ∀ u, (lv u : ℤ) = j - d (e u).rev := fun u ↦
      Int.toNat_of_nonneg (Finset.mem_filter.mp (he_mem u)).2.1
    have hlv_le : ∀ u, lv u ≤ p := fun u ↦ by
      have := (Finset.mem_filter.mp (he_mem u)).2.2; have := hlv_eq u; omega
    have hlv_mono : Monotone lv := fun u₁ u₂ hu ↦ by
      have he := Fin.le_iff_val_le_val.mp (e.monotone hu)
      have := hd (Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_rev]; omega) :
        (e u₂).rev ≤ (e u₁).rev); have := hlv_eq u₁; have := hlv_eq u₂; omega
    have hcv_le : ∀ u, cv u ≤ p.choose (lv u) := fun u ↦ by
      have hbox := isInBinomialBox_of_mem_FSet (hs (e u).rev)
      have := le_choose_of_isInBinomialBox hbox (lv u)
      have := nonneg_of_isInBinomialBox hbox (lv u : ℤ); dsimp only [cv]; rw [← hlv_eq u]; omega
    have hsum_cv : ∑ u : Fin R.card, cv u = (x0 j).toNat := by
      rw [hsum_e (fun a ↦ (s a.rev (j - d a.rev)).toNat), Finset.sum_subset (Finset.subset_univ R)
        (fun a _ haR ↦ by
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at haR
          simp [((isInBinomialBox_def p _).mp (isInBinomialBox_of_mem_FSet (hs a.rev))).1
            (j - d a.rev) (by omega)]), (hsum_nat j).1]
    have hR_lt_eq : ∀ (u : Fin R.card) (δ : ℤ) (_ : 0 ≤ δ),
        ∑ v ∈ Finset.univ.filter (· < u), (binomZ p ((j - δ) - d (e v).rev)).toNat =
          ∑ q ∈ Finset.univ.filter (fun q : Fin r ↦ (e u).rev.val + 1 ≤ q.val),
            (binomZ p ((j - δ) - d q)).toNat := fun u δ hδ ↦ by
      rw [Finset.sum_bij (t := R.filter (· < e u))
          (g := fun a ↦ (binomZ p ((j - δ) - d a.rev)).toNat) (fun v _ ↦ e v)
          (fun v hv ↦ Finset.mem_filter.mpr ⟨he_mem v, e.lt_iff_lt.mpr (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ _ _ h ↦ e.injective h)
          (fun _ ha ↦ let ⟨haR, halt⟩ := Finset.mem_filter.mp ha; let ⟨v, hv⟩ := he_surj haR
            ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, e.lt_iff_lt.mp (hv.symm ▸ halt)⟩, hv⟩)
          (fun _ _ ↦ rfl),
        Finset.sum_subset (fun a ha ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩) (fun a ha haR ↦ by
          have hlt := Fin.lt_def.mp (Finset.mem_filter.mp ha).2
          have := hd (Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_rev]; omega) :
            (e u).rev ≤ a.rev)
          have := (Finset.mem_filter.mp (he_mem u)).2.2
          rw [binomZ_of_neg p (by by_contra h0; exact haR (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, by omega, by omega⟩,
              (Finset.mem_filter.mp ha).2⟩))]; rfl)]
      exact Finset.sum_bij (fun a _ ↦ a.rev) (fun a ha ↦ by
          have := Fin.lt_def.mp (Finset.mem_filter.mp ha).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]; omega)
        (fun _ _ _ _ h ↦ Fin.rev_injective h)
        (fun q hq ↦ ⟨q.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by
          have := (Finset.mem_filter.mp hq).2; simp only [Fin.val_rev] at this ⊢; omega)⟩,
          Fin.rev_rev q⟩) (fun _ _ ↦ rfl)
    have hgreedy_eq : ∀ u : Fin R.card, greedyFill (fun v ↦ p.choose (lv v)) (∑ v, cv v) u =
        (t (e u).rev (j - d (e u).rev)).toNat := fun u ↦ by
      rw [greedyFill_def, hsum_cv,
        show ∑ v ∈ Finset.univ.filter (· < u), p.choose (lv v) =
            ∑ v ∈ Finset.univ.filter (· < u), (binomZ p ((j - 0) - d (e v).rev)).toNat from
          Finset.sum_congr rfl fun v _ ↦ by
            rw [sub_zero, ← hlv_eq v, binomZ_natCast, Int.toNat_natCast], hR_lt_eq u 0 le_rfl]
      have hwm := waterFillPhi_toNat_eq_min p d (x := x0) (e u).rev (j - d (e u).rev)
        (by simpa [sub_add_cancel] using (hsum_nat j).2)
      simp only [sub_add_cancel, sub_zero] at hwm ⊢
      rw [hwm, ← hlv_eq u, binomZ_natCast, Int.toNat_natCast]
    have htotal : ∑ u : Fin R.card, kkShadow (lv u) (t (e u).rev (j - d (e u).rev)).toNat ≤
        (x0 (j - 1)).toNat := by
      have hkk_m := kkShadow_sum_greedy_le hlv_mono hlv_le hcv_le; simp_rw [hgreedy_eq] at hkk_m
      refine (hkk_m.trans (Finset.sum_le_sum fun u _ ↦ ?_)).trans (by
        rw [hsum_e (fun a ↦ (s a.rev ((j - 1) - d a.rev)).toNat)]
        exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans (hsum_nat _).1.le)
      rcases Nat.eq_zero_or_pos (lv u) with h0 | hpos
      · rw [h0, kkShadow_zero_left]; exact Nat.zero_le _
      · have hkk := (mem_FSet_iff_kkShadow.mp (hs (e u).rev)).2 (lv u) hpos (hlv_le u)
        have hsub : ((lv u - 1 : ℕ) : ℤ) = (j - 1) - d (e u).rev := by have := hlv_eq u; omega
        have := nonneg_of_isInBinomialBox (isInBinomialBox_of_mem_FSet (hs (e u).rev))
          ((j - 1) - d (e u).rev); dsimp only [cv]; rw [← hlv_eq u]; rw [hsub] at hkk; omega
    obtain ⟨u₀, hu₀⟩ := he_surj (Finset.mem_filter.mpr
      ⟨Finset.mem_univ i.rev, by simp [j], by simp [j, hlp]⟩)
    have hu₀_rev : (e u₀).rev = i := by rw [hu₀, Fin.rev_rev]
    have hlu₀ : lv u₀ = l := by have := hlv_eq u₀; rw [hu₀_rev] at this; omega
    have hu₀_pos : 0 < greedyFill (fun v ↦ p.choose (lv v)) (∑ v, cv v) u₀ := by
      rw [hgreedy_eq u₀, hu₀_rev, show j - d i = (l : ℤ) by omega]; omega
    have hprev_sh : ∑ v ∈ Finset.univ.filter (· < u₀),
        kkShadow (lv v) (t (e v).rev (j - d (e v).rev)).toNat =
        ∑ q ∈ Finset.univ.filter (fun q : Fin r ↦ i.val + 1 ≤ q.val),
          (binomZ p ((j - 1) - d q)).toNat := by
      rw [Finset.sum_congr rfl fun v hv ↦ ?_, hR_lt_eq u₀ 1 (by omega), hu₀_rev]
      have hvu := (Finset.mem_filter.mp hv).2
      have hfill : (t (e v).rev (j - d (e v).rev)).toNat = p.choose (lv v) := by
        rw [← hgreedy_eq v, greedyFill_def]; rw [greedyFill_def] at hu₀_pos
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (show insert v (Finset.univ.filter
          (· < v)) ⊆ Finset.univ.filter (· < u₀) from fun w hw ↦ by
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact hw.elim (fun h ↦ h ▸ hvu) (fun h ↦ lt_trans h hvu))
          (f := fun w ↦ p.choose (lv w)) (fun _ _ _ ↦ Nat.zero_le _)
        rw [Finset.sum_insert (by simp)] at hle; omega
      rw [hfill]; rcases Nat.eq_zero_or_pos (lv v) with h0 | hpos
      · rw [h0, kkShadow_zero_left, binomZ_of_neg p (by have := hlv_eq v; omega)]; rfl
      · rw [kkShadow_choose hpos (hlv_le v),
          ← show ((lv v - 1 : ℕ) : ℤ) = (j - 1) - d (e v).rev by have := hlv_eq v; omega,
          binomZ_natCast, Int.toNat_natCast]
    have hsplit_le := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (insert u₀ (Finset.univ.filter (· < u₀))))
      (f := fun u ↦ kkShadow (lv u) (t (e u).rev (j - d (e u).rev)).toNat)
      (fun _ _ _ ↦ Nat.zero_le _)
    rw [Finset.sum_insert (by simp), hprev_sh, hlu₀, hu₀_rev, show j - d i = (l : ℤ) by omega]
      at hsplit_le
    have hbox := waterFillPhi_isInBinomialBox p d x0 i
    have h1 : t i (l : ℤ) ≤ (p.choose l : ℤ) := le_choose_of_isInBinomialBox hbox l
    have h2 : 0 ≤ t i (l : ℤ) := nonneg_of_isInBinomialBox hbox (l : ℤ)
    have hkk_b2 := (kkShadow_mono (l := l) (by omega : (t i (l : ℤ)).toNat ≤ p.choose l)).trans_eq
      (kkShadow_choose hl hlp)
    have hdeg : ((l - 1 : ℕ) : ℤ) + d i = j - 1 := by omega
    have hwm := waterFillPhi_toNat_eq_min p d (x := x0) i ((l - 1 : ℕ) : ℤ)
      (hdeg.symm ▸ (hsum_nat (j - 1)).2)
    rw [hdeg, binomZ_natCast, Int.toNat_natCast] at hwm
    have ht_nn : 0 ≤ t i ((l - 1 : ℕ) : ℤ) := nonneg_of_isInBinomialBox hbox ((l - 1 : ℕ) : ℤ)
    have hnat_le : kkShadow l (t i (l : ℤ)).toNat ≤ (t i ((l - 1 : ℕ) : ℤ)).toNat :=
      hwm.symm ▸ le_min hkk_b2 (by omega)
    change (kkShadow l (t i (l : ℤ)).toNat : ℤ) ≤ t i ((l - 1 : ℕ) : ℤ); omega
/-- For sorted `d` and any `x ∈ FFSet p d`, `waterFillPhi p d x` is a chained tuple. -/
theorem isChainedGen_waterFillPhi {p r : ℕ} {d : Fin r → ℤ} (hd : Monotone d)
    {x : ℤ →₀ ℤ} (hx : x ∈ FFSet p d) : IsChainedGen p d (waterFillPhi p d x) := by
  rw [isChainedGen_def]; intro i h; set i' : Fin r := ⟨i.val + 1, h⟩
  have hti := waterFillPhi_mem_FSet hd hx i; have hti' := waterFillPhi_mem_FSet hd hx i'
  have hdi : d i ≤ d i' := hd (Fin.le_iff_val_le_val.mpr (Nat.le_succ i.val))
  by_cases hneg : topStat (waterFillPhi p d x i) = -1; · rw [hneg]; omega
  · have htop_nn : 0 ≤ topStat (waterFillPhi p d x i) := by
      have := neg_one_le_topStat (waterFillPhi p d x i); omega
    have htop_le : topStat (waterFillPhi p d x i) ≤ (p : ℤ) := topStat_le_of_mem_FSet hti
    set m : ℤ := topStat (waterFillPhi p d x i); set j : ℤ := m + d i
    by_cases hjd : j < d i'; · omega
    · set m' : ℕ := (j - d i').toNat
      have hm'_eq : (m' : ℤ) = j - d i' := Int.toNat_of_nonneg (by omega)
      have hpos_ti : 0 < waterFillPhi p d x i m := ((topStat_eq_iff htop_nn).mp rfl).1
      rw [waterFillPhi_apply, waterFillQ_def, waterFillQ_def] at hpos_ti
      have harg_pos : 0 < x j - ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ i'.val ≤ k.val),
          binomZ p (j - d k) := by
        change 0 < max 0 (x j - ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ i'.val ≤ k.val),
          binomZ p (j - d k)) - max 0 (x j - ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦
            i.val ≤ k.val), binomZ p (j - d k)) at hpos_ti; omega
      have hti'_full : waterFillPhi p d x i' (m' : ℤ) = (p.choose m' : ℤ) := by
        rw [waterFillPhi_apply, show (m' : ℤ) + d i' = j by omega, waterFillQ_def, waterFillQ_def,
          max_eq_right (le_of_lt harg_pos)]
        rw [filter_ge_eq_insert_local i', Finset.sum_insert (by simp)] at harg_pos ⊢
        have := binomZ_nonneg p (j - d i')
        rw [max_eq_right (by omega), ← hm'_eq, binomZ_natCast]; omega
      obtain ⟨Δ, hΔ⟩ := mem_FSet_iff.mp hti'
      have hfaces : Δ.facesOfCard m' = (Finset.univ : Finset (Fin p)).powersetCard m' :=
        Finset.eq_of_subset_of_card_le (fun σ hσ ↦ Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ σ, (LowerSet.mem_facesOfCard.mp hσ).2⟩) (by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              ← LowerSet.faceCount_def]
            have := hti'_full; rw [← hΔ, fVec_apply_natCast] at this; exact_mod_cast this.symm.le)
      have hlt : m' < indegStat p (waterFillPhi p d x i') := by
        rw [← hΔ, lt_indegStat_iff (by omega)]; intro k hk; rw [fVec_apply_natCast]
        have hfk : Δ.facesOfCard k = (Finset.univ : Finset (Fin p)).powersetCard k := by
          ext τ; simp only [LowerSet.mem_facesOfCard, Finset.mem_powersetCard, Finset.subset_univ,
            true_and]; refine ⟨fun h ↦ h.2, fun hc ↦ ⟨?_, hc⟩⟩
          obtain ⟨ρ, hρ_sub, hρ_c⟩ := Finset.exists_subset_card_eq
            (show m' - k ≤ (Finset.univ \ τ).card by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ τ), Finset.card_univ,
                Fintype.card_fin, hc]; omega)
          exact Δ.lower Finset.subset_union_left (LowerSet.mem_facesOfCard.mp (hfaces.symm ▸
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
              rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
                (Finset.mem_sdiff.mp (hρ_sub h2)).2 h1), hc, hρ_c]; omega⟩)).1
        rw [LowerSet.faceCount_def, hfk, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]
      omega

section LexSubmoduleExistence
variable {p : ℕ} {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
local notation "IdealΛ" => Submodule (ExteriorAlgebra k V) (ExteriorAlgebra k V)
private lemma hilbertFuncIdeal_eq_waterFillPhi_of_isLex (b : Module.Basis (Fin p) k V) {r : ℕ}
    {d : Fin r → ℤ} (hd : Monotone d) {L : Fin r → IdealΛ} (hL : IsLexSubmoduleDef26 b d L)
    (i : Fin r) : hilbertFuncIdeal b (L i) = waterFillPhi p d (hilbertFuncModule b d L) i := by
  obtain ⟨hlex, hchain⟩ :=
    (isLexSubmoduleDef27_iff_isChainedGen b hd L).mp ((isLexSubmoduleDef26_iff_def27 b hd L).mp hL)
  have hphi := waterFillPhi_sumsetMap_of_isChained
    (fun q ↦ isInBinomialBox_of_mem_FSet (hilbertFuncIdeal_mem_FSet b (hlex q).1))
    (fun q ↦ indegStat_le_topStat_add_one (hilbertFuncIdeal_mem_FSet b (hlex q).1)) hchain
  rw [← hilbertFuncModule_eq_sumsetMap] at hphi; exact (congrFun hphi i).symm
/-- **Amata–Crupi Theorem 4.2 (a) $\Leftrightarrow$ (c)** on `FFSet p d`: for sorted `d` and every
`x ∈ FFSet p d`, there is a unique lex submodule `L` of `F` with `hilbertFuncModule b d L = x`. -/
theorem existsUnique_lexSubmodule_of_mem_FFSet (b : Module.Basis (Fin p) k V) {r : ℕ}
    {d : Fin r → ℤ} (hd : Monotone d) {x : ℤ →₀ ℤ} (hx : x ∈ FFSet p d) :
    ∃! L : Fin r → IdealΛ, IsLexSubmoduleDef26 b d L ∧ hilbertFuncModule b d L = x := by
  let t := waterFillPhi p d x; have htF : ∀ i, t i ∈ FSet p := waterFillPhi_mem_FSet hd hx
  let L := fun i ↦ lexIdealOfFVec b (t i)
  have hL_hf : ∀ i, hilbertFuncIdeal b (L i) = t i := fun i ↦
    hilbertFuncIdeal_lexIdealOfFVec b (htF i)
  refine ⟨L, ⟨(isLexSubmoduleDef26_iff_def27 b hd L).mpr <|
      (isLexSubmoduleDef27_iff_isChainedGen b hd L).mpr ⟨fun i ↦ isLexIdeal_lexIdealOfFVec b (t i),
        by simpa only [hL_hf] using isChainedGen_waterFillPhi hd hx⟩,
      by rw [hilbertFuncModule_eq_sumsetMap]; simpa only [hL_hf] using sumsetMap_waterFillPhi hx⟩,
    fun L' ⟨hL'_26, hL'_sum⟩ ↦ funext fun i ↦ (existsUnique_lexIdeal_of_mem_FSet b (htF i)).unique
      ⟨((isLexSubmoduleDef26_iff_def27 b hd L').mp hL'_26).1 i,
        by rw [hilbertFuncIdeal_eq_waterFillPhi_of_isLex b hd hL'_26 i, hL'_sum]⟩
      ⟨isLexIdeal_lexIdealOfFVec b (t i), hL_hf i⟩⟩
/-- **Amata–Crupi Theorem 4.2 (a) $\Leftrightarrow$ (c) (`eq:FF-in-lex`)** for arbitrary submodules
$M \subseteq F$. -/
theorem existsUnique_lexSubmodule_of_submodule (b : Module.Basis (Fin p) k V) {r : ℕ}
    {d : Fin r → ℤ} (hd : Monotone d)
    (M : Submodule (ExteriorAlgebra k V) (Fin r → ExteriorAlgebra k V)) :
    ∃! L : Fin r → IdealΛ,
      IsLexSubmoduleDef26 b d L ∧ hilbertFuncModule b d L = hilbertFuncQuotient b d M := by
  obtain ⟨I, hI, hhf⟩ := exists_monomialSubmodule_hilbertFuncQuotient_eq b d M
  exact existsUnique_lexSubmodule_of_mem_FFSet b hd <| by
    rw [hhf, hilbertFuncModule_eq_sumsetMap]
    exact mem_FFSet_iff.mpr ⟨_, fun i ↦ hilbertFuncIdeal_mem_FSet b (hI i), rfl⟩
/-- Characterization of `FFSet p d` via graded submodules and lex submodules (`eq:FF-in-lex`). -/
theorem range_hilbertFuncQuotient_graded_eq_FFSet (b : Module.Basis (Fin p) k V) {r : ℕ}
    {d : Fin r → ℤ} (hd : Monotone d) :
    {x : ℤ →₀ ℤ | ∃ M, IsGradedSubmodule (k := k) d M ∧ hilbertFuncQuotient b d M = x} =
      (FFSet p d : Set (ℤ →₀ ℤ)) ∧
    {x : ℤ →₀ ℤ | ∃ L, IsLexSubmoduleDef26 b d L ∧ hilbertFuncModule b d L = x} =
      (FFSet p d : Set (ℤ →₀ ℤ)) := by
  refine ⟨Set.ext fun x ↦ ?_, Set.ext fun x ↦ ?_⟩ <;> simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  · refine ⟨fun ⟨M, _, hM⟩ ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨I, hI, hhf⟩ := exists_monomialSubmodule_hilbertFuncQuotient_eq b d M
      rw [← hM, hhf, hilbertFuncModule_eq_sumsetMap]
      exact mem_FFSet_iff.mpr ⟨_, fun i ↦ hilbertFuncIdeal_mem_FSet b (hI i), rfl⟩
    · obtain ⟨L, hL, hhf⟩ := (existsUnique_lexSubmodule_of_mem_FFSet b hd hx).exists
      exact ⟨monomialSubmodule L, isGradedSubmodule_monomialSubmodule b d hL.1,
        (hilbertFuncQuotient_monomialSubmodule b d L).trans hhf⟩
  · exact ⟨fun ⟨L, hL, hL'⟩ ↦ hL' ▸ by
        rw [hilbertFuncModule_eq_sumsetMap]
        exact mem_FFSet_iff.mpr ⟨_, fun i ↦ hilbertFuncIdeal_mem_FSet b (hL.1 i), rfl⟩,
      fun hx ↦ (existsUnique_lexSubmodule_of_mem_FFSet b hd hx).exists⟩
end LexSubmoduleExistence

end WaterFillingAndLexExistence

/-! ### Section 5: Truncation, Properness (`lem-lexproper`), and Main Chaining Theorems -/

section ChainingAndProperness

/-- Truncation preservation under water-filling (`thm-poly-p`, L2182–2189). -/
theorem waterFillPhi_mem_FSetGen {n p r : ℕ} {d : Fin r → ℤ} (hd : Monotone d)
    {x : ℤ →₀ ℤ} (hx : x ∈ FFSetGen n p d) (i : Fin r) : waterFillPhi p d x i ∈ FSetGen n p := by
  obtain ⟨s, hs, rfl⟩ := mem_FFSetGen_iff.mp hx
  have hxF : sumsetMap d s ∈ FFSet p d :=
    mem_FFSet_iff.mpr ⟨s, fun q ↦ (mem_FSetGen_iff.mp (hs q)).1, rfl⟩
  rw [mem_FSetGen_iff]; refine ⟨waterFillPhi_mem_FSet hd hxF i, fun m hm ↦ ?_⟩
  set j : ℤ := m + d i
  have hx_le : sumsetMap d s j ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ i.val + 1 ≤ k.val), binomZ p (j - d k) := by
    rw [sumsetMap_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin r ↦ i.val + 1 ≤ k.val),
      Finset.sum_eq_zero (s := Finset.univ.filter (fun k : Fin r ↦ ¬(i.val + 1 ≤ k.val)))
        fun k hk ↦ (mem_FSetGen_iff.mp (hs k)).2 (j - d k) (by
          have := hd (Fin.le_iff_val_le_val.mpr (by have := (Finset.mem_filter.mp hk).2; omega) :
            k ≤ i); omega), add_zero]
    exact Finset.sum_le_sum fun k _ ↦ le_binomZ_of_mem_FSet (mem_FSetGen_iff.mp (hs k)).1 (j - d k)
  rw [waterFillPhi_apply, show m + d i = j from rfl, waterFillQ_def, waterFillQ_def,
    filter_ge_eq_insert_local i, Finset.sum_insert (by simp)]
  have := binomZ_nonneg p (j - d i); rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]
/-- **Truncation preservation for lex submodules (`thm-poly-p` chaining half)**:
$\mathfrak{m}^{n+1} \subseteq I_i$ for all $i$ forces $\mathfrak{m}^{n+1} \subseteq L_i$. -/
theorem lexSubmodule_truncation {n p r : ℕ} {k : Type*} [Field k] {V : Type*}
    [AddCommGroup V] [Module k V] (b : Module.Basis (Fin p) k V) {d : Fin r → ℤ}
    (hd : Monotone d) {I L : Fin r → Submodule (ExteriorAlgebra k V) (ExteriorAlgebra k V)}
    (hI : ∀ i, IsMonomialIdeal b (I i))
    (htrunc : ∀ i, maxIdealPow b (n + 1) ≤ (I i).restrictScalars k)
    (hL : IsLexSubmoduleDef26 b d L) (hhf : hilbertFuncModule b d L = hilbertFuncModule b d I) :
    ∀ i, maxIdealPow b (n + 1) ≤ (L i).restrictScalars k := by
  have hx : hilbertFuncModule b d I ∈ FFSetGen n p d := by
    rw [hilbertFuncModule_eq_sumsetMap]
    refine mem_FFSetGen_iff.mpr ⟨_, fun i ↦ ?_, rfl⟩
    have hsF := hilbertFuncIdeal_mem_FSet b (hI i)
    have htop := (maxIdealPow_le_iff_topStat_lt b (hI i)).mp (htrunc i)
    exact mem_FSetGen_iff.mpr ⟨hsF, (topStat_le_iff_of_mem_FSet hsF (by omega)).mp (by omega)⟩
  intro i
  rw [maxIdealPow_le_iff_topStat_lt b (hL.1 i),
    hilbertFuncIdeal_eq_waterFillPhi_of_isLex b hd hL i, hhf]
  have := topStat_le_of_mem_FSetGen (waterFillPhi_mem_FSetGen hd hx i); omega
/-- **General-$p$ chaining bijection (`thm-chaining`, `thm-poly-p`)**. -/
theorem sumsetMap_bijOn_CTSetGen {n p r : ℕ} (d : Fin r → ℤ) (hd : Monotone d) :
    Set.BijOn (sumsetMap d) (CTSetGen n p d : Set (Fin r → (ℤ →₀ ℤ)))
      (FFSetGen n p d : Set (ℤ →₀ ℤ)) := by
  refine ⟨fun t ht ↦ Finset.mem_coe.mpr (mem_FFSetGen_iff.mpr
    ⟨t, (mem_CTSetGen_iff.mp (Finset.mem_coe.mp ht)).1, rfl⟩), sumsetMap_injOn_CTSetGen d,
    fun x hx ↦ ?_⟩
  have hx' := Finset.mem_coe.mp hx; obtain ⟨s, hs, hsum⟩ := mem_FFSetGen_iff.mp hx'
  have hxF : x ∈ FFSet p d :=
    mem_FFSet_iff.mpr ⟨s, fun i ↦ (mem_FSetGen_iff.mp (hs i)).1, hsum⟩
  exact ⟨waterFillPhi p d x, Finset.mem_coe.mpr (mem_CTSetGen_iff.mpr
    ⟨waterFillPhi_mem_FSetGen hd hx', isChainedGen_waterFillPhi hd hxF⟩),
    sumsetMap_waterFillPhi hxF⟩
/-- **General-$p$ chaining cardinality theorem (`thm-poly-p` chaining half)**. -/
theorem card_FFSetGen_eq_card_CTSetGen {n p r : ℕ} {d : Fin r → ℤ} (hd : Monotone d) :
    (FFSetGen n p d).card = (CTSetGen n p d).card :=
  ((sumsetMap_bijOn_CTSetGen d hd).finsetCard_eq _).symm
/-- **Theorem `thm-chaining`** ($p = n$):
$|\mathrm{FF}(n; \boldsymbol{d})| = |\mathrm{CT}(n; \boldsymbol{d})|$. -/
theorem card_FFSet_eq_card_CTSet {n r : ℕ} {d : Fin r → ℤ} (hd : Monotone d) :
    (FFSet n d).card = (CTSet n d).card := by
  rw [FFSet_def, CTSet_def]; exact card_FFSetGen_eq_card_CTSetGen hd
/-- **Properness preservation under water-filling (`lem-lexproper`, L1717–1733)**. -/
theorem waterFillPhi_mem_SProperGen {n p r : ℕ} {d : Fin r → ℤ} (hd : Monotone d)
    {x : ℤ →₀ ℤ} (hx : x ∈ FFProperGen n p d) (i : Fin r) :
    waterFillPhi p d x i ∈ SProperGen n p := by
  obtain ⟨s, hs, rfl⟩ := mem_FFProperGen_iff.mp hx
  have hxG : sumsetMap d s ∈ FFSetGen n p d :=
    mem_FFSetGen_iff.mpr ⟨s, fun q ↦ (mem_SProperGen_iff.mp (hs q)).1, rfl⟩
  rw [mem_SProperGen_iff]
  have hval : ∀ m : ℕ, m ≤ 1 → waterFillPhi p d (sumsetMap d s) i (m : ℤ) = (p.choose m : ℤ) :=
    fun m hm ↦ by
    set j : ℤ := (m : ℤ) + d i
    have hge : ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ i.val ≤ k.val),
        binomZ p (j - d k) ≤ sumsetMap d s j := by
      rw [sumsetMap_apply,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r ↦ i.val ≤ k.val)]
      have hlow : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ ¬(i.val ≤ k.val)),
          s k (j - d k) := Finset.sum_nonneg fun k _ ↦ nonneg_of_isInBinomialBox
        (isInBinomialBox_of_mem_FSet (mem_FSetGen_iff.mp (mem_SProperGen_iff.mp (hs k)).1).1) _
      have hhi : ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ i.val ≤ k.val), s k (j - d k) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ i.val ≤ k.val), binomZ p (j - d k) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have := hd (Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hk).2 : i ≤ k)
          have hsk := mem_SProperGen_iff.mp (hs k)
          by_cases hneg : j - d k < 0
          · rw [binomZ_of_neg p hneg, ((isInBinomialBox_def p _).mp
              (isInBinomialBox_of_mem_FSet (mem_FSetGen_iff.mp hsk.1).1)).1 _ (Or.inl hneg)]
          · rcases (show j - d k = 0 ∨ j - d k = 1 by omega) with h0 | h1
            · rw [h0, hsk.2.1]; simpa using (binomZ_natCast p 0).symm
            · rw [h1, hsk.2.2]; simpa [Nat.choose_one_right] using (binomZ_natCast p 1).symm
      omega
    rw [filter_ge_eq_insert_local i, Finset.sum_insert (by simp)] at hge
    have := binomZ_nonneg p (j - d i)
    rw [waterFillPhi_apply, show (m : ℤ) + d i = j from rfl, waterFillQ_def, waterFillQ_def,
      filter_ge_eq_insert_local i, Finset.sum_insert (by simp),
      max_eq_right (by omega), max_eq_right (by omega),
      show j - d i = (m : ℤ) by omega, binomZ_natCast]; omega
  exact ⟨waterFillPhi_mem_FSetGen hd hxG i, by simpa using hval 0 (by omega),
    by simpa [Nat.choose_one_right] using hval 1 le_rfl⟩
/-- **Lemma `lem-lexproper`** (polymorphic over any field `k`, with general-$p$ truncation):
lexification preserves properness and $\mathfrak{m}^{n+1}$-truncation. -/
theorem lexSubmodule_proper_of_proper {n p r : ℕ} (hp : 1 ≤ p) {k : Type*} [Field k]
    {V : Type*} [AddCommGroup V] [Module k V] (b : Module.Basis (Fin p) k V)
    {d : Fin r → ℤ} (hd : Monotone d)
    {I L : Fin r → Submodule (ExteriorAlgebra k V) (ExteriorAlgebra k V)}
    (hI : IsProperMonomialSubmodule b I)
    (htrunc : ∀ i, maxIdealPow b (n + 1) ≤ (I i).restrictScalars k)
    (hL : IsLexSubmoduleDef26 b d L) (hhf : hilbertFuncModule b d L = hilbertFuncModule b d I) :
    IsProperMonomialSubmodule b L ∧ ∀ i, maxIdealPow b (n + 1) ≤ (L i).restrictScalars k := by
  have hx : hilbertFuncModule b d I ∈ FFProperGen n p d := by
    rw [hilbertFuncModule_eq_sumsetMap]
    refine mem_FFProperGen_iff.mpr ⟨_, fun i ↦ (mem_SProperGen_iff_two_le_indeg hp).mpr ?_, rfl⟩
    have hsF := hilbertFuncIdeal_mem_FSet b (hI.1 i)
    have htop := (maxIdealPow_le_iff_topStat_lt b (hI.1 i)).mp (htrunc i)
    exact ⟨mem_FSetGen_iff.mpr ⟨hsF, (topStat_le_iff_of_mem_FSet hsF (by omega)).mp (by omega)⟩,
      by rw [← indegIdeal_eq_indegStat b (I i)]; exact hI.2 i⟩
  refine ⟨⟨hL.1, fun i ↦ ?_⟩, lexSubmodule_truncation b hd hI.1 htrunc hL hhf⟩
  rw [indegIdeal_eq_indegStat b (L i), hilbertFuncIdeal_eq_waterFillPhi_of_isLex b hd hL i, hhf]
  exact ((mem_SProperGen_iff_two_le_indeg hp).mp (waterFillPhi_mem_SProperGen hd hx i)).2
/-- **Direct ** (general $p \ge 1$): for sorted `d` and any
`x ∈ FFProperGen n p d`, the unique lex submodule `L` with `hilbertFuncModule b d L = x` is proper
and satisfies `maxIdealPow b (n + 1) ≤ (L i).restrictScalars k` for every `i`. -/
theorem lexSubmodule_proper_of_mem_FFProperGen {n p r : ℕ} (hp : 1 ≤ p) {k : Type*} [Field k]
    {V : Type*} [AddCommGroup V] [Module k V] (b : Module.Basis (Fin p) k V)
    {d : Fin r → ℤ} (hd : Monotone d) {x : ℤ →₀ ℤ} (hx : x ∈ FFProperGen n p d) :
    ∃! L : Fin r → Submodule (ExteriorAlgebra k V) (ExteriorAlgebra k V),
      IsLexSubmoduleDef26 b d L ∧ hilbertFuncModule b d L = x ∧
      IsProperMonomialSubmodule (k := k) b L ∧
      ∀ i, maxIdealPow b (n + 1) ≤ (L i).restrictScalars k := by
  have hxF : x ∈ FFSet p d := by
    obtain ⟨s, hs, rfl⟩ := mem_FFProperGen_iff.mp hx
    exact mem_FFSet_iff.mpr ⟨s, fun i ↦ (mem_FSetGen_iff.mp (mem_SProperGen_iff.mp (hs i)).1).1,
      rfl⟩
  obtain ⟨L, ⟨hL26, hLhf⟩, hLuniq⟩ := existsUnique_lexSubmodule_of_mem_FFSet b hd hxF
  have hLprop : IsProperMonomialSubmodule (k := k) b L := by
    refine ⟨hL26.1, fun i ↦ ?_⟩
    rw [indegIdeal_eq_indegStat b (L i), hilbertFuncIdeal_eq_waterFillPhi_of_isLex b hd hL26 i,
      hLhf]
    exact ((mem_SProperGen_iff_two_le_indeg hp).mp (waterFillPhi_mem_SProperGen hd hx i)).2
  have hLtrunc : ∀ i, maxIdealPow b (n + 1) ≤ (L i).restrictScalars k := by
    intro i
    rw [maxIdealPow_le_iff_topStat_lt b (hL26.1 i),
      hilbertFuncIdeal_eq_waterFillPhi_of_isLex b hd hL26 i, hLhf]
    have hmem := (mem_SProperGen_iff.mp (waterFillPhi_mem_SProperGen hd hx i)).1
    have := topStat_le_of_mem_FSetGen hmem
    omega
  exact ⟨L, ⟨hL26, hLhf, hLprop, hLtrunc⟩, fun L' ⟨hL'26, hL'hf, _, _⟩ ↦ hLuniq L' ⟨hL'26, hL'hf⟩⟩
/-- **Direct ** ($p = n \ge 1$): for sorted `d` and any `x ∈ FFProper n d`,
the unique lex submodule `L` with `hilbertFuncModule b d L = x` is proper and
`maxIdealPow b (n + 1) ≤ (L i).restrictScalars k`. -/
theorem lexSubmodule_proper_of_mem_FFProper {n r : ℕ} (hn : 1 ≤ n) {k : Type*} [Field k]
    {V : Type*} [AddCommGroup V] [Module k V] (b : Module.Basis (Fin n) k V)
    {d : Fin r → ℤ} (hd : Monotone d) {x : ℤ →₀ ℤ} (hx : x ∈ FFProper n d) :
    ∃! L : Fin r → Submodule (ExteriorAlgebra k V) (ExteriorAlgebra k V),
      IsLexSubmoduleDef26 b d L ∧ hilbertFuncModule b d L = x ∧
      IsProperMonomialSubmodule (k := k) b L ∧
      ∀ i, maxIdealPow b (n + 1) ≤ (L i).restrictScalars k :=
  lexSubmodule_proper_of_mem_FFProperGen hn b hd (FFProper_def n d ▸ hx)
/-- **General-$p$ proper chaining bijection (`thm-proper`, `thm-asymptotics-p-proper`)**. -/
theorem sumsetMap_bijOn_CTProperGen {n p r : ℕ} {d : Fin r → ℤ} (hd : Monotone d) :
    Set.BijOn (sumsetMap d) (CTProperGen n p d : Set (Fin r → (ℤ →₀ ℤ)))
      (FFProperGen n p d : Set (ℤ →₀ ℤ)) := by
  refine ⟨fun t ht ↦ Finset.mem_coe.mpr (mem_FFProperGen_iff.mpr
      ⟨t, (mem_CTProperGen_iff.mp (Finset.mem_coe.mp ht)).1, rfl⟩),
    (sumsetMap_injOn_CTSetGen (n := n) (p := p) d).mono fun t ht ↦
      Finset.mem_coe.mpr (mem_CTSetGen_iff.mpr
        ⟨fun i ↦ (mem_SProperGen_iff.mp ((mem_CTProperGen_iff.mp (Finset.mem_coe.mp ht)).1 i)).1,
          (mem_CTProperGen_iff.mp (Finset.mem_coe.mp ht)).2⟩), fun x hx ↦ ?_⟩
  have hx' := Finset.mem_coe.mp hx; obtain ⟨s, hs, hsum⟩ := mem_FFProperGen_iff.mp hx'
  have hxF : x ∈ FFSet p d :=
    mem_FFSet_iff.mpr ⟨s, fun i ↦ (mem_FSetGen_iff.mp (mem_SProperGen_iff.mp (hs i)).1).1, hsum⟩
  exact ⟨waterFillPhi p d x, Finset.mem_coe.mpr (mem_CTProperGen_iff.mpr
    ⟨waterFillPhi_mem_SProperGen hd hx', isChainedGen_waterFillPhi hd hxF⟩),
    sumsetMap_waterFillPhi hxF⟩
/-- **General-$p$ proper chaining cardinality theorem (`thm-asymptotics-p-proper` half)**. -/
theorem card_FFProperGen_eq_card_CTProperGen {n p r : ℕ} {d : Fin r → ℤ}
    (hd : Monotone d) : (FFProperGen n p d).card = (CTProperGen n p d).card :=
  ((sumsetMap_bijOn_CTProperGen hd).finsetCard_eq _).symm
/-- **Theorem `thm-proper` chaining half** ($p = n$): proper chaining count equality. -/
theorem card_FFProper_eq_card_CTProper {n r : ℕ} {d : Fin r → ℤ} (hd : Monotone d) :
    (FFProper n d).card = (CTProper n d).card := by
  rw [FFProper_def, CTProper_def]; exact card_FFProperGen_eq_card_CTProperGen hd

end ChainingAndProperness

end Papers.arxiv_2610_14985
