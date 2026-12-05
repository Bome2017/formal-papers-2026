module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bachner, "Linear sofic
   representations of amenable algebras", arXiv:2602.05039 (v3),
   https://arxiv.org/abs/2602.05039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05039.Defs
public import Papers.arxiv_2602_05039.SoficGroupApprox
public import PaperLib.GroupTheory.Sofic.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner

import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Extensions of Sofic Representations of Amenable Groups

This module formalizes Remark `rem:sofic` (and its application in Theorem `thm:weak stability`
`(2)`) of Benjamin Bachner, *Linear sofic representations of amenable algebras*
(`arXiv:2602.05039v3`), under standard Lean axioms:

Whenever `Γ` is a discrete amenable group and `MonoidAlgebra K Γ` has no zero divisors, the
`K`-linear extension `k ↦ permLinearExtension K (σ k)` of any sequential sofic representation `σ`
of `Γ` is a linear sofic representation of `MonoidAlgebra K Γ`
(`isLinearSoficApprox_permLinearExtension`, `isLinearSoficApprox_permAlgExtension`), proved via
Følner towers, finite-set Ornstein–Weiss quasi-tiling, and block-diagonal interior rank bounds.

## Main declarations

- `Papers.«arxiv-2602.05039».isLinearSoficApprox_permLinearExtension`,
  `Papers.«arxiv-2602.05039».isLinearSoficApprox_permAlgExtension`

## Source correspondence

Anchored to
`Linear_sofic_representations_of_amenable_algebras_12.tex`:
- Section 3 (`\label{rem:sofic}`, lines 502–513): `isLinearSoficApprox_permLinearExtension`.
- Section 6 (`\label{thm:weak stability}`, lines 837–839 and 867–868):
  `isLinearSoficApprox_permAlgExtension`.
-/

public section

namespace Papers.arxiv_2602_05039

open Matrix

/-! ### Linear Extensions of Sofic Approximations of Amenable Groups -/

section GroupAlgebraLinearSofic

open scoped Pointwise symmDiff

private lemma coeff_finset_sum_apply {K : Type*} [Field K] {Γ ι : Type*}
    (s : Finset ι) (f : ι → MonoidAlgebra K Γ) (w : Γ) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

private lemma monoidAlgebra_eq_sum_single {K : Type*} [Field K] {Γ : Type*}
    {D : Finset Γ} {x : MonoidAlgebra K Γ} (hx : x.coeff.support ⊆ D) :
    x = ∑ g ∈ D, MonoidAlgebra.single g (x.coeff g) := by
  classical
  ext w; rw [coeff_finset_sum_apply]; simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hw : w ∈ D
  · rw [Finset.sum_eq_single w] <;> [simp; (intro g _ hgw; simp [hgw]); exact fun h ↦ absurd hw h]
  · have hw0 : x.coeff w = 0 := by
      by_contra hne; exact hw (hx (Finsupp.mem_support_iff.mpr hne))
    rw [hw0, Finset.sum_eq_zero]
    intro g hg; have hgw : g ≠ w := fun h ↦ hw (h ▸ hg); simp [hgw]

private lemma coeff_support_mul_subset {K : Type*} [Field K] {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (a b : MonoidAlgebra K Γ) :
    (a * b).coeff.support ⊆ a.coeff.support * b.coeff.support := by
  intro g hg
  rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_mul, Finsupp.sum] at hg
  obtain ⟨p₁, hp₁, hp₁0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  rw [Finsupp.sum] at hp₁0
  obtain ⟨p₂, hp₂, hp₂0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp₁0
  refine Finset.mem_mul.mpr ⟨p₁, hp₁, p₂, hp₂, ?_⟩
  by_contra hne; exact hp₂0 (ite_eq_right_iff.mpr fun h ↦ absurd h hne)

private lemma coeff_support_subset_wordFinset {K : Type*} [Field K] {Γ : Type*} [Group Γ]
    [DecidableEq Γ] (S : Finset (MonoidAlgebra K Γ)) (r : ℕ) {x : MonoidAlgebra K Γ}
    (hx : x ∈ wordSubmodule K S r) :
    x.coeff.support ⊆ wordFinset (S.biUnion (fun s ↦ s.coeff.support) ∪ {1}) r := by
  let D₀ : Finset Γ := S.biUnion (fun s ↦ s.coeff.support) ∪ {1}
  rw [wordSubmodule_def] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rw [Finset.mem_coe] at hy; revert hy
    induction r generalizing y with
    | zero =>
      intro hy; rw [mem_wordFinset_zero] at hy; subst hy; intro g hg
      rw [Finsupp.mem_support_iff, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
        Finsupp.single_apply] at hg
      by_cases h1 : (1 : Γ) = g
      · subst h1; exact one_mem_wordFinset D₀ 0
      · simp [h1] at hg
    | succ r ih =>
      intro hy
      rcases (mem_wordFinset_succ S r).mp hy with hy' | ⟨s, hs, w, hw, rfl⟩
      · exact (ih (y := y) hy').trans (wordFinset_mono D₀ (Nat.le_succ r))
      · have hs_sub : s.coeff.support ⊆ wordFinset D₀ 1 := fun g hg ↦
          subset_wordFinset_one D₀
            (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, hs, hg⟩))
        intro g hg
        rcases Finset.mem_mul.mp (coeff_support_mul_subset s w hg) with ⟨u, hu, v, hv, rfl⟩
        rw [show r + 1 = 1 + r by omega]
        exact mul_mem_wordFinset D₀ (hs_sub hu) (ih (y := w) hw hv)
  | zero => simp
  | add y₁ y₂ _ _ ih₁ ih₂ =>
    intro g hg; rw [MonoidAlgebra.coeff_add] at hg
    rcases Finset.mem_union.mp (Finsupp.support_add hg) with h1 | h2
    exacts [ih₁ h1, ih₂ h2]
  | smul c y _ ih =>
    intro g hg; rw [MonoidAlgebra.coeff_smul] at hg; exact ih (Finsupp.support_smul hg)

private def goodMulSet {Γ : Type*} [Group Γ] (D : Finset Γ) {m : ℕ}
    (τ : Γ → Equiv.Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ ∀ g ∈ D, ∀ h ∈ D, τ (g * h) i = τ g (τ h i)

private lemma finrank_span_single_image (K : Type*) [Field K] {m : ℕ} (S : Finset (Fin m)) :
    Module.finrank K
      ↥(Submodule.span K ((fun i : Fin m ↦ Pi.single i (1 : K)) '' (S : Set (Fin m)))) =
      S.card := by
  let b := Pi.basisFun K (Fin m)
  have hli : LinearIndependent K (fun i : S ↦ (Pi.single i.1 (1 : K) : Fin m → K)) := by
    convert b.linearIndependent.comp (fun i : S ↦ i.1) Subtype.val_injective using 1
    ext i; simp [b]
  have hsp : Submodule.span K (Set.range (fun i : S ↦ (Pi.single i.1 (1 : K) : Fin m → K))) =
      Submodule.span K ((fun i : Fin m ↦ Pi.single i (1 : K)) '' (S : Set (Fin m))) := by
    congr 1; ext v; simp
  rw [← hsp, finrank_span_eq_card hli, Fintype.card_coe]

private noncomputable def goodMulSubmodule (K : Type*) [Field K] {Γ : Type*} [Group Γ]
    (D : Finset Γ) {m : ℕ} (τ : Γ → Equiv.Perm (Fin m)) : Submodule K (Fin m → K) :=
  Submodule.span K ((fun i : Fin m ↦ Pi.single i (1 : K)) '' (goodMulSet D τ : Set (Fin m)))

private lemma mulVec_eq_of_mem_goodMulSubmodule (K : Type*) [Field K] {Γ : Type*} [Group Γ]
    (D : Finset Γ) {m : ℕ} (τ : Γ → Equiv.Perm (Fin m))
    {x y : MonoidAlgebra K Γ} (hx : x.coeff.support ⊆ D) (hy : y.coeff.support ⊆ D)
    {u : Fin m → K} (hu : u ∈ goodMulSubmodule K D τ) :
    permLinearExtension K τ (x * y) *ᵥ u =
      (permLinearExtension K τ x * permLinearExtension K τ y) *ᵥ u := by
  rw [goodMulSubmodule] at hu
  induction hu using Submodule.span_induction with
  | mem v hv =>
    rcases hv with ⟨i, hi, rfl⟩
    have hgood : ∀ g ∈ D, ∀ h ∈ D, τ (g * h) i = τ g (τ h i) := (Finset.mem_filter.mp hi).2
    rw [monoidAlgebra_eq_sum_single hx, monoidAlgebra_eq_sum_single hy, Finset.sum_mul,
      map_sum, Matrix.sum_mulVec, map_sum, Matrix.sum_mul, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [Finset.mul_sum, map_sum, Matrix.sum_mulVec, map_sum, Matrix.mul_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    rw [MonoidAlgebra.single_mul_single, permLinearExtension_single, permLinearExtension_single,
      permLinearExtension_single, Matrix.smul_mulVec, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, permRepMatrix_mulVec_single,
      permRepMatrix_mulVec_single, permRepMatrix_mulVec_single, smul_smul, hgood g hg h hh]
  | zero => simp
  | add v₁ v₂ _ _ ih₁ ih₂ => rw [Matrix.mulVec_add, Matrix.mulVec_add, ih₁, ih₂]
  | smul c v _ ih => rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ih]

private lemma card_biUnion_mul_ne_le {Γ : Type*} [Group Γ] {m : ℕ} (hm : 0 < m)
    (τ : Γ → Equiv.Perm (Fin m)) (F : Finset Γ) {δ : ℝ}
    (hmul : ∀ g ∈ F, ∀ h ∈ F, (τ g * τ h).normHammingDist (τ (g * h)) < δ) :
    (((F ×ˢ F).biUnion fun p ↦ Finset.univ.filter fun i : Fin m ↦
      (τ p.1 * τ p.2) i ≠ τ (p.1 * p.2) i).card : ℝ) ≤ (F.card : ℝ) ^ 2 * (δ * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum : (((F ×ˢ F).biUnion fun p ↦ Finset.univ.filter fun i : Fin m ↦
      (τ p.1 * τ p.2) i ≠ τ (p.1 * p.2) i).card : ℝ) ≤
      ∑ p ∈ F ×ˢ F, ((Finset.univ.filter fun i : Fin m ↦
        (τ p.1 * τ p.2) i ≠ τ (p.1 * p.2) i).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have hterm : ∀ p ∈ F ×ˢ F, ((Finset.univ.filter fun i : Fin m ↦
      (τ p.1 * τ p.2) i ≠ τ (p.1 * p.2) i).card : ℝ) ≤ δ * (m : ℝ) := by
    intro p hp; obtain ⟨hg, hh⟩ := Finset.mem_product.mp hp
    have hdist := hmul p.1 hg p.2 hh
    rw [Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_fin,
      div_lt_iff₀ hm_pos] at hdist
    exact hdist.le
  simpa [Finset.card_product, Nat.cast_mul, sq] using
    hsum.trans ((Finset.sum_le_sum hterm).trans (by simp))

private lemma eventually_card_goodMulSet_ge {Γ : Type*} [Group Γ] {n : ℕ → ℕ}
    {σ : ∀ k, Γ → Equiv.Perm (Fin (n k))} (hσ : IsSoficApproxSeq σ) (D : Finset Γ)
    {d : ℕ} (hd : 0 < d) :
    ∀ᶠ k in Filter.atTop, (1 - 1 / (d : ℝ)) * (n k : ℝ) ≤ ((goodMulSet D (σ k)).card : ℝ) := by
  let ε : ℝ := 1 / ((d : ℝ) * ((D.card : ℝ) ^ 2 + 1))
  have hε : 0 < ε := by positivity
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨_, hev⟩ := (isSoficApproxSeq_iff_eventually_finset σ).mp hσ
  filter_upwards [hev D hε] with k ⟨hmul, _⟩
  have hcompl_sub : Finset.univ \ goodMulSet D (σ k) ⊆ (D ×ˢ D).biUnion fun p ↦
      Finset.univ.filter fun i : Fin (n k) ↦ (σ k p.1 * σ k p.2) i ≠ σ k (p.1 * p.2) i := by
    intro i hi
    have hnot : ¬ ∀ g ∈ D, ∀ h ∈ D, σ k (g * h) i = σ k g (σ k h i) := by
      simpa [goodMulSet] using (Finset.mem_sdiff.mp hi).2
    push Not at hnot; rcases hnot with ⟨g, hg, h, hh, hneq⟩
    exact Finset.mem_biUnion.mpr ⟨(g, h), Finset.mem_product.mpr ⟨hg, hh⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun heq ↦ hneq heq.symm⟩⟩
  have htot := card_biUnion_mul_ne_le (hσ.pos k) (σ k) D hmul
  have hcoeff : (D.card : ℝ) ^ 2 * ε ≤ 1 / (d : ℝ) := by
    dsimp only [ε]; rw [mul_one_div, div_le_div_iff₀ (by positivity) hdR]; nlinarith
  have hcompl_le : ((Finset.univ \ goodMulSet D (σ k)).card : ℝ) ≤ (1 / (d : ℝ)) * (n k : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card hcompl_sub)).trans (htot.trans (by nlinarith))
  have hsplit : ((goodMulSet D (σ k)).card : ℝ) + ((Finset.univ \ goodMulSet D (σ k)).card : ℝ) =
      (n k : ℝ) := by
    have hnat : (goodMulSet D (σ k)).card + (Finset.univ \ goodMulSet D (σ k)).card = n k := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_fin]
    exact_mod_cast hnat
  linarith [show (1 - 1 / (d : ℝ)) * (n k : ℝ) = (n k : ℝ) - (1 / (d : ℝ)) * (n k : ℝ) by ring]

private lemma exists_foelner_mul_sdiff_lt {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] [TauCeti.Amenable Γ] [DecidableEq Γ]
    (K_set : Finset Γ) {η : ℝ} (hη : 0 < η) :
    ∃ E : Finset Γ, E.Nonempty ∧
      ∀ A : Finset Γ, A ⊆ K_set → (((A * E) \ E).card : ℝ) < η * (E.card : ℝ) := by
  let δ : ℝ := η / ((K_set.card : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨E, hEne, hF⟩ := (TauCeti.amenable_iff_exists_finset.mp ‹TauCeti.Amenable Γ›) K_set δ hδ
  refine ⟨E, hEne, fun A hAK ↦ ?_⟩
  have hsub : (A * E) \ E ⊆ A.biUnion fun g ↦ (g • E) \ E := by
    intro y hy; obtain ⟨hyAE, hyE⟩ := Finset.mem_sdiff.mp hy
    rcases Finset.mem_mul.mp hyAE with ⟨g, hgA, x, hxE, rfl⟩
    exact Finset.mem_biUnion.mpr
      ⟨g, hgA, Finset.mem_sdiff.mpr ⟨Finset.mem_smul_finset.mpr ⟨x, hxE, rfl⟩, hyE⟩⟩
  have hcard_le : (((A * E) \ E).card : ℝ) ≤ ∑ g ∈ A, (((g • E) \ E).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum_le : ∑ g ∈ A, (((g • E) \ E).card : ℝ) ≤
      ∑ g ∈ K_set, (((g • E) ∆ E).card : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hAK fun _ _ _ ↦ Nat.cast_nonneg _).trans
      (Finset.sum_le_sum fun _ _ ↦ Nat.cast_le.mpr (Finset.card_le_card fun _ hx ↦
        Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx))))
  have hK_lt : ∑ g ∈ K_set, (((g • E) ∆ E).card : ℝ) ≤ (K_set.card : ℝ) * (δ * (E.card : ℝ)) :=
    (Finset.sum_le_sum fun g hg ↦ (hF g hg).le).trans (by simp)
  have hEpos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hEne.card_pos
  have hcoeff : (K_set.card : ℝ) * δ < η := by
    dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  exact (hcard_le.trans (hsum_le.trans hK_lt)).trans_lt (by nlinarith)

private noncomputable def foelnerTowerList {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] [TauCeti.Amenable Γ] [DecidableEq Γ]
    (D : Finset Γ) (η : ℝ) (hη : 0 < η) : ℕ → List (Finset Γ)
  | 0 => []
  | t + 1 =>
      let prev := foelnerTowerList D η hη t
      let K_t : Finset Γ := D ∪ D.image (·⁻¹) ∪ {1} ∪
        prev.foldr (fun E acc ↦ E.image (·⁻¹) ∪ acc) ∅
      prev ++ [Classical.choose (exists_foelner_mul_sdiff_lt K_t hη)]

private noncomputable def foelnerTower {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] [TauCeti.Amenable Γ] [DecidableEq Γ]
    (D : Finset Γ) (η : ℝ) (hη : 0 < η) (t : ℕ) : Finset Γ :=
  (foelnerTowerList D η hη (t + 1)).getLast (by simp [foelnerTowerList])

private lemma foelnerTower_mem_list {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] [TauCeti.Amenable Γ] [DecidableEq Γ]
    (D : Finset Γ) {η : ℝ} (hη : 0 < η) {s t : ℕ} (hst : s < t) :
    foelnerTower D η hη s ∈ foelnerTowerList D η hη t := by
  induction t with
  | zero => exact absurd hst (Nat.not_lt_zero _)
  | succ t ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hst with hlt | rfl
    · exact List.mem_append_left _ (ih hlt)
    · simp [foelnerTower, foelnerTowerList]

private lemma foelnerTower_nonempty {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] [TauCeti.Amenable Γ] [DecidableEq Γ]
    (D : Finset Γ) {η : ℝ} (hη : 0 < η) (t : ℕ) :
    (foelnerTower D η hη t).Nonempty := by
  simp only [foelnerTower, foelnerTowerList, List.getLast_append_singleton]
  exact (Classical.choose_spec (exists_foelner_mul_sdiff_lt _ hη)).1

private lemma foelnerTower_mul_D_sdiff_lt {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] [TauCeti.Amenable Γ] [DecidableEq Γ]
    (D : Finset Γ) {η : ℝ} (hη : 0 < η) (t : ℕ) :
    (((D * foelnerTower D η hη t) \ foelnerTower D η hη t).card : ℝ) <
      η * ((foelnerTower D η hη t).card : ℝ) := by
  simp only [foelnerTower, foelnerTowerList, List.getLast_append_singleton]
  exact (Classical.choose_spec (exists_foelner_mul_sdiff_lt _ hη)).2 D
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))

private lemma foelnerTower_inv_mul_sdiff_lt {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] [TauCeti.Amenable Γ] [DecidableEq Γ]
    (D : Finset Γ) {η : ℝ} (hη : 0 < η) {s t : ℕ} (hst : s < t) :
    ((((foelnerTower D η hη s).image (·⁻¹) * foelnerTower D η hη t) \
      foelnerTower D η hη t).card : ℝ) < η * ((foelnerTower D η hη t).card : ℝ) := by
  have hmem := foelnerTower_mem_list D hη hst
  have hsub_foldr : ∀ l : List (Finset Γ), foelnerTower D η hη s ∈ l →
      (foelnerTower D η hη s).image (·⁻¹) ⊆ l.foldr (fun E acc ↦ E.image (·⁻¹) ∪ acc) ∅ := by
    intro l hl; induction l with
    | nil => simp at hl
    | cons x xs ih =>
      rcases List.mem_cons.mp hl with rfl | hxs
      exacts [Finset.subset_union_left, (ih hxs).trans Finset.subset_union_right]
  have hsub_f := hsub_foldr _ hmem
  generalize hEs : foelnerTower D η hη s = Es at hsub_f ⊢
  simp only [foelnerTower, foelnerTowerList, List.getLast_append_singleton]
  exact (Classical.choose_spec (exists_foelner_mul_sdiff_lt _ hη)).2 _
    (hsub_f.trans Finset.subset_union_right)

private structure GoodSets (Γ : Type*) [Group Γ] where
  sym : Finset Γ
  all : Finset Γ
  sub : sym ⊆ all
  inv : ∀ g ∈ sym, g⁻¹ ∈ sym
  mul : ∀ g ∈ sym, ∀ h ∈ sym, g⁻¹ * h ∈ all

private noncomputable def foelnerGoodSets {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (D : Finset Γ) (E : ℕ → Finset Γ) (R : ℕ) : GoodSets Γ :=
  let F_base : Finset Γ :=
    D ∪ (Finset.range R).biUnion (fun t ↦ E t ∪ D * E t) ∪
      (Finset.range R).biUnion fun s ↦
        (Finset.range R).biUnion fun t ↦ (E s).image (·⁻¹) * E t
  let F_sym : Finset Γ := F_base ∪ F_base.image (·⁻¹)
  { sym := F_sym
    all := F_sym ∪ Finset.image₂ (fun g h ↦ g⁻¹ * h) F_sym F_sym
    sub := Finset.subset_union_left
    inv := fun g hg ↦ by
      rcases Finset.mem_union.mp hg with hg1 | hg2
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg1)
      · rcases Finset.mem_image.mp hg2 with ⟨x, hx, rfl⟩
        rw [inv_inv]; exact Finset.mem_union_left _ hx
    mul := fun g hg h hh ↦ Finset.mem_union_right _ (Finset.mem_image₂_of_mem hg hh) }

private lemma foelnerGoodSets_subset_sym {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (D : Finset Γ) (E : ℕ → Finset Γ) (R : ℕ) : D ⊆ (foelnerGoodSets D E R).sym :=
  (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left

private lemma foelnerGoodSets_E_subset_sym {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (D : Finset Γ) (E : ℕ → Finset Γ) (R : ℕ) :
    ∀ t < R, E t ⊆ (foelnerGoodSets D E R).sym := fun t ht _ hx ↦
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht, Finset.mem_union_left _ hx⟩)))

private lemma foelnerGoodSets_DE_subset_sym {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (D : Finset Γ) (E : ℕ → Finset Γ) (R : ℕ) :
    ∀ t < R, D * E t ⊆ (foelnerGoodSets D E R).sym := fun t ht _ hx ↦
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht, Finset.mem_union_right _ hx⟩)))

private def isGoodRoot {Γ : Type*} [Group Γ] (F_all : Finset Γ) {m : ℕ}
    (τ : Γ → Equiv.Perm (Fin m)) (c : Fin m) : Prop :=
  τ 1 c = c ∧
    (∀ g ∈ F_all, ∀ h ∈ F_all, τ (g * h) c = τ g (τ h c)) ∧
    (∀ g ∈ F_all, g ≠ 1 → τ g c ≠ c)

private instance instDecidableIsGoodRoot {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (F_all : Finset Γ) {m : ℕ} (τ : Γ → Equiv.Perm (Fin m)) (c : Fin m) :
    Decidable (isGoodRoot F_all τ c) := by
  unfold isGoodRoot; infer_instance

private lemma isGoodRoot_injOn {Γ : Type*} [Group Γ] (G : GoodSets Γ)
    {m : ℕ} {τ : Γ → Equiv.Perm (Fin m)} {c : Fin m} (hc : isGoodRoot G.all τ c) :
    Set.InjOn (fun g : Γ ↦ τ g c) G.sym := by
  intro g hg h hh heq; dsimp only at heq; by_contra hne
  have hfix : τ (g⁻¹ * h) c = c := by
    calc τ (g⁻¹ * h) c
      _ = τ g⁻¹ (τ h c) := hc.2.1 g⁻¹ (G.sub (G.inv g hg)) h (G.sub hh)
      _ = τ g⁻¹ (τ g c) := by rw [heq]
      _ = τ (g⁻¹ * g) c := (hc.2.1 g⁻¹ (G.sub (G.inv g hg)) g (G.sub hg)).symm
      _ = c := by rw [inv_mul_cancel, hc.1]
  exact hc.2.2 (g⁻¹ * h) (G.mul g hg h hh) (fun h0 ↦ hne (inv_mul_eq_one.mp h0)) hfix

private lemma eventually_card_not_isGoodRoot_le {Γ : Type*} [Group Γ] [DecidableEq Γ] {n : ℕ → ℕ}
    {σ : ∀ k, Γ → Equiv.Perm (Fin (n k))} (hσ : IsSoficApproxSeq σ) (F_all : Finset Γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop,
      ((Finset.univ.filter fun c : Fin (n k) ↦ ¬ isGoodRoot F_all (σ k) c).card : ℝ) ≤
        ε * (n k : ℝ) := by
  let δ : ℝ := ε / ((F_all.card : ℝ) ^ 2 + (F_all.card : ℝ) + 2)
  have hδ : 0 < δ := by positivity
  obtain ⟨_, hev⟩ := (isSoficApproxSeq_iff_eventually_finset σ).mp hσ
  filter_upwards [hev (F_all ∪ {1}) hδ] with k ⟨hmul, hfree⟩
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hσ.pos k)
  let bad1 : Finset (Fin (n k)) := Finset.univ.filter fun c ↦ σ k 1 c ≠ c
  let bad2 : Finset (Fin (n k)) := (F_all ×ˢ F_all).biUnion fun p ↦
    Finset.univ.filter fun c ↦ (σ k p.1 * σ k p.2) c ≠ σ k (p.1 * p.2) c
  let bad3 : Finset (Fin (n k)) := F_all.biUnion fun g ↦
    Finset.univ.filter fun c ↦ g ≠ 1 ∧ σ k g c = c
  have hsub : (Finset.univ.filter fun c : Fin (n k) ↦ ¬ isGoodRoot F_all (σ k) c) ⊆
      bad1 ∪ (bad2 ∪ bad3) := by
    intro c hc; have hnot := (Finset.mem_filter.mp hc).2
    dsimp only [isGoodRoot] at hnot; push Not at hnot
    by_cases h1 : σ k 1 c ≠ c
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h1⟩)
    · push Not at h1
      by_cases h2 : ∀ g ∈ F_all, ∀ h ∈ F_all, σ k (g * h) c = σ k g (σ k h c)
      · obtain ⟨g, hg, hg1, hfix⟩ := hnot h1 h2
        exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨hg1, hfix⟩⟩⟩))
      · push Not at h2; rcases h2 with ⟨g, hg, h, hh, hneq⟩
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨(g, h), Finset.mem_product.mpr ⟨hg, hh⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun heq ↦ hneq heq.symm⟩⟩))
  have hb1 : (bad1.card : ℝ) ≤ δ * (n k : ℝ) := by
    have h1 := hmul 1 (by simp) 1 (by simp)
    rw [one_mul, Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_fin,
      div_lt_iff₀ hn_pos] at h1
    have hsub1 : bad1 ⊆ Finset.univ.filter fun c ↦ (σ k 1 * σ k 1) c ≠ σ k 1 c := fun c hc ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun heq ↦ (Finset.mem_filter.mp hc).2 <| by
        rw [Equiv.Perm.mul_apply] at heq; exact (σ k 1).injective heq⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub1)).trans h1.le
  have hb2 : (bad2.card : ℝ) ≤ (F_all.card : ℝ) ^ 2 * (δ * (n k : ℝ)) :=
    card_biUnion_mul_ne_le (hσ.pos k) (σ k) F_all
      fun g hg h hh ↦ hmul g (Finset.mem_union_left _ hg) h (Finset.mem_union_left _ hh)
  have hb3 : (bad3.card : ℝ) ≤ (F_all.card : ℝ) * (δ * (n k : ℝ)) := by
    have hsum : (bad3.card : ℝ) ≤ ∑ g ∈ F_all,
        ((Finset.univ.filter fun c ↦ g ≠ 1 ∧ σ k g c = c).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine hsum.trans ((Finset.sum_le_sum fun g hg ↦ ?_).trans
      (by rw [Finset.sum_const, nsmul_eq_mul]))
    by_cases hg1 : g = 1
    · have hemp : (Finset.univ.filter fun c : Fin (n k) ↦ g ≠ 1 ∧ σ k g c = c) = ∅ := by
        ext c; simp [hg1]
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    · have htr := hfree g (Finset.mem_union_left _ hg) hg1
      rw [Equiv.Perm.permTrace_fin_eq_card_fixed_div (hσ.pos k), div_lt_iff₀ hn_pos] at htr
      have hsub3 : (Finset.univ.filter fun c ↦ g ≠ 1 ∧ σ k g c = c) ⊆
          Finset.univ.filter fun c ↦ σ k g c = c :=
        fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ c, (Finset.mem_filter.mp hc).2.2⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub3)).trans htr.le
  have htot : ((Finset.univ.filter fun c : Fin (n k) ↦ ¬ isGoodRoot F_all (σ k) c).card : ℝ) ≤
      (bad1.card : ℝ) + ((bad2.card : ℝ) + (bad3.card : ℝ)) := by
    exact_mod_cast (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have hcoeff : (1 + (F_all.card : ℝ) ^ 2 + (F_all.card : ℝ)) * δ ≤ ε := by
    dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hbound : (bad1.card : ℝ) + ((bad2.card : ℝ) + (bad3.card : ℝ)) ≤
      ((1 + (F_all.card : ℝ) ^ 2 + (F_all.card : ℝ)) * δ) * (n k : ℝ) := by linarith
  exact htot.trans (hbound.trans (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)))

private noncomputable def packStageAux {Γ : Type*} (E : ℕ → Finset Γ) {m : ℕ}
    (τ : Γ → Equiv.Perm (Fin m)) (s : ℕ) (β : ℝ) (B_s : Finset (Fin m)) :
    ℕ → Finset (Fin m) → List (ℕ × Finset Γ × Fin m) →
      Finset (Fin m) × List (ℕ × Finset Γ × Fin m)
  | 0, C_curr, tiles => (C_curr, tiles)
  | fuel + 1, C_curr, tiles =>
      @dite _ (∃ c ∈ Finset.univ \ B_s,
          (1 - β) * ((E s).card : ℝ) ≤ (((E s).filter fun h ↦ τ h c ∉ C_curr).card : ℝ))
        (Classical.propDecidable _)
        (fun h ↦
          let c := Classical.choose h
          let E' := (E s).filter fun h ↦ τ h c ∉ C_curr
          let T' := E'.image fun h ↦ τ h c
          packStageAux E τ s β B_s fuel (C_curr ∪ T') ((s, E', c) :: tiles))
        (fun _ ↦ (C_curr, tiles))

private def tileSet {Γ : Type*} {m : ℕ} (τ : Γ → Equiv.Perm (Fin m))
    (tile : ℕ × Finset Γ × Fin m) : Finset (Fin m) :=
  tile.2.1.image fun h ↦ τ h tile.2.2

private def unionTrimmed {Γ : Type*} {m : ℕ} (τ : Γ → Equiv.Perm (Fin m))
    (tiles : List (ℕ × Finset Γ × Fin m)) : Finset (Fin m) :=
  tiles.foldr (fun tile acc ↦ tileSet τ tile ∪ acc) ∅

private def unionUntrimmed {Γ : Type*} (E : ℕ → Finset Γ) {m : ℕ}
    (τ : Γ → Equiv.Perm (Fin m)) (tiles : List (ℕ × Finset Γ × Fin m)) : Finset (Fin m) :=
  tiles.foldr (fun tile acc ↦ (E tile.1).image (fun h ↦ τ h tile.2.2) ∪ acc) ∅

private structure PackingState {Γ : Type*} [Group Γ] (E : ℕ → Finset Γ) (G : GoodSets Γ)
    {m : ℕ} (τ : Γ → Equiv.Perm (Fin m)) (β : ℝ) (R : ℕ) (C : Finset (Fin m))
    (tiles : List (ℕ × Finset Γ × Fin m)) : Prop where
  level_lt : ∀ tile ∈ tiles, tile.1 < R
  subset_E : ∀ tile ∈ tiles, tile.2.1 ⊆ E tile.1
  card_ge : ∀ tile ∈ tiles, (1 - β) * ((E tile.1).card : ℝ) ≤ (tile.2.1.card : ℝ)
  good_root : ∀ tile ∈ tiles, isGoodRoot G.all τ tile.2.2
  pairwise_disjoint : List.Pairwise Disjoint (tiles.map (tileSet τ))
  eq_trimmed : C = unionTrimmed τ tiles
  eq_untrimmed : C = unionUntrimmed E τ tiles

private lemma list_map_natCast_sum {α : Type*} (l : List α) (f : α → ℕ) :
    ((l.map f).sum : ℝ) = (l.map fun x ↦ (f x : ℝ)).sum := by
  induction l with | nil => simp | cons x xs ih => simp [ih]

private lemma list_map_mul_sum {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun x ↦ c * f x).sum = c * (l.map f).sum := by
  induction l with | nil => simp | cons x xs ih => simp [ih, mul_add]

private lemma list_map_sum_le_of_forall {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

private lemma mem_foldr_union_iff {α β : Type*} [DecidableEq β] (l : List α)
    (f : α → Finset β) (y : β) :
    y ∈ l.foldr (fun x acc ↦ f x ∪ acc) ∅ ↔ ∃ x ∈ l, y ∈ f x := by
  induction l with | nil => simp | cons x xs ih => simp [ih]

private lemma pairwise_disjoint_map_of_subset {α β : Type*} (l : List α) (f g : α → Finset β)
    (hsub : ∀ x, f x ⊆ g x) (hdisj : List.Pairwise Disjoint (l.map g)) :
    List.Pairwise Disjoint (l.map f) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rw [List.map_cons, List.pairwise_cons] at hdisj ⊢
    refine ⟨fun S hS ↦ ?_, ih hdisj.2⟩
    rcases List.mem_map.mp hS with ⟨y, hy, rfl⟩
    exact (hdisj.1 (g y) (List.mem_map_of_mem hy)).mono (hsub x) (hsub y)

private lemma pairwise_disjoint_of_ne {α β : Type*} {l : List α} {f : α → Finset β}
    (h : List.Pairwise Disjoint (l.map f)) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    Disjoint (f x) (f y) := by
  induction l with
  | nil => simp at hx
  | cons z zs ih =>
    rw [List.map_cons, List.pairwise_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl hne
    · exact h.1 _ (List.mem_map_of_mem hy')
    · exact (h.1 _ (List.mem_map_of_mem hx')).symm
    · exact ih h.2 hx' hy'

private lemma card_foldr_union_eq_sum {α β : Type*} [DecidableEq β] (l : List α)
    (f : α → Finset β) (hdisj : List.Pairwise Disjoint (l.map f)) :
    (l.foldr (fun x acc ↦ f x ∪ acc) ∅).card = (l.map fun x ↦ (f x).card).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.pairwise_cons] at hdisj
    have hdisj_u : Disjoint (f x) (xs.foldr (fun z acc ↦ f z ∪ acc) ∅) := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      obtain ⟨z, hz, hyz⟩ := (mem_foldr_union_iff xs f y).mp hy2
      exact Finset.disjoint_left.mp (hdisj.1 (f z) (List.mem_map_of_mem hz)) hy1 hyz
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [Finset.card_union_of_disjoint hdisj_u, ih hdisj.2]

private lemma card_sdiff_sub_of_subset {α : Type*} [DecidableEq α] {A B C : Finset α}
    (hBC : B ⊆ C) (hCA : C ⊆ A) :
    ((A \ C).card : ℝ) = ((A \ B).card : ℝ) - ((C \ B).card : ℝ) := by
  have hnat : (A \ C).card + (C \ B).card = (A \ B).card := by
    have hdisj : Disjoint (A \ C) (C \ B) := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
      (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h3⟩); exacts [⟨h1, fun h ↦ h2 (hBC h)⟩, ⟨hCA h1, h3⟩],
      fun ⟨h1, h2⟩ ↦ by by_cases h : x ∈ C; exacts [Or.inr ⟨h, h2⟩, Or.inl ⟨h1, h⟩]⟩
  have hreal : ((A \ C).card : ℝ) + ((C \ B).card : ℝ) = ((A \ B).card : ℝ) := by
    exact_mod_cast hnat
  linarith

private lemma packStageAux_spec {Γ : Type*} [Group Γ] (E : ℕ → Finset Γ) (G : GoodSets Γ)
    {m : ℕ} (τ : Γ → Equiv.Perm (Fin m)) (s R : ℕ) (hsR : s < R) (hEs_sub : E s ⊆ G.sym)
    {β : ℝ} (hβ_lt1 : β < 1) (hEs_pos : 0 < (E s).card)
    (C_old B_s : Finset (Fin m)) (hB_good : ∀ c ∈ Finset.univ \ B_s, isGoodRoot G.all τ c)
    (fuel : ℕ) (C_curr : Finset (Fin m)) (tiles : List (ℕ × Finset Γ × Fin m))
    (hfuel : (Finset.univ \ C_curr).card < fuel)
    (hC_old : C_old ⊆ C_curr) (hstate : PackingState E G τ β R C_curr tiles) :
    let res := packStageAux E τ s β B_s fuel C_curr tiles
    C_old ⊆ res.1 ∧ PackingState E G τ β R res.1 res.2 ∧
      (∀ c ∈ Finset.univ \ B_s,
        (((E s).filter fun h ↦ τ h c ∉ res.1).card : ℝ) < (1 - β) * ((E s).card : ℝ)) ∧
      (∀ tile ∈ res.2, tile ∈ tiles ∨ tile.1 = s) := by
  induction fuel generalizing C_curr tiles with
  | zero => exact absurd hfuel (Nat.not_lt_zero _)
  | succ fuel ih =>
    dsimp only [packStageAux]
    by_cases hex : ∃ c ∈ Finset.univ \ B_s,
        (1 - β) * ((E s).card : ℝ) ≤ (((E s).filter fun h ↦ τ h c ∉ C_curr).card : ℝ)
    · rw [dite_eq_left_of_eq_true (eq_true hex)]
      set c := Classical.choose hex
      have hc_spec := Classical.choose_spec hex
      set E' := (E s).filter fun h ↦ τ h c ∉ C_curr
      set T' := E'.image fun h ↦ τ h c
      have hT'_eq : T' = tileSet τ (s, E', c) := rfl
      have hc_good : isGoodRoot G.all τ c := hB_good c hc_spec.1
      have hE'_sub : E' ⊆ E s := Finset.filter_subset _ _
      have hT'_card : T'.card = E'.card :=
        Finset.card_image_of_injOn (((isGoodRoot_injOn G hc_good).mono hEs_sub).mono hE'_sub)
      have hT'_pos : 0 < T'.card := by
        have hposR : (0 : ℝ) < (E'.card : ℝ) := by
          have := mul_pos (sub_pos.mpr hβ_lt1) (Nat.cast_pos (α := ℝ).mpr hEs_pos)
          linarith [hc_spec.2]
        rw [hT'_card]; exact Nat.cast_pos.mp hposR
      have hT'_disj : Disjoint T' C_curr := Finset.disjoint_left.mpr fun _ hxT hxC ↦ by
        rcases Finset.mem_image.mp hxT with ⟨h, hhE', rfl⟩
        exact (Finset.mem_filter.mp hhE').2 hxC
      have hcompl_lt : (Finset.univ \ (C_curr ∪ T')).card < fuel := by
        have hdiff : Finset.univ \ (C_curr ∪ T') = (Finset.univ \ C_curr) \ T' := by
          ext x; simp [not_or]
        have hsubT : T' ⊆ Finset.univ \ C_curr := fun x hx ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hT'_disj hx⟩
        have hcard_le := Finset.card_le_card hsubT
        rw [hdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsubT]; omega
      have hstate_next : PackingState E G τ β R (C_curr ∪ T') ((s, E', c) :: tiles) := by
        refine ⟨fun tile ht ↦ ?_, fun tile ht ↦ ?_, fun tile ht ↦ ?_, fun tile ht ↦ ?_, ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp ht with rfl | ht'; exacts [hsR, hstate.level_lt tile ht']
        · rcases List.mem_cons.mp ht with rfl | ht'; exacts [hE'_sub, hstate.subset_E tile ht']
        · rcases List.mem_cons.mp ht with rfl | ht'; exacts [hc_spec.2, hstate.card_ge tile ht']
        · rcases List.mem_cons.mp ht with rfl | ht'; exacts [hc_good, hstate.good_root tile ht']
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun S' hS' ↦ ?_, hstate.pairwise_disjoint⟩
          rcases List.mem_map.mp hS' with ⟨tile, htile, rfl⟩; rw [← hT'_eq]
          refine hT'_disj.mono_right fun x hx ↦ ?_
          rw [hstate.eq_trimmed]
          exact (mem_foldr_union_iff tiles (tileSet τ) x).mpr ⟨tile, htile, hx⟩
        · simp only [unionTrimmed, List.foldr_cons, ← hT'_eq, hstate.eq_trimmed, Finset.union_comm]
        · simp only [unionUntrimmed, List.foldr_cons]
          have huntrim_eq : C_curr ∪ T' = C_curr ∪ (E s).image (fun h ↦ τ h c) := by
            ext x; simp only [Finset.mem_union, Finset.mem_image, T', E', Finset.mem_filter]
            refine ⟨by rintro (h1 | ⟨h, ⟨h2, _⟩, rfl⟩); exacts [Or.inl h1, Or.inr ⟨h, h2, rfl⟩],
              ?_⟩
            rintro (h1 | ⟨h, h2, rfl⟩)
            · exact Or.inl h1
            · by_cases hC : τ h c ∈ C_curr; exacts [Or.inl hC, Or.inr ⟨h, ⟨h2, hC⟩, rfl⟩]
          rw [huntrim_eq, hstate.eq_untrimmed, Finset.union_comm]; rfl
      have hrec := ih (C_curr ∪ T') ((s, E', c) :: tiles) hcompl_lt
        (hC_old.trans Finset.subset_union_left) hstate_next
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun tile htile ↦ ?_⟩
      rcases hrec.2.2.2 tile htile with hmem | hs_eq
      · rcases List.mem_cons.mp hmem with rfl | hmem'; exacts [Or.inr rfl, Or.inl hmem']
      · exact Or.inr hs_eq
    · rw [dite_eq_right_of_eq_false (eq_false hex)]; push Not at hex
      exact ⟨hC_old, hstate, hex, fun _ ht ↦ Or.inl ht⟩

private lemma stage_double_counting_bound {Γ : Type*} {m : ℕ} (τ : Γ → Equiv.Perm (Fin m))
    (E_s : Finset Γ) (hEs_pos : 0 < E_s.card) {β : ℝ}
    (C_old C_curr B_s : Finset (Fin m))
    (hB_disj : ∀ c ∈ Finset.univ \ B_s, ∀ h ∈ E_s, τ h c ∉ C_old)
    (hstop : ∀ c ∈ Finset.univ \ B_s,
      ((E_s.filter fun h ↦ τ h c ∉ C_curr).card : ℝ) < (1 - β) * (E_s.card : ℝ)) :
    β * ((Finset.univ \ B_s).card : ℝ) ≤ ((C_curr \ C_old).card : ℝ) := by
  let U_s : Finset (Fin m) := Finset.univ \ B_s
  let Δ_s : Finset (Fin m) := C_curr \ C_old
  have hrow : ∀ c ∈ U_s, β * (E_s.card : ℝ) ≤ ((E_s.filter fun h ↦ τ h c ∈ Δ_s).card : ℝ) := by
    intro c hc
    have hsplit : (E_s.filter fun h ↦ τ h c ∈ Δ_s).card +
        (E_s.filter fun h ↦ τ h c ∉ C_curr).card = E_s.card := by
      have heq : (E_s.filter fun h ↦ τ h c ∈ Δ_s) = E_s.filter fun h ↦ ¬ (τ h c ∉ C_curr) :=
        Finset.filter_congr fun h hh ↦ by
          simp only [Δ_s, Finset.mem_sdiff, not_not]
          exact ⟨fun h1 ↦ h1.1, fun h1 ↦ ⟨h1, hB_disj c hc h hh⟩⟩
      rw [heq, add_comm, Finset.card_filter_add_card_filter_not]
    have hsplitR : ((E_s.filter fun h ↦ τ h c ∈ Δ_s).card : ℝ) +
        ((E_s.filter fun h ↦ τ h c ∉ C_curr).card : ℝ) = (E_s.card : ℝ) := by
      exact_mod_cast hsplit
    linarith [hstop c hc,
      show (1 - β) * (E_s.card : ℝ) = (E_s.card : ℝ) - β * (E_s.card : ℝ) by ring]
  have hcol : ∀ h ∈ E_s, ((U_s.filter fun c ↦ τ h c ∈ Δ_s).card : ℝ) ≤ (Δ_s.card : ℝ) := fun h _ ↦
    Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun c ↦ τ h c)
      (fun _ hc ↦ (Finset.mem_filter.mp hc).2) (fun _ _ _ _ heq ↦ (τ h).injective heq))
  have hcomm : ∑ c ∈ U_s, ((E_s.filter fun h ↦ τ h c ∈ Δ_s).card : ℝ) =
      ∑ h ∈ E_s, ((U_s.filter fun c ↦ τ h c ∈ Δ_s).card : ℝ) := by
    have hnat : ∑ c ∈ U_s, (E_s.filter fun h ↦ τ h c ∈ Δ_s).card =
        ∑ h ∈ E_s, (U_s.filter fun c ↦ τ h c ∈ Δ_s).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    exact_mod_cast hnat
  have hlow : (U_s.card : ℝ) * (β * (E_s.card : ℝ)) ≤
      ∑ c ∈ U_s, ((E_s.filter fun h ↦ τ h c ∈ Δ_s).card : ℝ) := by
    simpa using Finset.sum_le_sum hrow
  have hhigh : ∑ h ∈ E_s, ((U_s.filter fun c ↦ τ h c ∈ Δ_s).card : ℝ) ≤
      (E_s.card : ℝ) * (Δ_s.card : ℝ) := by simpa using Finset.sum_le_sum hcol
  have hmul_le : (β * (U_s.card : ℝ)) * (E_s.card : ℝ) ≤ (Δ_s.card : ℝ) * (E_s.card : ℝ) := by
    linarith [show (U_s.card : ℝ) * (β * (E_s.card : ℝ)) = (β * (U_s.card : ℝ)) * (E_s.card : ℝ)
        by ring,
      show (E_s.card : ℝ) * (Δ_s.card : ℝ) = (Δ_s.card : ℝ) * (E_s.card : ℝ) by ring]
  exact (mul_le_mul_iff_of_pos_right (Nat.cast_pos.mpr hEs_pos)).mp hmul_le

private def forbidRootSet {Γ : Type*} [Group Γ] [DecidableEq Γ] (E : ℕ → Finset Γ)
    (F_all : Finset Γ) {m : ℕ} (τ : Γ → Equiv.Perm (Fin m)) (s : ℕ)
    (C_old : Finset (Fin m)) : Finset (Fin m) :=
  C_old ∪ (Finset.univ.filter fun c ↦ ¬ isGoodRoot F_all τ c) ∪
    (Finset.univ.filter fun c ↦ ∃ h ∈ E s, τ h c ∈ C_old)

private lemma card_forbidRootSet_sdiff_le {Γ : Type*} [Group Γ] [DecidableEq Γ] (E : ℕ → Finset Γ)
    (G : GoodSets Γ) {R : ℕ} (hE_sub : ∀ t < R, E t ⊆ G.sym)
    {β : ℝ} (hβ_half : β < 1 / 2) {η : ℝ} (hη : 0 < η)
    (hinv_lt : ∀ s t, s < t → t < R →
      ((((E s).image (·⁻¹) * E t) \ E t).card : ℝ) < η * ((E t).card : ℝ))
    {m : ℕ} (τ : Γ → Equiv.Perm (Fin m))
    {s : ℕ} (hsR : s < R) {C_old : Finset (Fin m)} {tiles : List (ℕ × Finset Γ × Fin m)}
    (hstate : PackingState E G τ β R C_old tiles)
    (htiles_gt : ∀ tile ∈ tiles, s < tile.1) :
    ((forbidRootSet E G.all τ s C_old \ C_old).card : ℝ) ≤
      ((Finset.univ.filter fun c : Fin m ↦ ¬ isGoodRoot G.all τ c).card : ℝ) +
        2 * (R : ℝ) * η * (m : ℝ) := by
  let badR : Finset (Fin m) := Finset.univ.filter fun c : Fin m ↦ ¬ isGoodRoot G.all τ c
  let bdyF : (ℕ × Finset Γ × Fin m) → Finset (Fin m) := fun tile ↦
    (((E s).image (·⁻¹) * E tile.1) \ E tile.1).image fun x ↦ τ x tile.2.2
  let bdy : Finset (Fin m) := tiles.foldr (fun tile acc ↦ bdyF tile ∪ acc) ∅
  have hsub : forbidRootSet E G.all τ s C_old \ C_old ⊆ badR ∪ bdy := by
    intro c₀ hc₀; obtain ⟨hforb, hc₀C⟩ := Finset.mem_sdiff.mp hc₀
    by_cases hgood : isGoodRoot G.all τ c₀
    · refine Finset.mem_union_right _ ?_
      have hexC : ∃ h ∈ E s, τ h c₀ ∈ C_old := by
        simp only [forbidRootSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at hforb
        rcases hforb with (h1 | h2) | h3
        exacts [absurd h1 hc₀C, absurd hgood h2, h3]
      rcases hexC with ⟨h, hhEs, hthC⟩
      rw [hstate.eq_untrimmed] at hthC
      obtain ⟨tile, htile, hmem⟩ := (mem_foldr_union_iff tiles _ (τ h c₀)).mp hthC
      rcases Finset.mem_image.mp hmem with ⟨g, hgEt, heq⟩
      have hctile := hstate.good_root tile htile
      have hhS := hE_sub s hsR hhEs
      have hgS := hE_sub tile.1 (hstate.level_lt tile htile) hgEt
      have h_rel : τ (h⁻¹ * g) tile.2.2 = c₀ := by
        calc τ (h⁻¹ * g) tile.2.2
          _ = τ h⁻¹ (τ g tile.2.2) := hctile.2.1 h⁻¹ (G.sub (G.inv h hhS)) g (G.sub hgS)
          _ = τ h⁻¹ (τ h c₀) := by rw [heq]
          _ = τ (h⁻¹ * h) c₀ := (hgood.2.1 h⁻¹ (G.sub (G.inv h hhS)) h (G.sub hhS)).symm
          _ = c₀ := by rw [inv_mul_cancel, hgood.1]
      have hnotEt : h⁻¹ * g ∉ E tile.1 := fun hin ↦ hc₀C <| by
        rw [hstate.eq_untrimmed]
        exact (mem_foldr_union_iff tiles _ c₀).mpr
          ⟨tile, htile, Finset.mem_image.mpr ⟨h⁻¹ * g, hin, h_rel⟩⟩
      exact (mem_foldr_union_iff tiles bdyF c₀).mpr ⟨tile, htile, Finset.mem_image.mpr ⟨h⁻¹ * g,
        Finset.mem_sdiff.mpr ⟨Finset.mem_mul.mpr
          ⟨h⁻¹, Finset.mem_image_of_mem _ hhEs, g, hgEt, rfl⟩, hnotEt⟩, h_rel⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hgood⟩)
  have hcard_bdy : (bdy.card : ℝ) ≤
      ((tiles.map fun tile ↦ (((E s).image (·⁻¹) * E tile.1) \ E tile.1).card).sum : ℝ) := by
    have hnat : bdy.card ≤
        (tiles.map fun tile ↦ (((E s).image (·⁻¹) * E tile.1) \ E tile.1).card).sum := by
      clear hstate htiles_gt hsub
      induction tiles with
      | nil => simp [bdy]
      | cons t ts ih =>
        simp only [bdy, List.foldr_cons, List.map_cons, List.sum_cons]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le ih)
    exact_mod_cast hnat
  have hsum_list :
      ((tiles.map fun tile ↦ (((E s).image (·⁻¹) * E tile.1) \ E tile.1).card).sum : ℝ) ≤
        2 * η * ((tiles.map fun tile ↦ (tileSet τ tile).card).sum : ℝ) := by
    rw [list_map_natCast_sum, list_map_natCast_sum, ← list_map_mul_sum]
    refine list_map_sum_le_of_forall tiles _ _ fun tile htile ↦ ?_
    have httR := hstate.level_lt tile htile
    have hinj := (isGoodRoot_injOn G (hstate.good_root tile htile)).mono (hE_sub tile.1 httR)
    have htile_card : ((tileSet τ tile).card : ℝ) = (tile.2.1.card : ℝ) := by
      exact_mod_cast Finset.card_image_of_injOn (hinj.mono (hstate.subset_E tile htile))
    have hE_card_le : ((E tile.1).card : ℝ) ≤ 2 * ((tileSet τ tile).card : ℝ) := by
      have hge := hstate.card_ge tile htile
      have := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - β by linarith)
        (Nat.cast_nonneg (α := ℝ) (E tile.1).card)
      linarith
    calc ((((E s).image (·⁻¹) * E tile.1) \ E tile.1).card : ℝ)
      _ ≤ η * ((E tile.1).card : ℝ) := (hinv_lt s tile.1 (htiles_gt tile htile) httR).le
      _ ≤ η * (2 * ((tileSet τ tile).card : ℝ)) := mul_le_mul_of_nonneg_left hE_card_le hη.le
      _ = 2 * η * ((tileSet τ tile).card : ℝ) := by ring
  have hsum_m : ((tiles.map fun tile ↦ (tileSet τ tile).card).sum : ℝ) ≤ (m : ℝ) := by
    rw [← card_foldr_union_eq_sum tiles (tileSet τ) hstate.pairwise_disjoint]
    change ((unionTrimmed τ tiles).card : ℝ) ≤ (m : ℝ)
    rw [← hstate.eq_trimmed]
    exact Nat.cast_le.mpr ((Finset.card_le_univ C_old).trans_eq (Fintype.card_fin m))
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr (Nat.lt_of_le_of_lt (Nat.zero_le s) hsR)
  have hsub_le : ((forbidRootSet E G.all τ s C_old \ C_old).card : ℝ) ≤
      (badR.card : ℝ) + (bdy.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * η by positivity) (Nat.cast_nonneg m)]

private noncomputable def owPackLevels {Γ : Type*} [Group Γ] [DecidableEq Γ] (E : ℕ → Finset Γ)
    (F_all : Finset Γ) {m : ℕ} (τ : Γ → Equiv.Perm (Fin m)) (β : ℝ) (R : ℕ) :
    ℕ → Finset (Fin m) × List (ℕ × Finset Γ × Fin m)
  | 0 => (∅, [])
  | j + 1 =>
      let prev := owPackLevels E F_all τ β R j
      let s := R - (j + 1)
      packStageAux E τ s β (forbidRootSet E F_all τ s prev.1) (m + 1) prev.1 prev.2

private lemma exists_ow_packing {Γ : Type*} [Group Γ] [DecidableEq Γ] (E : ℕ → Finset Γ)
    (G : GoodSets Γ) {R : ℕ} (hR : 0 < R) (hE_sub : ∀ t < R, E t ⊆ G.sym)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_half : β < 1 / 2) {η : ℝ} (hη : 0 < η)
    (hE_pos : ∀ t < R, 0 < (E t).card)
    (hinv_lt : ∀ s t, s < t → t < R →
      ((((E s).image (·⁻¹) * E t) \ E t).card : ℝ) < η * ((E t).card : ℝ))
    {d : ℕ} (hR_pow : (1 - β) ^ R < 1 / (4 * (d : ℝ)))
    (hβ_small : β ≤ 1 / (2 * (d : ℝ))) (hη_small : 2 * (R : ℝ) * η ≤ β / 4)
    {m : ℕ} (τ : Γ → Equiv.Perm (Fin m))
    (hbad_roots : ((Finset.univ.filter fun c : Fin m ↦ ¬ isGoodRoot G.all τ c).card : ℝ) ≤
      (β / 4) * (m : ℝ)) :
    ∃ (C : Finset (Fin m)) (tiles : List (ℕ × Finset Γ × Fin m)),
      PackingState E G τ β R C tiles ∧
      (1 - 1 / (2 * (d : ℝ))) * (m : ℝ) ≤ (C.card : ℝ) := by
  have hinv_j : ∀ j ≤ R,
      PackingState E G τ β R (owPackLevels E G.all τ β R j).1
        (owPackLevels E G.all τ β R j).2 ∧
      (∀ tile ∈ (owPackLevels E G.all τ β R j).2, R - j ≤ tile.1) ∧
      ((Finset.univ \ (owPackLevels E G.all τ β R j).1).card : ℝ) ≤
        (1 - β) ^ j * (m : ℝ) + (β / 2) * (m : ℝ) := by
    intro j hjR; induction j with
    | zero =>
      dsimp only [owPackLevels]
      refine ⟨⟨by simp, by simp, by simp, by simp, List.Pairwise.nil,
        by simp [unionTrimmed], by simp [unionUntrimmed]⟩, by simp, ?_⟩
      rw [Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin, pow_zero, one_mul]
      linarith [show (0 : ℝ) ≤ (β / 2) * (m : ℝ) by positivity]
    | succ j ih =>
      obtain ⟨hstate_j, hgt_j, hcov_j⟩ := ih (Nat.le_of_succ_le hjR)
      let prev := owPackLevels E G.all τ β R j
      let s := R - (j + 1)
      have hsR : s < R := Nat.sub_lt hR (Nat.succ_pos j)
      let B_s := forbidRootSet E G.all τ s prev.1
      have hB_good : ∀ c ∈ Finset.univ \ B_s, isGoodRoot G.all τ c := fun c hc ↦ by
        by_contra hbad
        exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hbad⟩)))
      have hB_disj : ∀ c ∈ Finset.univ \ B_s, ∀ h ∈ E s, τ h c ∉ prev.1 := fun c hc h hh hmem ↦
        (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨h, hh, hmem⟩⟩))
      have hfuel : (Finset.univ \ prev.1).card < m + 1 :=
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))
      have hspec := packStageAux_spec E G τ s R hsR (hE_sub s hsR) (by linarith)
        (hE_pos s hsR) prev.1 B_s hB_good (m + 1) prev.1 prev.2 hfuel subset_rfl hstate_j
      refine ⟨hspec.2.1, fun tile htile ↦ ?_, ?_⟩
      · rcases hspec.2.2.2 tile htile with hmem | h_eq
        · exact Nat.le_trans (Nat.sub_le_sub_left (Nat.le_succ j) R) (hgt_j tile hmem)
        · exact h_eq.ge
      · set C_next := (owPackLevels E G.all τ β R (j + 1)).1
        have hdc := stage_double_counting_bound τ (E s) (hE_pos s hsR) prev.1
          C_next B_s hB_disj hspec.2.2.1
        have hB_sdiff := card_forbidRootSet_sdiff_le E G hE_sub hβ_half hη hinv_lt τ hsR
          hstate_j fun tile htile ↦ by have := hgt_j tile htile; omega
        have hB_err : ((B_s \ prev.1).card : ℝ) ≤ (β / 2) * (m : ℝ) := by
          have := mul_le_mul_of_nonneg_right hη_small (Nat.cast_nonneg (α := ℝ) m); linarith
        have hUs_eq := card_sdiff_sub_of_subset
          (Finset.subset_union_left.trans Finset.subset_union_left : prev.1 ⊆ B_s)
          (Finset.subset_univ B_s)
        have hC_step' : ((Finset.univ \ C_next).card : ℝ) =
            ((Finset.univ \ prev.1).card : ℝ) - ((C_next \ prev.1).card : ℝ) :=
          card_sdiff_sub_of_subset hspec.1 (Finset.subset_univ C_next)
        have hβ_Us : β * ((Finset.univ \ B_s).card : ℝ) =
            β * ((Finset.univ \ prev.1).card : ℝ) - β * ((B_s \ prev.1).card : ℝ) := by
          rw [hUs_eq]; ring
        have hβ_err_mul : β * ((B_s \ prev.1).card : ℝ) ≤ β * ((β / 2) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hB_err hβ_pos.le
        have hstep_ineq : ((Finset.univ \ C_next).card : ℝ) ≤
            (1 - β) * ((Finset.univ \ prev.1).card : ℝ) + β * (β / 2) * (m : ℝ) := by
          linarith [hdc, hβ_Us, hC_step', hβ_err_mul,
            show (1 - β) * ((Finset.univ \ prev.1).card : ℝ) =
              ((Finset.univ \ prev.1).card : ℝ) - β * ((Finset.univ \ prev.1).card : ℝ) by ring]
        have hmul_cov : (1 - β) * ((Finset.univ \ prev.1).card : ℝ) ≤
            (1 - β) ^ (j + 1) * (m : ℝ) + (1 - β) * ((β / 2) * (m : ℝ)) := by
          calc (1 - β) * ((Finset.univ \ prev.1).card : ℝ)
            _ ≤ (1 - β) * ((1 - β) ^ j * (m : ℝ) + (β / 2) * (m : ℝ)) :=
                mul_le_mul_of_nonneg_left hcov_j (by linarith)
            _ = (1 - β) ^ (j + 1) * (m : ℝ) + (1 - β) * ((β / 2) * (m : ℝ)) := by
                rw [pow_succ']; ring
        linarith [show (1 - β) * ((β / 2) * (m : ℝ)) + β * (β / 2) * (m : ℝ) =
          (β / 2) * (m : ℝ) by ring]
  obtain ⟨hstateR, _, hcomplR⟩ := hinv_j R le_rfl
  refine ⟨(owPackLevels E G.all τ β R R).1, (owPackLevels E G.all τ β R R).2, hstateR, ?_⟩
  set C := (owPackLevels E G.all τ β R R).1
  have hsplit : (C.card : ℝ) + ((Finset.univ \ C).card : ℝ) = (m : ℝ) := by
    have hnat : C.card + (Finset.univ \ C).card = m := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C), Finset.card_fin]
    exact_mod_cast hnat
  have h1 := mul_le_mul_of_nonneg_right hR_pow.le (Nat.cast_nonneg (α := ℝ) m)
  have h2 := mul_le_mul_of_nonneg_right
    (show β / 2 ≤ 1 / (4 * (d : ℝ)) by
      linarith [show 1 / (2 * (d : ℝ)) / 2 = 1 / (4 * (d : ℝ)) by ring])
    (Nat.cast_nonneg (α := ℝ) m)
  linarith [show (1 / (4 * (d : ℝ))) * (m : ℝ) + (1 / (4 * (d : ℝ))) * (m : ℝ) =
      (1 / (2 * (d : ℝ))) * (m : ℝ) by ring,
    show (1 - 1 / (2 * (d : ℝ))) * (m : ℝ) = (m : ℝ) - (1 / (2 * (d : ℝ))) * (m : ℝ) by ring]

private lemma rank_ge_of_ow_packing (K : Type*) [Field K] {Γ : Type*} [Group Γ] [DecidableEq Γ]
    [IsDomain (MonoidAlgebra K Γ)] (D : Finset Γ) (h1D : 1 ∈ D)
    (E : ℕ → Finset Γ) (G : GoodSets Γ)
    {R : ℕ} (hD_sub : D ⊆ G.sym) (hDE_sub : ∀ t < R, D * E t ⊆ G.sym)
    {β : ℝ} (hβ_half : β < 1 / 2) {d : ℕ} (hd : 0 < d)
    (h_int_coeff : ∀ t < R,
      (D.card : ℝ) * ((((D * E t) \ E t).card : ℝ) + β * ((E t).card : ℝ)) ≤
        (1 / (4 * (d : ℝ))) * ((E t).card : ℝ))
    {m : ℕ} (τ : Γ → Equiv.Perm (Fin m))
    {C : Finset (Fin m)} {tiles : List (ℕ × Finset Γ × Fin m)}
    (hstate : PackingState E G τ β R C tiles)
    (hC_cov : (1 - 1 / (2 * (d : ℝ))) * (m : ℝ) ≤ (C.card : ℝ))
    {a : MonoidAlgebra K Γ} (haD : a.coeff.support ⊆ D) (ha0 : a ≠ 0) :
    (1 - 1 / (d : ℝ)) * (m : ℝ) ≤ ((permLinearExtension K τ a).rank : ℝ) := by
  let E_int : (ℕ × Finset Γ × Fin m) → Finset Γ := fun tile ↦
    tile.2.1.filter fun h ↦ ∀ g ∈ D, g * h ∈ tile.2.1
  let I_tile : (ℕ × Finset Γ × Fin m) → Finset (Fin m) := fun tile ↦
    (E_int tile).image fun h ↦ τ h tile.2.2
  have hI_card_ge : ∀ tile ∈ tiles,
      (1 - 1 / (2 * (d : ℝ))) * ((tileSet τ tile).card : ℝ) ≤ ((I_tile tile).card : ℝ) := by
    intro ⟨t, E', c⟩ htile
    have htR := hstate.level_lt (t, E', c) htile
    have hE'E := hstate.subset_E (t, E', c) htile
    have hE'card := hstate.card_ge (t, E', c) htile
    have hinj : Set.InjOn (fun h ↦ τ h c) ((D * E t : Finset Γ) : Set Γ) :=
      (isGoodRoot_injOn G (hstate.good_root (t, E', c) htile)).mono
        (Finset.coe_subset.mpr (hDE_sub t htR))
    have hEtD : E t ⊆ D * E t := fun h hh ↦ by
      simpa using Finset.mem_mul.mpr ⟨1, h1D, h, hh, one_mul h⟩
    have hE'D : E' ⊆ D * E t := hE'E.trans hEtD
    have htile_c : (tileSet τ (t, E', c)).card = E'.card :=
      Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr hE'D))
    have hI_c : (I_tile (t, E', c)).card = (E_int (t, E', c)).card :=
      Finset.card_image_of_injOn
        (hinj.mono (Finset.coe_subset.mpr ((Finset.filter_subset _ _).trans hE'D)))
    have hdiff_sub : E' \ E_int (t, E', c) ⊆
        D.biUnion fun g ↦ ((D * E t) \ E').image fun y ↦ g⁻¹ * y := by
      intro h hh; obtain ⟨hhE', hnot⟩ := Finset.mem_sdiff.mp hh
      have hex : ∃ g ∈ D, g * h ∉ E' := by simpa [E_int, hhE'] using hnot
      rcases hex with ⟨g, hgD, hghE'⟩
      exact Finset.mem_biUnion.mpr ⟨g, hgD, Finset.mem_image.mpr ⟨g * h,
        Finset.mem_sdiff.mpr ⟨Finset.mem_mul.mpr ⟨g, hgD, h, hE'E hhE', rfl⟩, hghE'⟩,
        inv_mul_cancel_left g h⟩⟩
    have hdiff_le : ((E' \ E_int (t, E', c)).card : ℝ) ≤
        (D.card : ℝ) * (((D * E t) \ E').card : ℝ) := by
      have h1 := (Finset.card_le_card hdiff_sub).trans Finset.card_biUnion_le
      have h2 : ∑ g ∈ D, (((D * E t) \ E').image fun y ↦ g⁻¹ * y).card ≤
          D.card * ((D * E t) \ E').card :=
        (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le).trans (by simp)
      exact_mod_cast h1.trans h2
    have hsdiff_split : (((D * E t) \ E').card : ℝ) =
        (((D * E t) \ E t).card : ℝ) + ((E t \ E').card : ℝ) := by
      linarith [card_sdiff_sub_of_subset hE'E hEtD]
    have hEt_sdiff : ((E t \ E').card : ℝ) ≤ β * ((E t).card : ℝ) := by
      have hreal : ((E t \ E').card : ℝ) + (E'.card : ℝ) = ((E t).card : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hE'E
      linarith
    have hEt_le : ((E t).card : ℝ) ≤ 2 * (E'.card : ℝ) := by
      have := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - β by linarith)
        (Nat.cast_nonneg (α := ℝ) (E t).card)
      linarith
    have hdiff_bound : ((E' \ E_int (t, E', c)).card : ℝ) ≤
        (1 / (2 * (d : ℝ))) * (E'.card : ℝ) := by
      have h1 := h_int_coeff t htR
      have h3 : (D.card : ℝ) * (((D * E t) \ E').card : ℝ) ≤
          (1 / (4 * (d : ℝ))) * ((E t).card : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) D.card]
      have h4 : (1 / (4 * (d : ℝ))) * ((E t).card : ℝ) ≤ (1 / (2 * (d : ℝ))) * (E'.card : ℝ) := by
        calc (1 / (4 * (d : ℝ))) * ((E t).card : ℝ)
          _ ≤ (1 / (4 * (d : ℝ))) * (2 * (E'.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hEt_le (by positivity)
          _ = (1 / (2 * (d : ℝ))) * (E'.card : ℝ) := by ring
      linarith
    have hE'_split : ((E_int (t, E', c)).card : ℝ) + ((E' \ E_int (t, E', c)).card : ℝ) =
        (E'.card : ℝ) := by
      have hnat : (E_int (t, E', c)).card + (E' \ E_int (t, E', c)).card = E'.card := by
        rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      exact_mod_cast hnat
    rw [htile_c, hI_c]
    linarith [show (1 - 1 / (2 * (d : ℝ))) * (E'.card : ℝ) =
      (E'.card : ℝ) - (1 / (2 * (d : ℝ))) * (E'.card : ℝ) by ring]
  let I_all : Finset (Fin m) := tiles.foldr (fun tile acc ↦ I_tile tile ∪ acc) ∅
  have hdisj_I := pairwise_disjoint_map_of_subset tiles I_tile (tileSet τ)
    (fun _ ↦ Finset.image_subset_image (Finset.filter_subset _ _)) hstate.pairwise_disjoint
  have hI_all_card : (1 - 1 / (d : ℝ)) * (m : ℝ) ≤ (I_all.card : ℝ) := by
    have hcard_eq : (I_all.card : ℝ) = ((tiles.map fun tile ↦ (I_tile tile).card).sum : ℝ) := by
      exact_mod_cast card_foldr_union_eq_sum tiles I_tile hdisj_I
    have hsum_ge : (1 - 1 / (2 * (d : ℝ))) * (C.card : ℝ) ≤
        ((tiles.map fun tile ↦ (I_tile tile).card).sum : ℝ) := by
      rw [hstate.eq_trimmed]
      change (1 - 1 / (2 * (d : ℝ))) *
        ((tiles.foldr (fun tile acc ↦ tileSet τ tile ∪ acc) ∅).card : ℝ) ≤ _
      rw [card_foldr_union_eq_sum tiles (tileSet τ) hstate.pairwise_disjoint,
        list_map_natCast_sum, list_map_natCast_sum, ← list_map_mul_sum]
      exact list_map_sum_le_of_forall tiles _ _ hI_card_ge
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hfac : 0 ≤ 1 - 1 / (2 * (d : ℝ)) := by
      have : 1 / (2 * (d : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
      linarith
    have hprod : (1 - 1 / (d : ℝ)) ≤ (1 - 1 / (2 * (d : ℝ))) * (1 - 1 / (2 * (d : ℝ))) := by
      have : 0 ≤ (1 / (2 * (d : ℝ))) ^ 2 := sq_nonneg _
      linarith [show (1 - 1 / (2 * (d : ℝ))) * (1 - 1 / (2 * (d : ℝ))) =
        1 - 1 / (d : ℝ) + (1 / (2 * (d : ℝ))) ^ 2 by field_simp; ring]
    have hsq : (1 - 1 / (d : ℝ)) * (m : ℝ) ≤ (1 - 1 / (2 * (d : ℝ))) * (C.card : ℝ) := by
      calc (1 - 1 / (d : ℝ)) * (m : ℝ)
        _ ≤ ((1 - 1 / (2 * (d : ℝ))) * (1 - 1 / (2 * (d : ℝ)))) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg m)
        _ = (1 - 1 / (2 * (d : ℝ))) * ((1 - 1 / (2 * (d : ℝ))) * (m : ℝ)) := by ring
        _ ≤ (1 - 1 / (2 * (d : ℝ))) * (C.card : ℝ) := mul_le_mul_of_nonneg_left hC_cov hfac
    linarith
  let V_I : Submodule K (Fin m → K) :=
    Submodule.span K ((fun i : Fin m ↦ Pi.single i (1 : K)) '' (I_all : Set (Fin m)))
  let φa := permLinearExtension K τ a
  have hφa_eq : φa = ∑ g ∈ D, a.coeff g • permRepMatrix K (τ g) := by
    rw [show φa = permLinearExtension K τ a from rfl]; nth_rw 1 [monoidAlgebra_eq_sum_single haD]
    rw [map_sum]; exact Finset.sum_congr rfl fun g _ ↦ permLinearExtension_single K τ g (a.coeff g)
  have hmap_in_tile : ∀ tile ∈ tiles, ∀ g ∈ D, ∀ j₀ ∈ I_tile tile,
      τ g j₀ ∈ tileSet τ tile := by
    intro ⟨t, E', c⟩ htile g hgD j₀ hj₀I
    rcases Finset.mem_image.mp hj₀I with ⟨h, hhInt, rfl⟩
    obtain ⟨hhE', hint⟩ := Finset.mem_filter.mp hhInt
    have hhS := hDE_sub t (hstate.level_lt (t, E', c) htile)
      (Finset.mem_mul.mpr ⟨1, h1D, h, hstate.subset_E (t, E', c) htile hhE', one_mul h⟩)
    rw [← (hstate.good_root (t, E', c) htile).2.1 g (G.sub (hD_sub hgD)) h (G.sub hhS)]
    exact Finset.mem_image_of_mem _ (hint g hgD)
  have hinj_V : LinearMap.ker (φa.mulVecLin.comp V_I.subtype) = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro ⟨u, hu⟩ hker
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      Matrix.mulVecLin_apply] at hker
    ext i
    have hsupp_u : ∀ j : Fin m, u j ≠ 0 → j ∈ I_all := by
      clear hker; induction hu using Submodule.span_induction with
      | mem v hv =>
        rcases hv with ⟨j₀, hj₀, rfl⟩; intro j hj
        by_cases hjj : j = j₀
        · subst hjj; exact hj₀
        · simp [hjj] at hj
      | zero => intro _ hj; simp at hj
      | add v₁ v₂ _ _ ih₁ ih₂ =>
        intro j hj; rw [Pi.add_apply] at hj
        by_cases h1 : v₁ j = 0
        · exact ih₂ j fun h2 ↦ hj (by rw [h1, h2, add_zero])
        · exact ih₁ j h1
      | smul c v _ ih =>
        intro j hj; rw [Pi.smul_apply, smul_eq_mul] at hj; exact ih j (right_ne_zero_of_mul hj)
    have hblock : ∀ tile ∈ tiles, ∀ j ∈ I_tile tile, u j = 0 := by
      intro ⟨t, E', c⟩ htile
      let u_t : Fin m → K := fun j ↦ if j ∈ I_tile (t, E', c) then u j else 0
      have h_ut_zero : φa *ᵥ u_t = 0 := by
        ext j; by_cases hjS : j ∈ tileSet τ (t, E', c)
        · have hagree : (φa *ᵥ u) j = (φa *ᵥ u_t) j := by
            rw [hφa_eq, Matrix.sum_mulVec, Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_apply]
            refine Finset.sum_congr rfl fun g hgD ↦ ?_
            rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply]
            congr 1; rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
            refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
            by_cases hmat : permRepMatrix K (τ g) j j₀ = 0
            · rw [hmat, zero_mul, zero_mul]
            · rw [permRepMatrix_apply] at hmat
              have hj_eq : τ g j₀ = j := by by_contra hne; simp [hne] at hmat
              by_cases hj₀I : j₀ ∈ I_tile (t, E', c)
              · simp [u_t, hj₀I]
              · have hu0 : u j₀ = 0 := by
                  by_contra hu_ne
                  obtain ⟨tile', htile', hj₀I'⟩ :=
                    (mem_foldr_union_iff tiles I_tile j₀).mp (hsupp_u j₀ hu_ne)
                  have hne_tile : tile' ≠ (t, E', c) := fun h ↦ hj₀I (h ▸ hj₀I')
                  exact Finset.disjoint_left.mp
                    (pairwise_disjoint_of_ne hstate.pairwise_disjoint htile' htile hne_tile)
                    (hj_eq ▸ hmap_in_tile tile' htile' g hgD j₀ hj₀I') hjS
                simp [u_t, hj₀I, hu0]
          rw [← hagree, hker, Pi.zero_apply]
        · by_contra hne
          rw [hφa_eq, Matrix.sum_mulVec, Finset.sum_apply] at hne
          obtain ⟨g, hgD, hg0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at hg0
          have hmul0 := right_ne_zero_of_mul hg0; rw [Matrix.mulVec, dotProduct] at hmul0
          obtain ⟨j₀, _, hj₀0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmul0
          have hj₀I : j₀ ∈ I_tile (t, E', c) := by
            by_contra hnot; exact right_ne_zero_of_mul hj₀0 (by simp [u_t, hnot])
          have hmat0 := left_ne_zero_of_mul hj₀0; rw [permRepMatrix_apply] at hmat0
          have hj_eq : τ g j₀ = j := by by_contra hne'; simp [hne'] at hmat0
          exact hjS (hj_eq ▸ hmap_in_tile (t, E', c) htile g hgD j₀ hj₀I)
      let x_t : MonoidAlgebra K Γ := ∑ h ∈ E_int (t, E', c), MonoidAlgebra.single h (u (τ h c))
      have hax_zero : a * x_t = 0 := by
        have hsupp_ax : (a * x_t).coeff.support ⊆ D * E t := by
          refine (coeff_support_mul_subset a x_t).trans (Finset.mul_subset_mul haD ?_)
          intro h hh; rw [Finsupp.mem_support_iff, coeff_finset_sum_apply] at hh
          obtain ⟨h', hh'Int, hne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
          rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hne0
          have heq : h' = h := by by_contra hne; simp [hne] at hne0
          subst heq
          exact hstate.subset_E (t, E', c) htile (Finset.filter_subset _ _ hh'Int)
        ext w; rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        by_cases hw : w ∈ D * E t
        · have hc := hstate.good_root (t, E', c) htile
          have htR := hstate.level_lt (t, E', c) htile
          have hinj : Set.InjOn (fun y ↦ τ y c) ((D * E t : Finset Γ) : Set Γ) :=
            (isGoodRoot_injOn G hc).mono (Finset.coe_subset.mpr (hDE_sub t htR))
          have hcoeff_eq : (a * x_t).coeff w = (φa *ᵥ u_t) (τ w c) := by
            conv_lhs => rw [monoidAlgebra_eq_sum_single haD]
            rw [Finset.sum_mul, coeff_finset_sum_apply, hφa_eq, Matrix.sum_mulVec, Finset.sum_apply]
            refine Finset.sum_congr rfl fun g hgD ↦ ?_
            rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
              Finset.mul_sum, Finset.mul_sum, coeff_finset_sum_apply]
            refine eq_comm.mp ?_
            rw [← Finset.sum_subset (Finset.subset_univ (I_tile (t, E', c))) fun j _ hjI ↦ by
              simp [u_t, hjI]]
            rw [Finset.sum_image (hinj.mono fun h hh ↦ Finset.mem_mul.mpr ⟨1, h1D, h,
              hstate.subset_E (t, E', c) htile (Finset.filter_subset _ _ hh), one_mul h⟩)]
            refine Finset.sum_congr rfl fun h hhInt ↦ ?_
            have hhEt := hstate.subset_E (t, E', c) htile (Finset.filter_subset _ _ hhInt)
            have hhS := hDE_sub t htR (Finset.mem_mul.mpr ⟨1, h1D, h, hhEt, one_mul h⟩)
            have hgh_mem : g * h ∈ D * E t := Finset.mem_mul.mpr ⟨g, hgD, h, hhEt, rfl⟩
            have hjI : τ h c ∈ I_tile (t, E', c) := Finset.mem_image_of_mem _ hhInt
            simp only [u_t, hjI, ↓reduceIte, permRepMatrix_apply, MonoidAlgebra.single_mul_single,
              MonoidAlgebra.coeff_single, Finsupp.single_apply,
              ← hc.2.1 g (G.sub (hD_sub hgD)) h (G.sub hhS)]
            by_cases hghw : g * h = w
            · subst hghw; simp
            · have hne_τ : τ (g * h) c ≠ τ w c := fun heq ↦ hghw (hinj hgh_mem hw heq)
              simp [hghw, hne_τ]
          rw [hcoeff_eq, h_ut_zero, Pi.zero_apply]
        · by_contra hne; exact hw (hsupp_ax (Finsupp.mem_support_iff.mpr hne))
      have hxt_zero : x_t = 0 := (mul_eq_zero.mp hax_zero).resolve_left ha0
      intro j hjI; rcases Finset.mem_image.mp hjI with ⟨h, hhInt, rfl⟩
      have h0 := congrArg (fun f : MonoidAlgebra K Γ ↦ f.coeff h) hxt_zero
      rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_finset_sum_apply] at h0
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply] at h0
      rw [Finset.sum_eq_single h] at h0
      · simpa using h0
      · intro h' _ hh'; simp [hh']
      · intro hh'; exact absurd hhInt hh'
    by_cases hui : u i = 0
    · exact hui
    · obtain ⟨tile, htile, hiI⟩ := (mem_foldr_union_iff tiles I_tile i).mp (hsupp_u i hui)
      exact hblock tile htile i hiI
  have hrn := (φa.mulVecLin.comp V_I.subtype).finrank_range_add_finrank_ker
  rw [hinj_V, finrank_bot, add_zero, finrank_span_single_image] at hrn
  have hrange_le : LinearMap.range (φa.mulVecLin.comp V_I.subtype) ≤
      LinearMap.range φa.mulVecLin := by rintro _ ⟨v, rfl⟩; exact ⟨v.1, rfl⟩
  exact hI_all_card.trans (Nat.cast_le.mpr (hrn ▸ Submodule.finrank_mono hrange_le))

/-- If `Γ` is a discrete amenable group such that `MonoidAlgebra K Γ` has no zero divisors, then
the `K`-linear extension `k ↦ permLinearExtension K (σ k)` of any sofic approximation sequence `σ`
of `Γ` is a linear sofic approximation of `MonoidAlgebra K Γ` with respect to every finite subset
`S : Finset (MonoidAlgebra K Γ)`. -/
theorem isLinearSoficApprox_permLinearExtension
    (K : Type*) [Field K] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [TauCeti.Amenable Γ] [IsDomain (MonoidAlgebra K Γ)] (S : Finset (MonoidAlgebra K Γ))
    {n : ℕ → ℕ} {σ : ∀ k, Γ → Equiv.Perm (Fin (n k))}
    (hσ : IsSoficApproxSeq σ) :
    IsLinearSoficApprox K S (fun k ↦ permLinearExtension K (σ k)) := by
  classical
  rw [isLinearSoficApprox_iff]; intro d hd
  let D₀ : Finset Γ := S.biUnion (fun s ↦ s.coeff.support) ∪ {1}
  let D : Finset Γ := wordFinset D₀ d
  have h1D : 1 ∈ D := one_mem_wordFinset D₀ d
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let β : ℝ := 1 / (8 * (d : ℝ) * ((D.card : ℝ) + 1))
  have hβ_pos : 0 < β := by positivity
  have hβ_small : β ≤ 1 / (2 * (d : ℝ)) := by
    dsimp only [β]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hD0 : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg _; nlinarith
  have hβ_half : β < 1 / 2 := by
    dsimp only [β]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hD0 : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg _; nlinarith
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (4 * (d : ℝ)) by positivity)
    (show 1 - β < 1 by linarith)
  let R : ℕ := r + 1
  have hR : 0 < R := Nat.succ_pos r
  have hR_pow : (1 - β) ^ R < 1 / (4 * (d : ℝ)) := by
    calc (1 - β) ^ R = (1 - β) ^ r * (1 - β) := pow_succ (1 - β) r
      _ ≤ (1 - β) ^ r * 1 := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) r)
      _ < 1 / (4 * (d : ℝ)) := by simpa using hr
  let η : ℝ := β / (8 * (R : ℝ))
  have hη : 0 < η := by positivity
  have hη_small : 2 * (R : ℝ) * η ≤ β / 4 := by
    dsimp only [η]; have hR0 : (R : ℝ) ≠ 0 := by positivity
    linarith [show 2 * (R : ℝ) * (β / (8 * (R : ℝ))) = β / 4 by field_simp; ring]
  let E : ℕ → Finset Γ := foelnerTower D η hη
  let G : GoodSets Γ := foelnerGoodSets D E R
  have h_int_coeff : ∀ t < R,
      (D.card : ℝ) * ((((D * E t) \ E t).card : ℝ) + β * ((E t).card : ℝ)) ≤
        (1 / (4 * (d : ℝ))) * ((E t).card : ℝ) := by
    intro t _
    have hD_lt := foelnerTower_mul_D_sdiff_lt D hη t
    have hEt_pos : (0 : ℝ) < ((E t).card : ℝ) :=
      Nat.cast_pos.mpr (foelnerTower_nonempty D hη t).card_pos
    have hη_le_β : η ≤ β := by
      dsimp only [η]; rw [div_le_iff₀ (by positivity)]
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      nlinarith
    have hsum_le : (((D * E t) \ E t).card : ℝ) + β * ((E t).card : ℝ) ≤
        2 * β * ((E t).card : ℝ) := by
      have := mul_le_mul_of_nonneg_right hη_le_β hEt_pos.le; linarith
    have hDβ : (D.card : ℝ) * (2 * β) ≤ 1 / (4 * (d : ℝ)) := by
      dsimp only [β]
      have hrew : (D.card : ℝ) * (2 * (1 / (8 * (d : ℝ) * ((D.card : ℝ) + 1)))) =
          (2 * (D.card : ℝ)) / (8 * (d : ℝ) * ((D.card : ℝ) + 1)) := by ring
      rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
      have hD0 : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg _; nlinarith
    calc (D.card : ℝ) * ((((D * E t) \ E t).card : ℝ) + β * ((E t).card : ℝ))
      _ ≤ (D.card : ℝ) * (2 * β * ((E t).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
      _ = ((D.card : ℝ) * (2 * β)) * ((E t).card : ℝ) := by ring
      _ ≤ (1 / (4 * (d : ℝ))) * ((E t).card : ℝ) :=
          mul_le_mul_of_nonneg_right hDβ hEt_pos.le
  filter_upwards [eventually_card_goodMulSet_ge hσ D hd,
    eventually_card_not_isGoodRoot_le hσ G.all (show 0 < β / 4 by positivity)] with k hgood_k hbad_k
  rw [isDApprox_iff]
  refine ⟨hd, goodMulSubmodule K D (σ k), ?_, ?_, ?_⟩
  · intro x hx y hy u hu
    exact mulVec_eq_of_mem_goodMulSubmodule K D (σ k)
      (coeff_support_subset_wordFinset S d hx) (coeff_support_subset_wordFinset S d hy) hu
  · rw [goodMulSubmodule, finrank_span_single_image]; exact hgood_k
  · intro a ha ha0
    obtain ⟨C, tiles, hstate, hC_cov⟩ := exists_ow_packing E G hR
      (foelnerGoodSets_E_subset_sym D E R) hβ_pos hβ_half hη
      (fun t _ ↦ (foelnerTower_nonempty D hη t).card_pos)
      (fun s t hst _ ↦ foelnerTower_inv_mul_sdiff_lt D hη hst)
      hR_pow hβ_small hη_small (σ k) hbad_k
    rw [Matrix.normRank_def]
    refine (le_div_iff₀ (Nat.cast_pos.mpr (hσ.pos k))).mpr ?_
    exact rank_ge_of_ow_packing K D h1D E G (foelnerGoodSets_subset_sym D E R)
      (foelnerGoodSets_DE_subset_sym D E R) hβ_half hd h_int_coeff (σ k) hstate hC_cov
      (coeff_support_subset_wordFinset S d ha) ha0

/-- For a sequence of group homomorphisms `σ k : Γ →* Equiv.Perm (Fin (n k))` forming a sofic
approximation sequence of an amenable group `Γ` with `[IsDomain (MonoidAlgebra K Γ)]`, the induced
`K`-algebra homomorphisms `k ↦ (permAlgExtension K (σ k)).toLinearMap` form a linear sofic
approximation of `MonoidAlgebra K Γ`. -/
theorem isLinearSoficApprox_permAlgExtension
    (K : Type*) [Field K] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [TauCeti.Amenable Γ] [IsDomain (MonoidAlgebra K Γ)] (S : Finset (MonoidAlgebra K Γ))
    {n : ℕ → ℕ} (σ : ∀ k, Γ →* Equiv.Perm (Fin (n k)))
    (hσ : IsSoficApproxSeq (fun k ↦ ⇑(σ k))) :
    IsLinearSoficApprox K S (fun k ↦ (permAlgExtension K (σ k)).toLinearMap) := by
  have hfun : (fun k ↦ (permAlgExtension K (σ k)).toLinearMap) =
      (fun k ↦ permLinearExtension K (σ k)) :=
    funext fun k ↦ permAlgExtension_toLinearMap K (σ k)
  rw [hfun]
  exact isLinearSoficApprox_permLinearExtension K S hσ

end GroupAlgebraLinearSofic

end Papers.arxiv_2602_05039
