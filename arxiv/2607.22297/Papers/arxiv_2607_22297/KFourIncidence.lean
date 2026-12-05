module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, "On the Maximality of
   Additive Codes", arXiv:2607.22297 (v1), https://arxiv.org/abs/2607.22297. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2607_22297.KFourSubspaces

import Mathlib.Data.Fintype.Perm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Logic.Equiv.Sum

/-!
# Weight Distribution and Incidence Counting for $K_4$-Star Subspaces (`lem:K4`)

This module builds on `BinarySixBlock` and `KFourSubspaces` to formalize the uniqueness,
cardinality, weight-distribution, and incidence-counting parts of Lemma `lem:K4` from Section 7
("An Extendable Additive Code with No Additive Extension") of Alderson (`arXiv:2607.22297v1`),
under standard Lean axioms:

1. Exact weight counts inside every `W ∈ W34`: four vectors of Hamming weight `3`
   (`ncard_weight_three_of_mem_W34`) and three vectors of Hamming weight `4`
   (`ncard_weight_four_of_mem_W34`).
2. Uniqueness of the $K_4$-edge identification up to $\mathrm{Aut}(K_4)$ (`starSubspace_eq_iff`,
   `starSubspace_eq_iff_perm`), together with $|\mathrm{Aut}(K_4)| = 24$
   (`card_aut_completeGraph_four`), finiteness (`finite_W34`), and `W34.ncard = 30` (`ncard_W34`).
3. $S_6$-transitivity and double-counting incidence results: every weight-`3` or weight-`4` vector
   in $\mathbb{F}_2^6$ lies in exactly `6` subspaces of `W34` (`ncard_W34_weight_three`,
   `ncard_W34_weight_four`), while nonzero vectors of other weights lie in `0`
   (`ncard_W34_weight_ne`).

## Main declarations

* `ncard_weight_three_of_mem_W34`, `ncard_weight_four_of_mem_W34`
* `starSubspace_eq_iff`, `starSubspace_eq_iff_perm`, `card_aut_completeGraph_four`
* `finite_W34`, `ncard_W34`
* `ncard_W34_weight_three`, `ncard_W34_weight_four`, `ncard_W34_weight_ne`

## Source correspondence

Citing `Additive-Extensions-Arxiv.tex` (`arXiv:2607.22297v1`):

* Section `\label{sec:counter}`, Lemma `\label{lem:K4}` (uniqueness up to $\mathrm{Aut}(K_4)$,
  $|\mathcal{W}| = 30$, $(4, 3)$ weight distribution, and incidence counts):
  `ncard_weight_three_of_mem_W34`, `ncard_weight_four_of_mem_W34`, `starSubspace_eq_iff`,
  `starSubspace_eq_iff_perm`, `card_aut_completeGraph_four`, `finite_W34`, `ncard_W34`,
  `ncard_W34_weight_three`, `ncard_W34_weight_four`, `ncard_W34_weight_ne`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22297

/-! ### Weight Counts, `Aut(K_4)` Uniqueness, and Incidence Counting for `W34` -/

section KFour

private lemma ncard_weight_three_starSubspace
    (e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) :
    {v : Fin 6 → ZMod 2 | v ∈ starSubspace e ∧ hammingNorm v = 3}.ncard = 4 := by
  have heq : {v : Fin 6 → ZMod 2 | v ∈ starSubspace e ∧ hammingNorm v = 3} =
      Set.range (starVec e) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨hv, hwt⟩
      rcases (mem_starSubspace_iff e).mp hv with rfl | ⟨u, rfl⟩ | ⟨u, w, huw, rfl⟩
      · simp at hwt
      · exact ⟨u, rfl⟩
      · rw [hammingNorm_starVec_add e huw] at hwt; omega
    · rintro ⟨u, rfl⟩
      exact ⟨starVec_mem_starSubspace e u, hammingNorm_starVec e u⟩
  rw [heq]
  have hinj := starVec_injective e
  have hcongr : (Set.univ : Set (Fin 4)).ncard = (Set.range (starVec e)).ncard :=
    Set.ncard_congr (fun u _ ↦ starVec e u) (fun u _ ↦ ⟨u, rfl⟩)
      (fun u v _ _ h ↦ hinj h)
      (fun b hb ↦ by rcases hb with ⟨u, rfl⟩; exact ⟨u, trivial, rfl⟩)
  rw [← hcongr, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every `W ∈ W34` contains exactly `4` vectors of Hamming weight `3`. -/
theorem ncard_weight_three_of_mem_W34
    {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)} (hW : W ∈ W34) :
    {v : Fin 6 → ZMod 2 | v ∈ W ∧ hammingNorm v = 3}.ncard = 4 := by
  rcases exists_edgeEquiv_eq_of_mem_W34 hW with ⟨e, rfl⟩
  exact ncard_weight_three_starSubspace e

/-- Every `W ∈ W34` contains exactly `3` vectors of Hamming weight `4`. -/
theorem ncard_weight_four_of_mem_W34
    {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)} (hW : W ∈ W34) :
    {v : Fin 6 → ZMod 2 | v ∈ W ∧ hammingNorm v = 4}.ncard = 3 := by
  classical
  have hW' := mem_W34_iff.mp hW
  let _ : Fintype W := Fintype.ofFinite W
  have hcardW : Fintype.card W = 8 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card, hW'.1]; decide
  let S3 : Finset W := Finset.univ.filter fun w : W ↦ hammingNorm (w : Fin 6 → ZMod 2) = 3
  let S4 : Finset W := Finset.univ.filter fun w : W ↦ hammingNorm (w : Fin 6 → ZMod 2) = 4
  let S0 : Finset W := {(0 : W)}
  have hdisj03 : Disjoint S0 S3 := by
    rw [Finset.disjoint_left]
    intro w hw0 hw3
    simp only [S0, Finset.mem_singleton] at hw0
    simp only [S3, Finset.mem_filter] at hw3
    subst hw0
    simp at hw3
  have hdisj04 : Disjoint S0 S4 := by
    rw [Finset.disjoint_left]
    intro w hw0 hw4
    simp only [S0, Finset.mem_singleton] at hw0
    simp only [S4, Finset.mem_filter] at hw4
    subst hw0
    simp at hw4
  have hdisj34 : Disjoint S3 S4 := by
    rw [Finset.disjoint_left]
    intro w hw3 hw4
    simp only [S3, S4, Finset.mem_filter] at hw3 hw4
    omega
  have hunion : S0 ∪ (S3 ∪ S4) = Finset.univ := by
    ext w
    simp only [S0, S3, S4, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    · right
      exact hW'.2 w w.2 (fun h ↦ hw0 (Subtype.ext h))
  have hcard_sum : 1 + S3.card + S4.card = 8 := by
    have hdisj034 : Disjoint S0 (S3 ∪ S4) := Finset.disjoint_union_right.mpr ⟨hdisj03, hdisj04⟩
    have := Finset.card_union_of_disjoint hdisj034
    rw [Finset.card_union_of_disjoint hdisj34, hunion, Finset.card_univ, hcardW] at this
    simpa [S0, add_assoc] using this.symm
  have hS3_card : S3.card = 4 := by
    have h3 := ncard_weight_three_of_mem_W34 hW
    have hcongr : S3.card = {v : Fin 6 → ZMod 2 | v ∈ W ∧ hammingNorm v = 3}.ncard := by
      rw [← Set.ncard_coe_finset S3]
      refine Set.ncard_congr (fun w _ ↦ (w : Fin 6 → ZMod 2))
        (fun w hw ↦ ⟨w.2, (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, hv.1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hv.2⟩), rfl⟩)
    omega
  have hS4_card : S4.card = {v : Fin 6 → ZMod 2 | v ∈ W ∧ hammingNorm v = 4}.ncard := by
    rw [← Set.ncard_coe_finset S4]
    exact Set.ncard_congr (fun w _ ↦ (w : Fin 6 → ZMod 2))
      (fun w hw ↦ ⟨w.2, (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, hv.1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hv.2⟩), rfl⟩)
  omega

private lemma starVec_mapEdgeSet_trans
    (e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6)
    (φ : (⊤ : SimpleGraph (Fin 4)) ≃g (⊤ : SimpleGraph (Fin 4))) (u : Fin 4) :
    starVec (φ.mapEdgeSet.trans e) u = starVec e (φ u) := by
  ext i
  rw [starVec_apply, starVec_apply, Equiv.symm_trans_apply]
  have hmem : u ∈ (φ.mapEdgeSet.symm (e.symm i) : Sym2 (Fin 4)) ↔
      φ u ∈ (e.symm i : Sym2 (Fin 4)) := by
    change u ∈ Sym2.map φ.symm (e.symm i : Sym2 (Fin 4)) ↔ φ u ∈ (e.symm i : Sym2 (Fin 4))
    rw [Sym2.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      simpa using hv
    · intro hu
      exact ⟨φ u, hu, φ.symm_apply_apply u⟩
  split_ifs with h₁ h₂ h₃
  · rfl
  · exact False.elim (h₂ (hmem.mp h₁))
  · exact False.elim (h₁ (hmem.mpr h₃))
  · rfl

private lemma mapEdgeSet_completeGraph_inj
    (e₁ : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) :
    Function.Injective fun φ : (⊤ : SimpleGraph (Fin 4)) ≃g (⊤ : SimpleGraph (Fin 4)) ↦
      φ.mapEdgeSet.trans e₁ := by
  intro φ₁ φ₂ h
  have hm : φ₁.mapEdgeSet = φ₂.mapEdgeSet :=
    Equiv.ext fun x ↦ e₁.injective (Equiv.congr_fun h x)
  refine RelIso.ext fun u ↦ ?_
  have hex : ∃ v w : Fin 4, v ≠ u ∧ w ≠ u ∧ v ≠ w := by
    fin_cases u
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  rcases hex with ⟨v, w, hvu, hwu, hvw⟩
  have he1 := congrArg (fun f : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃
      (⊤ : SimpleGraph (Fin 4)).edgeSet ↦ (f ⟨s(u, v), by simp [hvu.symm]⟩ : Sym2 (Fin 4))) hm
  have he2 := congrArg (fun f : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃
      (⊤ : SimpleGraph (Fin 4)).edgeSet ↦ (f ⟨s(u, w), by simp [hwu.symm]⟩ : Sym2 (Fin 4))) hm
  change s(φ₁ u, φ₁ v) = s(φ₂ u, φ₂ v) at he1
  change s(φ₁ u, φ₁ w) = s(φ₂ u, φ₂ w) at he2
  rw [Sym2.eq_iff] at he1 he2
  by_contra hne
  rcases he1 with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hne h1
  · rcases he2 with ⟨h2, _⟩ | ⟨h2, _⟩
    · exact hne h2
    · exact hvw (φ₂.injective (h1.symm.trans h2))

/-- **Lemma (`lem:K4`, uniqueness up to $\mathrm{Aut}(K_4)$)**: Two edge identifications yield the
same $K_4$-star subspace iff they differ by an automorphism of $K_4$. -/
theorem starSubspace_eq_iff (e₁ e₂ : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) :
    starSubspace e₁ = starSubspace e₂ ↔
      ∃ φ : (⊤ : SimpleGraph (Fin 4)) ≃g (⊤ : SimpleGraph (Fin 4)),
        e₂ = φ.mapEdgeSet.trans e₁ := by
  constructor
  · intro heq
    have hrange : Set.range (starVec e₂) = Set.range (starVec e₁) := by
      ext v
      have hv1 : v ∈ starSubspace e₁ ∧ hammingNorm v = 3 ↔ v ∈ Set.range (starVec e₁) := by
        constructor
        · rintro ⟨hv, hwt⟩
          rcases (mem_starSubspace_iff e₁).mp hv with rfl | ⟨u, rfl⟩ | ⟨u, w, huw, rfl⟩
          · simp at hwt
          · exact ⟨u, rfl⟩
          · rw [hammingNorm_starVec_add e₁ huw] at hwt; omega
        · rintro ⟨u, rfl⟩
          exact ⟨starVec_mem_starSubspace e₁ u, hammingNorm_starVec e₁ u⟩
      have hv2 : v ∈ starSubspace e₂ ∧ hammingNorm v = 3 ↔ v ∈ Set.range (starVec e₂) := by
        constructor
        · rintro ⟨hv, hwt⟩
          rcases (mem_starSubspace_iff e₂).mp hv with rfl | ⟨u, rfl⟩ | ⟨u, w, huw, rfl⟩
          · simp at hwt
          · exact ⟨u, rfl⟩
          · rw [hammingNorm_starVec_add e₂ huw] at hwt; omega
        · rintro ⟨u, rfl⟩
          exact ⟨starVec_mem_starSubspace e₂ u, hammingNorm_starVec e₂ u⟩
      rw [← hv2, ← hv1, heq]
    have hex : ∀ u : Fin 4, ∃ v : Fin 4, starVec e₂ u = starVec e₁ v := by
      intro u
      have : starVec e₂ u ∈ Set.range (starVec e₁) := by rw [← hrange]; exact ⟨u, rfl⟩
      rcases this with ⟨v, hv⟩
      exact ⟨v, hv.symm⟩
    let f : Fin 4 → Fin 4 := fun u ↦ Classical.choose (hex u)
    have hf_spec : ∀ u : Fin 4, starVec e₂ u = starVec e₁ (f u) :=
      fun u ↦ Classical.choose_spec (hex u)
    have hf_inj : Function.Injective f := by
      intro u₁ u₂ h
      apply starVec_injective e₂
      rw [hf_spec u₁, hf_spec u₂, h]
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    let φ : (⊤ : SimpleGraph (Fin 4)) ≃g (⊤ : SimpleGraph (Fin 4)) :=
      SimpleGraph.Iso.completeGraph σ
    refine ⟨φ, ?_⟩
    refine Equiv.ext fun edge ↦ ?_
    rcases edge with ⟨s, hs⟩
    induction s using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs
    have hsu : starVec e₁ (φ u) (e₂ ⟨s(u, v), by simp [hs]⟩) = 1 := by
      change starVec e₁ (f u) (e₂ ⟨s(u, v), by simp [hs]⟩) = 1
      rw [← hf_spec u, starVec_apply_edge]
      simp
    have hsv : starVec e₁ (φ v) (e₂ ⟨s(u, v), by simp [hs]⟩) = 1 := by
      change starVec e₁ (f v) (e₂ ⟨s(u, v), by simp [hs]⟩) = 1
      rw [← hf_spec v, starVec_apply_edge]
      simp
    rw [starVec_apply] at hsu hsv
    have hmem_u : φ u ∈ (e₁.symm (e₂ ⟨s(u, v), by simp [hs]⟩) : Sym2 (Fin 4)) := by
      by_contra hnu
      simp [hnu] at hsu
    have hmem_v : φ v ∈ (e₁.symm (e₂ ⟨s(u, v), by simp [hs]⟩) : Sym2 (Fin 4)) := by
      by_contra hnv
      simp [hnv] at hsv
    have hp : (e₁.symm (e₂ ⟨s(u, v), by simp [hs]⟩) : Sym2 (Fin 4)) = s(φ u, φ v) :=
      (Sym2.mem_and_mem_iff (φ.injective.ne hs)).mp ⟨hmem_u, hmem_v⟩
    have hedge_eq : e₁.symm (e₂ ⟨s(u, v), by simp [hs]⟩) =
        φ.mapEdgeSet ⟨s(u, v), by simp [hs]⟩ := by
      ext1
      exact hp
    have hres := congrArg e₁ hedge_eq
    rw [Equiv.apply_symm_apply] at hres
    exact hres
  · rintro ⟨φ, rfl⟩
    rw [starSubspace_def]
    dsimp only
    congr 1
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨φ.symm u, by rw [starVec_mapEdgeSet_trans, φ.apply_symm_apply]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨φ u, (starVec_mapEdgeSet_trans e₁ φ u).symm⟩

/-- Variant of `starSubspace_eq_iff` phrased via `Equiv.Perm (Fin 4)`. -/
theorem starSubspace_eq_iff_perm (e₁ e₂ : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) :
    starSubspace e₁ = starSubspace e₂ ↔
      ∃ σ : Equiv.Perm (Fin 4),
        e₂ = (SimpleGraph.Iso.completeGraph σ).mapEdgeSet.trans e₁ := by
  rw [starSubspace_eq_iff]
  constructor
  · rintro ⟨φ, h⟩
    refine ⟨φ.toEquiv, ?_⟩
    convert h using 2
    ext x
    rfl
  · rintro ⟨σ, h⟩
    exact ⟨SimpleGraph.Iso.completeGraph σ, h⟩

/-- The automorphism group of $K_4$ has cardinality `24`. -/
theorem card_aut_completeGraph_four :
    Nat.card ((⊤ : SimpleGraph (Fin 4)) ≃g (⊤ : SimpleGraph (Fin 4))) = 24 := by
  let ψ : ((⊤ : SimpleGraph (Fin 4)) ≃g (⊤ : SimpleGraph (Fin 4))) ≃ Equiv.Perm (Fin 4) :=
    { toFun := RelIso.toEquiv
      invFun := SimpleGraph.Iso.completeGraph
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  rw [Nat.card_congr ψ, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

/-- The family `W34` is finite. -/
theorem finite_W34 : W34.Finite := by
  have heq : W34 = Set.range starSubspace := by
    ext W
    constructor
    · intro hW
      rcases exists_edgeEquiv_eq_of_mem_W34 hW with ⟨e, rfl⟩
      exact ⟨e, rfl⟩
    · rintro ⟨e, rfl⟩
      exact starSubspace_mem_W34 e
  rw [heq]
  exact Set.finite_range starSubspace

/-- **Lemma (`lem:K4`, cardinality)**: There are exactly `30` subspaces in `W34`
($|\mathcal{W}| = 6! / |\mathrm{Aut}(K_4)| = 720 / 24 = 30$). -/
theorem ncard_W34 : W34.ncard = 30 := by
  classical
  let eW : W34 → ((⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) :=
    fun W ↦ Classical.choose (exists_edgeEquiv_eq_of_mem_W34 W.2)
  have heW : ∀ W : W34, starSubspace (eW W) = W.1 :=
    fun W ↦ (Classical.choose_spec (exists_edgeEquiv_eq_of_mem_W34 W.2)).symm
  let F : W34 × ((⊤ : SimpleGraph (Fin 4)) ≃g (⊤ : SimpleGraph (Fin 4))) →
      ((⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) :=
    fun ⟨W, φ⟩ ↦ φ.mapEdgeSet.trans (eW W)
  have hF_bij : Function.Bijective F := by
    constructor
    · rintro ⟨W₁, φ₁⟩ ⟨W₂, φ₂⟩ h
      have hsub : starSubspace (φ₁.mapEdgeSet.trans (eW W₁)) =
          starSubspace (φ₂.mapEdgeSet.trans (eW W₂)) := congrArg starSubspace h
      have hW1 : starSubspace (φ₁.mapEdgeSet.trans (eW W₁)) = W₁.1 := by
        rw [← (starSubspace_eq_iff (eW W₁) _).mpr ⟨φ₁, rfl⟩, heW W₁]
      have hW2 : starSubspace (φ₂.mapEdgeSet.trans (eW W₂)) = W₂.1 := by
        rw [← (starSubspace_eq_iff (eW W₂) _).mpr ⟨φ₂, rfl⟩, heW W₂]
      have hWeq : W₁ = W₂ := Subtype.ext (hW1.symm.trans (hsub.trans hW2))
      subst hWeq
      have hφeq : φ₁ = φ₂ := mapEdgeSet_completeGraph_inj (eW W₁) h
      subst hφeq
      rfl
    · intro e
      let W : W34 := ⟨starSubspace e, starSubspace_mem_W34 e⟩
      have heq : starSubspace (eW W) = starSubspace e := heW W
      rcases (starSubspace_eq_iff (eW W) e).mp heq with ⟨φ, hφ⟩
      exact ⟨(W, φ), hφ.symm⟩
  have hcard_prod : Nat.card (W34 × ((⊤ : SimpleGraph (Fin 4)) ≃g (⊤ : SimpleGraph (Fin 4)))) =
      Nat.card ((⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) :=
    Nat.card_congr (Equiv.ofBijective F hF_bij)
  rw [Nat.card_prod, card_aut_completeGraph_four] at hcard_prod
  have hcard_edgeEquiv : Nat.card ((⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) = 720 := by
    let e0 : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6 :=
      Fintype.equivFinOfCardEq card_edgeSet_completeGraph_four
    let ψ : ((⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) ≃ Equiv.Perm (Fin 6) :=
      Equiv.equivCongr e0 (Equiv.refl (Fin 6))
    rw [Nat.card_congr ψ, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [hcard_edgeEquiv, Nat.card_coe_set_eq] at hcard_prod
  omega

private def permLinearEquiv (τ : Equiv.Perm (Fin 6)) :
    (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin 6 → ZMod 2) where
  toFun v i := v (τ.symm i)
  invFun v i := v (τ i)
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' u v := by ext i; rfl
  map_smul' c v := by ext i; rfl

private lemma permLinearEquiv_hammingNorm (τ : Equiv.Perm (Fin 6)) (v : Fin 6 → ZMod 2) :
    hammingNorm (permLinearEquiv τ v) = hammingNorm v := by
  have heq : hammingNorm (fun i ↦ v (τ.symm i)) = hammingNorm v := by
    rw [hammingNorm_eq_card_supp6, hammingNorm_eq_card_supp6]
    have hx : ∀ i : Fin 6, i ∈ supp6 (fun k ↦ v (τ.symm k)) ↔ v (τ.symm i) ≠ 0 :=
      fun _ ↦ mem_supp6
    have hbij : Function.Bijective
        (fun x : {i : Fin 6 // i ∈ supp6 (fun i ↦ v (τ.symm i))} ↦
          (⟨τ.symm x.1, mem_supp6.mpr ((hx x.1).mp x.2)⟩ : {j : Fin 6 // j ∈ supp6 v})) := by
      constructor
      · intro ⟨a, ha⟩ ⟨b, hb⟩ h
        exact Subtype.ext (τ.symm.injective (Subtype.mk.inj h))
      · rintro ⟨j, hj⟩
        refine ⟨⟨τ j, (hx (τ j)).mpr ?_⟩, by ext; simp⟩
        simpa using mem_supp6.mp hj
    have h1 := Fintype.card_coe (supp6 (fun i ↦ v (τ.symm i)))
    have h2 := Fintype.card_coe (supp6 v)
    rw [← h1, ← h2, Fintype.card_of_bijective hbij]
  exact heq

private lemma map_permLinearEquiv_mem_W34_iff (τ : Equiv.Perm (Fin 6))
    {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)} :
    W.map (permLinearEquiv τ : (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2)) ∈ W34 ↔ W ∈ W34 := by
  simp only [mem_W34_iff, LinearEquiv.finrank_map_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h v hv hv0
    have hv' : permLinearEquiv τ v ∈
        W.map (permLinearEquiv τ : (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2)) := ⟨v, hv, rfl⟩
    have hne0 : permLinearEquiv τ v ≠ 0 := by
      intro h0
      exact hv0 ((permLinearEquiv τ).injective (h0.trans (map_zero _).symm))
    simpa [permLinearEquiv_hammingNorm] using h _ hv' hne0
  · intro h w hw hw0
    rcases hw with ⟨v, hv, rfl⟩
    have hv0 : v ≠ 0 := by
      intro h0
      subst h0
      exact hw0 (map_zero _)
    simpa [permLinearEquiv_hammingNorm] using h v hv hv0

private lemma exists_permLinearEquiv_eq_of_hammingNorm_eq {u v : Fin 6 → ZMod 2}
    (huv : hammingNorm u = hammingNorm v) :
    ∃ τ : Equiv.Perm (Fin 6), permLinearEquiv τ u = v := by
  classical
  have h1 : Fintype.card {i : Fin 6 // i ∈ supp6 u} =
      Fintype.card {i : Fin 6 // i ∈ supp6 v} := by
    rw [Fintype.card_coe, Fintype.card_coe, ← hammingNorm_eq_card_supp6,
      ← hammingNorm_eq_card_supp6, huv]
  have h2 : Fintype.card {i : Fin 6 // i ∉ supp6 u} =
      Fintype.card {i : Fin 6 // i ∉ supp6 v} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  let e1 : {i : Fin 6 // i ∈ supp6 u} ≃ {i : Fin 6 // i ∈ supp6 v} := Fintype.equivOfCardEq h1
  let e2 : {i : Fin 6 // i ∉ supp6 u} ≃ {i : Fin 6 // i ∉ supp6 v} := Fintype.equivOfCardEq h2
  let τ : Equiv.Perm (Fin 6) :=
    (Equiv.sumCompl (· ∈ supp6 u)).symm.trans
      ((e1.sumCongr e2).trans (Equiv.sumCompl (· ∈ supp6 v)))
  refine ⟨τ, ?_⟩
  ext i
  change u (τ.symm i) = v i
  by_cases hi : i ∈ supp6 v
  · have hsym : τ.symm i = (e1.symm ⟨i, hi⟩).1 := by
      simp [τ, Equiv.sumCompl_symm_apply_of_pos hi]
    rw [hsym]
    have hu1 : u (e1.symm ⟨i, hi⟩).1 = 1 := mem_supp6_iff_eq_one.mp (e1.symm ⟨i, hi⟩).2
    have hv1 : v i = 1 := mem_supp6_iff_eq_one.mp hi
    rw [hu1, hv1]
  · have hsym : τ.symm i = (e2.symm ⟨i, hi⟩).1 := by
      simp [τ, Equiv.sumCompl_symm_apply_of_neg hi]
    rw [hsym]
    have hu0 : u (e2.symm ⟨i, hi⟩).1 = 0 := by
      by_contra hne
      exact (e2.symm ⟨i, hi⟩).2 (mem_supp6.mpr hne)
    have hv0 : v i = 0 := by
      by_contra hne
      exact hi (mem_supp6.mpr hne)
    rw [hu0, hv0]

private lemma ncard_W34_mem_congr_of_hammingNorm_eq {u v : Fin 6 → ZMod 2}
    (huv : hammingNorm u = hammingNorm v) :
    {W ∈ W34 | u ∈ W}.ncard = {W ∈ W34 | v ∈ W}.ncard := by
  rcases exists_permLinearEquiv_eq_of_hammingNorm_eq huv with ⟨τ, rfl⟩
  let e : Submodule (ZMod 2) (Fin 6 → ZMod 2) ≃ Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
    { toFun := fun W ↦ W.map (permLinearEquiv τ : (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2))
      invFun := fun W ↦
        W.map ((permLinearEquiv τ).symm : (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2))
      left_inv := fun W ↦ by
        ext x
        simp only [Submodule.mem_map, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
        · intro hx; exact ⟨permLinearEquiv τ x, ⟨x, hx, rfl⟩, by simp⟩
      right_inv := fun W ↦ by
        ext x
        simp only [Submodule.mem_map, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
        · intro hx; exact ⟨(permLinearEquiv τ).symm x, ⟨x, hx, rfl⟩, by simp⟩ }
  refine Set.ncard_congr (fun W _ ↦ e W) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro W hW
    refine ⟨(map_permLinearEquiv_mem_W34_iff τ).mpr hW.1, ?_⟩
    exact ⟨u, hW.2, rfl⟩
  · intro W' hW'
    refine ⟨e.symm W', ?_, e.apply_symm_apply W'⟩
    have hmap : e (e.symm W') = W' := e.apply_symm_apply W'
    have heW : e.symm W' ∈ W34 := by
      rw [← map_permLinearEquiv_mem_W34_iff τ]
      change e (e.symm W') ∈ W34
      rw [hmap]
      exact hW'.1
    refine ⟨heW, ?_⟩
    exact ⟨permLinearEquiv τ u, hW'.2, by simp⟩

/-- **Lemma (`lem:K4`, weight-$3$ incidence)**: Every weight-$3$ vector in $\mathbb{F}_2^6$
lies in exactly `6` subspaces of `W34`. -/
theorem ncard_W34_weight_three {v : Fin 6 → ZMod 2} (hv : hammingNorm v = 3) :
    {W ∈ W34 | v ∈ W}.ncard = 6 := by
  classical
  let sW : Finset (Submodule (ZMod 2) (Fin 6 → ZMod 2)) := finite_W34.toFinset
  let sV : Finset (Fin 6 → ZMod 2) := Finset.univ.filter fun u ↦ hammingNorm u = 3
  have hsW_card : sW.card = 30 := by
    rw [← Set.ncard_coe_finset sW, Set.Finite.coe_toFinset, ncard_W34]
  have hsV_card : sV.card = 20 := by
    simpa [sV] using (card_filter_hammingNorm_eq 3).trans (by decide : Nat.choose 6 3 = 20)
  have hdouble : ∑ W ∈ sW, (sV.filter fun u ↦ u ∈ W).card =
      ∑ u ∈ sV, (sW.filter fun W ↦ u ∈ W).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlhs : ∑ W ∈ sW, (sV.filter fun u ↦ u ∈ W).card = 120 := by
    have h4 : ∀ W ∈ sW, (sV.filter fun u ↦ u ∈ W).card = 4 := by
      intro W hW
      have hW34 : W ∈ W34 := finite_W34.mem_toFinset.mp hW
      rw [← ncard_weight_three_of_mem_W34 hW34, ← Set.ncard_coe_finset]
      congr 1
      ext u
      simp [sV, and_comm]
    rw [Finset.sum_congr rfl h4, Finset.sum_const, hsW_card]; decide
  have hrhs : ∑ u ∈ sV, (sW.filter fun W ↦ u ∈ W).card = 20 * {W ∈ W34 | v ∈ W}.ncard := by
    have hc : ∀ u ∈ sV, (sW.filter fun W ↦ u ∈ W).card = {W ∈ W34 | v ∈ W}.ncard := by
      intro u hu
      have hu3 : hammingNorm u = 3 := (Finset.mem_filter.mp hu).2
      rw [← ncard_W34_mem_congr_of_hammingNorm_eq (hu3.trans hv.symm), ← Set.ncard_coe_finset]
      congr 1
      ext W
      simp [sW]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, hsV_card, smul_eq_mul]
  rw [hlhs, hrhs] at hdouble
  omega

/-- **Lemma (`lem:K4`, weight-$4$ incidence)**: Every weight-$4$ vector in $\mathbb{F}_2^6$
lies in exactly `6` subspaces of `W34`. -/
theorem ncard_W34_weight_four {v : Fin 6 → ZMod 2} (hv : hammingNorm v = 4) :
    {W ∈ W34 | v ∈ W}.ncard = 6 := by
  classical
  let sW : Finset (Submodule (ZMod 2) (Fin 6 → ZMod 2)) := finite_W34.toFinset
  let sV : Finset (Fin 6 → ZMod 2) := Finset.univ.filter fun u ↦ hammingNorm u = 4
  have hsW_card : sW.card = 30 := by
    rw [← Set.ncard_coe_finset sW, Set.Finite.coe_toFinset, ncard_W34]
  have hsV_card : sV.card = 15 := by
    simpa [sV] using (card_filter_hammingNorm_eq 4).trans (by decide : Nat.choose 6 4 = 15)
  have hdouble : ∑ W ∈ sW, (sV.filter fun u ↦ u ∈ W).card =
      ∑ u ∈ sV, (sW.filter fun W ↦ u ∈ W).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlhs : ∑ W ∈ sW, (sV.filter fun u ↦ u ∈ W).card = 90 := by
    have h3 : ∀ W ∈ sW, (sV.filter fun u ↦ u ∈ W).card = 3 := by
      intro W hW
      have hW34 : W ∈ W34 := finite_W34.mem_toFinset.mp hW
      rw [← ncard_weight_four_of_mem_W34 hW34, ← Set.ncard_coe_finset]
      congr 1
      ext u
      simp [sV, and_comm]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, hsW_card]; decide
  have hrhs : ∑ u ∈ sV, (sW.filter fun W ↦ u ∈ W).card = 15 * {W ∈ W34 | v ∈ W}.ncard := by
    have hc : ∀ u ∈ sV, (sW.filter fun W ↦ u ∈ W).card = {W ∈ W34 | v ∈ W}.ncard := by
      intro u hu
      have hu4 : hammingNorm u = 4 := (Finset.mem_filter.mp hu).2
      rw [← ncard_W34_mem_congr_of_hammingNorm_eq (hu4.trans hv.symm), ← Set.ncard_coe_finset]
      congr 1
      ext W
      simp [sW]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, hsV_card, smul_eq_mul]
  rw [hlhs, hrhs] at hdouble
  omega

/-- Every nonzero vector of Hamming weight outside `{3, 4}` lies in no subspace of `W34`. -/
theorem ncard_W34_weight_ne {v : Fin 6 → ZMod 2} (hv0 : v ≠ 0)
    (hv3 : hammingNorm v ≠ 3) (hv4 : hammingNorm v ≠ 4) :
    {W ∈ W34 | v ∈ W}.ncard = 0 := by
  have hemp : {W ∈ W34 | v ∈ W} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro W ⟨hW, hvW⟩
    rcases (mem_W34_iff.mp hW).2 v hvW hv0 with h3 | h4
    · exact hv3 h3
    · exact hv4 h4
  rw [hemp, Set.ncard_empty]

end KFour

end Papers.arxiv_2607_22297
