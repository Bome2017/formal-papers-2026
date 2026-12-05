module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paramhans Kushwaha, "On the Hilbert Series
   and Multiplicity of Generalized Binomial Edge Ideals", arXiv:2609.12730,
   https://arxiv.org/abs/2609.12730. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12730.Defs
public import Papers.arxiv_2609_12730.Decomposition
public import Papers.arxiv_2609_12730.CutSets
public import Papers.arxiv_2609_12730.PrimaryMultiplicity
public import Papers.arxiv_2609_12730.DeterminantalHilbert

import Mathlib.Data.Finset.Sum

/-!
# Hilbert Series of Joins and Partial Joins of Graphs

Formalizes Section 3 (`arx-corrected.tex:209-391`) under standard Lean axioms:
`joinNumeratorPoly`, `completeGraph_iso_join`, Figure 1–2 disconnectedness
(`not_connected_bot_fin_three`, `not_connected_edge_one_two`), **Theorem 3.2**
(`hilbertSeries_join_of_not_connected`, `hilbertSeries_join_of_not_connected_eq_joinNumeratorPoly`),
**Lemma 3.3** (`hilbertSeries_partialJoinComplete`), **Lemma 3.4** (`hilbertSeries_join_unit`),
**Lemma 3.5** (`hilbertSeries_top_join_edgeless`, `hilbertSeries_join_edgeless`), and **Lemma 3.6**
(`hilbertSeries_join_complete`).

## Source correspondence

* Def. 3.1 & Fig. 1 (`arx-corrected.tex:209-245`): `completeGraph_iso_join`,
  `not_connected_bot_fin_three`, `not_connected_edge_one_two`.
* Thm. 3.2 (`arx-corrected.tex:250-282`): `joinNumeratorPoly`, `joinNumeratorPoly_mul_invOneSubPow`,
  `hilbertSeries_join_of_not_connected`,
  `hilbertSeries_join_of_not_connected_eq_joinNumeratorPoly`.
* Fig. 2 & Lemmas 3.3–3.6 (`arx-corrected.tex:283-391`): `hilbertSeries_partialJoinComplete`,
  `hilbertSeries_join_unit`, `hilbertSeries_top_join_edgeless`, `hilbertSeries_join_edgeless`,
  `hilbertSeries_join_complete`.
-/

public section

namespace Papers.arxiv_2609_12730

open MvPolynomial (homogeneousSubmodule rename renameEquiv)

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Variable-elimination helpers and `joinNumeratorPoly` -/

section HelpersAndNumerator

private noncomputable def restrictInlAlgHom (K : Type*) [CommRing K] (m : ℕ) {V V₁ V₂ : Type*}
    (e : V₁ ⊕ V₂ ≃ V) : MvPolynomial (Fin m × V) K →ₐ[K] MvPolynomial (Fin m × V₁) K :=
  MvPolynomial.aeval fun p : Fin m × V ↦
    match e.symm p.2 with | .inl u => MvPolynomial.X (p.1, u) | .inr _ => 0

private noncomputable def liftInlAlgHom (K : Type*) [CommRing K] (m : ℕ) {V V₁ V₂ : Type*}
    (e : V₁ ⊕ V₂ ≃ V) : MvPolynomial (Fin m × V₁) K →ₐ[K] MvPolynomial (Fin m × V) K :=
  MvPolynomial.rename (Prod.map id (e ∘ Sum.inl))

private lemma liftInlAlgHom_minor2 {K : Type*} [CommRing K] {m : ℕ} {V V₁ V₂ : Type*}
    (e : V₁ ⊕ V₂ ≃ V) (i₁ i₂ : Fin m) (u₁ u₂ : V₁) :
    (liftInlAlgHom K m e).toRingHom (minor2 K i₁ i₂ u₁ u₂) =
      minor2 K i₁ i₂ (e (.inl u₁)) (e (.inl u₂)) := by
  change rename (Prod.map id (e ∘ Sum.inl)) _ = _; simp

private lemma map_liftInlAlgHom_le_top {K : Type*} [CommRing K] (m : ℕ) {V V₁ V₂ : Type*}
    (e : V₁ ⊕ V₂ ≃ V) (H₁ : SimpleGraph V₁) :
    (genBinomEdgeIdeal K m H₁).map (liftInlAlgHom K m e).toRingHom ≤
      genBinomEdgeIdeal K m (⊤ : SimpleGraph V) := by
  rw [Ideal.map_le_iff_le_comap, genBinomEdgeIdeal_eq_span, Ideal.span_le]
  rintro _ ⟨i₁, i₂, a, b, _, hab, rfl⟩
  simp only [SetLike.mem_coe, Ideal.mem_comap, liftInlAlgHom_minor2]
  exact minor2_mem_genBinomEdgeIdeal i₁ i₂ (by simpa using hab.ne)

private lemma comap_restrictInlAlgHom_eq_varIdeal_sup_map (K : Type*) [CommRing K] (m : ℕ)
    {V V₁ V₂ : Type*} (e : V₁ ⊕ V₂ ≃ V) (I : Ideal (MvPolynomial (Fin m × V₁) K)) :
    I.comap (restrictInlAlgHom K m e).toRingHom =
      varIdeal K m (Set.range (e ∘ Sum.inr)) ⊔ I.map (liftInlAlgHom K m e).toRingHom := by
  have hrl i u :
      restrictInlAlgHom K m e (MvPolynomial.X (i, e (.inl u))) = MvPolynomial.X (i, u) := by
    rw [restrictInlAlgHom, MvPolynomial.aeval_X, e.symm_apply_apply]
  have hrr i w : restrictInlAlgHom K m e (MvPolynomial.X (i, e (.inr w))) = 0 := by
    rw [restrictInlAlgHom, MvPolynomial.aeval_X, e.symm_apply_apply]
  have hxl i u : liftInlAlgHom K m e (MvPolynomial.X (i, u)) = MvPolynomial.X (i, e (.inl u)) :=
    MvPolynomial.rename_X _ _
  have hcomp : (restrictInlAlgHom K m e).comp (liftInlAlgHom K m e) = AlgHom.id K _ :=
    MvPolynomial.algHom_ext fun ⟨i, u⟩ ↦ by rw [AlgHom.comp_apply, AlgHom.id_apply, hxl, hrl]
  have hsub (f : MvPolynomial (Fin m × V) K) : f - liftInlAlgHom K m e
      (restrictInlAlgHom K m e f) ∈ varIdeal K m (Set.range (e ∘ Sum.inr)) := by
    induction f using MvPolynomial.induction_on with
    | C _ =>
      rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes, sub_self]
      exact zero_mem _
    | add _ _ hp hq => convert add_mem hp hq using 1; simp only [map_add]; ring
    | mul_X p iv hp =>
      obtain ⟨i, v⟩ := iv; obtain ⟨u | w, rfl⟩ := e.surjective v
      · rw [map_mul, hrl, map_mul, hxl]
        convert Ideal.mul_mem_right (MvPolynomial.X (i, e (.inl u))) _ hp using 1; ring
      · rw [map_mul, hrr, mul_zero, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ p (X_mem_varIdeal i ⟨w, rfl⟩)
  refine le_antisymm (fun f hf ↦ ?_) (sup_le ?_ ?_)
  · rw [← sub_add_cancel f (liftInlAlgHom K m e (restrictInlAlgHom K m e f))]
    exact add_mem (Ideal.mem_sup_left (hsub f))
      (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.mem_comap.mp hf)))
  · rw [varIdeal_def, Ideal.span_le]; rintro _ ⟨i, _, ⟨w, rfl⟩, rfl⟩
    change restrictInlAlgHom K m e (MvPolynomial.X (i, e (.inr w))) ∈ I
    rw [hrr]; exact zero_mem I
  · rw [Ideal.map_le_iff_le_comap]; intro g hg
    change restrictInlAlgHom K m e (liftInlAlgHom K m e g) ∈ I
    rwa [← AlgHom.comp_apply, hcomp, AlgHom.id_apply]

private lemma hilbertSeries_varIdeal_range_inr_sup_map (K : Type*) [Field K] (m : ℕ)
    {V V₁ V₂ : Type*} [Finite V₁] [Finite V₂] (e : V₁ ⊕ V₂ ≃ V)
    {I : Ideal (MvPolynomial (Fin m × V₁) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin m × V₁) K)) :
    hilbertSeries K (varIdeal K m (Set.range (e ∘ Sum.inr)) ⊔
        I.map (liftInlAlgHom K m e).toRingHom) = hilbertSeries K I := by
  let φ : (Fin m × V₁) ⊕ (Fin m × V₂) ≃ Fin m × V :=
    (Equiv.prodSumDistrib (Fin m) V₁ V₂).symm.trans (Equiv.prodCongr (Equiv.refl (Fin m)) e)
  have hmap : ((Ideal.span (Set.range fun j : Fin m × V₂ ↦
        (MvPolynomial.X j : MvPolynomial (Fin m × V₂) K))).map (rename Sum.inr).toRingHom ⊔
      I.map (rename Sum.inl).toRingHom).map (renameEquiv K φ).toRingHom =
      varIdeal K m (Set.range (e ∘ Sum.inr)) ⊔ I.map (liftInlAlgHom K m e).toRingHom := by
    rw [Ideal.map_sup, Ideal.map_map, Ideal.map_map]; congr 1
    · rw [Ideal.map_span, varIdeal_def]; congr 1; ext p
      simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, ⟨⟨i, w⟩, rfl⟩, h⟩ ↦ h ▸ ⟨i, e (.inr w), ⟨w, rfl⟩,
          by change rename φ (rename Sum.inr _) = _; simp [φ]⟩,
        fun ⟨i, _, ⟨w, rfl⟩, h⟩ ↦ ⟨MvPolynomial.X (i, w), ⟨(i, w), rfl⟩,
          h ▸ by change rename φ (rename Sum.inr _) = _; simp [φ]⟩⟩
    · congr 1; exact MvPolynomial.ringHom_ext (by simp) fun ⟨_, _⟩ ↦ by simp [φ, liftInlAlgHom]
  rw [← hmap, hilbertSeries_map_renameEquiv, hilbertSeries_irrel_sup_map_inl K hI]

private lemma primeIdealCut_eq_varIdeal_sup_map_of_equiv {K : Type*} [CommRing K] (m : ℕ)
    {V V₁ V₂ : Type*} (e : V₁ ⊕ V₂ ≃ V) (G : SimpleGraph V) (H₁ : SimpleGraph V₁)
    (T₁ : Set V₁) (S : Set V)
    (hS : ∀ x : V₁ ⊕ V₂, e x ∈ S ↔ match x with | .inl u => u ∈ T₁ | .inr _ => True)
    (hadj : ∀ u v : V₁, u ∉ T₁ → v ∉ T₁ → (G.Adj (e (.inl u)) (e (.inl v)) ↔ H₁.Adj u v)) :
    primeIdealCut K m G S = varIdeal K m (Set.range (e ∘ Sum.inr)) ⊔
        (primeIdealCut K m H₁ T₁).map (liftInlAlgHom K m e).toRingHom := by
  have hS' : S = Set.range (e ∘ Sum.inr) ∪ (e ∘ Sum.inl) '' T₁ := by
    ext z; obtain ⟨u | w, rfl⟩ := e.surjective z <;> simp [hS, e.apply_eq_iff_eq]
  have hinv_mem (z : {x : V // x ∉ S}) : ∃ u : V₁, e.symm z.1 = .inl u ∧ u ∉ T₁ := by
    rcases hx : e.symm z.1 with u | w
    · refine ⟨u, rfl, fun hu ↦ z.2 ?_⟩
      have hm := (hS (.inl u)).mpr hu; rwa [← hx, e.apply_symm_apply] at hm
    · have hm := (hS (.inr w)).mpr trivial
      rw [← hx, e.apply_symm_apply] at hm; exact (z.2 hm).elim
  let eDel : deleteVertices H₁ T₁ ≃g deleteVertices G S :=
    { toEquiv :=
        { toFun := fun u ↦ ⟨e (.inl u.1), fun h ↦ u.2 ((hS (.inl u.1)).mp h)⟩
          invFun := fun z ↦ ⟨(hinv_mem z).choose, (hinv_mem z).choose_spec.2⟩
          left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Sum.inl.inj
            ((hinv_mem _).choose_spec.1.symm.trans (by simp)))
          right_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (by
            change e (.inl (hinv_mem ⟨z, hz⟩).choose) = z
            rw [← (hinv_mem ⟨z, hz⟩).choose_spec.1, e.apply_symm_apply]) }
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.coe_fn_mk, deleteVertices_adj]; exact hadj a.1 b.1 a.2 b.2 }
  have hvar : (varIdeal K m T₁).map (liftInlAlgHom K m e).toRingHom =
      varIdeal K m ((e ∘ Sum.inl) '' T₁) := by
    rw [varIdeal_def, varIdeal_def, Ideal.map_span]; congr 1; ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, ⟨i, u, hu, rfl⟩, h⟩ ↦ h ▸ ⟨i, e (.inl u), ⟨u, hu, rfl⟩,
        MvPolynomial.rename_X _ _⟩,
      fun ⟨i, _, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨MvPolynomial.X (i, u), ⟨i, u, hu, rfl⟩,
        h ▸ MvPolynomial.rename_X _ _⟩⟩
  have hmin : (Ideal.span {p | ∃ (i₁ i₂ : Fin m) (u w : {x : V₁ // x ∉ T₁}),
        (deleteVertices H₁ T₁).Reachable u w ∧ p = minor2 K i₁ i₂ u.1 w.1}).map
        (liftInlAlgHom K m e).toRingHom =
      Ideal.span {p | ∃ (i₁ i₂ : Fin m) (u w : {x : V // x ∉ S}),
        (deleteVertices G S).Reachable u w ∧ p = minor2 K i₁ i₂ u.1 w.1} := by
    rw [Ideal.map_span]; congr 1; ext p; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, ⟨i₁, i₂, u, w, hr, h⟩, h'⟩ ↦ h' ▸ h ▸ ⟨i₁, i₂, eDel u, eDel w,
        eDel.reachable_iff.mpr hr, by rw [liftInlAlgHom_minor2]; rfl⟩,
      fun ⟨i₁, i₂, u, w, hr, h⟩ ↦ ⟨minor2 K i₁ i₂ (eDel.symm u).1 (eDel.symm w).1,
        ⟨i₁, i₂, eDel.symm u, eDel.symm w, eDel.symm.reachable_iff.mpr hr, rfl⟩, h ▸ by
          rw [liftInlAlgHom_minor2,
            show e (.inl (eDel.symm u).1) = (eDel (eDel.symm u)).1 from rfl,
            show e (.inl (eDel.symm w).1) = (eDel (eDel.symm w)).1 from rfl,
            congrArg Subtype.val (eDel.apply_symm_apply u),
            congrArg Subtype.val (eDel.apply_symm_apply w)]⟩⟩
  rw [primeIdealCut_def, primeIdealCut_def, Ideal.map_sup, hvar, hmin, ← sup_assoc,
    ← varIdeal_union, hS']

private lemma biInf_primeIdealCut_eq_varIdeal_sup_map {K : Type*} [CommRing K] (m : ℕ)
    {V V₁ V₂ ι : Type*} (e : V₁ ⊕ V₂ ≃ V) (s : Finset ι) (f : ι → Set V)
    (G : SimpleGraph V) (H₁ : SimpleGraph V₁) (g : ι → Set V₁)
    (hS : ∀ a ∈ s, ∀ x : V₁ ⊕ V₂, e x ∈ f a ↔ match x with | .inl u => u ∈ g a | .inr _ => True)
    (hadj : ∀ a ∈ s, ∀ u v : V₁, u ∉ g a → v ∉ g a →
      (G.Adj (e (.inl u)) (e (.inl v)) ↔ H₁.Adj u v))
    (hbi : (⨅ a ∈ s, primeIdealCut K m H₁ (g a)) = genBinomEdgeIdeal K m H₁) :
    (⨅ a ∈ s, primeIdealCut K m G (f a)) =
      varIdeal K m (Set.range (e ∘ Sum.inr)) ⊔
        (genBinomEdgeIdeal K m H₁).map (liftInlAlgHom K m e).toRingHom := by
  have hsub : (⨅ a ∈ s, primeIdealCut K m G (f a)) =
      (⨅ a ∈ s, primeIdealCut K m H₁ (g a)).comap (restrictInlAlgHom K m e).toRingHom := by
    rw [show (⨅ a ∈ s, primeIdealCut K m H₁ (g a)).comap (restrictInlAlgHom K m e).toRingHom =
        ⨅ a ∈ s, (primeIdealCut K m H₁ (g a)).comap (restrictInlAlgHom K m e).toRingHom from by
      ext x; simp only [Ideal.mem_comap, Ideal.mem_iInf]]
    refine iInf_congr fun a ↦ iInf_congr fun ha ↦ ?_
    rw [comap_restrictInlAlgHom_eq_varIdeal_sup_map]
    exact primeIdealCut_eq_varIdeal_sup_map_of_equiv (K := K) m e G H₁ (g a) (f a) (hS a ha)
      (hadj a ha)
  rw [hsub, hbi, comap_restrictInlAlgHom_eq_varIdeal_sup_map]

private lemma genBinomEdgeIdeal_top_sup_varIdeal_range_inr {K : Type*} [CommRing K] (m : ℕ)
    {V V₁ V₂ : Type*} (e : V₁ ⊕ V₂ ≃ V) :
    genBinomEdgeIdeal K m (⊤ : SimpleGraph V) ⊔ varIdeal K m (Set.range (e ∘ Sum.inr)) =
      varIdeal K m (Set.range (e ∘ Sum.inr)) ⊔
        (genBinomEdgeIdeal K m (⊤ : SimpleGraph V₁)).map (liftInlAlgHom K m e).toRingHom := by
  refine le_antisymm (sup_le ?_ le_sup_left)
    (sup_le le_sup_right ((map_liftInlAlgHom_le_top m e (⊤ : SimpleGraph V₁)).trans le_sup_left))
  rw [genBinomEdgeIdeal_eq_span, Ideal.span_le]; rintro _ ⟨i₁, i₂, x, y, _, hxy, rfl⟩
  rcases hx : e.symm x with a | j
  · rcases hy : e.symm y with b | k
    · have hx' : x = e (.inl a) := by rw [← hx, Equiv.apply_symm_apply]
      have hy' : y = e (.inl b) := by rw [← hy, Equiv.apply_symm_apply]
      rw [hx', hy', ← liftInlAlgHom_minor2]; exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _
        (minor2_mem_genBinomEdgeIdeal i₁ i₂ fun h ↦ hxy (by rw [hx', hy', h])))
    · rw [show y = e (.inr k) by rw [← hy, Equiv.apply_symm_apply], minor2_def]
      exact Ideal.mem_sup_left (sub_mem (Ideal.mul_mem_left _ _ (X_mem_varIdeal i₂ ⟨k, rfl⟩))
        (Ideal.mul_mem_right _ _ (X_mem_varIdeal i₁ ⟨k, rfl⟩)))
  · rw [show x = e (.inr j) by rw [← hx, Equiv.apply_symm_apply], minor2_def]
    exact Ideal.mem_sup_left (sub_mem (Ideal.mul_mem_right _ _ (X_mem_varIdeal i₁ ⟨j, rfl⟩))
      (Ideal.mul_mem_left _ _ (X_mem_varIdeal i₂ ⟨j, rfl⟩)))

private lemma hilbertSeries_completeGraph_eq_of_equiv (K : Type*) [Field K] (m : ℕ)
    {V V' : Type*} (e : V ≃ V') :
    hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) =
      hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V')) :=
  hilbertSeries_genBinomEdgeIdeal_iso K m ⟨e, by simp⟩

private lemma not_connected_edgeless {q : ℕ} (hq : 2 ≤ q) : ¬ (edgelessGraph q).Connected := by
  intro hc; rw [edgelessGraph_def] at hc
  have h := congrArg Fin.val (SimpleGraph.reachable_bot.mp (hc ⟨0, by omega⟩ ⟨1, by omega⟩))
  dsimp only at h; omega

private def joinEmptyIso {V : Type*} (H : SimpleGraph V) : H.join (edgelessGraph 0) ≃g H where
  toEquiv := ⟨fun | .inl u => u | .inr i => Fin.elim0 i, Sum.inl,
    fun | .inl _ => rfl | .inr i => Fin.elim0 i, fun _ => rfl⟩
  map_rel_iff' {a b} := by
    rcases a with _ | i <;> [rcases b with _ | j; exact Fin.elim0 i] <;>
      first | exact Fin.elim0 j | simp

private lemma hilbertSeries_kumar_eq (K : Type*) [Field K] (m : ℕ) {V : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) :
    hilbertSeries K (genBinomEdgeIdeal K m G) +
        hilbertSeries K (genBinomEdgeIdeal K m (deleteVertex (cliqueCompletion G v) v)) =
      hilbertSeries K (genBinomEdgeIdeal K m (cliqueCompletion G v)) +
        hilbertSeries K (genBinomEdgeIdeal K m (deleteVertex G v)) := by
  rw [genBinomEdgeIdeal_eq_inf_cliqueCompletion K m G v, hilbertSeries_inf_eq K
      (isHomogeneous_genBinomEdgeIdeal K m _)
      ((isHomogeneous_varIdeal K m _).sup (isHomogeneous_liftDeleteVertexIdeal K m G v)),
    cliqueCompletion_sup_varIdeal_sup_liftDeleteVertexIdeal K m G v,
    hilbertSeries_varIdeal_singleton_sup_liftDeleteVertexIdeal K m G v,
    hilbertSeries_varIdeal_singleton_sup_liftDeleteVertexIdeal K m (cliqueCompletion G v) v]
  ring

private lemma primeIdealCut_join_empty (K : Type*) [CommRing K] (m : ℕ) {V W : Type*}
    [Nonempty V] [Nonempty W] (H : SimpleGraph V) (H' : SimpleGraph W) :
    primeIdealCut K m (H.join H') ∅ = genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ W)) :=
  primeIdealCut_empty_of_preconnected K m ((deleteVerticesEmptyIso (H.join H')).connected_iff.mp
    (connected_deleteVertices_join ⟨.inl (Classical.arbitrary V), ⟨_, rfl⟩, Set.notMem_empty _⟩
      ⟨.inr (Classical.arbitrary W), ⟨_, rfl⟩, Set.notMem_empty _⟩)).preconnected

/-- The numerator polynomial
$\sum_{i=0}^{m-1} \binom{m-1}{i}\bigl(\binom{p+q-1}{i} - \binom{p-1}{i}(1-t)^q -
\binom{q-1}{i}(1-t)^p\bigr) t^i$ in `Polynomial ℤ` appearing in the join Hilbert series formula
(Theorem 3.2 and Theorem 3.7). -/
noncomputable def joinNumeratorPoly (m p q : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range m, Polynomial.C ((m - 1).choose i : ℤ) *
    (Polynomial.C ((p + q - 1).choose i : ℤ) -
      Polynomial.C ((p - 1).choose i : ℤ) * (1 - Polynomial.X) ^ q -
      Polynomial.C ((q - 1).choose i : ℤ) * (1 - Polynomial.X) ^ p) * Polynomial.X ^ i

theorem joinNumeratorPoly_def (m p q : ℕ) :
    joinNumeratorPoly m p q =
      ∑ i ∈ Finset.range m, Polynomial.C ((m - 1).choose i : ℤ) *
        (Polynomial.C ((p + q - 1).choose i : ℤ) -
          Polynomial.C ((p - 1).choose i : ℤ) * (1 - Polynomial.X) ^ q -
          Polynomial.C ((q - 1).choose i : ℤ) * (1 - Polynomial.X) ^ p) * Polynomial.X ^ i := by
  rfl

@[simp]
theorem joinNumeratorPoly_zero_left (p q : ℕ) : joinNumeratorPoly 0 p q = 0 := by
  simp [joinNumeratorPoly_def]

private lemma detNumeratorPoly_eq_range_m (m n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range (min m n),
        (((m - 1).choose i * (n - 1).choose i : ℕ) : ℤ) • Polynomial.X ^ i) =
      ∑ i ∈ Finset.range m,
        Polynomial.C ((m - 1).choose i : ℤ) * Polynomial.C ((n - 1).choose i : ℤ) *
          Polynomial.X ^ i := by
  rw [Finset.sum_subset (Finset.range_mono (min_le_left m n)) fun i hi hni ↦ by
    simp only [Finset.mem_range, not_lt] at hi hni
    rw [Nat.choose_eq_zero_of_lt (by omega : n - 1 < i), mul_zero, Nat.cast_zero, zero_smul]]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Polynomial.smul_eq_C_mul, Nat.cast_mul, map_mul]

/-- Exact power-series identity linking `joinNumeratorPoly m |V| |W|` (divided by
$(1 - t)^{m + |V| + |W| - 1}$) to the determinantal difference
`HS(S/J_{m, K_{|V|+|W|}}) - HS(S/J_{m, K_{|V|}}) - HS(S/J_{m, K_{|W|}})`. -/
theorem joinNumeratorPoly_mul_invOneSubPow (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m)
    (V W : Type*) [Fintype V] [Nonempty V] [Fintype W] [Nonempty W] :
    ((joinNumeratorPoly m (Fintype.card V) (Fintype.card W) : Polynomial ℤ) : PowerSeries ℤ) *
        (PowerSeries.invOneSubPow ℤ (m + Fintype.card V + Fintype.card W - 1)).val =
      hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ W))) -
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) -
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph W)) := by
  let p := Fintype.card V; let q := Fintype.card W
  have hp : 1 ≤ p := Fintype.card_pos; have hq : 1 ≤ q := Fintype.card_pos
  let S (n : ℕ) : Polynomial ℤ := ∑ i ∈ Finset.range m,
    Polynomial.C ((m - 1).choose i : ℤ) * Polynomial.C ((n - 1).choose i : ℤ) * Polynomial.X ^ i
  have hpoly : joinNumeratorPoly m p q =
      S (p + q) - S p * (1 - Polynomial.X) ^ q - S q * (1 - Polynomial.X) ^ p := by
    rw [joinNumeratorPoly_def]; simp only [S, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hinv (a b : ℕ) (hab : a + b = m + p + q - 1) : (1 - PowerSeries.X : PowerSeries ℤ) ^ b *
      (PowerSeries.invOneSubPow ℤ (m + p + q - 1)).val = (PowerSeries.invOneSubPow ℤ a).val := by
    simpa [hab] using PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val
      (S := ℤ) (d := a) b
  change ((joinNumeratorPoly m p q : Polynomial ℤ) : PowerSeries ℤ) * _ = _
  rw [hpoly, Polynomial.coe_sub, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
    Polynomial.coe_pow, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X, sub_mul, sub_mul, mul_assoc, mul_assoc,
    hinv (m + p - 1) q (by omega), hinv (m + q - 1) p (by omega),
    hilbertSeries_genBinomEdgeIdeal_top K hm (V ⊕ W), Fintype.card_sum,
    detNumeratorPoly_eq_range_m m (p + q) (by omega), add_assoc,
    hilbertSeries_genBinomEdgeIdeal_top K hm V, detNumeratorPoly_eq_range_m m p hp,
    hilbertSeries_genBinomEdgeIdeal_top K hm W, detNumeratorPoly_eq_range_m m q hq]

end HelpersAndNumerator

/-! ### Complete graphs as joins, Figure 1, and Theorem 3.2 -/

section JoinDisconnected

/-- `K_n = K_{n₁} * K_{n₂}` whenever `n₁ + n₂ = n` (`Definition 3.1`). -/
def completeGraph_iso_join (n₁ n₂ : ℕ) :
    (⊤ : SimpleGraph (Fin (n₁ + n₂))) ≃g
      (⊤ : SimpleGraph (Fin n₁)).join (⊤ : SimpleGraph (Fin n₂)) where
  toEquiv := finSumFinEquiv.symm
  map_rel_iff' {x y} := by
    rw [show (⊤ : SimpleGraph (Fin n₁)).join (⊤ : SimpleGraph (Fin n₂)) = ⊤ by
      ext a b; cases a <;> cases b <;> simp]; simp

@[simp]
theorem completeGraph_iso_join_apply (n₁ n₂ : ℕ) (x : Fin (n₁ + n₂)) :
    completeGraph_iso_join n₁ n₂ x = finSumFinEquiv.symm x := by rfl

/-- The three-vertex edgeless graph $K_3^c$ (left factor of Figure 1) is disconnected. -/
theorem not_connected_bot_fin_three : ¬ (⊥ : SimpleGraph (Fin 3)).Connected := fun hc ↦
  absurd (SimpleGraph.reachable_bot.mp (hc (0 : Fin 3) 1)) (by decide)

/-- The three-vertex graph on `Fin 3` with isolated vertex `0` and single edge `{1, 2}`
(right factor of Figure 1 and left factor of Figure 2) is disconnected. -/
theorem not_connected_edge_one_two : ¬ (SimpleGraph.edge (1 : Fin 3) 2).Connected := by
  intro hc; obtain ⟨p⟩ := hc (0 : Fin 3) 1
  cases p with | @cons _ y _ hadj _ =>
    exact (by fin_cases y <;> simp [SimpleGraph.edge_adj] :
      ¬ (SimpleGraph.edge (1 : Fin 3) 2).Adj 0 y) hadj

/-- **Theorem 3.2 (Bridge form).** Hilbert series of $H * H'$ for disconnected graphs `H` and `H'`
on nonempty finite vertex types:
$\mathrm{HS}(S/J_{m, H * H'}) = \mathrm{HS}(S_H/J_{m, H}) + \mathrm{HS}(S_{H'}/J_{m, H'}) +
\mathrm{HS}(S/J_{m, K_{|V|+|W|}}) - \mathrm{HS}(S_p/J_{m, K_{|V|}}) -
\mathrm{HS}(S_q/J_{m, K_{|W|}})$. -/
theorem hilbertSeries_join_of_not_connected (K : Type*) [Field K] (m : ℕ) {V W : Type*}
    [Finite V] [Nonempty V] [Finite W] [Nonempty W] {H : SimpleGraph V} {H' : SimpleGraph W}
    (hH : ¬ H.Connected) (hH' : ¬ H'.Connected) :
    hilbertSeries K (genBinomEdgeIdeal K m (H.join H')) =
      hilbertSeries K (genBinomEdgeIdeal K m H) +
        hilbertSeries K (genBinomEdgeIdeal K m H') +
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ W))) -
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) -
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph W)) := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite W
  let e₁ : V ⊕ W ≃ V ⊕ W := Equiv.refl _; let e₂ : W ⊕ V ≃ V ⊕ W := Equiv.sumComm W V
  let inlHom := (liftInlAlgHom K m e₁).toRingHom; let inrHom := (liftInlAlgHom K m e₂).toRingHom
  have hr₁ : Set.range (e₁ ∘ Sum.inr) = Set.range (Sum.inr : W → V ⊕ W) := rfl
  have hr₂ : Set.range (e₂ ∘ Sum.inr) = Set.range (Sum.inl : V → V ⊕ W) := by
    ext (_ | _) <;> simp [e₂]
  let P₀ : Ideal (MvPolynomial (Fin m × (V ⊕ W)) K) := primeIdealCut K m (H.join H') ∅
  let Q₁ : Ideal (MvPolynomial (Fin m × (V ⊕ W)) K) := ⨅ T₂ ∈ cutSets H',
    primeIdealCut K m (H.join H') (((Finset.univ : Finset V).disjSum T₂ : Finset _) : Set _)
  let Q₂ : Ideal (MvPolynomial (Fin m × (V ⊕ W)) K) := ⨅ T₁ ∈ cutSets H,
    primeIdealCut K m (H.join H') ((T₁.disjSum (Finset.univ : Finset W) : Finset _) : Set _)
  have hP₀_eq : P₀ = genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ W)) :=
    primeIdealCut_join_empty K m H H'
  have hQ₁_eq :
      Q₁ = varIdeal K m (Set.range Sum.inl) ⊔ (genBinomEdgeIdeal K m H').map inrHom := by
    have h := biInf_primeIdealCut_eq_varIdeal_sup_map (K := K) m e₂ (cutSets H')
      (fun T₂ ↦ (((Finset.univ : Finset V).disjSum T₂ : Finset _) : Set _)) (H.join H') H'
      (fun T₂ ↦ (T₂ : Set W)) (fun _ _ x ↦ by cases x <;> simp [e₂])
      (fun _ _ _ _ _ _ ↦ by simp [e₂]) (genBinomEdgeIdeal_eq_biInf_cutSets K m H').symm
    rw [hr₂] at h; exact h
  have hQ₂_eq :
      Q₂ = varIdeal K m (Set.range Sum.inr) ⊔ (genBinomEdgeIdeal K m H).map inlHom := by
    have h := biInf_primeIdealCut_eq_varIdeal_sup_map (K := K) m e₁ (cutSets H)
      (fun T₁ ↦ ((T₁.disjSum (Finset.univ : Finset W) : Finset _) : Set _)) (H.join H') H
      (fun T₁ ↦ (T₁ : Set V)) (fun _ _ x ↦ by cases x <;> simp [e₁])
      (fun _ _ _ _ _ _ ↦ by simp [e₁]) (genBinomEdgeIdeal_eq_biInf_cutSets K m H).symm
    rw [hr₁] at h; exact h
  let Q₃ : Ideal (MvPolynomial (Fin m × (V ⊕ W)) K) := Q₂ ⊓ P₀
  have hJ : genBinomEdgeIdeal K m (H.join H') = Q₁ ⊓ Q₃ := by
    rw [genBinomEdgeIdeal_eq_biInf_cutSets]
    refine le_antisymm (le_inf (le_iInf₂ fun T₂ hT₂ ↦ iInf₂_le _
        ((mem_cutSets_join_of_not_connected_iff hH hH').mpr (Or.inr (Or.inr ⟨T₂, hT₂, rfl⟩))))
      (le_inf (le_iInf₂ fun T₁ hT₁ ↦ iInf₂_le _
          ((mem_cutSets_join_of_not_connected_iff hH hH').mpr (Or.inr (Or.inl ⟨T₁, hT₁, rfl⟩))))
        ((iInf₂_le ∅ (empty_mem_cutSets _)).trans_eq (by rw [Finset.coe_empty]))))
      (le_iInf₂ fun S hS ↦ ?_)
    rcases (mem_cutSets_join_of_not_connected_iff hH hH').mp hS with
      rfl | ⟨T₁, hT₁, rfl⟩ | ⟨T₂, hT₂, rfl⟩
    · rw [Finset.coe_empty]; exact inf_le_right.trans inf_le_right
    · exact inf_le_right.trans (inf_le_left.trans (iInf₂_le T₁ hT₁))
    · exact inf_le_left.trans (iInf₂_le T₂ hT₂)
  have hQ₂_sup_P₀ : Q₂ ⊔ P₀ = varIdeal K m (Set.range Sum.inr) ⊔
      (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)).map inlHom := by
    rw [hQ₂_eq, sup_assoc, show (genBinomEdgeIdeal K m H).map inlHom ⊔ P₀ = P₀ from
        sup_eq_right.mpr (hP₀_eq ▸ map_liftInlAlgHom_le_top m e₁ H), sup_comm, hP₀_eq]
    exact genBinomEdgeIdeal_top_sup_varIdeal_range_inr m e₁
  have hQ₁_sup_Q₃ : Q₁ ⊔ Q₃ = varIdeal K m (Set.range Sum.inl) ⊔
      (genBinomEdgeIdeal K m (⊤ : SimpleGraph W)).map inrHom := by
    have hP₀_top := genBinomEdgeIdeal_top_sup_varIdeal_range_inr (K := K) m e₂
    rw [hr₂] at hP₀_top
    refine le_antisymm (sup_le (hQ₁_eq ▸ sup_le le_sup_left
        ((Ideal.map_mono (genBinomEdgeIdeal_mono K m le_top)).trans le_sup_right))
      ((inf_le_right : Q₃ ≤ P₀).trans (hP₀_eq ▸ le_sup_left.trans hP₀_top.le))) (sup_le
        (le_sup_of_le_left (hQ₁_eq ▸ le_sup_left)) (le_sup_of_le_right
          (le_inf (Ideal.map_le_iff_le_comap.mpr ?_)
            (hP₀_eq ▸ map_liftInlAlgHom_le_top m e₂ (⊤ : SimpleGraph W)))))
    rw [genBinomEdgeIdeal_eq_span, Ideal.span_le]; rintro _ ⟨i₁, i₂, w₁, _, _, _, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, hQ₂_eq, liftInlAlgHom_minor2, minor2_def]
    exact Ideal.mem_sup_left (sub_mem (Ideal.mul_mem_right _ _ (X_mem_varIdeal i₁ ⟨w₁, rfl⟩))
      (Ideal.mul_mem_left _ _ (X_mem_varIdeal i₂ ⟨w₁, rfl⟩)))
  have hQ₁_hom : Q₁.IsHomogeneous (homogeneousSubmodule (Fin m × (V ⊕ W)) K) := hQ₁_eq ▸
    (isHomogeneous_varIdeal K m _).sup
      (isHomogeneous_map_rename K _ (isHomogeneous_genBinomEdgeIdeal K m H'))
  have hQ₂_hom : Q₂.IsHomogeneous (homogeneousSubmodule (Fin m × (V ⊕ W)) K) := hQ₂_eq ▸
    (isHomogeneous_varIdeal K m _).sup
      (isHomogeneous_map_rename K _ (isHomogeneous_genBinomEdgeIdeal K m H))
  rw [hJ, hilbertSeries_inf_eq K hQ₁_hom (hQ₂_hom.inf
      (hP₀_eq ▸ isHomogeneous_genBinomEdgeIdeal K m _)),
    hQ₁_sup_Q₃, hilbertSeries_inf_eq K hQ₂_hom (hP₀_eq ▸ isHomogeneous_genBinomEdgeIdeal K m _),
    hQ₂_sup_P₀, hQ₁_eq, hQ₂_eq, hP₀_eq, ← hr₂, ← hr₁,
    hilbertSeries_varIdeal_range_inr_sup_map K m e₂ (isHomogeneous_genBinomEdgeIdeal K m H'),
    hilbertSeries_varIdeal_range_inr_sup_map K m e₁ (isHomogeneous_genBinomEdgeIdeal K m H),
    hilbertSeries_varIdeal_range_inr_sup_map K m e₁ (isHomogeneous_genBinomEdgeIdeal K m _),
    hilbertSeries_varIdeal_range_inr_sup_map K m e₂ (isHomogeneous_genBinomEdgeIdeal K m _)]
  ring

/-- **Theorem 3.2 (Rational form).** Explicit formula for `hilbertSeries K (genBinomEdgeIdeal K m
(H.join H'))` when `H` and `H'` are disconnected and `1 ≤ m`. -/
theorem hilbertSeries_join_of_not_connected_eq_joinNumeratorPoly (K : Type*) [Field K] {m : ℕ}
    (hm : 1 ≤ m) {V W : Type*} [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    {H : SimpleGraph V} {H' : SimpleGraph W} (hH : ¬ H.Connected) (hH' : ¬ H'.Connected) :
    hilbertSeries K (genBinomEdgeIdeal K m (H.join H')) =
      hilbertSeries K (genBinomEdgeIdeal K m H) +
        hilbertSeries K (genBinomEdgeIdeal K m H') +
        ((joinNumeratorPoly m (Fintype.card V) (Fintype.card W) : Polynomial ℤ) :
          PowerSeries ℤ) *
          (PowerSeries.invOneSubPow ℤ (m + Fintype.card V + Fintype.card W - 1)).val := by
  rw [hilbertSeries_join_of_not_connected K m hH hH', joinNumeratorPoly_mul_invOneSubPow K hm V W]
  ring

end JoinDisconnected

/-! ### Lemma 3.3 (Partial join $H(*)^r K_q$) -/

section PartialJoin

private def finSplitEquiv (r q : ℕ) (hrq : r ≤ q) : Fin (q - r) ⊕ Fin r ≃ Fin q where
  toFun | .inl k => ⟨r + k.1, by omega⟩ | .inr j => ⟨j.1, by omega⟩
  invFun x := if h : x.1 < r then .inr ⟨x.1, h⟩ else .inl ⟨x.1 - r, by omega⟩
  left_inv x := by rcases x with k | j <;> dsimp only <;> split_ifs <;>
    first | omega | rfl | exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
  right_inv x := by dsimp only; split_ifs <;> first | rfl | exact Fin.ext (by dsimp only; omega)

private lemma finSplitEquiv_inl (r q : ℕ) (hrq : r ≤ q) (k : Fin (q - r)) :
    finSplitEquiv r q hrq (.inl k) = ⟨r + k.1, by omega⟩ := rfl

private lemma finSplitEquiv_inr (r q : ℕ) (hrq : r ≤ q) (j : Fin r) :
    finSplitEquiv r q hrq (.inr j) = ⟨j.1, by omega⟩ := rfl

private lemma compCount_sum_top {V W' : Type*} [Fintype V] [Fintype W'] [Nonempty W']
    (H : SimpleGraph V) (T : Set V) :
    compCount (H ⊕g (⊤ : SimpleGraph W')) (Sum.inl '' T) = compCount H T + 1 := by
  classical
  rw [compCount_eq_numComponents, compCount_eq_numComponents]
  let eDel : deleteVertices (H ⊕g (⊤ : SimpleGraph W')) (Sum.inl '' T) ≃g
      deleteVertices H T ⊕g (⊤ : SimpleGraph W') :=
    { toEquiv :=
        { toFun := fun | ⟨.inl a, ha⟩ => .inl ⟨a, fun h ↦ ha ⟨a, h, rfl⟩⟩ | ⟨.inr w, _⟩ => .inr w
          invFun := Sum.elim (fun a ↦ ⟨.inl a.1, fun ⟨_, ha, hEq⟩ ↦ a.2 (Sum.inl.inj hEq ▸ ha)⟩)
            (fun w ↦ ⟨.inr w, fun ⟨_, _, hEq⟩ ↦ by cases hEq⟩)
          left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
          right_inv := fun x ↦ by cases x <;> rfl }
      map_rel_iff' := fun {a b} ↦ by
        rcases a with ⟨_ | _, _⟩ <;> rcases b with ⟨_ | _, _⟩ <;> simp }
  rw [numComponents_iso eDel, numComponents_sum, numComponents_top]

private lemma cutSets_sum_top_iff {V W' : Type*} [Fintype V] [Fintype W'] [Nonempty W']
    (H : SimpleGraph V) (S : Finset (V ⊕ W')) :
    S ∈ cutSets (H ⊕g (⊤ : SimpleGraph W')) ↔
      ∃ T₁ ∈ cutSets H, S = T₁.map ⟨Sum.inl, Sum.inl_injective⟩ := by
  classical
  have hdiff (A : Set V) (u : V) :
      (Sum.inl '' A : Set (V ⊕ W')) \ {Sum.inl u} = Sum.inl '' (A \ {u}) := by
    ext (_ | _) <;> simp [and_comm]
  refine ⟨fun hS ↦ ?_, fun ⟨T₁, hT₁, hEq⟩ ↦ ?_⟩
  · have hR (w : W') : Sum.inr w ∉ S := fun hw ↦ by
      have hcl : (H ⊕g (⊤ : SimpleGraph W')).IsClique
          (insert (Sum.inr w) ((H ⊕g (⊤ : SimpleGraph W')).neighborSet (Sum.inr w))) := by
        rintro (_ | _) h₁ (_ | _) h₂ hne <;> simp at h₁ h₂
        exact SimpleGraph.sum_adj_inr.mpr (Sum.inr_injective.ne_iff.mp hne)
      exact notMem_of_mem_cutSets_of_isClique_closedNeighbor hcl hS hw
    let L := S.toLeft
    have hS_eq : S = L.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext (_ | _) <;> simp [L, Finset.mem_map, hR]
    refine ⟨L, mem_cutSets_iff.mpr (isCutSet_iff.mpr fun u hu ↦ ?_), hS_eq⟩
    have hlt := isCutSet_iff.mp (mem_cutSets_iff.mp hS) (Sum.inl u) (Finset.mem_toLeft.mp hu)
    rw [show (S : Set (V ⊕ W')) = Sum.inl '' (L : Set V) by rw [hS_eq]; simp, hdiff,
      compCount_sum_top, compCount_sum_top] at hlt; omega
  · subst hEq; rw [mem_cutSets_iff, isCutSet_iff]; rintro (u | w) hz
    · have hlt := isCutSet_iff.mp (mem_cutSets_iff.mp hT₁) u (by simpa using hz)
      rw [show ((T₁.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (V ⊕ W')) : Set (V ⊕ W')) =
          Sum.inl '' (T₁ : Set V) by simp, hdiff, compCount_sum_top, compCount_sum_top]; omega
    · simp at hz

/-- **Lemma 3.3.** Hilbert series of the partial join $H(*)^r K_q$ (`partialJoinComplete H q r`)
for `r < q`:
$\mathrm{HS}(S/J_{m, H(*)^r K_q}) = \mathrm{HS}(S_H/J_{m, H})\,\mathrm{HS}(S_{q-r}/J_{m, K_{q-r}})
+ \mathrm{HS}(S/J_{m, K_{p+q}}) - \mathrm{HS}(S_{p+q-r}/J_{m, K_{p+q-r}})$. -/
theorem hilbertSeries_partialJoinComplete (K : Type*) [Field K] (m : ℕ) {V : Type*} [Finite V]
    [Nonempty V] (H : SimpleGraph V) {q r : ℕ} (hrq : r < q) :
    hilbertSeries K (genBinomEdgeIdeal K m (partialJoinComplete H q r)) =
      hilbertSeries K (genBinomEdgeIdeal K m H) *
          hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin (q - r)))) +
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ Fin q))) -
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ Fin (q - r)))) := by
  classical
  let _ := Fintype.ofFinite V
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · simp [hilbertSeries_genBinomEdgeIdeal_sum]
  let G := partialJoinComplete H q r; let R : Finset (Fin q) := Finset.univ.filter (·.1 < r)
  let e : (V ⊕ Fin (q - r)) ⊕ Fin r ≃ V ⊕ Fin q :=
    (Equiv.sumAssoc V (Fin (q - r)) (Fin r)).trans
      (Equiv.sumCongr (Equiv.refl V) (finSplitEquiv r q hrq.le))
  let P₀ : Ideal (MvPolynomial (Fin m × (V ⊕ Fin q)) K) := primeIdealCut K m G ∅
  let Q : Ideal (MvPolynomial (Fin m × (V ⊕ Fin q)) K) :=
    ⨅ T₁ ∈ cutSets H, primeIdealCut K m G ((T₁.disjSum R : Finset _) : Set _)
  have hP₀_eq : P₀ = genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ Fin q)) :=
    primeIdealCut_empty_of_preconnected K m
      (connected_partialJoinComplete H hr1 hrq.le).preconnected
  let _ : Nonempty (Fin (q - r)) := ⟨⟨0, by omega⟩⟩
  have hQ_eq : Q = varIdeal K m (Set.range (e ∘ Sum.inr)) ⊔
      (genBinomEdgeIdeal K m (H ⊕g (⊤ : SimpleGraph (Fin (q - r))))).map
        (liftInlAlgHom K m e).toRingHom := by
    have he₁ (u : V) : e (.inl (.inl u)) = .inl u := rfl
    have he₂ (k : Fin (q - r)) : e (.inl (.inr k)) = .inr (finSplitEquiv r q hrq.le (.inl k)) :=
      rfl
    have he₃ (a : Fin r) : e (.inr a) = .inr (finSplitEquiv r q hrq.le (.inr a)) := rfl
    have h := biInf_primeIdealCut_eq_varIdeal_sup_map (K := K) m e (cutSets H)
      (fun T₁ ↦ ((T₁.disjSum R : Finset _) : Set _)) G (H ⊕g (⊤ : SimpleGraph (Fin (q - r))))
      (fun T₁ ↦ Sum.inl '' (T₁ : Set V))
      (fun T₁ _ x ↦ by
        rcases x with (u | k) | a
        · simp [he₁, SetLike.mem_coe]
        · simp [he₂, R, finSplitEquiv_inl, SetLike.mem_coe]
        · simp [he₃, R, finSplitEquiv_inr, SetLike.mem_coe])
      (fun _ _ x y _ _ ↦ by
        rcases x with u₁ | k₁ <;> rcases y with u₂ | k₂
        · simp [G, he₁, partialJoinComplete_def]
        · simp [G, he₁, he₂, finSplitEquiv_inl, partialJoinComplete_def]
        · simp [G, he₁, he₂, finSplitEquiv_inl, partialJoinComplete_def]
        · simp [G, he₂, finSplitEquiv_inl, partialJoinComplete_def, Fin.ext_iff])
      (by
        rw [genBinomEdgeIdeal_eq_biInf_cutSets]
        refine le_antisymm (le_iInf₂ fun S hS ↦ ?_) (le_iInf₂ fun T₁ hT₁ ↦
          (iInf₂_le (T₁.map ⟨Sum.inl, Sum.inl_injective⟩)
            ((cutSets_sum_top_iff H _).mpr ⟨T₁, hT₁, rfl⟩)).trans_eq (by simp))
        obtain ⟨T₁, hT₁, rfl⟩ := (cutSets_sum_top_iff H S).mp hS
        exact (iInf₂_le T₁ hT₁).trans_eq (by simp))
    exact h
  have hJ : genBinomEdgeIdeal K m G = P₀ ⊓ Q := by
    rw [genBinomEdgeIdeal_eq_biInf_cutSets]
    refine le_antisymm (le_inf ((iInf₂_le (∅ : Finset (V ⊕ Fin q))
        (empty_mem_cutSets G)).trans_eq (by rw [Finset.coe_empty]))
      (le_iInf₂ fun T₁ hT₁ ↦ iInf₂_le _
        ((mem_cutSets_partialJoinComplete_iff hrq).mpr (Or.inr ⟨T₁, hT₁, rfl⟩))))
      (le_iInf₂ fun S hS ↦ ?_)
    rcases (mem_cutSets_partialJoinComplete_iff hrq).mp hS with rfl | ⟨T₁, hT₁, rfl⟩
    · rw [Finset.coe_empty]; exact inf_le_left
    · exact inf_le_right.trans (iInf₂_le T₁ hT₁)
  have hP₀_sup_Q : P₀ ⊔ Q = varIdeal K m (Set.range (e ∘ Sum.inr)) ⊔
      (genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ Fin (q - r)))).map
        (liftInlAlgHom K m e).toRingHom := by
    have hle := hP₀_eq ▸ map_liftInlAlgHom_le_top (K := K) m e
      (H ⊕g (⊤ : SimpleGraph (Fin (q - r))))
    rw [hQ_eq, sup_left_comm, sup_eq_left.mpr hle, sup_comm, hP₀_eq]
    exact genBinomEdgeIdeal_top_sup_varIdeal_range_inr m e
  rw [hJ, hilbertSeries_inf_eq K (hP₀_eq ▸ isHomogeneous_genBinomEdgeIdeal K m _)
      (hQ_eq ▸ (isHomogeneous_varIdeal K m _).sup
        (isHomogeneous_map_rename K _ (isHomogeneous_genBinomEdgeIdeal K m _))),
    hP₀_sup_Q, hQ_eq, (hilbertSeries_varIdeal_range_inr_sup_map K m e
      (isHomogeneous_genBinomEdgeIdeal K m _)).trans
        (hilbertSeries_genBinomEdgeIdeal_sum K m H _),
    hilbertSeries_varIdeal_range_inr_sup_map K m e (isHomogeneous_genBinomEdgeIdeal K m _),
    hP₀_eq]; ring

end PartialJoin

/-! ### Lemmas 3.4, 3.5, and 3.6 (Joins with $\{v\}$, $K_q^c$, and $K_q$) -/

section JoinSpecialGraphs

private def unitDelEquiv {V : Type*} : {z : V ⊕ Unit // z ≠ .inr ()} ≃ V where
  toFun := fun | ⟨.inl u, _⟩ => u | ⟨.inr (), h⟩ => (h rfl).elim
  invFun u := ⟨.inl u, Sum.inl_ne_inr⟩
  left_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr (), h⟩ => (h rfl).elim
  right_inv _ := rfl

/-- **Lemma 3.4.** Hilbert series of $H * \{v\}$ (`H.join (⊤ : SimpleGraph Unit)`) for any finite
graph `H`. -/
theorem hilbertSeries_join_unit (K : Type*) [Field K] (m : ℕ) {V : Type*} [Finite V]
    (H : SimpleGraph V) :
    hilbertSeries K (genBinomEdgeIdeal K m (H.join (⊤ : SimpleGraph Unit))) =
      hilbertSeries K (genBinomEdgeIdeal K m H) +
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ Unit))) -
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) := by
  let G := H.join (⊤ : SimpleGraph Unit); let v : V ⊕ Unit := .inr ()
  have hcl : cliqueCompletion G v = (⊤ : SimpleGraph (V ⊕ Unit)) := by
    ext (u₁ | ⟨⟩) (u₂ | ⟨⟩) <;>
      first | (by_cases hu : u₁ = u₂ <;> simp [G, v, cliqueCompletion_adj, hu]) | simp [G]
  have hdel : deleteVertex G v ≃g H := ⟨unitDelEquiv, fun {a b} ↦ by
    rcases a with ⟨_ | ⟨⟩, ha⟩ <;> rcases b with ⟨_ | ⟨⟩, hb⟩ <;>
      first | exact (ha rfl).elim | exact (hb rfl).elim | simp [G, unitDelEquiv]⟩
  have hdel_top : deleteVertex (⊤ : SimpleGraph (V ⊕ Unit)) v ≃g (⊤ : SimpleGraph V) :=
    ⟨unitDelEquiv, fun {a b} ↦ by rcases a with ⟨_ | ⟨⟩, ha⟩ <;> rcases b with ⟨_ | ⟨⟩, hb⟩ <;>
      first | exact (ha rfl).elim | exact (hb rfl).elim | simp [unitDelEquiv]⟩
  have h := hilbertSeries_kumar_eq K m G v
  rw [hcl, hilbertSeries_genBinomEdgeIdeal_iso K m hdel,
    hilbertSeries_genBinomEdgeIdeal_iso K m hdel_top] at h
  exact eq_sub_of_add_eq (by linear_combination h)

/-- Helper for **Lemma 3.5**: Hilbert series of $K_p * K_q^c$ (`(⊤ : SimpleGraph V).join
(edgelessGraph q)`). -/
theorem hilbertSeries_top_join_edgeless (K : Type*) [Field K] (m : ℕ) {V : Type*} [Finite V]
    [Nonempty V] (q : ℕ) :
    hilbertSeries K (genBinomEdgeIdeal K m ((⊤ : SimpleGraph V).join (edgelessGraph q))) =
      hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ Fin q))) +
        hilbertSeries K (⊥ : Ideal (MvPolynomial (Fin m × Fin q) K)) -
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin q))) := by
  classical
  let _ := Fintype.ofFinite V
  rcases Nat.lt_trichotomy q 1 with hq0 | rfl | hq2
  · obtain rfl : q = 0 := by omega
    rw [show (⊤ : SimpleGraph V).join (edgelessGraph 0) = ⊤ from by
        ext (_ | i) (_ | j) <;> first | exact Fin.elim0 i | exact Fin.elim0 j | simp,
      show (⊤ : SimpleGraph (Fin 0)) = ⊥ from by ext x; exact Fin.elim0 x,
      genBinomEdgeIdeal_bot]; ring
  · rw [show (⊤ : SimpleGraph V).join (edgelessGraph 1) = ⊤ from by
        ext (_ | _) (_ | _) <;> simp [Fin.eq_zero],
      show (⊤ : SimpleGraph (Fin 1)) = ⊥ from by
        ext x y; obtain rfl := Subsingleton.elim x y; simp, genBinomEdgeIdeal_bot]; ring
  · let _ : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    let G := (edgelessGraph q).join (⊤ : SimpleGraph V)
    let P₀ : Ideal (MvPolynomial (Fin m × (Fin q ⊕ V)) K) := primeIdealCut K m G ∅
    let P₁ : Ideal (MvPolynomial (Fin m × (Fin q ⊕ V)) K) := primeIdealCut K m G
      (((∅ : Finset (Fin q)).disjSum (Finset.univ : Finset V) : Finset _) : Set _)
    have hP₀_eq : P₀ = genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin q ⊕ V)) :=
      primeIdealCut_join_empty K m (edgelessGraph q) ⊤
    have hP₁_eq : P₁ = varIdeal K m (Set.range Sum.inr) := by
      have h := primeIdealCut_eq_varIdeal_sup_map_of_equiv (K := K) m (Equiv.refl _) G
        (edgelessGraph q) (∅ : Set (Fin q))
        (((∅ : Finset (Fin q)).disjSum (Finset.univ : Finset V) : Finset _) : Set _)
        (fun x ↦ by cases x <;> simp) (fun _ _ _ _ ↦ by simp [G])
      rw [edgelessGraph_def, show primeIdealCut K m (⊥ : SimpleGraph (Fin q)) ∅ = ⊥ from by
          rw [primeIdealCut_def, varIdeal_empty, bot_sup_eq, Ideal.span_eq_bot]
          rintro _ ⟨_, _, u, w, hr, rfl⟩
          rw [congrArg Subtype.val (SimpleGraph.reachable_bot.mp
            (hr.mono fun {_ _} h ↦ by simp at h)), minor2_self_right],
        Ideal.map_bot, sup_bot_eq] at h
      exact h
    have hJ : genBinomEdgeIdeal K m G = P₀ ⊓ P₁ := by
      rw [genBinomEdgeIdeal_eq_biInf_cutSets,
        cutSets_join_top_of_not_connected (not_connected_edgeless hq2), edgelessGraph_def,
        cutSets_bot]
      refine le_antisymm (le_inf
        ((iInf₂_le (∅ : Finset (Fin q ⊕ V)) (by simp)).trans_eq (by rw [Finset.coe_empty]))
        (iInf₂_le ((∅ : Finset (Fin q)).disjSum Finset.univ)
          (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨∅, Finset.mem_singleton_self _, rfl⟩))))
        (le_iInf₂ fun S hS ↦ ?_)
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_map] at hS
      rcases hS with rfl | ⟨_, rfl, rfl⟩
      · rw [Finset.coe_empty]; exact inf_le_left
      · exact inf_le_right
    rw [hilbertSeries_genBinomEdgeIdeal_iso K m (SimpleGraph.Iso.joinComm :
          (⊤ : SimpleGraph V).join (edgelessGraph q) ≃g G),
      hJ, hilbertSeries_inf_eq K (hP₀_eq ▸ isHomogeneous_genBinomEdgeIdeal K m _)
        (hP₁_eq ▸ isHomogeneous_varIdeal K m _), hP₀_eq, hP₁_eq,
      show Set.range (Sum.inr : V → Fin q ⊕ V) =
        Set.range (⇑(Equiv.refl (Fin q ⊕ V)) ∘ Sum.inr) from rfl,
      genBinomEdgeIdeal_top_sup_varIdeal_range_inr m (Equiv.refl _),
      show hilbertSeries K (varIdeal K m (Set.range (⇑(Equiv.refl (Fin q ⊕ V)) ∘ Sum.inr))) =
          hilbertSeries K (⊥ : Ideal (MvPolynomial (Fin m × Fin q) K)) from by
        simpa using hilbertSeries_varIdeal_range_inr_sup_map K m (Equiv.refl _)
          (Ideal.IsHomogeneous.bot _),
      hilbertSeries_varIdeal_range_inr_sup_map K m (Equiv.refl _)
        (isHomogeneous_genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin q))),
      hilbertSeries_completeGraph_eq_of_equiv K m (Equiv.sumComm (Fin q) V)]

/-- **Lemma 3.5.** Hilbert series of $H * K_q^c$ (`H.join (edgelessGraph q)`):
$\mathrm{HS}(S/J_{m, H * K_q^c}) = \mathrm{HS}(S_H/J_{m, H}) +
\mathrm{HS}(S/J_{m, K_p * K_q^c}) - \mathrm{HS}(S_p/J_{m, K_p})$. -/
theorem hilbertSeries_join_edgeless (K : Type*) [Field K] (m : ℕ) {V : Type*} [Finite V]
    (H : SimpleGraph V) (q : ℕ) :
    hilbertSeries K (genBinomEdgeIdeal K m (H.join (edgelessGraph q))) =
      hilbertSeries K (genBinomEdgeIdeal K m H) +
        hilbertSeries K (genBinomEdgeIdeal K m ((⊤ : SimpleGraph V).join (edgelessGraph q))) -
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) := by
  induction q with
  | zero =>
    rw [hilbertSeries_genBinomEdgeIdeal_iso K m (joinEmptyIso H),
      hilbertSeries_genBinomEdgeIdeal_iso K m (joinEmptyIso (⊤ : SimpleGraph V))]; ring
  | succ q ih =>
    let G := H.join (edgelessGraph (q + 1)); let v : V ⊕ Fin (q + 1) := .inr (Fin.last q)
    have hcl : cliqueCompletion G v = (⊤ : SimpleGraph V).join (edgelessGraph (q + 1)) := by
      ext (u₁ | j₁) (u₂ | j₂)
      · by_cases hu : u₁ = u₂ <;> simp [G, v, cliqueCompletion_adj, hu]
      · simp [G]
      · simp [G]
      · simp only [G, v, cliqueCompletion_adj, SimpleGraph.join_adj_inr, edgelessGraph_def,
          SimpleGraph.bot_adj, Set.mem_insert_iff, SimpleGraph.mem_neighborSet, Sum.inr.injEq,
          false_or, or_false, iff_false, not_and]
        intro hj h1 h2; subst h1; exact hj (congrArg Sum.inr h2.symm)
    let delEquiv : {z : V ⊕ Fin (q + 1) // z ≠ v} ≃ V ⊕ Fin q :=
      { toFun := fun x ↦ match x with
          | ⟨.inl u, _⟩ => .inl u
          | ⟨.inr j, hj⟩ => .inr ⟨j.1, by
              have := j.2; have hne : j ≠ Fin.last q := fun h ↦ hj (congrArg Sum.inr h)
              have hl : (Fin.last q).1 = q := rfl; omega⟩
        invFun := Sum.elim (fun u ↦ ⟨.inl u, Sum.inl_ne_inr⟩)
          (fun k ↦ ⟨.inr k.castSucc, fun h ↦ (Fin.castSucc_lt_last k).ne (Sum.inr.inj h)⟩)
        left_inv := fun ⟨x, _⟩ ↦ by cases x with | inl _ => rfl | inr _ => exact Subtype.ext rfl
        right_inv := fun x ↦ match x with | .inl _ => rfl | .inr _ => congrArg Sum.inr rfl }
    have hdel_iso : deleteVertex G v ≃g H.join (edgelessGraph q) := ⟨delEquiv, fun {a b} ↦ by
      rcases a with ⟨_ | _, _⟩ <;> rcases b with ⟨_ | _, _⟩ <;>
        simp [G, delEquiv, edgelessGraph_def]⟩
    have hdel_cl_iso :
        deleteVertex (cliqueCompletion G v) v ≃g (⊤ : SimpleGraph V).join (edgelessGraph q) :=
      ⟨delEquiv, fun {a b} ↦ by
        rw [hcl]; rcases a with ⟨_ | _, _⟩ <;> rcases b with ⟨_ | _, _⟩ <;>
          simp [delEquiv, edgelessGraph_def]⟩
    have h := hilbertSeries_kumar_eq K m G v
    rw [hilbertSeries_genBinomEdgeIdeal_iso K m hdel_iso,
      hilbertSeries_genBinomEdgeIdeal_iso K m hdel_cl_iso, hcl, ih] at h
    exact eq_sub_of_add_eq (by linear_combination h)

/-- **Lemma 3.6.** Hilbert series of $H * K_q$ (`H.join (⊤ : SimpleGraph (Fin q))`):
$\mathrm{HS}(S/J_{m, H * K_q}) = \mathrm{HS}(S_H/J_{m, H}) + \mathrm{HS}(S/J_{m, K_{p+q}}) -
\mathrm{HS}(S_p/J_{m, K_p})$. -/
theorem hilbertSeries_join_complete (K : Type*) [Field K] (m : ℕ) {V : Type*} [Finite V]
    [Nonempty V] (H : SimpleGraph V) (q : ℕ) :
    hilbertSeries K (genBinomEdgeIdeal K m (H.join (⊤ : SimpleGraph (Fin q)))) =
      hilbertSeries K (genBinomEdgeIdeal K m H) +
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (V ⊕ Fin q))) -
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) := by
  let _ := Fintype.ofFinite V
  let eUnit : Fin 1 ≃ Unit := ⟨fun _ ↦ (), fun _ ↦ 0, fun i ↦ Subsingleton.elim _ i, fun _ ↦ rfl⟩
  rcases Nat.lt_trichotomy q 1 with hq0 | rfl | hq2
  · obtain rfl : q = 0 := by omega
    rw [show (⊤ : SimpleGraph (Fin 0)) = edgelessGraph 0 from by ext x; exact Fin.elim0 x,
      hilbertSeries_genBinomEdgeIdeal_iso K m (joinEmptyIso H),
      hilbertSeries_completeGraph_eq_of_equiv K m (joinEmptyIso H).toEquiv]; ring
  · have he₁ : H.join (⊤ : SimpleGraph (Fin 1)) ≃g H.join (⊤ : SimpleGraph Unit) :=
      ⟨Equiv.sumCongr (Equiv.refl V) eUnit, fun {a b} ↦ by
        cases a <;> cases b <;> simp [Fin.eq_zero]⟩
    rw [hilbertSeries_genBinomEdgeIdeal_iso K m he₁, hilbertSeries_join_unit,
      hilbertSeries_completeGraph_eq_of_equiv K m (Equiv.sumCongr (Equiv.refl V) eUnit)]
  · let H' : SimpleGraph (V ⊕ Unit) := H ⊕g (⊤ : SimpleGraph Unit)
    let G' : SimpleGraph ((V ⊕ Unit) ⊕ Fin q) := H'.join (edgelessGraph q)
    let w : (V ⊕ Unit) ⊕ Fin q := .inl (.inr ())
    have hH'_not : ¬ H'.Connected := fun hc ↦ by
      have hc1 := (numComponents_eq_one_iff_connected H').mpr hc
      rw [numComponents_sum, numComponents_top] at hc1; have h1 := one_le_numComponents H; omega
    let _ : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    have hG'_thm32 := hilbertSeries_join_of_not_connected K m hH'_not (not_connected_edgeless hq2)
    let delEquiv : {z : (V ⊕ Unit) ⊕ Fin q // z ≠ w} ≃ V ⊕ Fin q :=
      { toFun := fun x ↦ match x with
          | ⟨.inl (.inl u), _⟩ => .inl u | ⟨.inl (.inr ()), h⟩ => (h rfl).elim
          | ⟨.inr j, _⟩ => .inr j
        invFun := Sum.elim (fun u ↦ ⟨.inl (.inl u), by simp [w]⟩) (fun j ↦ ⟨.inr j, by simp [w]⟩)
        left_inv := fun ⟨x, h⟩ ↦ by rcases x with (_ | ⟨⟩) | _ <;> [rfl; exact (h rfl).elim; rfl]
        right_inv := fun x ↦ by cases x <;> rfl }
    have hdelG'_iso : deleteVertex G' w ≃g H.join (edgelessGraph q) := ⟨delEquiv, fun {a b} ↦ by
      rcases a with ⟨(_ | ⟨⟩) | _, ha⟩ <;> rcases b with ⟨(_ | ⟨⟩) | _, hb⟩ <;>
        first | exact (ha rfl).elim | exact (hb rfl).elim | simp [G', H', delEquiv]⟩
    let eqvFin : V ⊕ Fin (q + 1) ≃ (V ⊕ Unit) ⊕ Fin q :=
      { toFun := fun x ↦ match x with
          | .inl u => .inl (.inl u)
          | .inr k => if hk : k.1 < q then .inr ⟨k.1, hk⟩ else .inl (.inr ())
        invFun := fun x ↦ match x with
          | .inl (.inl u) => .inl u | .inl (.inr ()) => .inr (Fin.last q)
          | .inr j => .inr j.castSucc
        left_inv := fun x ↦ by cases x with
          | inl _ => rfl
          | inr k => dsimp only; split_ifs with hk
                     · exact congrArg Sum.inr (Fin.ext rfl)
                     · exact congrArg Sum.inr (Fin.ext (by have := k.2; change q = k.1; omega))
        right_inv := fun x ↦ match x with
          | .inl (.inl _) => rfl | .inl (.inr ()) => by simp [Fin.last]
          | .inr j => by simp [j.2] }
    have hclG'_iso : cliqueCompletion G' w ≃g partialJoinComplete H (q + 1) q :=
      ⟨eqvFin.symm, fun {a b} ↦ by rcases a with (_ | ⟨⟩) | _ <;> rcases b with (_ | ⟨⟩) | _ <;>
        simp [eqvFin, G', H', w, cliqueCompletion_adj, partialJoinComplete_def,
          (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne.symm]⟩
    have hdelCl_iso :
        deleteVertex (cliqueCompletion G' w) w ≃g H.join (⊤ : SimpleGraph (Fin q)) :=
      ⟨delEquiv, fun {a b} ↦ by rcases a with ⟨(_ | ⟨⟩) | _, ha⟩ <;>
        rcases b with ⟨(_ | ⟨⟩) | _, hb⟩ <;> first | exact (ha rfl).elim | exact (hb rfl).elim |
          simp [G', H', w, cliqueCompletion_adj, delEquiv]⟩
    have hkumar := hilbertSeries_kumar_eq K m G' w
    rw [hilbertSeries_genBinomEdgeIdeal_iso K m hdelCl_iso,
      hilbertSeries_genBinomEdgeIdeal_iso K m hclG'_iso,
      hilbertSeries_partialJoinComplete K m H (Nat.lt_succ_self q),
      hilbertSeries_genBinomEdgeIdeal_iso K m hdelG'_iso, hG'_thm32,
      hilbertSeries_join_edgeless, hilbertSeries_top_join_edgeless,
      hilbertSeries_genBinomEdgeIdeal_sum, edgelessGraph_def, genBinomEdgeIdeal_bot,
      show q + 1 - q = 1 by omega, hilbertSeries_completeGraph_eq_of_equiv K m eUnit,
      hilbertSeries_completeGraph_eq_of_equiv K m (Equiv.sumCongr (Equiv.refl V) eUnit),
      hilbertSeries_completeGraph_eq_of_equiv K m eqvFin] at hkumar
    exact eq_sub_of_add_eq' (by linear_combination hkumar)

end JoinSpecialGraphs

end Papers.arxiv_2609_12730
