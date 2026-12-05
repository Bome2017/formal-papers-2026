module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khallil Berrekkal, Joanna A.
   Ellis-Monaghan, Merijn Moody, Clélia de Mulatier, "A formal framework for higher-order spin
   models via hypergraphs, polymatroids, and the Tutte polynomial", arXiv:2608.14628,
   https://arxiv.org/abs/2608.14628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14628.InteractionFamilies

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Graphical Model Comparisons and Loopblind Interaction Families

This module formalizes Example 2.12 and Section 2.5 of Berrekkal, Ellis-Monaghan, Moody, and
de Mulatier, *A formal framework for higher-order spin models via hypergraphs, polymatroids, and
the Tutte polynomial* (`arXiv:2608.14628v1`).

## Main declarations

- `graphModel_deltaPottsTwo_iso_parityIsing`, `graphModel_andIsing_not_iso_parityIsing`: on any
  finite simple graph `G`, `2`-state Delta Potts is isomorphic to Parity Ising, while And Ising is
  not isomorphic to Parity Ising whenever `G` has an edge (Example 2.12).
- `InteractionFamily.eq_const_of_indep_coord`, `InteractionFamily.subset_unique_of_nonconst`:
  symmetry-driven uniqueness of supporting subsets for non-constant multiset evaluations.
- `InteractionFamily.IsLoopblind`, `InteractionFamily.loopblind_subset_unique`,
  `InteractionFamily.exists_loopless_maxEntDist_eq`: loopblind interaction families, automatic
  uniqueness of the reducing subset, and reduction of maximum-entropy distributions to loopless
  hypergraphs (Definition 2.27, Propositions 2.28–2.29).
- `andIsing_isLoopblind`, `deltaPotts_isLoopblind`, `parityIsing_isLoopblind`,
  `boolParityIsing_isLoopblind`: loopblindness of the flagship families (Proposition 2.30).

## Source correspondence

In `mainaxv.tex` (`arXiv:2608.14628v1`):
- `\label{ex:graphmodequiv}`: `graphModel_deltaPottsTwo_iso_parityIsing`,
  `graphModel_andIsing_not_iso_parityIsing`.
- `\label{def:loopless}`: `InteractionFamily.IsLoopblind` (repaired non-constancy hypothesis on
  `s ↦ Φ^{|A|}(s|_A)`).
- `\label{prop:loopless_uniqueness}`: `InteractionFamily.loopblind_subset_unique`.
- `\label{prop:loopless_reduction}`: `InteractionFamily.exists_loopless_maxEntDist_eq`.
- Proposition 2.30: `andIsing_isLoopblind`, `deltaPotts_isLoopblind`, `parityIsing_isLoopblind`,
  `boolParityIsing_isLoopblind`.

## Formalization notes

In `\label{def:loopless}` and `\label{prop:loopless_uniqueness}`, non-constancy must be required
for the restricted map `s ↦ Φ^{|A|}(s|_A)` rather than merely `Φ^{|A|}`; see `README.md`
(`## Formalization Notes`) and `Witnesses.lean` (`loopless_uniqueness_unamended_counterexample`)
for the counterexample on `deltaPottsFamily 2`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_14628

/-! ### 1. Graphical Models Comparison (Example 2.12) -/

private lemma two_potts_parity_rel (a b : ZMod 2) :
    (deltaPottsFamily 2).phi 2 ![a, b] =
      ((1 / 2 : ℝ) : ℂ) * parityIsingFamily.phi 2 ![paritySpinEquiv.symm a,
        paritySpinEquiv.symm b] + ((1 / 2 : ℝ) : ℂ) := by
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
    have hv := ZMod.val_lt x
    rw [← ZMod.natCast_zmod_val x]
    rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h <;> simp [h]
  have h01ne : (0 : ZMod 2) ≠ 1 := by decide
  have h10ne : (1 : ZMod 2) ≠ 0 := h01ne.symm
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl
  · simp [Fin.forall_fin_two, Fin.prod_univ_two]
    norm_num
  · simp [Fin.forall_fin_two, Fin.prod_univ_two, h01ne]
  · simp [Fin.forall_fin_two, Fin.prod_univ_two, h10ne]
  · simp [Fin.forall_fin_two, Fin.prod_univ_two]
    norm_num

/-- Example 2.12 (`ex:graphmodequiv`, positive part): On any finite simple graph `G`, the `2`-state
Delta Potts model is isomorphic to the Parity Ising model with `α_e = 1/2`, `β_e = 1/2`. -/
noncomputable def graphModel_deltaPottsTwo_iso_parityIsing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ModelIso
      ((deltaPottsFamily 2).inducedLooplessModel (simpleGraphToMultiHypergraph G))
      (parityIsingFamily.inducedLooplessModel (simpleGraphToMultiHypergraph G)) where
  graphIso := HypergraphIso.refl _
  spinEquiv := paritySpinEquiv.symm
  alpha _ := 1 / 2
  beta _ := 1 / 2
  alpha_ne_zero _ _ := by norm_num
  linear_rel e s := by
    let H := simpleGraphToMultiHypergraph G
    have he : e.1 ∈ H.edges := e.2
    have hcard : #(H.inc e.1) = 2 := simpleGraphToMultiHypergraph_card_inc G he
    let b : Fin 2 ≃ H.inc e.1 := (finCongr hcard.symm).trans (Finset.equivFin _).symm
    let b' : Fin #(H.inc e.1) ≃ H.inc e.1 := (finCongr hcard).trans b
    have hphi1 : ((deltaPottsFamily 2).inducedLooplessModel H).phi e.1 s =
        (deltaPottsFamily 2).phi 2 (fun i ↦ s ⟨(b i).1, H.inc_subset_verts he (b i).2⟩) := by
      rw [(deltaPottsFamily 2).inducedLooplessModel_phi_equiv H he s b']
      have hcast : ∀ (n : ℕ) (hn : n = 2) (f : Fin n → ZMod 2),
          (∀ i : Fin n, f i = s ⟨(b (Fin.cast hn i)).1,
            H.inc_subset_verts he (b (Fin.cast hn i)).2⟩) →
          (deltaPottsFamily 2).phi n f =
            (deltaPottsFamily 2).phi 2 (fun i ↦ s ⟨(b i).1, H.inc_subset_verts he (b i).2⟩) := by
        rintro _ rfl f hf
        congr 1; funext i; exact hf i
      exact hcast _ hcard _ fun i ↦ rfl
    let s' : (MultisetHypergraph.ofMultiHypergraph H).verts → ℤˣ :=
      fun v' ↦ paritySpinEquiv.symm (s ((HypergraphIso.refl _).vertEquiv.symm v'))
    have hs'_eq : ∀ v : (MultisetHypergraph.ofMultiHypergraph H).verts,
        s' v = paritySpinEquiv.symm (s v) := fun v ↦ by
      simp only [s', HypergraphIso.refl_vertEquiv, Equiv.refl_symm, Equiv.refl_apply]
    have hphi2 : (parityIsingFamily.inducedLooplessModel H).phi
        ((HypergraphIso.refl _).edgeEquiv e).1 s' =
        parityIsingFamily.phi 2
          (fun i ↦ paritySpinEquiv.symm (s ⟨(b i).1, H.inc_subset_verts he (b i).2⟩)) := by
      simp only [HypergraphIso.refl_edgeEquiv, Equiv.refl_apply]
      rw [parityIsingFamily.inducedLooplessModel_phi_equiv H he s' b']
      have hcast : ∀ (n : ℕ) (hn : n = 2) (f : Fin n → ℤˣ),
          (∀ i : Fin n, f i = paritySpinEquiv.symm
            (s ⟨(b (Fin.cast hn i)).1, H.inc_subset_verts he (b (Fin.cast hn i)).2⟩)) →
          parityIsingFamily.phi n f =
            parityIsingFamily.phi 2
              (fun i ↦ paritySpinEquiv.symm (s ⟨(b i).1, H.inc_subset_verts he (b i).2⟩)) := by
        rintro _ rfl f hf
        congr 1; funext i; exact hf i
      exact hcast _ hcard _ fun i ↦ hs'_eq _
    change ((deltaPottsFamily 2).inducedLooplessModel H).phi e.1 s =
      ((1 / 2 : ℝ) : ℂ) *
        (parityIsingFamily.inducedLooplessModel H).phi
          ((HypergraphIso.refl _).edgeEquiv e).1 s' + ((1 / 2 : ℝ) : ℂ)
    rw [hphi1, hphi2]
    let a0 : ZMod 2 := s ⟨(b 0).1, H.inc_subset_verts he (b 0).2⟩
    let a1 : ZMod 2 := s ⟨(b 1).1, H.inc_subset_verts he (b 1).2⟩
    have hf1 : (fun i : Fin 2 ↦ s ⟨(b i).1, H.inc_subset_verts he (b i).2⟩) = ![a0, a1] := by
      funext i; fin_cases i <;> rfl
    have hf2 : (fun i : Fin 2 ↦ paritySpinEquiv.symm (s ⟨(b i).1, H.inc_subset_verts he (b i).2⟩)) =
        ![paritySpinEquiv.symm a0, paritySpinEquiv.symm a1] := by
      funext i; fin_cases i <;> rfl
    rw [hf1, hf2]
    exact two_potts_parity_rel a0 a1

/-- Example 2.12 (`ex:graphmodequiv`, negative part): On any finite simple graph `G` with at least
one edge, the And Ising model and the Parity Ising model are not isomorphic. -/
theorem graphModel_andIsing_not_iso_parityIsing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) :
    IsEmpty (ModelIso
      (andIsingFamily.inducedLooplessModel (simpleGraphToMultiHypergraph G))
      (parityIsingFamily.inducedLooplessModel (simpleGraphToMultiHypergraph G))) := by
  classical
  refine ⟨fun iso ↦ ?_⟩
  obtain ⟨e₀, he₀⟩ := hE
  let H := simpleGraphToMultiHypergraph G
  let M_and := andIsingFamily.inducedLooplessModel H
  let M_par := parityIsingFamily.inducedLooplessModel H
  let e : (MultisetHypergraph.ofMultiHypergraph H).edges := ⟨e₀, he₀⟩
  let e' : (MultisetHypergraph.ofMultiHypergraph H).edges := iso.graphIso.edgeEquiv e
  have hc1 : #(H.inc e.1) = 2 := simpleGraphToMultiHypergraph_card_inc G he₀
  have hc2 : #(H.inc e'.1) = 2 := simpleGraphToMultiHypergraph_card_inc G e'.2
  let S₁ : Finset ((MultisetHypergraph.ofMultiHypergraph H).verts → ZMod 2) :=
    Finset.univ.filter fun s ↦ M_and.phi e.1 s = 1
  let T₁ : Finset ((MultisetHypergraph.ofMultiHypergraph H).verts → ℤˣ) :=
    Finset.univ.filter fun t ↦
      (iso.alpha e.1 : ℂ) * M_par.phi e'.1 t + (iso.beta e.1 : ℂ) = 1
  have hlin : ∀ s, M_and.phi e.1 s =
      (iso.alpha e.1 : ℂ) * M_par.phi e'.1 (iso.stateEquiv s) + (iso.beta e.1 : ℂ) := fun s ↦ by
    have h := iso.linear_rel e s
    have hst : (fun v' ↦ iso.spinEquiv (s (iso.graphIso.vertEquiv.symm v'))) = iso.stateEquiv s :=
      funext fun v' ↦ (iso.stateEquiv_apply s v').symm
    rw [hst] at h
    exact h
  have hbij : #S₁ = #T₁ := by
    refine Finset.card_bij (fun s _ ↦ iso.stateEquiv s) ?_ ?_ ?_
    · intro s hs
      simp only [S₁, T₁, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rw [← hlin s]
      exact hs
    · intro s₁ _ s₂ _ h
      exact iso.stateEquiv.injective h
    · intro t ht
      refine ⟨iso.stateEquiv.symm t, ?_, iso.stateEquiv.apply_symm_apply t⟩
      simp only [S₁, T₁, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rw [hlin (iso.stateEquiv.symm t), iso.stateEquiv.apply_symm_apply t]
      exact ht
  obtain ⟨u, v, huv, he_eq⟩ : ∃ u v : V, u ≠ v ∧ H.inc e.1 = {u, v} :=
    Finset.card_eq_two.mp hc1
  obtain ⟨u', v', huv', he'_eq⟩ : ∃ u' v' : V, u' ≠ v' ∧ H.inc e'.1 = {u', v'} :=
    Finset.card_eq_two.mp hc2
  have huV : u ∈ (MultisetHypergraph.ofMultiHypergraph H).verts := Finset.mem_univ u
  have hvV : v ∈ (MultisetHypergraph.ofMultiHypergraph H).verts := Finset.mem_univ v
  have hu'V : u' ∈ (MultisetHypergraph.ofMultiHypergraph H).verts := Finset.mem_univ u'
  have hv'V : v' ∈ (MultisetHypergraph.ofMultiHypergraph H).verts := Finset.mem_univ v'
  have hAnd_card : 4 * #S₁ = 2 ^ Fintype.card V := by
    let S₂ : Finset ((MultisetHypergraph.ofMultiHypergraph H).verts → ZMod 2) :=
      Finset.univ.filter fun s ↦ s ⟨u, huV⟩ = 1 ∧ s ⟨v, hvV⟩ = 1
    have hfilt : S₁ = S₂ := by
      ext s
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      change (andIsingFamily.inducedModel
        (MultisetHypergraph.ofMultiHypergraph H)).phi e.1 s = 1 ↔ _
      rw [andIsingFamily.inducedModel_phi_of_mem _ e.2 s, andIsingFamily_evalMultiset]
      have hmem : ∀ x, x ∈ (MultisetHypergraph.ofMultiHypergraph H).restrictState e.2 s ↔
          x = s ⟨u, huV⟩ ∨ x = s ⟨v, hvV⟩ := fun x ↦ by
        simp only [MultisetHypergraph.restrictState_def, MultisetHypergraph.ofMultiHypergraph_inc,
          he_eq, Multiset.mem_pmap, Finset.mem_val, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨w, rfl | rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
        · rintro (rfl | rfl)
          · exact ⟨u, Or.inl rfl, rfl⟩
          · exact ⟨v, Or.inr rfl, rfl⟩
      have hiff : (∀ x ∈ (MultisetHypergraph.ofMultiHypergraph H).restrictState e.2 s, x = 1) ↔
          s ⟨u, huV⟩ = 1 ∧ s ⟨v, hvV⟩ = 1 := by
        constructor
        · intro h
          exact ⟨h _ ((hmem _).mpr (Or.inl rfl)), h _ ((hmem _).mpr (Or.inr rfl))⟩
        · rintro ⟨hu, hv⟩ x hx
          rcases (hmem x).mp hx with rfl | rfl <;> assumption
      split_ifs with h
      · exact ⟨fun _ ↦ hiff.mp h, fun _ ↦ rfl⟩
      · exact ⟨fun h0 ↦ by norm_num at h0, fun h' ↦ (h (hiff.mpr h')).elim⟩
    rw [hfilt]
    have hmul :
        Fintype.card ((ZMod 2 × ZMod 2) ×
          {s : (MultisetHypergraph.ofMultiHypergraph H).verts → ZMod 2 //
            s ⟨u, huV⟩ = 1 ∧ s ⟨v, hvV⟩ = 1}) =
          Fintype.card ((MultisetHypergraph.ofMultiHypergraph H).verts → ZMod 2) := by
      refine Fintype.card_congr
        { toFun := fun ⟨⟨a, b⟩, ⟨s, _⟩⟩ x ↦
            if x.1 = u then a else if x.1 = v then b else s x
          invFun := fun f ↦
            ⟨⟨f ⟨u, huV⟩, f ⟨v, hvV⟩⟩,
              ⟨fun x ↦ if x.1 = u then 1 else if x.1 = v then 1 else f x,
                by simp, by simp [huv.symm]⟩⟩
          left_inv := by
            rintro ⟨⟨a, b⟩, ⟨s, hsu, hsv⟩⟩
            ext
            · simp
            · simp [huv.symm]
            · rename_i x
              by_cases hxu : x.1 = u
              · have hx : x = ⟨u, huV⟩ := Subtype.ext hxu
                subst hx; simpa using hsu.symm
              · by_cases hxv : x.1 = v
                · have hx : x = ⟨v, hvV⟩ := Subtype.ext hxv
                  subst hx; simpa [huv.symm] using hsv.symm
                · simp [hxu, hxv]
          right_inv := by
            intro f
            funext x
            by_cases hxu : x.1 = u
            · have hx : x = ⟨u, huV⟩ := Subtype.ext hxu
              subst hx; simp
            · by_cases hxv : x.1 = v
              · have hx : x = ⟨v, hvV⟩ := Subtype.ext hxv
                subst hx; simp [huv.symm]
              · simp [hxu, hxv] }
    have hcard_all :
        Fintype.card ((MultisetHypergraph.ofMultiHypergraph H).verts → ZMod 2) =
          2 ^ Fintype.card V := by
      simp [H, ZMod.card]
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_subtype, hcard_all] at hmul
    change 4 * #S₂ = 2 ^ Fintype.card V
    dsimp only [S₂]
    linarith
  have hPar_eval : ∀ t : (MultisetHypergraph.ofMultiHypergraph H).verts → ℤˣ,
      M_par.phi e'.1 t = ((t ⟨u', hu'V⟩ : ℤ) : ℂ) * ((t ⟨v', hv'V⟩ : ℤ) : ℂ) := fun t ↦ by
    let b' : Fin #(H.inc e'.1) ≃ H.inc e'.1 :=
      (finCongr hc2).trans
        { toFun := fun i ↦ if i = 0 then ⟨u', by rw [he'_eq]; simp⟩
            else ⟨v', by rw [he'_eq]; simp⟩
          invFun := fun x ↦ if x.1 = u' then 0 else 1
          left_inv := fun i ↦ by fin_cases i <;> simp [huv'.symm]
          right_inv := fun x ↦ by
            let v0 : V := x.1
            have hx0 : v0 ∈ H.inc e'.1 := x.2
            rw [he'_eq] at hx0
            have hx : x.1 = u' ∨ x.1 = v' := by simpa [v0] using hx0
            rcases hx with hx | hx <;> apply Subtype.ext <;> simp [hx, huv'.symm] }
    change (parityIsingFamily.inducedLooplessModel H).phi e'.1 t = _
    rw [parityIsingFamily.inducedLooplessModel_phi_equiv H e'.2 t b', parityIsingFamily_phi]
    have hcast : ∀ (n : ℕ) (hn : n = 2) (f : Fin n → ℂ),
        (∏ i : Fin n, f i) = f (Fin.cast hn.symm 0) * f (Fin.cast hn.symm 1) := by
      rintro _ rfl f
      exact Fin.prod_univ_two f
    rw [hcast _ hc2]
    simp [b']
  have hPar_val : ∀ t, M_par.phi e'.1 t = 1 ∨ M_par.phi e'.1 t = -1 := fun t ↦ by
    rw [hPar_eval t]
    rcases Int.units_eq_one_or (t ⟨u', hu'V⟩) with hu' | hu' <;>
      rcases Int.units_eq_one_or (t ⟨v', hv'V⟩) with hv' | hv'
    · left; rw [hu', hv']; norm_num
    · right; rw [hu', hv']; norm_num
    · right; rw [hu', hv']; norm_num
    · left; rw [hu', hv']; norm_num
  have hPar_eq_card : ∀ c : ℤˣ,
      2 * #(Finset.univ.filter fun t : (MultisetHypergraph.ofMultiHypergraph H).verts → ℤˣ ↦
          M_par.phi e'.1 t = ((c : ℤ) : ℂ)) =
        2 ^ Fintype.card V := fun c ↦ by
    let flip : ((MultisetHypergraph.ofMultiHypergraph H).verts → ℤˣ) ≃
        ((MultisetHypergraph.ofMultiHypergraph H).verts → ℤˣ) :=
      { toFun := fun t x ↦ if x.1 = u' then -t x else t x
        invFun := fun t x ↦ if x.1 = u' then -t x else t x
        left_inv := fun t ↦ by funext x; by_cases h : x.1 = u' <;> simp [h]
        right_inv := fun t ↦ by funext x; by_cases h : x.1 = u' <;> simp [h] }
    have hflip_app : ∀ t x, flip t x = if x.1 = u' then -t x else t x := fun _ _ ↦ rfl
    have hflip_phi : ∀ t, M_par.phi e'.1 (flip t) = -(M_par.phi e'.1 t) := fun t ↦ by
      rw [hPar_eval, hPar_eval]
      simp only [hflip_app, ite_true, huv'.symm, ite_false, Units.val_neg, Int.cast_neg]
      ring
    have hcompl :
        #(Finset.univ.filter fun t : (MultisetHypergraph.ofMultiHypergraph H).verts → ℤˣ ↦
            M_par.phi e'.1 t = ((c : ℤ) : ℂ)) =
          #(Finset.univ.filter fun t : (MultisetHypergraph.ofMultiHypergraph H).verts → ℤˣ ↦
            M_par.phi e'.1 t ≠ ((c : ℤ) : ℂ)) := by
      refine Finset.card_bij (fun t _ ↦ flip t) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        rw [hflip_phi, ht]
        rcases Int.units_eq_one_or c with rfl | rfl <;> norm_num
      · intro t₁ _ t₂ _ h
        exact flip.injective h
      · intro t ht
        refine ⟨flip t, ?_, flip.apply_symm_apply t⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        rw [hflip_phi]
        rcases hPar_val t with h1 | hm1 <;> rcases Int.units_eq_one_or c with rfl | rfl <;>
          simp_all
    let S_all : Finset ((MultisetHypergraph.ofMultiHypergraph H).verts → ℤˣ) := Finset.univ
    let S_eq := S_all.filter fun t ↦ M_par.phi e'.1 t = ((c : ℤ) : ℂ)
    let S_ne := S_all.filter fun t ↦ M_par.phi e'.1 t ≠ ((c : ℤ) : ℂ)
    have hdisj : Disjoint S_eq S_ne := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      exact (Finset.mem_filter.mp ht2).2 (Finset.mem_filter.mp ht1).2
    have hunion : S_eq ∪ S_ne = S_all := by
      ext t
      simp only [S_eq, S_ne, S_all, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, ne_eq, em]
    have hsum : #S_eq + #S_ne = #S_all := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hall : #S_all = 2 ^ Fintype.card V := by
      have h2 : Fintype.card ℤˣ = 2 := by decide
      rw [Finset.card_univ, Fintype.card_fun, h2]
      simp [H]
    change 2 * #S_eq = 2 ^ Fintype.card V
    change #S_eq = #S_ne at hcompl
    omega
  have hα : (iso.alpha e.1 : ℂ) ≠ 0 := by exact_mod_cast iso.alpha_ne_zero e.1 e.2
  have hne : (iso.alpha e.1 : ℂ) * 1 + (iso.beta e.1 : ℂ) ≠
      (iso.alpha e.1 : ℂ) * (-1) + (iso.beta e.1 : ℂ) := by
    intro heq
    have : 2 * (iso.alpha e.1 : ℂ) = 0 := by linear_combination heq
    exact hα (by simpa using this)
  have hpow_pos : 0 < 2 ^ Fintype.card V := by positivity
  by_cases hc1 : (iso.alpha e.1 : ℂ) * 1 + (iso.beta e.1 : ℂ) = 1
  · have hT : T₁ = Finset.univ.filter fun t ↦ M_par.phi e'.1 t = (((1 : ℤˣ) : ℤ) : ℂ) := by
      ext t
      simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and, Units.val_one, Int.cast_one]
      rcases hPar_val t with ht | ht <;> rw [ht]
      · exact iff_of_true hc1 rfl
      · have h2 : (iso.alpha e.1 : ℂ) * (-1) + (iso.beta e.1 : ℂ) ≠ 1 :=
          fun h ↦ hne (hc1.trans h.symm)
        exact iff_of_false h2 (by norm_num)
    have hp := hPar_eq_card 1
    rw [hT] at hbij
    omega
  · by_cases hcm1 : (iso.alpha e.1 : ℂ) * (-1) + (iso.beta e.1 : ℂ) = 1
    · have hT : T₁ = Finset.univ.filter fun t ↦ M_par.phi e'.1 t = (((-1 : ℤˣ) : ℤ) : ℂ) := by
        ext t
        simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and, Units.val_neg, Units.val_one,
          Int.cast_neg, Int.cast_one]
        rcases hPar_val t with ht | ht <;> rw [ht]
        · exact iff_of_false hc1 (by norm_num)
        · exact iff_of_true hcm1 rfl
      have hp := hPar_eq_card (-1)
      rw [hT] at hbij
      omega
    · have hT : T₁ = ∅ := by
        ext t
        simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rcases hPar_val t with ht | ht <;> rw [ht]
        · exact hc1
        · exact hcm1
      rw [hT, Finset.card_empty] at hbij
      omega

/-- Example 2.12 (`ex:graphmodequiv`, negative part for `2`-Potts): On any finite simple graph `G`
with at least one edge, the And Ising model and the `2`-state Delta Potts model are not isomorphic.
-/
theorem graphModel_andIsing_not_iso_deltaPottsTwo {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) :
    IsEmpty (ModelIso
      (andIsingFamily.inducedLooplessModel (simpleGraphToMultiHypergraph G))
      ((deltaPottsFamily 2).inducedLooplessModel (simpleGraphToMultiHypergraph G))) :=
  ⟨fun iso ↦ (graphModel_andIsing_not_iso_parityIsing G hE).false
    (iso.trans (graphModel_deltaPottsTwo_iso_parityIsing G))⟩

/-! ### 2. Loopblind Interaction Families (Section 2.5) -/

namespace InteractionFamily

section Loopblind

variable {S : Type*}

/-- Key symmetry lemma: if a symmetric function `Φ^m : (Fin m → S) → ℂ` does not depend on one
coordinate `i₀ : Fin m`, then `Φ^m` is constant on all of `Fin m → S`. -/
lemma eq_const_of_indep_coord (I : InteractionFamily S) {m : ℕ} (i₀ : Fin m)
    (hind : ∀ (s : Fin m → S) (a : S), I.phi m (Function.update s i₀ a) = I.phi m s)
    (s t : Fin m → S) : I.phi m s = I.phi m t := by
  have hind_all : ∀ (j : Fin m) (u : Fin m → S) (a : S),
      I.phi m (Function.update u j a) = I.phi m u := by
    intro j u a
    have hcomp : Function.update u j a ∘ Equiv.swap i₀ j =
        Function.update (u ∘ Equiv.swap i₀ j) i₀ a := by
      funext x
      by_cases hx : x = i₀
      · subst hx; simp [Equiv.swap_apply_left]
      · by_cases hxj : x = j
        · subst hxj
          simp [Equiv.swap_apply_right, Function.update_of_ne hx,
            Function.update_of_ne (Ne.symm hx)]
        · simp [Equiv.swap_apply_of_ne_of_ne hx hxj, hx, hxj]
    calc I.phi m (Function.update u j a)
        = I.phi m (Function.update u j a ∘ Equiv.swap i₀ j) := (I.symm m _ _).symm
      _ = I.phi m (Function.update (u ∘ Equiv.swap i₀ j) i₀ a) := by rw [hcomp]
      _ = I.phi m (u ∘ Equiv.swap i₀ j) := hind _ _
      _ = I.phi m u := I.symm m _ _
  suffices ∀ (A : Finset (Fin m)),
      I.phi m (fun j ↦ if j ∈ A then t j else s j) = I.phi m s by
    have h1 := this Finset.univ
    simpa using h1.symm
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert j A hj ih =>
    have hupd : (fun x ↦ if x ∈ insert j A then t x else s x) =
        Function.update (fun x ↦ if x ∈ A then t x else s x) j (t j) := by
      funext x
      by_cases hxj : x = j
      · subst hxj; simp
      · simp [hxj]
    rw [hupd, hind_all j, ih]

/-- Helper: if two subsets `A₁, A₂ : Finset α` agree under `I.evalMultiset (·.val.map s)` for all
`s : α → S` and this function is not constant, then `A₁ = A₂`. This underlies both Proposition 2.28
and Proposition 3.15. -/
theorem subset_unique_of_nonconst {α : Type*} (I : InteractionFamily S)
    {A₁ A₂ : Finset α}
    (hnc : ¬ ∃ c : ℂ, ∀ s : α → S, I.evalMultiset (A₁.val.map s) = c)
    (heq : ∀ s : α → S, I.evalMultiset (A₁.val.map s) = I.evalMultiset (A₂.val.map s)) :
    A₁ = A₂ := by
  classical
  by_contra hne
  suffices hsub : ∀ {B₁ B₂ : Finset α},
      (¬ ∃ c : ℂ, ∀ s : α → S, I.evalMultiset (B₁.val.map s) = c) →
      (∀ s : α → S, I.evalMultiset (B₁.val.map s) = I.evalMultiset (B₂.val.map s)) →
      B₁ ⊆ B₂ by
    exact hne (Finset.Subset.antisymm (hsub hnc heq)
      (hsub (fun ⟨c, hc⟩ ↦ hnc ⟨c, fun s ↦ (heq s).trans (hc s)⟩) (fun s ↦ (heq s).symm)))
  intro B₁ B₂ hnc₁ heq₁ x hx₁
  by_contra hx₂
  let b : Fin #B₁ ≃ B₁ := (Finset.equivFin B₁).symm
  let i₀ : Fin #B₁ := b.symm ⟨x, hx₁⟩
  have hbi₀ : (b i₀).1 = x := by simp [i₀]
  have hind : ∀ (u : Fin #B₁ → S) (a : S),
      I.phi #B₁ (Function.update u i₀ a) = I.phi #B₁ u := by
    intro u a
    let s : α → S := fun y ↦ if hy : y ∈ B₁ then u (b.symm ⟨y, hy⟩) else a
    let s' : α → S := Function.update s x a
    have hB₁_s : (fun i : Fin #B₁ ↦ s (b i).1) = u := by
      funext i
      simp [s, (b i).2]
    have hB₁_s' : (fun i : Fin #B₁ ↦ s' (b i).1) = Function.update u i₀ a := by
      funext i
      by_cases hi : i = i₀
      · subst hi; simp [s', hbi₀]
      · have hne_x : (b i).1 ≠ x := fun h ↦
          hi (b.injective (Subtype.ext (h.trans hbi₀.symm)))
        simp [s', hne_x, s, (b i).2, Function.update_of_ne hi]
    have hB₂_eq : B₂.val.map s' = B₂.val.map s := by
      refine Multiset.map_congr rfl fun y hy ↦ ?_
      have hne_x : y ≠ x := fun h ↦ hx₂ (h ▸ hy)
      simp [s', hne_x]
    calc I.phi #B₁ (Function.update u i₀ a)
        = I.evalMultiset (B₁.val.map s') := by
            rw [I.evalMultiset_finset_equiv B₁ s' b, hB₁_s']
      _ = I.evalMultiset (B₂.val.map s') := heq₁ s'
      _ = I.evalMultiset (B₂.val.map s) := by rw [hB₂_eq]
      _ = I.evalMultiset (B₁.val.map s) := (heq₁ s).symm
      _ = I.phi #B₁ u := by rw [I.evalMultiset_finset_equiv B₁ s b, hB₁_s]
  rcases isEmpty_or_nonempty S with hE | hneS
  · refine hnc₁ ⟨0, fun s ↦ False.elim (hE.false (s x))⟩
  · obtain ⟨a₀⟩ := hneS
    refine hnc₁ ⟨I.phi #B₁ (fun _ ↦ a₀), fun s ↦ ?_⟩
    rw [I.evalMultiset_finset_equiv B₁ s b]
    exact I.eq_const_of_indep_coord i₀ hind _ _

/-- Definition 2.27 (`def:loopless`, repaired non-constancy of `s ↦ Φ^{|A|}(s|_A)`): An interaction
family `I` is *loopblind* if for every `k > 0` and every multiset `A` of elements of `Fin k` such
that `s ↦ I.evalMultiset (A.map s)` is not constant on `Fin k → S`, there exists a unique subset
`A' : Finset (Fin k)` supported in `A` with
`I.evalMultiset (A.map s) = I.evalMultiset (A'.val.map s)` for all `s`. -/
def IsLoopblind (I : InteractionFamily S) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (A : Multiset (Fin k)),
    (¬ ∃ c : ℂ, ∀ s : Fin k → S, I.evalMultiset (A.map s) = c) →
    ∃! (A' : Finset (Fin k)), (∀ i ∈ A', i ∈ A) ∧
      ∀ s : Fin k → S, I.evalMultiset (A.map s) = I.evalMultiset (A'.val.map s)

/-- Characterization of `InteractionFamily.IsLoopblind`. -/
lemma isLoopblind_iff (I : InteractionFamily S) :
    I.IsLoopblind ↔
      ∀ (k : ℕ), 0 < k → ∀ (A : Multiset (Fin k)),
        (¬ ∃ c : ℂ, ∀ s : Fin k → S, I.evalMultiset (A.map s) = c) →
        ∃! (A' : Finset (Fin k)), (∀ i ∈ A', i ∈ A) ∧
          ∀ s : Fin k → S, I.evalMultiset (A.map s) = I.evalMultiset (A'.val.map s) :=
  Iff.rfl

/-- Proposition 2.28 (`prop:loopless_uniqueness`, repaired): In `IsLoopblind`, uniqueness of the
reducing subset `A'` is automatic whenever `s ↦ I.evalMultiset (A.map s)` is not constant. -/
theorem loopblind_subset_unique (I : InteractionFamily S) {k : ℕ} (A : Multiset (Fin k))
    (hnc : ¬ ∃ c : ℂ, ∀ s : Fin k → S, I.evalMultiset (A.map s) = c)
    {A₁ A₂ : Finset (Fin k)}
    (h₁ : ∀ s : Fin k → S, I.evalMultiset (A.map s) = I.evalMultiset (A₁.val.map s))
    (h₂ : ∀ s : Fin k → S, I.evalMultiset (A.map s) = I.evalMultiset (A₂.val.map s)) :
    A₁ = A₂ :=
  I.subset_unique_of_nonconst
    (fun ⟨c, hc⟩ ↦ hnc ⟨c, fun s ↦ (h₁ s).trans (hc s)⟩)
    (fun s ↦ (h₁ s).symm.trans (h₂ s))

/-- Convenience constructor for `IsLoopblind` using automatic uniqueness
(`loopblind_subset_unique`). -/
lemma isLoopblind_of_exists (I : InteractionFamily S)
    (hex : ∀ (k : ℕ), 0 < k → ∀ (A : Multiset (Fin k)),
      (¬ ∃ c : ℂ, ∀ s : Fin k → S, I.evalMultiset (A.map s) = c) →
      ∃ (A' : Finset (Fin k)), (∀ i ∈ A', i ∈ A) ∧
        ∀ s : Fin k → S, I.evalMultiset (A.map s) = I.evalMultiset (A'.val.map s)) :
    I.IsLoopblind := fun k hk A hnc ↦ by
  obtain ⟨A', hsub, heq⟩ := hex k hk A hnc
  exact ⟨A', ⟨hsub, heq⟩, fun B ⟨_, hBeq⟩ ↦ (I.loopblind_subset_unique A hnc heq hBeq).symm⟩

private lemma multiset_pmap_map {α β γ : Type*} {p : β → Prop}
    (f : ∀ b, p b → γ) (g : α → β) (m : Multiset α) (hm : ∀ a ∈ m, p (g a)) :
    (m.map g).pmap f (fun b hb ↦ by obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb; exact hm a ha) =
      m.pmap (fun a ha ↦ f (g a) ha) hm := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    simp only [Multiset.map_cons, Multiset.pmap_cons]
    congr 1
    exact ih _

/-- Proposition 2.29 (`prop:loopless_reduction`): For any loopblind interaction family `I` and any
hypergraph `H = (V, E)`, there exists a loopless hypergraph `Hbar` on the same vertex and edge sets
such that `p(s | M(H; I), g) = p(s | M(Hbar; I), g)` for all `g` and `s`. -/
theorem exists_loopless_maxEntDist_eq {V E : Type*} [DecidableEq E] [Finite S]
    {I : InteractionFamily S} (hI : I.IsLoopblind) (H : MultisetHypergraph V E) :
    ∃ (Hbar : MultisetHypergraph V E) (hV : Hbar.verts = H.verts),
      Hbar.IsLoopless ∧ Hbar.edges = H.edges ∧
      ∀ (g : E → ℂ) (s : H.verts → S),
        (I.inducedModel H).maxEntDist g s =
          (I.inducedModel Hbar).maxEntDist g (fun v ↦ s ⟨v.1, hV ▸ v.2⟩) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have hedge : ∀ e : E, ∃ (m : Multiset V) (hsub : ∀ v ∈ m, v ∈ H.verts),
      m.Nodup ∧ (e ∉ H.edges → m = 0) ∧
      ∀ (he : e ∈ H.edges), ∃ c : ℂ, ∀ s : H.verts → S,
        I.evalMultiset (H.restrictState he s) =
          I.evalMultiset (m.pmap (fun v hv ↦ s ⟨v, hv⟩) hsub) + c := by
    intro e
    by_cases he : e ∈ H.edges
    · by_cases hconst : ∃ c : ℂ, ∀ s : H.verts → S, I.evalMultiset (H.restrictState he s) = c
      · obtain ⟨c, hc⟩ := hconst
        refine ⟨0, fun _ h ↦ (Multiset.notMem_zero _ h).elim, Multiset.nodup_zero,
          fun hn ↦ (hn he).elim, fun he' ↦ ⟨c - I.evalMultiset 0, fun s ↦ ?_⟩⟩
        rw [hc s]
        simp
      · have hVpos : 0 < #H.verts := by
          by_contra h0
          simp only [not_lt, Nat.le_zero, Finset.card_eq_zero] at h0
          refine hconst ⟨I.evalMultiset 0, fun s ↦ ?_⟩
          have hinc0 : H.inc e = 0 := by
            rw [Multiset.eq_zero_iff_forall_notMem]
            intro v hv
            have := H.inc_subset_verts he hv
            rw [h0] at this
            exact Finset.notMem_empty _ this
          simp [hinc0]
        let bv : Fin #H.verts ≃ H.verts := (Finset.equivFin H.verts).symm
        let A : Multiset (Fin #H.verts) :=
          (H.inc e).pmap (fun v hv ↦ bv.symm ⟨v, hv⟩) (H.inc_subset_verts he)
        have hA_map : ∀ s : H.verts → S, A.map (s ∘ bv) = H.restrictState he s := fun s ↦ by
          simp [A, MultisetHypergraph.restrictState_def, Multiset.map_pmap]
        have hncA : ¬ ∃ c : ℂ, ∀ t : Fin #H.verts → S, I.evalMultiset (A.map t) = c := by
          rintro ⟨c, hc⟩
          exact hconst ⟨c, fun s ↦ by rw [← hA_map s]; exact hc (s ∘ bv)⟩
        obtain ⟨A', ⟨hA'sub, hA'eq⟩, _⟩ := hI #H.verts hVpos A hncA
        let m : Multiset V := A'.val.map fun i ↦ (bv i).1
        have hm_nd : m.Nodup := by
          refine Multiset.Nodup.map ?_ A'.nodup
          intro i j hij
          exact bv.injective (Subtype.ext hij)
        have hm_sub : ∀ v ∈ m, v ∈ H.verts := by
          intro v hv
          obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hv
          exact (bv i).2
        refine ⟨m, hm_sub, hm_nd, fun hn ↦ (hn he).elim, fun he' ↦ ⟨0, fun s ↦ ?_⟩⟩
        rw [add_zero, ← hA_map s, hA'eq (s ∘ bv)]
        congr 1
        dsimp only [m]
        rw [multiset_pmap_map (fun v hv ↦ s ⟨v, hv⟩) (fun i ↦ (bv i).1) A'.val
          (fun i _ ↦ (bv i).2)]
        have hfun : (fun (a : Fin #H.verts) (ha : (bv a).1 ∈ H.verts) ↦ s ⟨(bv a).1, ha⟩) =
            fun a _ ↦ (s ∘ bv) a := rfl
        rw [hfun, Multiset.pmap_eq_map]
    · exact ⟨0, fun _ h ↦ (Multiset.notMem_zero _ h).elim, Multiset.nodup_zero, fun _ ↦ rfl,
        fun he' ↦ (he he').elim⟩
  choose inc' hsub' hnd' hzero' hdiff using hedge
  let Hbar : MultisetHypergraph V E :=
    { verts := H.verts
      edges := H.edges
      inc := inc'
      inc_subset_verts := fun e _ v hv ↦ hsub' e v hv
      inc_eq_zero_of_notMem := fun e he ↦ hzero' e he }
  refine ⟨Hbar, rfl, (MultisetHypergraph.isLoopless_iff Hbar).mpr fun e _ ↦ hnd' e, rfl,
    fun g s ↦ ?_⟩
  have hconst_edge : ∀ e ∈ H.edges, ∃ c : ℂ, ∀ t : H.verts → S,
      (I.inducedModel H).phi e t = (I.inducedModel Hbar).phi e t + c := by
    intro e he
    obtain ⟨c, hc⟩ := hdiff e he
    refine ⟨c, fun t ↦ ?_⟩
    rw [I.inducedModel_phi_of_mem H he t, I.inducedModel_phi_of_mem Hbar he t,
      MultisetHypergraph.restrictState_def Hbar he t]
    exact hc t
  choose c hc using hconst_edge
  let factor : ℂ := ∏ e ∈ H.edges, Complex.exp (g e * if he : e ∈ H.edges then c e he else 0)
  have hfac_ne : factor ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun e _ ↦ Complex.exp_ne_zero _
  have hw : ∀ t : H.verts → S,
      (I.inducedModel H).weight g t = factor * (I.inducedModel Hbar).weight g t := fun t ↦ by
    rw [HypergraphicalModel.weight_def, HypergraphicalModel.weight_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    have hce : (if he' : e ∈ H.edges then c e he' else 0) = c e he := by
      simp only [he, ↓reduceDIte]
    rw [hc e he t, hce, mul_add, Complex.exp_add, mul_comm]
  have hZ : (I.inducedModel H).partitionFunction g =
      factor * (I.inducedModel Hbar).partitionFunction g := by
    rw [HypergraphicalModel.partitionFunction_eq_sum,
      HypergraphicalModel.partitionFunction_eq_sum, Finset.mul_sum]
    simp only [← HypergraphicalModel.weight_def]
    exact Finset.sum_congr rfl fun t _ ↦ hw t
  rw [HypergraphicalModel.maxEntDist_def, HypergraphicalModel.maxEntDist_def,
    ← HypergraphicalModel.weight_def, ← HypergraphicalModel.weight_def, hw s, hZ,
    mul_div_mul_left _ _ hfac_ne]

end Loopblind

end InteractionFamily

/-! ### 3. Loopblindness of Parity Ising, Delta Potts, and And Ising (Proposition 2.30) -/

/-- Proposition 2.30 (And Ising): `andIsingFamily` is loopblind, reducing any multiset `A` to its
underlying finset `A.toFinset`. -/
theorem andIsing_isLoopblind : andIsingFamily.IsLoopblind := by
  refine andIsingFamily.isLoopblind_of_exists fun k _ A _ ↦ ?_
  refine ⟨A.toFinset, fun i hi ↦ Multiset.mem_toFinset.mp hi, fun s ↦ ?_⟩
  rw [andIsingFamily_evalMultiset, andIsingFamily_evalMultiset]
  have hiff : (∀ x ∈ A.map s, x = 1) ↔ ∀ x ∈ A.toFinset.val.map s, x = 1 := by
    simp [Multiset.mem_map]
  by_cases hp : ∀ x ∈ A.map s, x = 1
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hp).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc (hiff.mp hp)).elim]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hp hc).elim,
      ite_eq_right_iff.mpr fun hc ↦ (hp (hiff.mpr hc)).elim]

/-- Proposition 2.30 (Delta Potts): `deltaPottsFamily q` is loopblind for every `q : ℕ`, reducing
any multiset `A` to its underlying finset `A.toFinset`. -/
theorem deltaPotts_isLoopblind (q : ℕ) : (deltaPottsFamily q).IsLoopblind := by
  refine (deltaPottsFamily q).isLoopblind_of_exists fun k _ A _ ↦ ?_
  refine ⟨A.toFinset, fun i hi ↦ Multiset.mem_toFinset.mp hi, fun s ↦ ?_⟩
  rw [deltaPottsFamily_evalMultiset, deltaPottsFamily_evalMultiset]
  have hiff : (∀ x ∈ A.map s, ∀ y ∈ A.map s, x = y) ↔
      ∀ x ∈ A.toFinset.val.map s, ∀ y ∈ A.toFinset.val.map s, x = y := by
    simp [Multiset.mem_map]
  by_cases hp : ∀ x ∈ A.map s, ∀ y ∈ A.map s, x = y
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hp).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc (hiff.mp hp)).elim]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hp hc).elim,
      ite_eq_right_iff.mpr fun hc ↦ (hp (hiff.mpr hc)).elim]

private lemma multiset_map_prod_eq_finset_prod {α : Type*} [DecidableEq α]
    (f : α → ℂ) (m : Multiset α) :
    (m.map f).prod = ∏ i ∈ m.toFinset, f i ^ (m.count i) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    by_cases ha : a ∈ m
    · have hto : (a ::ₘ m).toFinset = m.toFinset := by
        ext x; simp [or_iff_right_of_imp (fun h : x = a ↦ h ▸ ha)]
      rw [Multiset.map_cons, Multiset.prod_cons, ih, hto,
        ← Finset.mul_prod_erase m.toFinset _ (Multiset.mem_toFinset.mpr ha),
        ← Finset.mul_prod_erase m.toFinset _ (Multiset.mem_toFinset.mpr ha)]
      have hrest :
          ∏ i ∈ m.toFinset.erase a, f i ^ ((a ::ₘ m).count i) =
            ∏ i ∈ m.toFinset.erase a, f i ^ (m.count i) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hi).1]
      rw [hrest, Multiset.count_cons_self, pow_succ', mul_assoc]
    · have hto : (a ::ₘ m).toFinset = insert a m.toFinset := by
        ext x; simp
      rw [Multiset.map_cons, Multiset.prod_cons, ih, hto,
        Finset.prod_insert (by simpa using ha), Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr ha, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ a := fun h ↦ ha (h ▸ Multiset.mem_toFinset.mp hi)
      rw [Multiset.count_cons_of_ne hne]

private lemma multiset_map_sum_eq_finset_sum {α : Type*} [DecidableEq α]
    (f : α → ZMod 2) (m : Multiset α) :
    (m.map f).sum = ∑ i ∈ m.toFinset, (m.count i) • f i := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    by_cases ha : a ∈ m
    · have hto : (a ::ₘ m).toFinset = m.toFinset := by
        ext x; simp [or_iff_right_of_imp (fun h : x = a ↦ h ▸ ha)]
      rw [Multiset.map_cons, Multiset.sum_cons, ih, hto,
        ← Finset.add_sum_erase m.toFinset _ (Multiset.mem_toFinset.mpr ha),
        ← Finset.add_sum_erase m.toFinset _ (Multiset.mem_toFinset.mpr ha)]
      have hrest :
          ∑ i ∈ m.toFinset.erase a, (a ::ₘ m).count i • f i =
            ∑ i ∈ m.toFinset.erase a, m.count i • f i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hi).1]
      rw [hrest, Multiset.count_cons_self, add_nsmul, one_nsmul]
      abel
    · have hto : (a ::ₘ m).toFinset = insert a m.toFinset := by
        ext x; simp
      rw [Multiset.map_cons, Multiset.sum_cons, ih, hto,
        Finset.sum_insert (by simpa using ha), Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr ha, one_nsmul]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ a := fun h ↦ ha (h ▸ Multiset.mem_toFinset.mp hi)
      rw [Multiset.count_cons_of_ne hne]

/-- Proposition 2.30 (Parity Ising): `parityIsingFamily` is loopblind, reducing any multiset `A`
to the subset of indices appearing with odd multiplicity in `A`. -/
theorem parityIsing_isLoopblind : parityIsingFamily.IsLoopblind := by
  refine parityIsingFamily.isLoopblind_of_exists fun k _ A _ ↦ ?_
  let Aodd : Finset (Fin k) := A.toFinset.filter fun i ↦ Odd (A.count i)
  refine ⟨Aodd, fun i hi ↦ Multiset.mem_toFinset.mp (Finset.mem_filter.mp hi).1, fun s ↦ ?_⟩
  rw [parityIsingFamily_evalMultiset, parityIsingFamily_evalMultiset,
    Multiset.map_map, Multiset.map_map, multiset_map_prod_eq_finset_prod]
  have hAodd : (Aodd.val.map ((fun x : ℤˣ ↦ ((x : ℤ) : ℂ)) ∘ s)).prod =
      ∏ i ∈ Aodd, (((s i : ℤ) : ℂ)) := rfl
  rw [hAodd]
  have hpow : ∀ i ∈ A.toFinset,
      (((s i : ℤ) : ℂ)) ^ (A.count i) = if Odd (A.count i) then ((s i : ℤ) : ℂ) else 1 := by
    intro i _
    rcases Int.units_eq_one_or (s i) with h1 | hm1
    · rw [h1]; simp
    · rw [hm1]
      rcases Nat.even_or_odd (A.count i) with hev | hodd
      · rw [ite_eq_right_iff.mpr fun h ↦ ((Nat.not_odd_iff_even.mpr hev) h).elim]
        simpa using hev.neg_one_pow
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hodd).elim]
        simpa using hodd.neg_one_pow
  simp only [Function.comp_apply]
  rw [Finset.prod_congr rfl hpow, Finset.prod_ite, Finset.prod_const_one, mul_one]

/-- Boolean Parity Ising `boolParityIsingFamily` is also loopblind, reducing any multiset `A` to
the subset of indices appearing with odd multiplicity in `A`. -/
theorem boolParityIsing_isLoopblind : boolParityIsingFamily.IsLoopblind := by
  refine boolParityIsingFamily.isLoopblind_of_exists fun k _ A _ ↦ ?_
  let Aodd : Finset (Fin k) := A.toFinset.filter fun i ↦ Odd (A.count i)
  refine ⟨Aodd, fun i hi ↦ Multiset.mem_toFinset.mp (Finset.mem_filter.mp hi).1, fun s ↦ ?_⟩
  rw [boolParityIsingFamily_evalMultiset, boolParityIsingFamily_evalMultiset]
  have hsum_eq : (A.map s).sum = (Aodd.val.map s).sum := by
    rw [multiset_map_sum_eq_finset_sum]
    have hAodd : (Aodd.val.map s).sum = ∑ i ∈ Aodd, s i := rfl
    rw [hAodd]
    have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
    have hterm : ∀ i ∈ A.toFinset, (A.count i) • s i = if Odd (A.count i) then s i else 0 := by
      intro i _
      rcases Nat.even_or_odd (A.count i) with hev | hodd
      · rw [ite_eq_right_iff.mpr fun h ↦ ((Nat.not_odd_iff_even.mpr hev) h).elim]
        obtain ⟨r, hr⟩ := hev
        rw [hr, ← two_mul, mul_nsmul, two_nsmul, h2, smul_zero]
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hodd).elim]
        obtain ⟨r, hr⟩ := hodd
        rw [hr, add_nsmul, one_nsmul, mul_nsmul, two_nsmul, h2, smul_zero, zero_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [hsum_eq]

end Papers.arxiv_2608_14628
