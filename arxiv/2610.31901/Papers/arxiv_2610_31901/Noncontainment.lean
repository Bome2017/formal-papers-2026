module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Chau, Tai Huy Ha, Thanh Vu,
   "Associated primes and v-numbers of integral closures of powers of edge ideals",
   arXiv:2610.31901, https://arxiv.org/abs/2610.31901. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31901.CapacityHall
public import Papers.arxiv_2610_31901.EarDecomposition

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Finset.Card

/-!
# Associated-Prime Noncontainment and Arbitrary Reverse Gaps (`arXiv:2610.31901`)

This module formalizes the noncontainment and reverse-gap results from Section 3 of
Chau–Hà–Vu (*Associated primes and v-numbers of integral closures of powers of edge ideals*,
`arXiv:2610.31901`):

1. `thm_noncontainment`: for `t ≥ 4`, a graph on `4 * t - 2` vertices (`B` built from `C_3`,
   `C_{2(t-3)+1}`, and an apex `z`, with a leaf on each vertex of `B`) satisfying
   `\mathfrak{m} ∈ Ass(S / \overline{I(G)^t})` and `\mathfrak{m} ∉ Ass(S / I(G)^t)`.
2. `disjointTriangles`: the disjoint union `q K_3` of `q` triangles on `Fin q × Fin 3`.
3. `lem_triangles_indices`: exact `\iota_{\mathrm{ord}}(q K_3)` and `\iota_{\mathrm{int}}(q K_3)`
   for `q ≥ 1`.
4. `thm_reverse_counterexample`: for `r ≥ 1`,
   `integralMaximalIndex G = ordinaryMaximalIndex G + r`.
5. `thm_reverse_noncontainment`: for `t ≥ 4`, `\mathfrak{m} ∈ Ass(S / I(G)^t)` and
   `\mathfrak{m} ∉ Ass(S / \overline{I(G)^t})`.

## Source correspondence

Formalizes Section 3 of `VnumberIntegralClosures.tex`:
- `\label{thm:noncontainment}` (`387-418`): `thm_noncontainment`.
- `\label{lem:triangles_indices}` (`584-611`): `disjointTriangles`, `lem_triangles_indices`.
- `\label{thm:reverse_counterexample}` (`613-628`): `thm_reverse_counterexample`.
- Reverse noncontainment (`630`): `thm_reverse_noncontainment`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_31901

open MvPolynomial SimpleGraph

/-! ### 1. Isomorphism Transport and Combinatorial Helpers -/

section Helpers

private lemma map_symm_map_ideal {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (φ : R₁ ≃+* R₂) (I : Ideal R₁) : (I.map φ.toRingHom).map φ.symm.toRingHom = I := by
  rw [Ideal.map_map, show φ.symm.toRingHom.comp φ.toRingHom = RingHom.id R₁ from
    RingHom.ext fun p ↦ by simp, Ideal.map_id]

private lemma associatedPrimes_map_equiv_mp {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [IsNoetherianRing R₁] [IsNoetherianRing R₂] (φ : R₁ ≃+* R₂) {I P : Ideal R₁}
    (hP : P ∈ associatedPrimes R₁ (R₁ ⧸ I)) :
    P.map φ.toRingHom ∈ associatedPrimes R₂ (R₂ ⧸ I.map φ.toRingHom) := by
  rw [← Ideal.ideal_associatedPrimes_eq_quotient, Submodule.AssociatePrimes.mem_iff,
    Submodule.isAssociatedPrime_iff] at hP ⊢
  obtain ⟨hPp, f, hf⟩ := hP
  have hI : I.map φ.toRingHom = I.comap φ.symm.toRingHom := (Ideal.comap_symm φ).symm
  have hPm : P.map φ.toRingHom = P.comap φ.symm.toRingHom := (Ideal.comap_symm φ).symm
  refine ⟨hPm ▸ hPp.comap φ.symm.toRingHom, φ f, ?_⟩
  ext r
  rw [hI, hPm, Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_comap, Ideal.mem_comap,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, map_mul, φ.symm_apply_apply,
    hf, Submodule.mem_colon_singleton, smul_eq_mul]

private lemma associatedPrimes_map_equiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [IsNoetherianRing R₁] [IsNoetherianRing R₂] (φ : R₁ ≃+* R₂) (I P : Ideal R₁) :
    P ∈ associatedPrimes R₁ (R₁ ⧸ I) ↔
      P.map φ.toRingHom ∈ associatedPrimes R₂ (R₂ ⧸ I.map φ.toRingHom) := by
  refine ⟨associatedPrimes_map_equiv_mp φ, fun h ↦ ?_⟩
  have hb := associatedPrimes_map_equiv_mp φ.symm h
  rwa [map_symm_map_ideal, map_symm_map_ideal] at hb

private lemma map_renameEquiv_idealOfVars {V W k : Type*} [CommRing k] (e : V ≃ W) :
    (idealOfVars V k).map (renameEquiv k e).toRingEquiv.toRingHom = idealOfVars W k := by
  rw [← coordVarIdeal_univ, ← coordVarIdeal_univ, coordVarIdeal_def, coordVarIdeal_def,
    Ideal.map_span]
  congr 1; ext p
  simp only [Set.mem_image, Set.mem_univ, true_and, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, renameEquiv_apply]
  exact ⟨by rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨e v, (rename_X e v).symm⟩,
    by rintro ⟨w, rfl⟩; exact ⟨X (e.symm w), ⟨e.symm w, rfl⟩, by simp⟩⟩

private lemma map_renameEquiv_edgeIdeal {V W k : Type*} [CommRing k]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (G.edgeIdeal k).map (renameEquiv k e.toEquiv).toRingEquiv.toRingHom = H.edgeIdeal k := by
  rw [edgeIdeal_def, edgeIdeal_def, Ideal.map_span]
  congr 1; ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, renameEquiv_apply]
  exact ⟨by rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
            exact ⟨e u, e v, e.map_rel_iff.mpr huv, by simp [map_mul, rename_X]⟩,
    by rintro ⟨u, v, huv, rfl⟩
       exact ⟨X (e.symm u) * X (e.symm v), ⟨e.symm u, e.symm v, e.symm.map_rel_iff.mpr huv, rfl⟩,
         by simp [map_mul, rename_X]⟩⟩

private lemma map_renameEquiv_integralClosureIdeal {V W k : Type*} [CommRing k] (e : V ≃ W)
    (I : Ideal (MvPolynomial V k)) :
    I.integralClosureIdeal.map (renameEquiv k e).toRingEquiv.toRingHom =
      (I.map (renameEquiv k e).toRingEquiv.toRingHom).integralClosureIdeal := by
  let φ := (renameEquiv k e).toRingEquiv
  exact (Ideal.integralClosureIdeal_map φ I).symm

private lemma idealOfVars_mem_associatedPrimes_pow_iff_of_iso {V W k : Type*} [Field k]
    [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (t : ℕ) :
    idealOfVars V k ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ G.edgeIdeal k ^ t) ↔
      idealOfVars W k ∈
        associatedPrimes (MvPolynomial W k) (MvPolynomial W k ⧸ H.edgeIdeal k ^ t) := by
  have h := associatedPrimes_map_equiv (renameEquiv k e.toEquiv).toRingEquiv
    (G.edgeIdeal k ^ t) (idealOfVars V k)
  rwa [map_renameEquiv_idealOfVars e.toEquiv, Ideal.map_pow, map_renameEquiv_edgeIdeal e] at h

private lemma idealOfVars_mem_associatedPrimes_integralClosure_pow_iff_of_iso {V W k : Type*}
    [Field k] [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (t : ℕ) :
    idealOfVars V k ∈ associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ (G.edgeIdeal k ^ t).integralClosureIdeal) ↔
      idealOfVars W k ∈ associatedPrimes (MvPolynomial W k)
        (MvPolynomial W k ⧸ (H.edgeIdeal k ^ t).integralClosureIdeal) := by
  have h := associatedPrimes_map_equiv (renameEquiv k e.toEquiv).toRingEquiv
    (G.edgeIdeal k ^ t).integralClosureIdeal (idealOfVars V k)
  rwa [map_renameEquiv_idealOfVars e.toEquiv, map_renameEquiv_integralClosureIdeal e.toEquiv,
    Ideal.map_pow, map_renameEquiv_edgeIdeal e] at h

private lemma exists_graph_fin_of_iso {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ H : SimpleGraph (Fin (Fintype.card V)), Nonempty (G ≃g H) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  exact ⟨{ Adj := fun i j ↦ G.Adj (e.symm i) (e.symm j)
           symm := ⟨fun _ _ h ↦ h.symm⟩
           loopless := ⟨fun i h ↦ G.loopless.irrefl (e.symm i) h⟩ },
    ⟨⟨e, fun {u v} ↦ by simp⟩⟩⟩

private lemma monomial_notMem_of_colon_eq {V k : Type*} [Field k]
    {I : Ideal (MvPolynomial V k)} {a : V →₀ ℕ}
    (hcol : I.colon ({monomial a (1 : k)} : Set (MvPolynomial V k)) = idealOfVars V k) :
    monomial a (1 : k) ∉ I := by
  intro hmem
  apply (isPrime_idealOfVars V k).ne_top
  rw [← hcol, eq_top_iff]
  intro r _
  exact Submodule.mem_colon_singleton.mpr (by rw [smul_eq_mul]; exact I.mul_mem_left r hmem)

private lemma mul_X_mem_of_colon_eq {V k : Type*} [CommRing k]
    {I : Ideal (MvPolynomial V k)} {a : V →₀ ℕ}
    (hcol : I.colon ({monomial a (1 : k)} : Set (MvPolynomial V k)) = idealOfVars V k) (w : V) :
    monomial (a + Finsupp.single w 1) (1 : k) ∈ I := by
  have hw : (X w : MvPolynomial V k) ∈ idealOfVars V k := by
    rw [← coordVarIdeal_univ, coordVarIdeal_def]; exact Ideal.subset_span ⟨w, Set.mem_univ w, rfl⟩
  rwa [← hcol, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul,
    add_comm] at hw

private lemma colon_monomial_eq_idealOfVars {V k : Type*} [Field k]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) {a : V →₀ ℕ}
    (hnot : monomial a (1 : k) ∉ I)
    (hmul : ∀ w : V, monomial (a + Finsupp.single w 1) (1 : k) ∈ I) :
    I.colon ({monomial a (1 : k)} : Set (MvPolynomial V k)) = idealOfVars V k := by
  refine le_antisymm (fun p hp ↦ ?_) ?_
  · rw [← coordVarIdeal_univ, mem_coordVarIdeal_iff]
    intro m hm
    have hm_mem := (hI.isMonomialIdeal_colon_singleton_monomial a).mem_iff.mp hp m hm
    by_contra! hm0
    have hmz : m = 0 := Finsupp.ext fun i ↦ hm0 i (Set.mem_univ i)
    rw [hmz, Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, zero_add,
      one_mul] at hm_mem
    exact hnot hm_mem
  · rw [← coordVarIdeal_univ, coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨w, -, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
      one_mul, add_comm]
    exact hmul w

private lemma mem_associatedPrimes_of_colon_eq {V k : Type*} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} {a : V →₀ ℕ}
    (hcol : I.colon ({monomial a (1 : k)} : Set (MvPolynomial V k)) = idealOfVars V k) :
    idealOfVars V k ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I) := by
  rw [← Ideal.ideal_associatedPrimes_eq_quotient, Submodule.AssociatePrimes.mem_iff,
    Submodule.isAssociatedPrime_iff]
  exact ⟨isPrime_idealOfVars V k, monomial a 1, hcol.symm⟩

private lemma sigma_fin_eq {V : Type*} {b : V → ℕ} {x y : Σ w : V, Fin (b w)}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y :=
  Sigma.ext h1 ((Fin.heq_ext_iff (congrArg b h1)).mpr h2)

private lemma sigma_fin_snd_lt_of_fst_eq {V : Type*} {b : V → ℕ} {x : Σ w : V, Fin (b w)}
    {w : V} (hx : x.1 = w) : x.2.1 < b w :=
  congrArg b hx ▸ x.2.2

private lemma le_matchingNumber_of_add_single_isolated {V : Type*} [Finite V]
    {G : SimpleGraph V} {a : V →₀ ℕ} {w : V} {s : ℕ}
    (hno : ∀ u, G.Adj w u → a u = 0)
    (hmatch : s ≤ (parallelGraph G ⇑(a + Finsupp.single w (1 : ℕ) : V →₀ ℕ)).matchingNumber) :
    s ≤ (parallelGraph G a).matchingNumber := by
  classical
  rw [le_matchingNumber_iff, cliqueUnion_two_isContained_iff] at hmatch ⊢
  obtain ⟨f, g, hf, hg, hfg, hadj⟩ := hmatch
  have hne : ∀ i : Fin s, (f i).1 ≠ w ∧ (g i).1 ≠ w := fun i ↦ by
    have had := (parallelGraph_adj G _ _ _).mp (hadj i)
    refine ⟨fun hfi ↦ ?_, fun hgi ↦ ?_⟩
    · have h0 := hno (g i).1 ((congrArg (fun x ↦ G.Adj x (g i).1) hfi).mp had)
      have hne' : (g i).1 ≠ w := fun h ↦ G.ne_of_adj had (hfi.trans h.symm)
      have hval : (a + Finsupp.single w (1 : ℕ) : V →₀ ℕ) (g i).1 = 0 := by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne', add_zero, h0]
      exact absurd (Nat.lt_of_lt_of_eq (g i).2.2 hval) (Nat.not_lt_zero _)
    · have h0 := hno (f i).1 ((congrArg (fun x ↦ G.Adj x (f i).1) hgi).mp had.symm)
      have hne' : (f i).1 ≠ w := fun h ↦ G.ne_of_adj had (h.trans hgi.symm)
      have hval : (a + Finsupp.single w (1 : ℕ) : V →₀ ℕ) (f i).1 = 0 := by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne', add_zero, h0]
      exact absurd (Nat.lt_of_lt_of_eq (f i).2.2 hval) (Nat.not_lt_zero _)
  let castV : ∀ x : Σ v : V, Fin ((a + Finsupp.single w (1 : ℕ) : V →₀ ℕ) v),
      x.1 ≠ w → Σ v : V, Fin (a v) := fun x hx ↦ ⟨x.1, ⟨x.2.1, by
    have hval : (a + Finsupp.single w (1 : ℕ) : V →₀ ℕ) x.1 = a x.1 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hx, add_zero]
    exact Nat.lt_of_lt_of_eq x.2.2 hval⟩⟩
  have hcinj : ∀ {x₁ x₂ : Σ v, Fin ((a + Finsupp.single w (1 : ℕ) : V →₀ ℕ) v)}
      (hx₁ : x₁.1 ≠ w) (hx₂ : x₂.1 ≠ w), castV x₁ hx₁ = castV x₂ hx₂ → x₁ = x₂ := by
    intro x₁ x₂ hx₁ hx₂ heq
    have h1 : x₁.1 = x₂.1 := congrArg (fun z : Σ v, Fin (a v) ↦ z.1) heq
    have h2 : x₁.2.1 = x₂.2.1 := congrArg (fun z : Σ v, Fin (a v) ↦ z.2.1) heq
    exact sigma_fin_eq h1 h2
  refine ⟨fun i ↦ castV (f i) (hne i).1, fun i ↦ castV (g i) (hne i).2,
    fun i j h ↦ hf (hcinj (hne i).1 (hne j).1 h),
    fun i j h ↦ hg (hcinj (hne i).2 (hne j).2 h),
    fun i j h ↦ hfg i j (hcinj (hne i).1 (hne j).2 h), fun i ↦ ?_⟩
  rw [parallelGraph_adj]
  exact (parallelGraph_adj G ⇑(a + Finsupp.single w (1 : ℕ)) (f i) (g i)).mp (hadj i)

private lemma finsupp_sum_apply_eq {α β M : Type*} [AddCommMonoid M] (s : Finset α)
    (f : α → β →₀ M) (x : β) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (Finsupp.lapply x : (β →₀ M) →ₗ[ℕ] M) f s

private lemma prod_edges_mem_edgeIdeal_pow {V R : Type*} [DecidableEq V] [CommRing R]
    {G : SimpleGraph V} {m : ℕ} {a : V →₀ ℕ} (u v : Fin m → V) (hadj : ∀ i, G.Adj (u i) (v i))
    (hle : ∀ x : V, ∑ i : Fin m, ((if u i = x then 1 else 0) + (if v i = x then 1 else 0)) ≤ a x) :
    monomial a (1 : R) ∈ G.edgeIdeal R ^ m := by
  have hmon : ∀ s : Finset (Fin m),
      monomial (∑ i ∈ s, (Finsupp.single (u i) (1 : ℕ) + Finsupp.single (v i) 1)) (1 : R) ∈
        G.edgeIdeal R ^ s.card := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [Ideal.one_eq_top]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ', ← one_mul (1 : R),
        ← monomial_mul_monomial]
      refine Ideal.mul_mem_mul ?_ ih
      simpa [X, monomial_mul_monomial] using mul_X_mem_edgeIdeal_of_adj R (hadj a)
  have hprod := hmon Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hprod
  refine monomial_one_mem_of_le (fun x ↦ ?_) hprod
  rw [finsupp_sum_apply_eq Finset.univ
    (fun i ↦ (Finsupp.single (u i) (1 : ℕ) + Finsupp.single (v i) 1 : V →₀ ℕ)) x]
  have hsum : (∑ i : Fin m,
      (Finsupp.single (u i) (1 : ℕ) + Finsupp.single (v i) 1 : V →₀ ℕ) x) =
      ∑ i : Fin m, ((if u i = x then 1 else 0) + (if v i = x then 1 else 0)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  exact hsum ▸ hle x

private lemma sum_ite_add_le_one_of_disj {m : ℕ} (P Q : Fin m → Prop)
    [DecidablePred P] [DecidablePred Q] (hP : ∀ i j, P i → P j → i = j)
    (hQ : ∀ i j, Q i → Q j → i = j) (hdisj : ∀ i j, ¬ (P i ∧ Q j)) :
    (∑ i : Fin m, ((if P i then 1 else 0) + (if Q i then 1 else 0))) ≤ 1 := by
  have single_le : ∀ (R : Fin m → Prop) [DecidablePred R],
      (∀ i j, R i → R j → i = j) → (∑ i : Fin m, if R i then 1 else 0) ≤ 1 := fun R _ hR ↦ by
    by_cases hex : ∃ i₀ : Fin m, R i₀
    · obtain ⟨i₀, hi₀⟩ := hex
      rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ ite_eq_right fun hj ↦ hji (hR j i₀ hj hi₀))
        (fun h ↦ False.elim (h (Finset.mem_univ i₀)))]
      simp [hi₀]
    · push Not at hex
      rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right (hex i)]
      exact Nat.zero_le 1
  rw [Finset.sum_add_distrib]
  by_cases hp : ∃ i, P i
  · obtain ⟨i, hi⟩ := hp
    rw [Finset.sum_eq_zero (fun j _ ↦ ite_eq_right fun hj ↦ hdisj i j ⟨hi, hj⟩), add_zero]
    exact single_le P hP
  · push Not at hp
    rw [Finset.sum_eq_zero (fun i _ ↦ ite_eq_right (hp i)), zero_add]
    exact single_le Q hQ

end Helpers

/-! ### 2. Noncontainment `Ass(S / \overline{I(G)^t}) ⊈ Ass(S / I(G)^t)` (`t ≥ 4`) -/

section Noncontainment

private abbrev BaseVert (t : ℕ) : Type := Fin 3 ⊕ Fin (2 * (t - 3) + 1) ⊕ Unit

private def baseGraph (t : ℕ) : SimpleGraph (BaseVert t) where
  Adj x y := match x, y with
    | .inl a, .inl b => a ≠ b
    | .inr (.inl a), .inr (.inl b) => (cycleGraph (2 * (t - 3) + 1)).Adj a b
    | .inl a, .inr (.inr ()) => a = 0
    | .inr (.inr ()), .inl a => a = 0
    | .inr (.inl a), .inr (.inr ()) => a = 0
    | .inr (.inr ()), .inr (.inl a) => a = 0
    | _, _ => False
  symm := ⟨by rintro (a | a | ⟨⟩) (b | b | ⟨⟩) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by
    rintro (a | a | ⟨⟩) h
    · exact h rfl
    · exact (cycleGraph _).loopless.irrefl a h
    · exact h⟩

private def noncontainmentGraph (t : ℕ) : SimpleGraph (BaseVert t × Bool) where
  Adj x y := (x.2 = false ∧ y.2 = false ∧ (baseGraph t).Adj x.1 y.1) ∨
    (x.1 = y.1 ∧ x.2 ≠ y.2)
  symm := ⟨by
    rintro ⟨x, bx⟩ ⟨y, by_⟩ (⟨h1, h2, hadj⟩ | ⟨heq, hne⟩)
    · exact Or.inl ⟨h2, h1, hadj.symm⟩
    · exact Or.inr ⟨heq.symm, hne.symm⟩⟩
  loopless := ⟨by
    rintro ⟨x, bx⟩ (⟨-, -, hadj⟩ | ⟨-, hne⟩)
    · exact (baseGraph t).loopless.irrefl x hadj
    · exact hne rfl⟩

private lemma cycleGraph_adj_add_one {m : ℕ} (hm : 1 ≤ m) (i : Fin (2 * m + 1)) :
    (cycleGraph (2 * m + 1)).Adj i (i + 1) := by
  rw [SimpleGraph.cycleGraph_adj']
  right
  rw [add_sub_cancel_left]
  simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)]

private lemma cycleGraph_adj_sub_one {m : ℕ} (hm : 1 ≤ m) (i : Fin (2 * m + 1)) :
    (cycleGraph (2 * m + 1)).Adj i (i - 1) := by
  have h := (cycleGraph_adj_add_one hm (i - 1)).symm; rwa [sub_add_cancel] at h

private lemma cycleGraph_strictHall {m : ℕ} (hm : 1 ≤ m) {S : Finset (Fin (2 * m + 1))}
    (hSne : S.Nonempty)
    (hSind : (cycleGraph (2 * m + 1)).IsIndepSet (S : Set (Fin (2 * m + 1)))) :
    S.card + 1 ≤ ((cycleGraph (2 * m + 1)).finsetNeighborFinset S).card := by
  let N := (cycleGraph (2 * m + 1)).finsetNeighborFinset S
  have himg1 : S.image (· + 1) ⊆ N := fun y hy ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact ((cycleGraph (2 * m + 1)).mem_finsetNeighborFinset _ _).mpr
      ⟨i, hi, cycleGraph_adj_add_one hm i⟩
  have himg2 : S.image (· - 1) ⊆ N := fun y hy ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact ((cycleGraph (2 * m + 1)).mem_finsetNeighborFinset _ _).mpr
      ⟨i, hi, cycleGraph_adj_sub_one hm i⟩
  by_contra! hlt
  have hlt' : N.card < S.card + 1 := hlt
  have hc1 : (S.image (· + 1)).card = S.card :=
    Finset.card_image_of_injective S fun _ _ h ↦ add_right_cancel h
  have hc2 : (S.image (· - 1)).card = S.card :=
    Finset.card_image_of_injective S fun _ _ h ↦ sub_left_inj.mp h
  have heq1 : S.image (· + 1) = N := Finset.eq_of_subset_of_card_le himg1 (hc1.symm ▸ by omega)
  have heq2 : S.image (· - 1) = N := Finset.eq_of_subset_of_card_le himg2 (hc2.symm ▸ by omega)
  have hstep : ∀ i ∈ S, (i + 1) + 1 ∈ S := fun i hi ↦ by
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp (heq2 ▸ heq1 ▸ Finset.mem_image_of_mem _ hi)
    have hjeq : j = (i + 1) + 1 := eq_add_of_sub_eq hji
    exact hjeq ▸ hj
  obtain ⟨i₀, hi₀⟩ := hSne
  let sh : ℕ → Fin (2 * m + 1) := fun k ↦
    ⟨(i₀.1 + 2 * k) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
  have hmul : ∀ k : ℕ, sh k ∈ S := fun k ↦ by
    induction k with
    | zero =>
      have h0 : sh 0 = i₀ := Fin.ext (by simp [sh, Nat.mod_eq_of_lt i₀.2])
      rwa [h0]
    | succ k ih =>
      have hsucc : sh (k + 1) = (sh k + 1) + 1 := by
        have h1 : (1 : Fin (2 * m + 1)).val = 1 := by
          simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)]
        apply Fin.ext
        dsimp only [sh]
        rw [Fin.val_add, Fin.val_add, h1]
        change (i₀.1 + 2 * (k + 1)) % (2 * m + 1) =
          (((i₀.1 + 2 * k) % (2 * m + 1) + 1) % (2 * m + 1) + 1) % (2 * m + 1)
        rw [Nat.mod_add_mod, add_assoc, Nat.mod_add_mod,
          show i₀.1 + 2 * (k + 1) = i₀.1 + 2 * k + (1 + 1) by omega]
      exact hsucc ▸ hstep _ ih
  have hm_mem := hmul m
  have hlast : sh m = i₀ - 1 := eq_sub_of_add_eq (Fin.ext (by
    have h1 : (1 : Fin (2 * m + 1)).val = 1 := by
      simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)]
    dsimp only [sh]
    rw [Fin.val_add, h1, Nat.mod_add_mod, add_assoc, Nat.add_mod_right,
      Nat.mod_eq_of_lt i₀.2]))
  rw [hlast] at hm_mem
  have hadj := cycleGraph_adj_sub_one hm i₀
  exact hSind hi₀ hm_mem hadj.ne hadj

private lemma card_baseVert {t : ℕ} (X : Finset (BaseVert t)) :
    X.card = (Finset.univ.filter fun a : Fin 3 ↦ (.inl a : BaseVert t) ∈ X).card +
      (Finset.univ.filter fun a : Fin (2 * (t - 3) + 1) ↦ (.inr (.inl a) : BaseVert t) ∈ X).card +
      (Finset.univ.filter fun u : Unit ↦ (.inr (.inr u) : BaseVert t) ∈ X).card := by
  classical
  have h0 : X.card = ∑ x : BaseVert t, if x ∈ X then 1 else 0 := by
    rw [← Finset.card_filter]; congr 1; ext; simp
  rw [h0, Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, ← add_assoc]

private lemma baseGraph_strictHall {t : ℕ} (ht : 4 ≤ t) {S : Set (BaseVert t)}
    (hSne : S.Nonempty) (hSind : (baseGraph t).IsIndepSet S) :
    S.ncard + 1 ≤ ((baseGraph t).setNeighborSet S).ncard := by
  classical
  let Sf : Finset (BaseVert t) := S.toFinite.toFinset
  let Nf : Finset (BaseVert t) := (baseGraph t).finsetNeighborFinset Sf
  have hS_eq : S.ncard = Sf.card := Set.ncard_eq_toFinset_card S S.toFinite
  have hN_eq : ((baseGraph t).setNeighborSet S).ncard = Nf.card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext x; simp [Nf, Sf]
  let S₁ := Finset.univ.filter fun a : Fin 3 ↦ (.inl a : BaseVert t) ∈ Sf
  let S₂ := Finset.univ.filter fun a : Fin (2 * (t - 3) + 1) ↦ (.inr (.inl a) : BaseVert t) ∈ Sf
  let S₃ := Finset.univ.filter fun u : Unit ↦ (.inr (.inr u) : BaseVert t) ∈ Sf
  let N₁ := Finset.univ.filter fun a : Fin 3 ↦ (.inl a : BaseVert t) ∈ Nf
  let N₂ := Finset.univ.filter fun a : Fin (2 * (t - 3) + 1) ↦ (.inr (.inl a) : BaseVert t) ∈ Nf
  let N₃ := Finset.univ.filter fun u : Unit ↦ (.inr (.inr u) : BaseVert t) ∈ Nf
  have hS_card : S.ncard = S₁.card + S₂.card + S₃.card := hS_eq.trans (card_baseVert Sf)
  have hN_card : ((baseGraph t).setNeighborSet S).ncard = N₁.card + N₂.card + N₃.card :=
    hN_eq.trans (card_baseVert Nf)
  rw [hS_card, hN_card]
  have hS₁_le : S₁.Nonempty → S₁.card + 1 ≤ N₁.card := fun ⟨a, ha⟩ ↦ by
    have haS : (.inl a : BaseVert t) ∈ S := by simpa [S₁, Sf] using ha
    have hsub : S₁ ⊆ {a} := fun b hb ↦ by
      by_contra hba; rw [Finset.mem_singleton] at hba
      exact hSind haS (by simpa [S₁, Sf] using hb) (by simp [Ne.symm hba])
        (show (baseGraph t).Adj (.inl a) (.inl b) from Ne.symm hba)
    have hsup : Finset.univ.erase a ⊆ N₁ := fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ b,
      ((baseGraph t).mem_finsetNeighborFinset _ _).mpr ⟨.inl a, S.toFinite.mem_toFinset.mpr haS,
        (Finset.mem_erase.mp hb).1.symm⟩⟩
    have hc1 : S₁.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    have hc2 : 2 ≤ N₁.card := (by simp : (Finset.univ.erase a).card = 2) ▸ Finset.card_le_card hsup
    omega
  have hS₂_le : S₂.Nonempty → S₂.card + 1 ≤ N₂.card := fun hS₂ne ↦ by
    have hS₂ind : (cycleGraph (2 * (t - 3) + 1)).IsIndepSet
        (S₂ : Set (Fin (2 * (t - 3) + 1))) := fun a ha b hb hne hadj ↦
      hSind (by simpa [S₂, Sf] using ha) (by simpa [S₂, Sf] using hb) (by simp [hne])
        (show (baseGraph t).Adj (.inr (.inl a)) (.inr (.inl b)) from hadj)
    have hsub : (cycleGraph (2 * (t - 3) + 1)).finsetNeighborFinset S₂ ⊆ N₂ := fun b hb ↦ by
      obtain ⟨a, ha, hadj⟩ := ((cycleGraph (2 * (t - 3) + 1)).mem_finsetNeighborFinset _ _).mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b,
        ((baseGraph t).mem_finsetNeighborFinset _ _).mpr
          ⟨.inr (.inl a), (Finset.mem_filter.mp ha).2, hadj⟩⟩
    exact (cycleGraph_strictHall (m := t - 3) (by omega) hS₂ne hS₂ind).trans
      (Finset.card_le_card hsub)
  have hS₃_le1 : S₃.card ≤ 1 := (Finset.card_le_univ S₃).trans (by simp)
  have hweak1 : S₁.card ≤ N₁.card := by
    by_cases hs1 : S₁.Nonempty
    · exact Nat.le_of_succ_le (hS₁_le hs1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs1, Finset.card_empty]; exact Nat.zero_le _
  have hweak2 : S₂.card ≤ N₂.card := by
    by_cases hs2 : S₂.Nonempty
    · exact Nat.le_of_succ_le (hS₂_le hs2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs2, Finset.card_empty]; exact Nat.zero_le _
  by_cases hap : (.inr (.inr ()) : BaseVert t) ∈ Sf
  · have hN1_pos : 1 ≤ N₁.card := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_univ 0, ((baseGraph t).mem_finsetNeighborFinset _ _).mpr
        ⟨.inr (.inr ()), hap, rfl⟩⟩⟩
    have hN2_pos : 1 ≤ N₂.card := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_univ 0, ((baseGraph t).mem_finsetNeighborFinset _ _).mpr
        ⟨.inr (.inr ()), hap, rfl⟩⟩⟩
    have h1 : S₁.card + 1 ≤ N₁.card := by
      by_cases hs1 : S₁.Nonempty
      · exact hS₁_le hs1
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs1, Finset.card_empty]; exact hN1_pos
    have h2 : S₂.card + 1 ≤ N₂.card := by
      by_cases hs2 : S₂.Nonempty
      · exact hS₂_le hs2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs2, Finset.card_empty]; exact hN2_pos
    omega
  · have hS3_0 : S₃.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
      fun ⟨⟩ hu ↦ hap (Finset.mem_filter.mp hu).2)
    obtain ⟨v, hv⟩ := (Set.Finite.toFinset_nonempty _).mpr hSne
    rcases v with a | a | ⟨⟩
    · have := hS₁_le ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hv⟩⟩; omega
    · have := hS₂_le ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hv⟩⟩; omega
    · exact False.elim (hap hv)

private lemma noncontainment_integral_mem {k : Type*} [Field k] {t : ℕ} (ht : 4 ≤ t) :
    idealOfVars (BaseVert t × Bool) k ∈ associatedPrimes (MvPolynomial (BaseVert t × Bool) k)
      (MvPolynomial (BaseVert t × Bool) k ⧸
        ((noncontainmentGraph t).edgeIdeal k ^ t).integralClosureIdeal) := by
  classical
  let G := noncontainmentGraph t
  let a : BaseVert t × Bool →₀ ℕ := ∑ v : BaseVert t, Finsupp.single (v, false) 1
  have ha_apply : ∀ v b, a (v, b) = if b = false then 1 else 0 := fun v b ↦ by
    dsimp only [a]; rw [finsupp_sum_apply_eq]
    cases b
    · rw [Finset.sum_eq_single v (fun _ _ huv ↦ by simp [huv]) (by simp)]; simp
    · exact Finset.sum_eq_zero fun _ _ ↦ by simp
  have hcardB : Fintype.card (BaseVert t) = 2 * t - 1 := by
    simp only [BaseVert, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
  have ha_deg : a.degree + 1 = 2 * t := by
    rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type]
    have hsum : ∑ v : BaseVert t, ∑ b : Bool, a (v, b) = Fintype.card (BaseVert t) :=
      (Finset.sum_congr rfl fun v _ ↦ by simp [ha_apply] :
        (∑ v : BaseVert t, ∑ b : Bool, a (v, b)) = ∑ _v : BaseVert t, 1).trans (by simp)
    rw [hsum, hcardB]; omega
  have hsubDeg_eq : ∀ X : Set (BaseVert t × Bool),
      subsetDegree a X = {v : BaseVert t | (v, false) ∈ X}.ncard := fun X ↦ by
    rw [subsetDegree_eq_sum, Set.ncard_eq_toFinset_card', Finset.sum_filter, Fintype.sum_prod_type]
    have h2 : ∀ v : BaseVert t, (∑ b : Bool, if (v, b) ∈ X then a (v, b) else 0) =
        if (v, false) ∈ X then 1 else 0 := fun v ↦ by simp [ha_apply]
    rw [Finset.sum_congr rfl (fun v _ ↦ h2 v), ← Finset.card_filter]
    congr 1; ext v; simp
  refine mem_associatedPrimes_of_colon_eq (lem_capacity.mpr ⟨ha_deg, fun U hUne hUind ↦ ?_⟩)
  rw [hsubDeg_eq, hsubDeg_eq]
  let S : Set (BaseVert t) := {v : BaseVert t | (v, false) ∈ U}
  by_cases hSne : S.Nonempty
  · have hSind : (baseGraph t).IsIndepSet S := fun u hu v hv hne hadj ↦
      hUind hu hv (by simp [hne]) (Or.inl ⟨rfl, rfl, hadj⟩)
    have hNsub : (baseGraph t).setNeighborSet S ⊆
        {v : BaseVert t | (v, false) ∈ G.setNeighborSet U} := fun v hv ↦ by
      obtain ⟨u, huS, hadj⟩ := ((baseGraph t).mem_setNeighborSet S v).mp hv
      exact (G.mem_setNeighborSet U (v, false)).mpr ⟨(u, false), huS, Or.inl ⟨rfl, rfl, hadj⟩⟩
    exact (baseGraph_strictHall ht hSne hSind).trans (Set.ncard_le_ncard hNsub (Set.toFinite _))
  · have hS0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
    have hc0 : {v : BaseVert t | (v, false) ∈ U}.ncard = 0 := by
      change S.ncard = 0; simp [hS0]
    obtain ⟨⟨v, b⟩, hvb⟩ := hUne
    cases b
    · have hvS : v ∈ S := hvb; rw [hS0] at hvS; exact False.elim hvS
    · have hpos : 1 ≤ {v : BaseVert t | (v, false) ∈ G.setNeighborSet U}.ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr
          ⟨v, (G.mem_setNeighborSet U (v, false)).mpr ⟨(v, true), hvb, Or.inr ⟨rfl, by simp⟩⟩⟩
      rw [hc0, zero_add]; exact hpos

private lemma cycle_matching_block {m : ℕ} (hm : 1 ≤ m) (r : Fin (2 * m + 1))
    (k s : ℕ) (hk : k + 2 * s ≤ 2 * m + 1) :
    let u : Fin s → Fin (2 * m + 1) := fun i ↦ r + ⟨k + 2 * i.1, by omega⟩
    let v : Fin s → Fin (2 * m + 1) := fun i ↦ r + ⟨k + 2 * i.1 + 1, by omega⟩
    (∀ i, (cycleGraph (2 * m + 1)).Adj (u i) (v i)) ∧
      (∀ d : Fin (2 * m + 1),
        ∑ i : Fin s, ((if u i = r + d then 1 else 0) + (if v i = r + d then 1 else 0)) ≤
          if k ≤ d.1 ∧ d.1 < k + 2 * s then 1 else 0) := by
  intro u v
  refine ⟨fun i ↦ ?_, fun d ↦ ?_⟩
  · have hveq : v i = u i + 1 := by
      have hv : v i = r + (⟨k + 2 * i.1, by omega⟩ + 1) := by
        dsimp only [v]
        congr 1; apply Fin.ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : k + 2 * i.1 + 1 < 2 * m + 1),
          Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 1)]
      dsimp only [u]
      rw [hv, ← add_assoc]
    exact hveq ▸ cycleGraph_adj_add_one hm (u i)
  · have hu_iff : ∀ i : Fin s, u i = r + d ↔ k + 2 * i.1 = d.1 := fun i ↦ by
      refine ⟨fun h ↦ ?_, fun h ↦ by dsimp [u]; congr 1; exact Fin.ext h⟩
      have h' := congrArg Fin.val (add_left_cancel h); exact h'
    have hv_iff : ∀ i : Fin s, v i = r + d ↔ k + 2 * i.1 + 1 = d.1 := fun i ↦ by
      refine ⟨fun h ↦ ?_, fun h ↦ by dsimp [v]; congr 1; exact Fin.ext h⟩
      have h' := congrArg Fin.val (add_left_cancel h); exact h'
    by_cases hd : k ≤ d.1 ∧ d.1 < k + 2 * s
    · rw [ite_eq_left hd]
      exact sum_ite_add_le_one_of_disj (fun i ↦ u i = r + d) (fun i ↦ v i = r + d)
        (fun i j hi hj ↦ Fin.ext (by rw [hu_iff] at hi hj; omega))
        (fun i j hi hj ↦ Fin.ext (by rw [hv_iff] at hi hj; omega))
        (fun i j ⟨hi, hj⟩ ↦ by rw [hu_iff] at hi; rw [hv_iff] at hj; omega)
    · rw [ite_eq_right hd]
      exact Nat.le_of_eq (Finset.sum_eq_zero fun i _ ↦ by
        have h1 : u i ≠ r + d := fun h ↦ hd (by rw [hu_iff] at h; omega)
        have h2 : v i ≠ r + d := fun h ↦ hd (by rw [hv_iff] at h; omega)
        simp [h1, h2])

private lemma cyc_out_edges {m : ℕ} (hm : 1 ≤ m) (r : Fin (2 * m + 1)) :
    let u : Fin m → Fin (2 * m + 1) := fun i ↦ r + ⟨1 + 2 * i.1, by omega⟩
    let v : Fin m → Fin (2 * m + 1) := fun i ↦ r + ⟨1 + 2 * i.1 + 1, by omega⟩
    (∀ i, (cycleGraph (2 * m + 1)).Adj (u i) (v i)) ∧
      (∀ x : Fin (2 * m + 1),
        ∑ i : Fin m, ((if u i = x then 1 else 0) + (if v i = x then 1 else 0)) ≤
          if x = r then 0 else 1) := by
  have hb := cycle_matching_block hm r 1 m (by omega)
  refine ⟨hb.1, fun x ↦ ?_⟩
  have hx : r + (x - r) = x := add_sub_cancel r x
  have h := hb.2 (x - r); rw [hx] at h
  refine h.trans ?_
  by_cases hxr : x = r
  · subst hxr; simp
  · simp [hxr]; split_ifs <;> omega

private lemma cyc_plus_edges {m : ℕ} (hm : 1 ≤ m) (r : Fin (2 * m + 1)) :
    let u : Fin (m + 1) → Fin (2 * m + 1) := fun i ↦
      if hi0 : i.1 = 0 then r else if hi1 : i.1 = 1 then r else
        r + ⟨2 + 2 * (i.1 - 2), by have := hi0; have := hi1; omega⟩
    let v : Fin (m + 1) → Fin (2 * m + 1) := fun i ↦
      if hi0 : i.1 = 0 then r + 1 else if hi1 : i.1 = 1 then r - 1 else
        r + ⟨2 + 2 * (i.1 - 2) + 1, by have := hi0; have := hi1; omega⟩
    (∀ i, (cycleGraph (2 * m + 1)).Adj (u i) (v i)) ∧
      (∀ x : Fin (2 * m + 1),
        ∑ i : Fin (m + 1), ((if u i = x then 1 else 0) + (if v i = x then 1 else 0)) ≤
          if x = r then 2 else 1) := by
  intro u v
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hm' : 1 ≤ m' + 1 := by omega
  have hb := cycle_matching_block hm' r 2 m' (by omega)
  refine ⟨fun i ↦ ?_, fun x ↦ ?_⟩
  · by_cases hi0 : i.1 = 0
    · simp only [u, v, hi0, ↓reduceDIte]; exact cycleGraph_adj_add_one hm' r
    · by_cases hi1 : i.1 = 1
      · simp only [u, v, hi1, ↓reduceDIte]; exact cycleGraph_adj_sub_one hm' r
      · simp only [u, v, hi0, hi1, ↓reduceDIte]
        exact hb.1 ⟨i.1 - 2, by omega⟩
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hu0 : u 0 = r := by simp [u]
    have hv0 : v 0 = r + 1 := by simp [v]
    have hu1 : u (Fin.succ 0) = r := by simp [u]
    have hv1 : v (Fin.succ 0) = r - 1 := by simp [v]
    have hrest : (∑ i : Fin m',
        ((if u i.succ.succ = x then 1 else 0) + (if v i.succ.succ = x then 1 else 0))) =
        ∑ i : Fin m',
          ((if r + ⟨2 + 2 * i.1, by omega⟩ = x then 1 else 0) +
           (if r + ⟨2 + 2 * i.1 + 1, by omega⟩ = x then 1 else 0)) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [u, v]
    rw [hu0, hv0, hu1, hv1, hrest]
    have hmid := hb.2 (x - r); rw [add_sub_cancel r x] at hmid; dsimp only at hmid
    have h01 : r + 1 ≠ r := (cycleGraph_adj_add_one hm' r).ne.symm
    have h02 : r - 1 ≠ r := (cycleGraph_adj_sub_one hm' r).ne.symm
    have h12 : r + 1 ≠ r - 1 := fun h ↦ by
      have h20 : (1 : Fin (2 * (m' + 1) + 1)) + 1 = 0 := by
        calc (1 : Fin (2 * (m' + 1) + 1)) + 1 = (r + 1) - (r - 1) := by abel
          _ = 0 := sub_eq_zero.mpr h
      have hv := congrArg Fin.val h20
      rw [Fin.val_add, Fin.val_one, Fin.val_zero,
        Nat.mod_eq_of_lt (by omega : 2 < 2 * (m' + 1) + 1)] at hv
      omega
    by_cases hxr : x = r
    · subst hxr; simp only [↓reduceIte, sub_self, Fin.val_zero] at hmid ⊢
      simp [h01, h02]
    · by_cases hx1 : x = r + 1
      · subst hx1
        have hd1 : (r + 1 - r : Fin (2 * (m' + 1) + 1)).1 = 1 := by
          rw [add_sub_cancel_left, Fin.val_one]
        simp only [hd1] at hmid; simp [hxr, h12.symm]; omega
      · by_cases hx2 : x = r - 1
        · subst hx2
          have h2m : (r - 1 - r : Fin (2 * (m' + 1) + 1)).1 = 2 * (m' + 1) := by
            rw [sub_sub_cancel_left, Fin.val_neg, Fin.val_one]
            simp
          have hmid0 : (∑ i : Fin m',
              ((if r + ⟨2 + 2 * i.1, by omega⟩ = r - 1 then 1 else 0) +
               (if r + ⟨2 + 2 * i.1 + 1, by omega⟩ = r - 1 then 1 else 0))) = 0 := by
            rw [h2m] at hmid
            have hite0 : (if 2 ≤ 2 * (m' + 1) ∧ 2 * (m' + 1) < 2 + 2 * m' then 1 else 0) = 0 :=
              ite_eq_right (by omega)
            omega
          rw [hmid0]
          simp [hxr, Ne.symm hxr, h12]
        · have hle1 : (∑ i : Fin m',
              ((if r + ⟨2 + 2 * i.1, by omega⟩ = x then 1 else 0) +
               (if r + ⟨2 + 2 * i.1 + 1, by omega⟩ = x then 1 else 0))) ≤ 1 := by
            refine hmid.trans ?_; split_ifs <;> omega
          simp only [hxr, Ne.symm hxr, Ne.symm hx1, Ne.symm hx2, ↓reduceIte, add_zero, zero_add]
          exact hle1

private lemma noncontainment_comb_edges {k : Type*} [Field k] {t : ℕ} (ht : 4 ≤ t)
    {a : BaseVert t × Bool →₀ ℕ}
    (ha_not : monomial a (1 : k) ∉ (noncontainmentGraph t).edgeIdeal k ^ t)
    (ha_B : ∀ v : BaseVert t, 1 ≤ a (v, false)) :
    (∀ v : BaseVert t, v ≠ .inr (.inr ()) → a (v, true) = 0) ∧
      ∀ v : BaseVert t, a (v, false) = 1 := by
  let G := noncontainmentGraph t
  let m := t - 3
  have hm : 1 ≤ m := by omega
  have mem_split : ∀ {n₁ n₂ : ℕ} (hn : n₁ + n₂ = t)
      (u₁ v₁ : Fin n₁ → BaseVert t × Bool) (u₂ v₂ : Fin n₂ → BaseVert t × Bool),
      (∀ i, G.Adj (u₁ i) (v₁ i)) → (∀ j, G.Adj (u₂ j) (v₂ j)) →
      (∀ x : BaseVert t × Bool,
        (∑ i : Fin n₁, ((if u₁ i = x then 1 else 0) + (if v₁ i = x then 1 else 0))) +
        (∑ j : Fin n₂, ((if u₂ j = x then 1 else 0) + (if v₂ j = x then 1 else 0))) ≤ a x) →
      False := fun {n₁ n₂} hn u₁ v₁ u₂ v₂ hu₁ hu₂ hle ↦ by
    have hadj_ac : ∀ i : Fin (n₁ + n₂),
        G.Adj (Fin.addCases u₁ u₂ i) (Fin.addCases v₁ v₂ i) := fun i ↦ by
      cases i using Fin.addCases with
      | left i => simpa using hu₁ i
      | right j => simpa using hu₂ j
    have hle_ac : ∀ x : BaseVert t × Bool,
        ∑ i : Fin (n₁ + n₂),
          ((if Fin.addCases u₁ u₂ i = x then 1 else 0) +
           (if Fin.addCases v₁ v₂ i = x then 1 else 0)) ≤ a x := fun x ↦ by
      rw [Fin.sum_univ_add]
      simpa using hle x
    have hmem : monomial a (1 : k) ∈ G.edgeIdeal k ^ (n₁ + n₂) :=
      prod_edges_mem_edgeIdeal_pow (Fin.addCases u₁ u₂) (Fin.addCases v₁ v₂) hadj_ac hle_ac
    rw [hn] at hmem; exact ha_not hmem
  have cyc_out : ∀ (r : Fin (2 * m + 1)) (u₁ v₁ : Fin 3 → BaseVert t × Bool),
      (∀ i, G.Adj (u₁ i) (v₁ i)) →
      (∀ x : BaseVert t × Bool,
        (∑ i : Fin 3, ((if u₁ i = x then 1 else 0) + (if v₁ i = x then 1 else 0))) +
        (match x with | (.inr (.inl d), false) => if d = r then 0 else 1 | _ => 0) ≤ a x) →
      False := fun r u₁ v₁ hu₁ hle ↦ by
    let u₂ : Fin m → BaseVert t × Bool :=
      fun i ↦ (.inr (.inl (r + ⟨1 + 2 * i.1, by omega⟩)), false)
    let v₂ : Fin m → BaseVert t × Bool :=
      fun i ↦ (.inr (.inl (r + ⟨1 + 2 * i.1 + 1, by omega⟩)), false)
    refine mem_split (by omega) u₁ v₁ u₂ v₂ hu₁
      (fun i ↦ Or.inl ⟨rfl, rfl, (cyc_out_edges hm r).1 i⟩) fun ⟨w, b⟩ ↦ ?_
    have h2 : (∑ i : Fin m, ((if u₂ i = (w, b) then 1 else 0) +
        (if v₂ i = (w, b) then 1 else 0))) ≤
        match (w, b) with | (.inr (.inl d), false) => if d = r then 0 else 1 | _ => 0 := by
      cases b
      · rcases w with d | d | uw
        · exact Nat.le_of_eq (Finset.sum_eq_zero fun _ _ ↦ by simp [u₂, v₂])
        · simpa [u₂, v₂] using (cyc_out_edges hm r).2 d
        · cases uw; exact Nat.le_of_eq (Finset.sum_eq_zero fun _ _ ↦ by simp [u₂, v₂])
      · rcases w with d | d | uw <;>
          exact Nat.le_of_eq (Finset.sum_eq_zero fun _ _ ↦ by simp [u₂, v₂])
    exact (add_le_add_right h2 _).trans (hle (w, b))
  have tri_out : ∀ c : Fin 3, ∃ u v : Fin 3, u ≠ v ∧ u ≠ c ∧ v ≠ c := fun c ↦ by
    fin_cases c <;> first
      | exact ⟨1, 2, by decide, by decide, by decide⟩
      | exact ⟨0, 2, by decide, by decide, by decide⟩
      | exact ⟨0, 1, by decide, by decide, by decide⟩
  have hleaf0 : ∀ v : BaseVert t, v ≠ .inr (.inr ()) → a (v, true) = 0 := fun v hv ↦ by
    by_contra hnz
    have hv1 : 1 ≤ a (v, true) := Nat.one_le_iff_ne_zero.mpr hnz
    rcases v with c | r | u
    · obtain ⟨c₁, c₂, hc₁₂, hc₁c, hc₂c⟩ := tri_out c
      refine cyc_out 0 ![(.inl c, true), (.inl c₁, false), (.inr (.inr ()), false)]
        ![(.inl c, false), (.inl c₂, false), (.inr (.inl 0), false)] (fun i ↦ ?_) fun ⟨w, b⟩ ↦ ?_
      · fin_cases i
        · exact Or.inr ⟨rfl, by simp⟩
        · exact Or.inl ⟨rfl, rfl, hc₁₂⟩
        · exact Or.inl ⟨rfl, rfl, rfl⟩
      · cases b <;> rcases w with d | d | uw <;> simp only [Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        · have hB := ha_B (.inl d)
          have hdc : ((.inl c, true) : BaseVert t × Bool) ≠ (.inl d, false) := by simp
          have hd0 : ((.inr (.inr ()), false) : BaseVert t × Bool) ≠ (.inl d, false) := by simp
          have hd1 : ((.inr (.inl 0), false) : BaseVert t × Bool) ≠ (.inl d, false) := by simp
          have h1 : (if c₁ = d then 1 else 0) + (if c₂ = d then 1 else 0) ≤ 1 := by
            by_cases h1' : c₁ = d <;> by_cases h2' : c₂ = d
            · exact absurd (h1'.trans h2'.symm) hc₁₂
            · simp [h1', h2']
            · simp [h1', h2']
            · simp [h1', h2']
          by_cases hcd : c = d
          · subst hcd; simp [hdc, hd0, hd1, hc₁c, hc₂c]; omega
          · simp [hdc, hd0, hd1, hcd]; omega
        · have hB := ha_B (.inr (.inl d))
          by_cases hd0 : d = 0
          · subst hd0; simp; omega
          · simp [hd0, Ne.symm hd0]; omega
        · cases uw; have hB := ha_B (.inr (.inr ())); simp; omega
        · by_cases hcd : c = d
          · subst hcd; simp; omega
          · simp [hcd]
        · simp
        · cases uw; simp
    · refine cyc_out r ![(.inr (.inl r), true), (.inr (.inr ()), false), (.inl 1, false)]
        ![(.inr (.inl r), false), (.inl 0, false), (.inl 2, false)] (fun i ↦ ?_) fun ⟨w, b⟩ ↦ ?_
      · fin_cases i
        · exact Or.inr ⟨rfl, by simp⟩
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl, (by decide : (1 : Fin 3) ≠ 2)⟩
      · cases b <;> rcases w with d | d | uw <;> simp only [Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        · have h0 := ha_B (.inl 0); have h1 := ha_B (.inl 1); have h2 := ha_B (.inl 2)
          fin_cases d <;> simp <;> omega
        · have hB := ha_B (.inr (.inl d))
          by_cases hdr : d = r
          · subst hdr; simp; omega
          · have hne : r ≠ d := Ne.symm hdr; simp [hdr, hne]; omega
        · cases uw; have hB := ha_B (.inr (.inr ())); simp; omega
        · simp
        · by_cases hrd : r = d
          · subst hrd; simp; omega
          · simp [hrd]
        · cases uw; simp
    · cases u; exact hv rfl
  refine ⟨hleaf0, fun v ↦ le_antisymm ?_ (ha_B v)⟩
  by_contra! hv2
  rcases v with c | r | u
  · obtain ⟨c₁, c₂, hc₁₂, hc₁c, hc₂c⟩ := tri_out c
    refine cyc_out 0 ![(.inl c, false), (.inl c, false), (.inr (.inr ()), false)]
      ![(.inl c₁, false), (.inl c₂, false), (.inr (.inl 0), false)] (fun i ↦ ?_) fun ⟨w, b⟩ ↦ ?_
    · fin_cases i
      · exact Or.inl ⟨rfl, rfl, hc₁c.symm⟩
      · exact Or.inl ⟨rfl, rfl, hc₂c.symm⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
    · cases b <;> rcases w with d | d | uw <;> simp only [Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · have hB := ha_B (.inl d)
        by_cases hcd : c = d
        · subst hcd; simp [hc₁c, hc₂c]; omega
        · have h12 : (if c₁ = d then 1 else 0) + (if c₂ = d then 1 else 0) ≤ 1 := by
            by_cases h1 : c₁ = d <;> by_cases h2 : c₂ = d
            · exact absurd (h1.trans h2.symm) hc₁₂
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
          simp [hcd] at h12 ⊢; omega
      · have hB := ha_B (.inr (.inl d))
        by_cases hd0 : d = 0
        · subst hd0; simp; omega
        · simp [hd0, Ne.symm hd0]; omega
      · cases uw; have hB := ha_B (.inr (.inr ())); simp; omega
      · simp
      · simp
      · cases uw; simp
  · let u₂ : Fin (m + 1) → BaseVert t × Bool := fun i ↦
      (.inr (.inl (if hi0 : i.1 = 0 then r else if hi1 : i.1 = 1 then r else
        r + ⟨2 + 2 * (i.1 - 2), by have := hi0; have := hi1; omega⟩)), false)
    let v₂ : Fin (m + 1) → BaseVert t × Bool := fun i ↦
      (.inr (.inl (if hi0 : i.1 = 0 then r + 1 else if hi1 : i.1 = 1 then r - 1 else
        r + ⟨2 + 2 * (i.1 - 2) + 1, by have := hi0; have := hi1; omega⟩)), false)
    refine mem_split (by omega) ![(.inr (.inr ()), false), (.inl 1, false)]
      ![(.inl 0, false), (.inl 2, false)] u₂ v₂
      (fun i ↦ by fin_cases i <;>
        first | exact Or.inl ⟨rfl, rfl, rfl⟩ |
          exact Or.inl ⟨rfl, rfl, (by decide : (1 : Fin 3) ≠ 2)⟩)
      (fun i ↦ Or.inl ⟨rfl, rfl, (cyc_plus_edges hm r).1 i⟩) fun ⟨w, b⟩ ↦ ?_
    cases b <;> rcases w with d | d | uw
    · have hu0 : (∑ j : Fin (m + 1), ((if u₂ j = (.inl d, false) then 1 else 0) +
          (if v₂ j = (.inl d, false) then 1 else 0))) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [u₂, v₂]
      rw [hu0, add_zero, Fin.sum_univ_two]
      fin_cases d <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Prod.mk.injEq,
          reduceCtorEq, false_and, ↓reduceIte, zero_add] <;>
        exact ha_B _
    · have hz1 : (∑ i : Fin 2, ((if (![(.inr (.inr ()), false), (.inl 1, false)] i :
          BaseVert t × Bool) = (.inr (.inl d), false) then 1 else 0) +
          (if (![(.inl 0, false), (.inl 2, false)] i :
          BaseVert t × Bool) = (.inr (.inl d), false) then 1 else 0))) = 0 := by
        simp [Fin.sum_univ_two]
      have h2 : (∑ i : Fin (m + 1), ((if u₂ i = (.inr (.inl d), false) then 1 else 0) +
          (if v₂ i = (.inr (.inl d), false) then 1 else 0))) ≤ if d = r then 2 else 1 := by
        simpa [u₂, v₂] using (cyc_plus_edges hm r).2 d
      rw [hz1, zero_add]
      by_cases hdr : d = r
      · subst hdr; simp only [↓reduceIte] at h2; omega
      · simp only [hdr, ↓reduceIte] at h2; exact h2.trans (ha_B (.inr (.inl d)))
    · cases uw
      have hu0 : (∑ j : Fin (m + 1), ((if u₂ j = (.inr (.inr ()), false) then 1 else 0) +
          (if v₂ j = (.inr (.inr ()), false) then 1 else 0))) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [u₂, v₂]
      rw [hu0, add_zero, Fin.sum_univ_two]
      simp [ha_B (.inr (.inr ()))]
    · simp [u₂, v₂, Fin.sum_univ_two]
    · simp [u₂, v₂, Fin.sum_univ_two]
    · cases uw; simp [u₂, v₂, Fin.sum_univ_two]
  · cases u
    refine cyc_out 0 ![(.inr (.inr ()), false), (.inr (.inr ()), false), (.inl 1, false)]
      ![(.inl 0, false), (.inr (.inl 0), false), (.inl 2, false)]
      (fun i ↦ by fin_cases i <;>
        first | exact Or.inl ⟨rfl, rfl, rfl⟩ |
          exact Or.inl ⟨rfl, rfl, (by decide : (1 : Fin 3) ≠ 2)⟩)
      fun ⟨w, b⟩ ↦ ?_
    cases b <;> rcases w with d | d | uw <;> simp only [Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · have h0 := ha_B (.inl 0); have h1 := ha_B (.inl 1); have h2 := ha_B (.inl 2)
      fin_cases d <;> simp <;> omega
    · have hB := ha_B (.inr (.inl d))
      by_cases hd0 : d = 0
      · subst hd0; simp; omega
      · simp [hd0, Ne.symm hd0]; omega
    · cases uw; simp; omega
    · simp
    · simp
    · cases uw; simp

private lemma noncontainment_ordinary_notMem {k : Type*} [Field k] {t : ℕ} (ht : 4 ≤ t) :
    idealOfVars (BaseVert t × Bool) k ∉ associatedPrimes (MvPolynomial (BaseVert t × Bool) k)
      (MvPolynomial (BaseVert t × Bool) k ⧸ (noncontainmentGraph t).edgeIdeal k ^ t) := by
  classical
  let G := noncontainmentGraph t
  intro hass
  obtain ⟨a, -, hcol⟩ :=
    ((isMonomialIdeal_edgeIdeal (R := k) G).pow t).isAssociatedPrime_idealOfVars_iff.mp hass
  have ha_not := monomial_notMem_of_colon_eq hcol
  have ha_mul := mul_X_mem_of_colon_eq hcol
  have ha_B : ∀ v : BaseVert t, 1 ≤ a (v, false) := fun v ↦ by
    by_contra! hlt
    have hv0 : a (v, false) = 0 := by omega
    have hno : ∀ u, G.Adj (v, true) u → a u = 0 := fun u had ↦ by
      rcases had with ⟨h1, -, -⟩ | ⟨h1, h2⟩
      · cases h1
      · exact (Prod.ext h1.symm (by cases hu2 : u.2 <;> simp_all) : u = (v, false)) ▸ hv0
    exact ha_not ((mem_edgeIdeal_pow_iff_le_matchingNumber G t a).mpr
      (le_matchingNumber_of_add_single_isolated hno
        ((mem_edgeIdeal_pow_iff_le_matchingNumber G t _).mp (ha_mul (v, true)))))
  obtain ⟨hleaf0, hB1⟩ := noncontainment_comb_edges ht ha_not ha_B
  let b : BaseVert t × Bool →₀ ℕ := a + Finsupp.single (.inr (.inr ()), true) 1
  have hmatch := (mem_edgeIdeal_pow_iff_le_matchingNumber G t b).mp (ha_mul (.inr (.inr ()), true))
  rw [le_matchingNumber_iff, cliqueUnion_two_isContained_iff] at hmatch
  obtain ⟨f, g, hf, hg, hfg, hadj⟩ := hmatch
  have hb_B : ∀ v : BaseVert t, b (v, false) = 1 := fun v ↦ by
    simp [b, Finsupp.add_apply, hB1 v]
  have hb_leaf0 : ∀ v : BaseVert t, v ≠ .inr (.inr ()) → b (v, true) = 0 := fun v hv ↦ by
    simp [b, Finsupp.add_apply, Prod.mk.injEq, hleaf0 v hv, hv]
  let A : Finset (Fin t) := Finset.univ.filter fun i ↦
    (f i).1 = (.inr (.inr ()), false) ∨ (g i).1 = (.inr (.inr ()), false)
  let B : Finset (Fin t) := Finset.univ.filter fun i ↦
    (∃ c : Fin 3, (f i).1 = (.inl c, false)) ∧ (∃ d : Fin 3, (g i).1 = (.inl d, false))
  let C : Finset (Fin t) := Finset.univ.filter fun i ↦
    (∃ c : Fin (2 * (t - 3) + 1), (f i).1 = (.inr (.inl c), false)) ∧
      (∃ d : Fin (2 * (t - 3) + 1), (g i).1 = (.inr (.inl d), false))
  have huniv : Finset.univ ⊆ A ∪ B ∪ C := fun i _ ↦ by
    have memA : (f i).1 = (.inr (.inr ()), false) ∨ (g i).1 = (.inr (.inr ()), false) →
        i ∈ A ∪ B ∪ C := fun h ↦
      Finset.mem_union_left C
        (Finset.mem_union_left B (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
    have had := (parallelGraph_adj G _ _ _).mp (hadj i)
    have hnot_true : ∀ (x : Σ w : BaseVert t × Bool, Fin (b w)) {v : BaseVert t},
        x.1 = (v, true) → v = .inr (.inr ()) := fun x v hx ↦ by
      by_contra hne
      have hlt := sigma_fin_snd_lt_of_fst_eq hx; rw [hb_leaf0 v hne] at hlt; omega
    rcases had with ⟨hf2, hg2, hadB⟩ | ⟨h1, h2⟩
    · rcases hf1 : (f i).1.1 with c | c | ⟨⟩ <;> rcases hg1 : (g i).1.1 with d | d | ⟨⟩
      · exact Finset.mem_union_left C (Finset.mem_union_right A (Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, ⟨⟨c, Prod.ext hf1 hf2⟩, ⟨d, Prod.ext hg1 hg2⟩⟩⟩))
      · simp [baseGraph, hf1, hg1] at hadB
      · exact memA (Or.inr (Prod.ext hg1 hg2))
      · simp [baseGraph, hf1, hg1] at hadB
      · exact Finset.mem_union_right (A ∪ B) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, ⟨⟨c, Prod.ext hf1 hf2⟩, ⟨d, Prod.ext hg1 hg2⟩⟩⟩)
      · exact memA (Or.inr (Prod.ext hg1 hg2))
      · exact memA (Or.inl (Prod.ext hf1 hf2))
      · exact memA (Or.inl (Prod.ext hf1 hf2))
      · exact memA (Or.inl (Prod.ext hf1 hf2))
    · cases hfb : (f i).1.2 <;> cases hgb : (g i).1.2
      · exact False.elim (h2 (hfb.trans hgb.symm))
      · exact memA (Or.inl (Prod.ext (h1.trans (hnot_true (g i) (Prod.ext rfl hgb))) hfb))
      · exact memA (Or.inr (Prod.ext (h1.symm.trans (hnot_true (f i) (Prod.ext rfl hfb))) hgb))
      · exact False.elim (h2 (hfb.trans hgb.symm))
  have hpt_eq : ∀ {x y : Σ w : BaseVert t × Bool, Fin (b w)} {v : BaseVert t},
      x.1 = (v, false) → y.1 = (v, false) → x = y := fun {x y v} hx hy ↦ by
    have hx0 : x.2.1 = 0 := by have h := sigma_fin_snd_lt_of_fst_eq hx; rw [hb_B] at h; omega
    have hy0 : y.2.1 = 0 := by have h := sigma_fin_snd_lt_of_fst_eq hy; rw [hb_B] at h; omega
    exact sigma_fin_eq (hx.trans hy.symm) (hx0.trans hy0.symm)
  have hA_le : A.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
    rcases (Finset.mem_filter.mp hi).2 with hi1 | hi2 <;>
      rcases (Finset.mem_filter.mp hj).2 with hj1 | hj2
    · exact hf (hpt_eq hi1 hj1)
    · exact False.elim (hfg i j (hpt_eq hi1 hj2))
    · exact False.elim (hfg j i (hpt_eq hj1 hi2))
    · exact hg (hpt_eq hi2 hj2)
  have card_pair_le : ∀ {α : Type} [Fintype α] (emb : α → BaseVert t) (S : Finset (Fin t)),
      (∀ i ∈ S, (∃ c, (f i).1 = (emb c, false)) ∧ ∃ d, (g i).1 = (emb d, false)) →
      2 * S.card ≤ Fintype.card α := fun {α} _ emb S hS ↦ by
    let ψ : S ⊕ S → α := fun x ↦ match x with
      | .inl i => (hS i.1 i.2).1.choose
      | .inr i => (hS i.1 i.2).2.choose
    have hinj : Function.Injective ψ := by
      rintro (i | i) (j | j) hij <;> dsimp only [ψ] at hij
      · congr 1; exact Subtype.ext (hf (hpt_eq (hS i.1 i.2).1.choose_spec
          (by rw [hij]; exact (hS j.1 j.2).1.choose_spec)))
      · exact False.elim (hfg i.1 j.1 (hpt_eq (hS i.1 i.2).1.choose_spec
          (by rw [hij]; exact (hS j.1 j.2).2.choose_spec)))
      · exact False.elim (hfg j.1 i.1 (hpt_eq (hS j.1 j.2).1.choose_spec
          (by rw [← hij]; exact (hS i.1 i.2).2.choose_spec)))
      · congr 1; exact Subtype.ext (hg (hpt_eq (hS i.1 i.2).2.choose_spec
          (by rw [hij]; exact (hS j.1 j.2).2.choose_spec)))
    have hc := Fintype.card_le_of_injective ψ hinj
    simp only [Fintype.card_sum, Fintype.card_coe] at hc; omega
  have hB_le : B.card ≤ 1 := by
    have h2 := card_pair_le (fun c : Fin 3 ↦ (.inl c : BaseVert t)) B
      fun i hi ↦ (Finset.mem_filter.mp hi).2
    rw [Fintype.card_fin] at h2; omega
  have hC_le : C.card ≤ t - 3 := by
    have h2 := card_pair_le (fun c : Fin (2 * (t - 3) + 1) ↦ (.inr (.inl c) : BaseVert t)) C
      fun i hi ↦ (Finset.mem_filter.mp hi).2
    rw [Fintype.card_fin] at h2; omega
  have ht_le : t ≤ (A ∪ B ∪ C).card := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card huniv
  have hunion := (Finset.card_union_le (A ∪ B) C).trans
    (Nat.add_le_add_right (Finset.card_union_le A B) C.card)
  omega

/-- **Associated-prime noncontainment for `t ≥ 4`**:
for every `t ≥ 4`, there exists a finite simple graph `G` such that
`idealOfVars _ k ∈ Ass(S / \overline{I(G)^t})` while `idealOfVars _ k ∉ Ass(S / I(G)^t)`. -/
theorem thm_noncontainment {k : Type*} [Field k] {t : ℕ} (ht : 4 ≤ t) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      idealOfVars (Fin n) k ∈ associatedPrimes (MvPolynomial (Fin n) k)
          (MvPolynomial (Fin n) k ⧸ (G.edgeIdeal k ^ t).integralClosureIdeal) ∧
        idealOfVars (Fin n) k ∉ associatedPrimes (MvPolynomial (Fin n) k)
          (MvPolynomial (Fin n) k ⧸ G.edgeIdeal k ^ t) := by
  obtain ⟨H, ⟨iso⟩⟩ := exists_graph_fin_of_iso (noncontainmentGraph t)
  exact ⟨_, H,
    (idealOfVars_mem_associatedPrimes_integralClosure_pow_iff_of_iso iso t).mp
      (noncontainment_integral_mem ht),
    fun hmem ↦ noncontainment_ordinary_notMem ht
      ((idealOfVars_mem_associatedPrimes_pow_iff_of_iso iso t).mpr hmem)⟩

end Noncontainment

/-! ### 3. Disjoint Triangles and Reverse Gaps -/

section DisjointTriangles

/-- The disjoint union `q K_3` of `q` triangles on `Fin q × Fin 3`. -/
def disjointTriangles (q : ℕ) : SimpleGraph (Fin q × Fin 3) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Adjacency characterization for `disjointTriangles`. -/
@[simp]
theorem disjointTriangles_adj (q : ℕ) (x y : Fin q × Fin 3) :
    (disjointTriangles q).Adj x y ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := Iff.rfl

private lemma triangles_matching_le_sum {q s : ℕ} {a : Fin q × Fin 3 →₀ ℕ}
    (hmatch : s ≤ (parallelGraph (disjointTriangles q) a).matchingNumber) :
    s ≤ ∑ c : Fin q, (∑ j : Fin 3, a (c, j)) / 2 := by
  rw [le_matchingNumber_iff, cliqueUnion_two_isContained_iff] at hmatch
  obtain ⟨f, g, hf, hg, hfg, hadj⟩ := hmatch
  let E : Fin q → Finset (Fin s) := fun c ↦ Finset.univ.filter fun i ↦ (f i).1.1 = c
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin q)) E := fun c₁ _ c₂ _ hne ↦
    Finset.disjoint_left.mpr fun i h1 h2 ↦
      hne (((Finset.mem_filter.mp h1).2.symm).trans (Finset.mem_filter.mp h2).2)
  have hcover : (Finset.univ : Finset (Fin s)) = (Finset.univ : Finset (Fin q)).biUnion E := by
    ext i; simp [E]
  have hs_sum : s = ∑ c : Fin q, (E c).card := by
    calc s = (Finset.univ : Finset (Fin s)).card := by simp
      _ = ((Finset.univ : Finset (Fin q)).biUnion E).card := by rw [← hcover]
      _ = ∑ c : Fin q, (E c).card := Finset.card_biUnion fun c₁ h1 c₂ h2 hne ↦ hdisj h1 h2 hne
  refine hs_sum ▸ Finset.sum_le_sum fun c _ ↦ ?_
  let toTri : ∀ x : Σ w : Fin q × Fin 3, Fin (a w), x.1.1 = c → Σ j : Fin 3, Fin (a (c, j)) :=
    fun x hx ↦ ⟨x.1.2, ⟨x.2.1, sigma_fin_snd_lt_of_fst_eq (Prod.ext hx rfl)⟩⟩
  have hpt : ∀ {x y : Σ w : Fin q × Fin 3, Fin (a w)} (hx : x.1.1 = c) (hy : y.1.1 = c),
      toTri x hx = toTri y hy → x = y := fun hx hy heq ↦
    sigma_fin_eq (Prod.ext (hx.trans hy.symm) (congrArg Sigma.fst heq))
      (congrArg (fun z : Σ j : Fin 3, Fin (a (c, j)) ↦ z.2.1) heq)
  let ψ : E c ⊕ E c → Σ j : Fin 3, Fin (a (c, j)) := fun x ↦ match x with
    | .inl i => toTri (f i.1) (Finset.mem_filter.mp i.2).2
    | .inr i => toTri (g i.1) (((parallelGraph_adj _ _ _ _).mp (hadj i.1)).1.symm.trans
        (Finset.mem_filter.mp i.2).2)
  have hfi : ∀ i : E c, (f i.1).1.1 = c := fun i ↦ (Finset.mem_filter.mp i.2).2
  have hgi : ∀ i : E c, (g i.1).1.1 = c := fun i ↦
    ((parallelGraph_adj _ _ _ _).mp (hadj i.1)).1.symm.trans (Finset.mem_filter.mp i.2).2
  have hinj : Function.Injective ψ := by
    rintro (i | i) (j | j) hij
    · congr 1; exact Subtype.ext (hf (hpt (hfi i) (hfi j) hij))
    · exact False.elim (hfg i.1 j.1 (hpt (hfi i) (hgi j) hij))
    · exact False.elim (hfg j.1 i.1 (hpt (hfi j) (hgi i) hij.symm))
    · congr 1; exact Subtype.ext (hg (hpt (hgi i) (hgi j) hij))
  have hc := Fintype.card_le_of_injective ψ hinj
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_sigma, Fintype.card_fin] at hc
  omega

private lemma triangles_ordinary_upper {k : Type*} [Field k] {q : ℕ} (hq : 1 ≤ q) :
    ordinaryMaximalIndex (k := k) (disjointTriangles q) ≤ q + 1 ∧
      ∃ s : ℕ, 1 ≤ s ∧ idealOfVars (Fin q × Fin 3) k ∈
        associatedPrimes (MvPolynomial (Fin q × Fin 3) k)
          (MvPolynomial (Fin q × Fin 3) k ⧸ (disjointTriangles q).edgeIdeal k ^ s) := by
  let H := disjointTriangles q
  let a₀ : Fin q × Fin 3 →₀ ℕ := ∑ p : Fin q × Fin 3, Finsupp.single p 1
  have ha₀_apply : ∀ p : Fin q × Fin 3, a₀ p = 1 := fun p ↦ by
    dsimp only [a₀]; rw [finsupp_sum_apply_eq]
    rw [Finset.sum_eq_single p (fun _ _ hxp ↦ by simp [hxp]) (by simp)]; simp
  have ha₀_not : monomial a₀ (1 : k) ∉ H.edgeIdeal k ^ (q + 1) := fun hmem ↦ by
    have hle := triangles_matching_le_sum ((mem_edgeIdeal_pow_iff_le_matchingNumber H (q + 1) a₀).mp
      hmem)
    have hrhs : (∑ c : Fin q, (∑ j : Fin 3, a₀ (c, j)) / 2) = q := by simp [ha₀_apply]
    omega
  have ha₀_mul : ∀ w : Fin q × Fin 3,
      monomial (a₀ + Finsupp.single w 1) (1 : k) ∈ H.edgeIdeal k ^ (q + 1) := fun ⟨c₀, j₀⟩ ↦ by
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    obtain ⟨j₁, j₂, hj₀₁, hj₀₂, hj₁₂⟩ :
        ∃ j₁ j₂ : Fin 3, j₀ ≠ j₁ ∧ j₀ ≠ j₂ ∧ j₁ ≠ j₂ := by
      fin_cases j₀ <;> first | exact ⟨1, 2, by decide, by decide, by decide⟩ |
        exact ⟨0, 2, by decide, by decide, by decide⟩ |
        exact ⟨0, 1, by decide, by decide, by decide⟩
    let skip : Fin q' → Fin (q' + 1) := fun i ↦
      if i.1 < c₀.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
    have hskip_inj : Function.Injective skip := fun i₁ i₂ h ↦ by
      dsimp only [skip] at h; split_ifs at h <;> exact Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)
    have hskip_ne : ∀ i, skip i ≠ c₀ := fun i h ↦ by
      dsimp only [skip] at h; split_ifs at h <;> exact absurd (congrArg Fin.val h) (by dsimp; omega)
    let u₀ : Fin (q' + 1 + 1) → Fin (q' + 1) × Fin 3 := Fin.cases (c₀, j₀)
      (Fin.cases (c₀, j₀) fun i ↦ (skip i, 0))
    let v₀ : Fin (q' + 1 + 1) → Fin (q' + 1) × Fin 3 := Fin.cases (c₀, j₁)
      (Fin.cases (c₀, j₂) fun i ↦ (skip i, 1))
    refine prod_edges_mem_edgeIdeal_pow u₀ v₀ (fun i ↦ ?_) fun ⟨c, j⟩ ↦ ?_
    · cases i using Fin.cases with
      | zero => exact ⟨rfl, hj₀₁⟩
      | succ i =>
        cases i using Fin.cases with
        | zero => exact ⟨rfl, hj₀₂⟩
        | succ _ => exact ⟨rfl, by simp [u₀, v₀]⟩
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h0_eq : (if u₀ 0 = (c, j) then 1 else 0) + (if v₀ 0 = (c, j) then 1 else 0) =
          (if (c₀, j₀) = (c, j) then 1 else 0) + (if (c₀, j₁) = (c, j) then 1 else 0) := rfl
      have h1_eq : (if u₀ (Fin.succ 0) = (c, j) then 1 else 0) +
            (if v₀ (Fin.succ 0) = (c, j) then 1 else 0) =
          (if (c₀, j₀) = (c, j) then 1 else 0) + (if (c₀, j₂) = (c, j) then 1 else 0) := rfl
      have htail_eq : (∑ i : Fin q',
          ((if u₀ i.succ.succ = (c, j) then 1 else 0) +
           (if v₀ i.succ.succ = (c, j) then 1 else 0))) =
          ∑ i : Fin q',
            ((if (skip i, (0 : Fin 3)) = (c, j) then 1 else 0) +
             (if (skip i, (1 : Fin 3)) = (c, j) then 1 else 0)) :=
        Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [h0_eq, h1_eq, htail_eq, Finsupp.add_apply, ha₀_apply]
      clear h0_eq h1_eq htail_eq
      have hrest : (∑ i : Fin q',
          ((if (skip i, (0 : Fin 3)) = (c, j) then 1 else 0) +
           (if (skip i, (1 : Fin 3)) = (c, j) then 1 else 0))) ≤ if c = c₀ then 0 else 1 := by
        by_cases hcc : c = c₀
        · subst hcc; rw [ite_eq_left rfl]
          exact Nat.le_of_eq (Finset.sum_eq_zero fun i _ ↦ by
            simp [show skip i ≠ c from hskip_ne i])
        · rw [ite_eq_right hcc]
          exact sum_ite_add_le_one_of_disj (fun i ↦ (skip i, (0 : Fin 3)) = (c, j))
            (fun i ↦ (skip i, (1 : Fin 3)) = (c, j))
            (fun _ _ h1 h2 ↦ hskip_inj ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm))
            (fun _ _ h1 h2 ↦ hskip_inj ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm))
            (fun _ _ ⟨h1, h2⟩ ↦ by
              have h01 := (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm
              dsimp only at h01
              exact absurd h01 (by decide))
      by_cases hcc : c = c₀
      · subst hcc
        have hrest0 : (∑ i : Fin q',
            ((if (skip i, (0 : Fin 3)) = (c, j) then 1 else 0) +
             (if (skip i, (1 : Fin 3)) = (c, j) then 1 else 0))) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [hskip_ne i]
        rw [hrest0]
        by_cases hjj : j = j₀
        · subst hjj; simp [Ne.symm hj₀₁, Ne.symm hj₀₂]
        · by_cases hj1 : j = j₁
          · subst hj1; simp [hj₀₁, Ne.symm hj₁₂]
          · by_cases hj2 : j = j₂
            · subst hj2; simp [hj₀₂, hj₁₂]
            · simp [Ne.symm hjj, Ne.symm hj1, Ne.symm hj2]
      · have hc0j : ∀ j', ((c₀, j') = (c, j)) ↔ False := fun _ ↦
          iff_false_intro (fun h ↦ hcc (congrArg Prod.fst h).symm)
        have hsing : (Finsupp.single (c₀, j₀) (1 : ℕ)) (c, j) = 0 :=
          Finsupp.single_eq_of_ne (fun h ↦ hcc (congrArg Prod.fst h))
        simp only [hc0j, ↓reduceIte, hsing, add_zero]
        rw [ite_eq_right hcc] at hrest
        omega
  have hass := mem_associatedPrimes_of_colon_eq
    (colon_monomial_eq_idealOfVars ((isMonomialIdeal_edgeIdeal (R := k) H).pow (q + 1))
      ha₀_not ha₀_mul)
  exact ⟨ordinaryMaximalIndex_le (by omega) hass, q + 1, by omega, hass⟩

private lemma triangles_ordinary_lower {k : Type*} [Field k] {q : ℕ} :
    ∀ s : ℕ, 1 ≤ s → idealOfVars (Fin q × Fin 3) k ∈
      associatedPrimes (MvPolynomial (Fin q × Fin 3) k)
        (MvPolynomial (Fin q × Fin 3) k ⧸ (disjointTriangles q).edgeIdeal k ^ s) →
    q + 1 ≤ s := by
  let H := disjointTriangles q
  intro s hs hass
  obtain ⟨a, -, hcol⟩ :=
    ((isMonomialIdeal_edgeIdeal (R := k) H).pow s).isAssociatedPrime_idealOfVars_iff.mp hass
  have ha_not := monomial_notMem_of_colon_eq hcol
  have ha_mul := mul_X_mem_of_colon_eq hcol
  have htri_edge : ∀ c : Fin q, ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ 1 ≤ a (c, j₁) ∧ 1 ≤ a (c, j₂) := by
    intro c; by_contra! hno
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 3, ∀ j : Fin 3, j ≠ j₀ → a (c, j) = 0 := by
      by_cases h0 : 1 ≤ a (c, 0)
      · exact ⟨0, fun j hj ↦ by have := hno 0 j hj.symm h0; omega⟩
      · by_cases h1 : 1 ≤ a (c, 1)
        · exact ⟨1, fun j hj ↦ by have := hno 1 j hj.symm h1; fin_cases j <;> simp_all⟩
        · exact ⟨2, fun j hj ↦ by fin_cases j <;> simp_all⟩
    have hno_adj : ∀ u, H.Adj (c, j₀) u → a u = 0 := fun ⟨c', j'⟩ ⟨hc, hj⟩ ↦ by
      dsimp at hc hj; subst hc; exact hj₀ j' (Ne.symm hj)
    exact ha_not ((mem_edgeIdeal_pow_iff_le_matchingNumber H s a).mpr
      (le_matchingNumber_of_add_single_isolated hno_adj
        ((mem_edgeIdeal_pow_iff_le_matchingNumber H s _).mp (ha_mul (c, j₀)))))
  choose j₁ j₂ hj₁₂ ha₁ ha₂ using htri_edge
  have hmem_q : monomial a (1 : k) ∈ H.edgeIdeal k ^ q := by
    refine prod_edges_mem_edgeIdeal_pow (fun c ↦ (c, j₁ c)) (fun c ↦ (c, j₂ c))
      (fun c ↦ ⟨rfl, hj₁₂ c⟩) fun ⟨c, j⟩ ↦ ?_
    rw [Finset.sum_eq_single c (fun c' _ hc' ↦ by simp [Prod.mk.injEq, hc'])
      (fun h ↦ False.elim (h (Finset.mem_univ c)))]
    by_cases h1 : j₁ c = j <;> by_cases h2 : j₂ c = j
    · exact False.elim (hj₁₂ c (h1.trans h2.symm))
    · simp only [Prod.mk.injEq, true_and, h1, h2, ↓reduceIte]; simpa [h1] using ha₁ c
    · simp only [Prod.mk.injEq, true_and, h1, h2, ↓reduceIte]; simpa [h2] using ha₂ c
    · simp only [Prod.mk.injEq, true_and, h1, h2, ↓reduceIte]; exact Nat.zero_le _
  by_contra! hlt
  exact ha_not (Ideal.pow_le_pow_right (by omega : s ≤ q) hmem_q)

private lemma triangles_hall_iff {q : ℕ} (a : Fin q × Fin 3 →₀ ℕ) :
    (∀ U : Set (Fin q × Fin 3), U.Nonempty → (disjointTriangles q).IsIndepSet U →
      subsetDegree a U + 1 ≤ subsetDegree a ((disjointTriangles q).setNeighborSet U)) ↔
      ∀ (c : Fin q) (j : Fin 3), 2 * a (c, j) + 1 ≤ ∑ j' : Fin 3, a (c, j') := by
  classical
  let H := disjointTriangles q
  constructor
  · intro hHall c j
    have h := hHall {(c, j)} (Set.singleton_nonempty _) (by simp)
    have hN : H.setNeighborSet {(c, j)} =
        ((Finset.univ.erase j).image fun j' ↦ (c, j') : Finset (Fin q × Fin 3)) := by
      ext ⟨c', j'⟩; simp [H, eq_comm, and_comm]
    rw [subsetDegree_singleton, hN, subsetDegree_coe,
      Finset.sum_image (fun _ _ _ _ heq ↦ congrArg Prod.snd heq)] at h
    have hsum := Finset.sum_erase_add Finset.univ (fun j' ↦ a (c, j')) (Finset.mem_univ j)
    omega
  · intro htri U hUne hUind
    rw [subsetDegree_eq_sum, subsetDegree_eq_sum]
    let S : Fin q → Finset (Fin 3) := fun c ↦ Finset.univ.filter fun j ↦ (c, j) ∈ U
    let N : Fin q → Finset (Fin 3) := fun c ↦
      Finset.univ.filter fun j ↦ (c, j) ∈ H.setNeighborSet U
    have hsum_split : ∀ (X : Set (Fin q × Fin 3)) [DecidablePred (· ∈ X)],
        (∑ x ∈ Finset.univ.filter (· ∈ X), a x) =
          ∑ c : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (c, j) ∈ X), a (c, j) :=
      fun X _ ↦ by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun c _ ↦ (Finset.sum_filter _ _).symm
    have hSc_le1 : ∀ c : Fin q, (S c).card ≤ 1 := fun c ↦
      Finset.card_le_one.mpr fun j₁ h1 j₂ h2 ↦ by
        by_contra hne
        exact hUind (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          (by simp [hne]) ⟨rfl, hne⟩
    have hstep : ∀ c : Fin q, (S c).Nonempty →
        (∑ j ∈ S c, a (c, j)) + 1 ≤ ∑ j ∈ N c, a (c, j) := fun c ⟨j, hj⟩ ↦ by
      have hSc : S c = {j} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hj, fun j' hj' ↦
        Finset.card_le_one.mp (hSc_le1 c) j' hj' j hj⟩
      have hNc : Finset.univ.erase j ⊆ N c := fun j' hj' ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ j', (H.mem_setNeighborSet U (c, j')).mpr
          ⟨(c, j), (Finset.mem_filter.mp hj).2, ⟨rfl, (Finset.mem_erase.mp hj').1.symm⟩⟩⟩
      rw [hSc, Finset.sum_singleton]
      have hsub := Finset.sum_le_sum_of_subset (f := fun j' ↦ a (c, j')) hNc
      have hsum := Finset.sum_erase_add Finset.univ (fun j' ↦ a (c, j')) (Finset.mem_univ j)
      have h := htri c j; omega
    obtain ⟨⟨c₀, j₀⟩, hc₀⟩ := hUne
    have hsplit : ∀ F : Fin q → ℕ,
        ∑ c : Fin q, F c = F c₀ + ∑ c ∈ Finset.univ.erase c₀, F c := fun F ↦
      (Finset.add_sum_erase Finset.univ F (Finset.mem_univ c₀)).symm
    have hrest : ∑ c ∈ Finset.univ.erase c₀, ∑ j ∈ S c, a (c, j) ≤
        ∑ c ∈ Finset.univ.erase c₀, ∑ j ∈ N c, a (c, j) := Finset.sum_le_sum fun c _ ↦ by
      by_cases hne : (S c).Nonempty
      · exact Nat.le_of_succ_le (hstep c hne)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact Nat.zero_le _
    rw [hsum_split U, hsum_split (H.setNeighborSet U),
      hsplit (fun c ↦ ∑ j ∈ S c, a (c, j)), hsplit (fun c ↦ ∑ j ∈ N c, a (c, j))]
    have h0 := hstep c₀ ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hc₀⟩⟩
    omega

private lemma triangles_integral_upper {k : Type*} [Field k] {q : ℕ} (hq : 1 ≤ q) :
    let target := if Odd q then (3 * q + 1) / 2 else (3 * q + 4) / 2
    integralMaximalIndex (k := k) (disjointTriangles q) ≤ target ∧
      ∃ s : ℕ, 1 ≤ s ∧ idealOfVars (Fin q × Fin 3) k ∈
        associatedPrimes (MvPolynomial (Fin q × Fin 3) k)
          (MvPolynomial (Fin q × Fin 3) k ⧸
            ((disjointTriangles q).edgeIdeal k ^ s).integralClosureIdeal) := by
  classical
  have : Nonempty (Fin q × Fin 3) := ⟨(⟨0, by omega⟩, 0)⟩
  let H := disjointTriangles q
  let c0 : Fin q := ⟨0, by omega⟩
  let s₀ : ℕ := if Odd q then (3 * q + 1) / 2 else (3 * q + 4) / 2
  have hs₀_pos : 1 ≤ s₀ := by dsimp only [s₀]; split_ifs <;> omega
  let a : Fin q × Fin 3 →₀ ℕ :=
    if Odd q then ∑ p : Fin q × Fin 3, Finsupp.single p 1
    else (∑ p : Fin q × Fin 3, Finsupp.single p 1) + ∑ j : Fin 3, Finsupp.single (c0, j) 1
  have ha_val : ∀ (c : Fin q) (j : Fin 3),
      a (c, j) = if Odd q then 1 else if c = c0 then 2 else 1 := fun c j ↦ by
    have h1 : ∀ p : Fin q × Fin 3,
        (∑ x : Fin q × Fin 3, (Finsupp.single x 1 : Fin q × Fin 3 →₀ ℕ)) p = 1 := fun p ↦ by
      rw [finsupp_sum_apply_eq, Finset.sum_eq_single p (fun _ _ hxp ↦ by simp [hxp]) (by simp)]
      simp
    have h2 : (∑ j' : Fin 3, (Finsupp.single (c0, j') 1 : Fin q × Fin 3 →₀ ℕ)) (c, j) =
        if c = c0 then 1 else 0 := by
      rw [finsupp_sum_apply_eq]
      by_cases hc : c = c0
      · subst hc; rw [ite_eq_left rfl, Finset.sum_eq_single j (fun _ _ hj' ↦ by simp [hj'])
          (by simp)]; simp
      · rw [ite_eq_right hc]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hc]
    dsimp only [a]; by_cases hodd : Odd q
    · rw [ite_eq_left hodd, ite_eq_left hodd]; exact h1 (c, j)
    · rw [ite_eq_right hodd, ite_eq_right hodd, Finsupp.add_apply, h1 (c, j), h2]
      split_ifs <;> omega
  have hdeg : a.degree + 1 = 2 * s₀ := by
    rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type]
    by_cases hodd : Odd q
    · have hsum : (∑ c : Fin q, ∑ j : Fin 3, a (c, j)) = 3 * q := by
        simp [ha_val, hodd, mul_comm]
      obtain ⟨m, rfl⟩ := hodd
      have hs0 : s₀ = 3 * m + 2 := by dsimp only [s₀]; rw [ite_eq_left ⟨m, rfl⟩]; omega
      rw [hsum, hs0]; omega
    · obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hodd
      have hsplit : (∑ c : Fin (m + m), ∑ j : Fin 3, a (c, j)) =
          (∑ j : Fin 3, a (c0, j)) + ∑ c ∈ Finset.univ.erase c0, ∑ j : Fin 3, a (c, j) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _)).symm
      have hc0 : (∑ j : Fin 3, a (c0, j)) = 6 := by simp [ha_val, hodd]
      have hrest : (∑ c ∈ Finset.univ.erase c0, ∑ j : Fin 3, a (c, j)) = 3 * (m + m - 1) := by
        have hcongr : ∑ c ∈ Finset.univ.erase c0, ∑ j : Fin 3, a (c, j) =
            ∑ _c ∈ Finset.univ.erase c0, 3 :=
          Finset.sum_congr rfl fun c hc ↦ by simp [ha_val, hodd, (Finset.mem_erase.mp hc).1]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
      have hs0 : s₀ = 3 * m + 2 := by dsimp only [s₀]; rw [ite_eq_right hodd]; omega
      rw [hsplit, hc0, hrest, hs0]; omega
  have hcol : (H.edgeIdeal k ^ s₀).integralClosureIdeal.colon
      ({monomial a (1 : k)} : Set (MvPolynomial (Fin q × Fin 3) k)) =
      idealOfVars (Fin q × Fin 3) k := by
    rw [lem_capacity]
    refine ⟨hdeg, (triangles_hall_iff a).mpr fun c j ↦ ?_⟩
    by_cases hodd : Odd q <;> by_cases hc : c = c0 <;> simp [ha_val, hodd, hc]
  have hass := mem_associatedPrimes_of_colon_eq hcol
  exact ⟨integralMaximalIndex_le hs₀_pos hass, s₀, hs₀_pos, hass⟩

private lemma triangles_integral_lower {k : Type*} [Field k] {q : ℕ} (hq : 1 ≤ q) :
    ∀ s : ℕ, 1 ≤ s → idealOfVars (Fin q × Fin 3) k ∈
      associatedPrimes (MvPolynomial (Fin q × Fin 3) k)
        (MvPolynomial (Fin q × Fin 3) k ⧸
          ((disjointTriangles q).edgeIdeal k ^ s).integralClosureIdeal) →
    (if Odd q then (3 * q + 1) / 2 else (3 * q + 4) / 2) ≤ s := by
  have : Nonempty (Fin q × Fin 3) := ⟨(⟨0, by omega⟩, 0)⟩
  let H := disjointTriangles q
  intro s hs hass
  have hmon := (isMonomialIdeal_edgeIdeal (R := k) H).isMonomialIdeal_integralClosureIdeal_pow s
  obtain ⟨a, -, hcol⟩ := hmon.isAssociatedPrime_idealOfVars_iff.mp hass
  obtain ⟨hdeg, hHall⟩ := (lem_capacity (G := H)).mp hcol
  have htri := (triangles_hall_iff a).mp hHall
  have ha_pos : ∀ (c : Fin q) (j : Fin 3), 1 ≤ a (c, j) := fun c j ↦ by
    have h0 := htri c 0; have h1 := htri c 1; have h2 := htri c 2
    rw [Fin.sum_univ_three] at h0 h1 h2
    have hall : 1 ≤ a (c, 0) ∧ 1 ≤ a (c, 1) ∧ 1 ≤ a (c, 2) := by omega
    fin_cases j <;> tauto
  have hsum_ge3 : ∀ c : Fin q, 3 ≤ ∑ j : Fin 3, a (c, j) := fun c ↦ by
    rw [Fin.sum_univ_three]
    have h0 := ha_pos c 0; have h1 := ha_pos c 1; have h2 := ha_pos c 2; omega
  have hsum_ne4 : ∀ c : Fin q, ∑ j : Fin 3, a (c, j) ≠ 4 := fun c h4 ↦ by
    have h0 := htri c 0; have h1 := htri c 1; have h2 := htri c 2
    rw [h4] at h0 h1 h2; rw [Fin.sum_univ_three] at h4; omega
  have hdeg_ge : 3 * q ≤ a.degree := by
    rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type]
    calc 3 * q = ∑ _c : Fin q, 3 := by simp [mul_comm]
      _ ≤ ∑ c : Fin q, ∑ j : Fin 3, a (c, j) := Finset.sum_le_sum fun c _ ↦ hsum_ge3 c
  by_cases hodd : Odd q
  · rw [ite_eq_left hodd]; obtain ⟨m, rfl⟩ := hodd; omega
  · rw [ite_eq_right hodd]
    obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hodd
    have hdeg_ne : a.degree ≠ 3 * (m + m) + 1 := fun heq ↦ by
      rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type] at heq
      have hdiff : ∑ c : Fin (m + m), ((∑ j : Fin 3, a (c, j)) - 3) = 1 := by
        have h1 : ∑ c : Fin (m + m), ((∑ j : Fin 3, a (c, j)) - 3 + 3) =
            ∑ c : Fin (m + m), ∑ j : Fin 3, a (c, j) :=
          Finset.sum_congr rfl fun c _ ↦ Nat.sub_add_cancel (hsum_ge3 c)
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, heq] at h1; omega
      have hex : ∃ c₀ : Fin (m + m), (∑ j : Fin 3, a (c₀, j)) - 3 ≠ 0 := by
        by_contra! hall
        have h0 := Finset.sum_eq_zero fun c (_ : c ∈ Finset.univ) ↦ hall c
        omega
      obtain ⟨c₀, hc₀⟩ := hex
      have hc₀_le1 : (∑ j : Fin 3, a (c₀, j)) - 3 ≤ 1 :=
        hdiff ▸ Finset.single_le_sum (f := fun c ↦ (∑ j : Fin 3, a (c, j)) - 3)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c₀)
      exact hsum_ne4 c₀ (by omega)
    omega

/-- **Exact maximal-ideal indices of disjoint triangles**:
for `q ≥ 1`, `ordinaryMaximalIndex (disjointTriangles q) = q + 1` and
`integralMaximalIndex (disjointTriangles q) = (3q + 1)/2` if `Odd q`, `(3q + 4)/2` otherwise. -/
theorem lem_triangles_indices {k : Type*} [Field k] {q : ℕ} (hq : 1 ≤ q) :
    ordinaryMaximalIndex (k := k) (disjointTriangles q) = q + 1 ∧
      integralMaximalIndex (k := k) (disjointTriangles q) =
        if Odd q then (3 * q + 1) / 2 else (3 * q + 4) / 2 := by
  obtain ⟨hord_le, s1, hs1, h1⟩ := triangles_ordinary_upper (k := k) hq
  obtain ⟨hint_le, s2, hs2, h2⟩ := triangles_integral_upper (k := k) hq
  exact ⟨le_antisymm hord_le (le_ordinaryMaximalIndex ⟨s1, hs1, h1⟩ triangles_ordinary_lower),
    le_antisymm hint_le (le_integralMaximalIndex ⟨s2, hs2, h2⟩ (triangles_integral_lower hq))⟩

/-- **Arbitrary reverse index gap**:
for every `r ≥ 1`, there exists a finite simple graph `G` such that
`integralMaximalIndex (k := k) G = ordinaryMaximalIndex (k := k) G + r`. -/
theorem thm_reverse_counterexample {k : Type*} [Field k] {r : ℕ} (hr : 1 ≤ r) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      integralMaximalIndex (k := k) G = ordinaryMaximalIndex (k := k) G + r := by
  let q := 2 * r + 1
  obtain ⟨H, ⟨iso⟩⟩ := exists_graph_fin_of_iso (disjointTriangles q)
  refine ⟨_, H, ?_⟩
  have hint_eq : integralMaximalIndex (k := k) (disjointTriangles q) =
      integralMaximalIndex (k := k) H := by
    rw [integralMaximalIndex_def, integralMaximalIndex_def]; congr 1; ext t
    exact and_congr_right fun _ ↦
      idealOfVars_mem_associatedPrimes_integralClosure_pow_iff_of_iso iso t
  have hord_eq : ordinaryMaximalIndex (k := k) (disjointTriangles q) =
      ordinaryMaximalIndex (k := k) H := by
    rw [ordinaryMaximalIndex_def, ordinaryMaximalIndex_def]; congr 1; ext t
    exact and_congr_right fun _ ↦ idealOfVars_mem_associatedPrimes_pow_iff_of_iso iso t
  obtain ⟨hord, hint⟩ := lem_triangles_indices (k := k) (q := q) (by omega)
  rw [← hint_eq, ← hord_eq, hord, hint, ite_eq_left ⟨r, rfl⟩]; omega

/-- **Reverse associated-prime noncontainment (`VnumberIntegralClosures.tex:630`)**:
for every `t ≥ 4`, there exists a finite simple graph `G` such that
`idealOfVars _ k ∈ Ass(S / I(G)^t)` while `idealOfVars _ k ∉ Ass(S / \overline{I(G)^t})`. -/
theorem thm_reverse_noncontainment {k : Type*} [Field k] {t : ℕ} (ht : 4 ≤ t) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      idealOfVars (Fin n) k ∈
          associatedPrimes (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k ⧸ G.edgeIdeal k ^ t) ∧
        idealOfVars (Fin n) k ∉ associatedPrimes (MvPolynomial (Fin n) k)
          (MvPolynomial (Fin n) k ⧸ (G.edgeIdeal k ^ t).integralClosureIdeal) := by
  let q := t - 1
  obtain ⟨H, ⟨iso⟩⟩ := exists_graph_fin_of_iso (disjointTriangles q)
  obtain ⟨hord, hint⟩ := lem_triangles_indices (k := k) (q := q) (by omega)
  refine ⟨_, H, ?_, ?_⟩
  · have hne : {s : ℕ | 1 ≤ s ∧ idealOfVars (Fin q × Fin 3) k ∈
        associatedPrimes (MvPolynomial (Fin q × Fin 3) k)
          (MvPolynomial (Fin q × Fin 3) k ⧸ (disjointTriangles q).edgeIdeal k ^ s)}.Nonempty := by
      obtain ⟨_, s1, hs1, h1⟩ := triangles_ordinary_upper (k := k) (q := q) (by omega)
      exact ⟨s1, hs1, h1⟩
    have hsInf := Nat.sInf_mem hne
    rw [← ordinaryMaximalIndex_def, hord, show q + 1 = t from by omega] at hsInf
    exact (idealOfVars_mem_associatedPrimes_pow_iff_of_iso iso t).mp hsInf.2
  · intro hmem
    have hle := integralMaximalIndex_le (by omega : 1 ≤ t)
      ((idealOfVars_mem_associatedPrimes_integralClosure_pow_iff_of_iso iso t).mpr hmem)
    rw [hint] at hle; split_ifs at hle <;> omega

end DisjointTriangles

end Papers.arxiv_2610_31901

end
