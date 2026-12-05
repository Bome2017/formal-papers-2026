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

public import Papers.arxiv_2610_31901.Defs

import Mathlib.Algebra.BigOperators.Finprod

/-!
# Arbitrarily Larger Integral-Closure v-Numbers (`arXiv:2610.31901`)

This module provides graph-isomorphism invariance of `vNumber` on powers of edge ideals and their
integral closures, monomial edge-product membership characterizations, and formalizes the family
`G_{t,r}` (`t ≥ 3`, `r ≥ 1`) witnessing arbitrarily large positive gap
`v(\overline{I(G)^t}) - v(I(G)^t) ≥ r - 1` from Section 4 of Chau–Hà–Vu
(*Associated primes and v-numbers of integral closures of powers of edge ideals*,
`arXiv:2610.31901`).

## Main declarations

- `vNumber_edgeIdeal_pow_eq_of_iso`: graph isomorphism invariance of `vNumber (G.edgeIdeal k ^ t)`
  and `vNumber (G.edgeIdeal k ^ t).integralClosureIdeal`.
- `mem_edgeIdeal_pow_iff_exists_edges`, `finset_edges_mem_pow`, `prod_edges_mem_edgeIdeal_pow`:
  combinatorial edge-product membership helpers for `G.edgeIdeal R ^ t`.
- `thm_integral_larger_arbitrarily`: for any `t ≥ 3` and `r ≥ 1`, there exists a finite simple
  graph `G` with `vNumber (G.edgeIdeal k ^ t) + (r - 1) ≤
  vNumber (G.edgeIdeal k ^ t).integralClosureIdeal`.

## Source correspondence

Formalizes Section 4 (`VnumberIntegralClosures.tex:707-737`) of
`VnumberIntegralClosures.tex` (`arXiv:2610.31901`):
- Arbitrarily larger integral-closure `v`-number theorem (`707-737`):
  `thm_integral_larger_arbitrarily`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_31901

open MvPolynomial SimpleGraph

/-! ### 1. Graph Isomorphism Invariance and Edge-Power Helpers -/

section VNumberIso

/-- Evaluation of a finite sum of `Finsupp` elements at a coordinate. -/
theorem finsupp_sum_apply_eq {α β M : Type*} [AddCommMonoid M] (s : Finset α)
    (f : α → β →₀ M) (x : β) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (Finsupp.lapply x : (β →₀ M) →ₗ[ℕ] M) f s

private lemma map_ringEquiv_colon_singleton {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R ≃+* S) (I : Ideal R) (f : R) :
    (I.map φ.toRingHom).colon {φ f} = (I.colon {f}).map φ.toRingHom := by
  ext s
  rw [Submodule.mem_colon_singleton, smul_eq_mul,
    Ideal.mem_map_iff_of_surjective φ.toRingHom φ.surjective,
    Ideal.mem_map_iff_of_surjective φ.toRingHom φ.surjective]
  constructor
  · rintro ⟨r, hr, hrs⟩
    refine ⟨φ.symm s, ?_, φ.apply_symm_apply s⟩
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    have hmul : φ (φ.symm s * f) = φ r := by
      calc φ (φ.symm s * f) = φ (φ.symm s) * φ f := map_mul φ (φ.symm s) f
        _ = s * φ f := by rw [φ.apply_symm_apply]
        _ = φ r := hrs.symm
    exact φ.injective hmul ▸ hr
  · rintro ⟨x, hx, rfl⟩
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx
    exact ⟨x * f, hx, map_mul φ x f⟩

private lemma map_symm_map_ideal_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R ≃+* S) (K : Ideal R) : (K.map φ.toRingHom).map φ.symm.toRingHom = K := by
  rw [Ideal.map_map]; have hid : φ.symm.toRingHom.comp φ.toRingHom = RingHom.id R := by ext1 x; simp
  rw [hid, Ideal.map_id]

private lemma localVNumber_map_renameEquiv {V W k : Type*} [CommRing k] (e : V ≃ W)
    (I P : Ideal (MvPolynomial V k)) :
    localVNumber (I.map (renameEquiv k e).toRingEquiv.toRingHom)
      (P.map (renameEquiv k e).toRingEquiv.toRingHom) = localVNumber I P := by
  let φ : MvPolynomial V k ≃+* MvPolynomial W k := (renameEquiv k e).toRingEquiv
  rw [localVNumber_def, localVNumber_def]; congr 1; ext d; constructor
  · rintro ⟨g, hg_hom, hg_col⟩
    refine ⟨φ.symm g, (IsHomogeneous.rename_isHomogeneous_iff e.symm.injective).mpr hg_hom, ?_⟩
    have h1 : (I.colon {φ.symm g}).map φ.toRingHom = P.map φ.toRingHom := by
      rw [← map_ringEquiv_colon_singleton φ I (φ.symm g), φ.apply_symm_apply g]; exact hg_col
    simpa only [map_symm_map_ideal_ringEquiv φ] using congrArg (Ideal.map φ.symm.toRingHom) h1
  · rintro ⟨f, hf_hom, hf_col⟩
    exact ⟨φ f, hf_hom.rename_isHomogeneous,
      (map_ringEquiv_colon_singleton φ I f).trans (hf_col ▸ rfl)⟩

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
       exact ⟨X (e.symm u) * X (e.symm v),
         ⟨e.symm u, e.symm v, e.symm.map_rel_iff.mpr huv, rfl⟩,
         by simp [map_mul, rename_X]⟩⟩

/-- Isomorphic finite graphs have equal `v`-numbers for `I(G)^t` and `\overline{I(G)^t}`. -/
theorem vNumber_edgeIdeal_pow_eq_of_iso {V W k : Type*} [Field k] [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (t : ℕ) :
    vNumber (G.edgeIdeal k ^ t) = vNumber (H.edgeIdeal k ^ t) ∧
      vNumber (G.edgeIdeal k ^ t).integralClosureIdeal =
        vNumber (H.edgeIdeal k ^ t).integralClosureIdeal := by
  let φ : MvPolynomial V k ≃+* MvPolynomial W k := (renameEquiv k e.toEquiv).toRingEquiv
  have hmap : ∀ K : Ideal (MvPolynomial V k), vNumber (K.map φ.toRingHom) = vNumber K := by
    intro K; rw [vNumber_def, vNumber_def]; congr 1; ext d
    simp only [Set.mem_image, ← Ideal.ideal_associatedPrimes_eq_quotient,
      Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_iff]
    constructor
    · rintro ⟨Q, ⟨hQ_prime, g, hg⟩, rfl⟩; let P := Q.comap φ.toRingHom
      have hPQ : P.map φ.toRingHom = Q := Ideal.map_comap_of_surjective _ φ.surjective Q
      refine ⟨P, ⟨hQ_prime.comap _, φ.symm g, ?_⟩, ?_⟩
      · have h1 : (K.colon {φ.symm g}).map φ.toRingHom = Q := by
          rw [← map_ringEquiv_colon_singleton φ K (φ.symm g), φ.apply_symm_apply g]; exact hg.symm
        have h2 := congrArg (Ideal.map φ.symm.toRingHom) h1
        rw [map_symm_map_ideal_ringEquiv φ] at h2
        have hQeq : Q.map φ.symm.toRingHom = P := by
          ext r; dsimp only [P]
          rw [Ideal.mem_map_iff_of_surjective φ.symm.toRingHom φ.symm.surjective, Ideal.mem_comap]
          exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hr ↦ ⟨φ r, hr, by simp⟩⟩
        exact (h2.trans hQeq).symm
      · rw [← localVNumber_map_renameEquiv e.toEquiv K P, hPQ]
    · rintro ⟨P, ⟨hP_prime, f, hf⟩, rfl⟩
      refine ⟨P.map φ.toRingHom, ⟨(Ideal.comap_symm φ).symm ▸ hP_prime.comap _, φ f, ?_⟩,
        localVNumber_map_renameEquiv e.toEquiv K P⟩
      exact ((map_ringEquiv_colon_singleton φ K f).trans (hf ▸ rfl)).symm
  have hI : (G.edgeIdeal k).map φ.toRingHom = H.edgeIdeal k :=
    map_renameEquiv_edgeIdeal e
  have hIt : (G.edgeIdeal k ^ t).map φ.toRingHom = H.edgeIdeal k ^ t := by rw [Ideal.map_pow, hI]
  have hJ : (G.edgeIdeal k ^ t).integralClosureIdeal.map φ.toRingHom =
      (H.edgeIdeal k ^ t).integralClosureIdeal :=
    (Ideal.integralClosureIdeal_map φ (G.edgeIdeal k ^ t)).symm.trans
      (congrArg Ideal.integralClosureIdeal hIt)
  exact ⟨(hmap (G.edgeIdeal k ^ t)).symm.trans (hIt ▸ rfl),
    (hmap (G.edgeIdeal k ^ t).integralClosureIdeal).symm.trans (hJ ▸ rfl)⟩

/-- Monomial membership in `G.edgeIdeal R ^ t` in terms of `t` edges whose sum is at most `a`. -/
theorem mem_edgeIdeal_pow_iff_exists_edges {V R : Type*} [CommSemiring R] [Nontrivial R]
    {G : SimpleGraph V} {t : ℕ} {a : V →₀ ℕ} :
    monomial a (1 : R) ∈ G.edgeIdeal R ^ t ↔
      ∃ (u v : Fin t → V), (∀ i, G.Adj (u i) (v i)) ∧
        (∑ i, (Finsupp.single (u i) (1 : ℕ) + Finsupp.single (v i) 1)) ≤ a := by
  classical
  have hI : IsMonomialIdeal (G.edgeIdeal R) := isMonomialIdeal_edgeIdeal G
  rw [← mem_monomialUpperSet_iff, hI.mem_monomialUpperSet_pow_iff]
  constructor
  · rintro ⟨f, hf, hfle⟩
    have hex : ∀ i, ∃ uv : V × V,
        G.Adj uv.1 uv.2 ∧ Finsupp.single uv.1 1 + Finsupp.single uv.2 1 ≤ f i := fun i ↦ by
      have hm : monomial (f i) (1 : R) ∈ G.edgeIdeal R := mem_monomialUpperSet_iff.mp (hf i)
      have hnot := (mem_edgeIdeal_iff.mp hm) (f i)
        (mem_support_iff.mpr (by rw [MvPolynomial.coeff_monomial]; simp))
      simp only [isIndepSet_iff, Set.Pairwise, Finset.mem_coe, Finsupp.mem_support_iff] at hnot
      push Not at hnot; obtain ⟨u, hu, v, hv, hne, hadj⟩ := hnot
      refine ⟨(u, v), hadj, fun x ↦ ?_⟩
      rw [Finsupp.add_apply]; by_cases hxu : x = u
      · subst hxu; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero]; omega
      · by_cases hxv : x = v
        · subst hxv; rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_same, zero_add]
          omega
        · rw [Finsupp.single_eq_of_ne hxu, Finsupp.single_eq_of_ne hxv]; exact Nat.zero_le _
    choose uv huv_adj huv_le using hex
    exact ⟨fun i ↦ (uv i).1, fun i ↦ (uv i).2, huv_adj,
      (Finset.sum_le_sum fun i _ ↦ huv_le i).trans hfle⟩
  · rintro ⟨u, v, hadj, hle⟩
    refine ⟨fun i ↦ Finsupp.single (u i) 1 + Finsupp.single (v i) 1, fun i ↦ ?_, hle⟩
    rw [mem_monomialUpperSet_iff]
    simpa [X, monomial_mul_monomial] using mul_X_mem_edgeIdeal_of_adj R (hadj i)

/-- A finset of edges of `G` produces a monomial in `G.edgeIdeal R ^ s.card`. -/
theorem finset_edges_mem_pow {V ι R : Type*} [CommSemiring R]
    {G : SimpleGraph V} (s : Finset ι) (e : ι → V × V) (hadj : ∀ i ∈ s, G.Adj (e i).1 (e i).2) :
    monomial (∑ i ∈ s, (Finsupp.single (e i).1 (1 : ℕ) + Finsupp.single (e i).2 1)) (1 : R) ∈
      G.edgeIdeal R ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ', ← one_mul (1 : R),
      ← monomial_mul_monomial]
    exact Ideal.mul_mem_mul
      (by simpa [X, monomial_mul_monomial] using
        mul_X_mem_edgeIdeal_of_adj R (hadj a (Finset.mem_insert_self a s)))
      (ih fun i hi ↦ hadj i (Finset.mem_insert_of_mem hi))

/-- A list of edges of `G` produces a monomial in `G.edgeIdeal R ^ L.length`. -/
theorem list_edges_mem_pow {V R : Type*} [CommSemiring R]
    {G : SimpleGraph V} (L : List (V × V)) (hadj : ∀ e ∈ L, G.Adj e.1 e.2) :
    monomial (L.map fun e ↦ Finsupp.single e.1 (1 : ℕ) + Finsupp.single e.2 1).sum (1 : R) ∈
      G.edgeIdeal R ^ L.length := by
  induction L with
  | nil => simp [Ideal.one_eq_top]
  | cons e L ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, pow_succ', ← one_mul (1 : R),
      ← monomial_mul_monomial]
    exact Ideal.mul_mem_mul
      (by simpa [X, monomial_mul_monomial] using
        mul_X_mem_edgeIdeal_of_adj R (hadj e List.mem_cons_self))
      (ih fun p hp ↦ hadj p (List.mem_cons_of_mem e hp))

/-- A `Fin m`-indexed family of edges of `G` whose coordinate multiplicity sums are bounded by `a`
gives `monomial a 1 ∈ G.edgeIdeal R ^ m`. -/
theorem prod_edges_mem_edgeIdeal_pow {V R : Type*} [DecidableEq V] [CommRing R]
    {G : SimpleGraph V} {m : ℕ} {a : V →₀ ℕ} (u v : Fin m → V) (hadj : ∀ i, G.Adj (u i) (v i))
    (hle : ∀ x : V,
      ∑ i : Fin m, ((if u i = x then 1 else 0) + (if v i = x then 1 else 0)) ≤ a x) :
    monomial a (1 : R) ∈ G.edgeIdeal R ^ m := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · rw [Subsingleton.elim (monomial a (1 : R)) 0]
    exact Ideal.zero_mem _
  · have hprod := finset_edges_mem_pow (R := R) (Finset.univ : Finset (Fin m))
      (fun i ↦ (u i, v i)) (fun i _ ↦ hadj i)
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

end VNumberIso

/-! ### 2. Arbitrarily Larger `v(\overline{I(G)^t})` (`t ≥ 3`) -/

section IntegralLargerArbitrarily

private def HtrAdj (r : ℕ) :
    (Fin 3 ⊕ (Fin 3 × Fin r × Fin 2)) → (Fin 3 ⊕ (Fin 3 × Fin r × Fin 2)) → Prop
  | .inl a₁, .inl a₂ => a₁ ≠ a₂
  | .inl a, .inr (a', _, _) => a = a'
  | .inr (a', _, _), .inl a => a = a'
  | .inr (a₁, i₁, b₁), .inr (a₂, i₂, b₂) => a₁ = a₂ ∧ i₁ = i₂ ∧ b₁ ≠ b₂

private def HtrGraph (t r : ℕ) :
    SimpleGraph (Fin (t - 1) × (Fin 3 ⊕ (Fin 3 × Fin r × Fin 2))) where
  Adj x y := x.1 = y.1 ∧ HtrAdj r x.2 y.2
  symm := ⟨fun x y ⟨hc, h⟩ ↦ ⟨hc.symm, by
    rcases x with ⟨_, a₁ | ⟨a₁, i₁, b₁⟩⟩ <;> rcases y with ⟨_, a₂ | ⟨a₂, i₂, b₂⟩⟩ <;>
      simp_all [HtrAdj, eq_comm]⟩⟩
  loopless := ⟨fun x ⟨_, h⟩ ↦ by rcases x with ⟨_, a | ⟨a, i, b⟩⟩ <;> simp [HtrAdj] at h⟩

private noncomputable def htrAlpha (t r : ℕ) :
    Fin (t - 1) × (Fin 3 ⊕ (Fin 3 × Fin r × Fin 2)) →₀ ℕ :=
  ∑ p : Fin (t - 1) × Fin 3, Finsupp.single (p.1, .inl p.2) 1

private lemma htrAlpha_apply (t r : ℕ) (c : Fin (t - 1)) (a : Fin 3) :
    htrAlpha t r (c, .inl a) = 1 ∧ ∀ i b, htrAlpha t r (c, .inr (a, i, b)) = 0 := by
  classical
  refine ⟨?_, fun i b ↦ ?_⟩ <;> dsimp only [htrAlpha] <;> rw [finsupp_sum_apply_eq]
  · rw [Finset.sum_eq_single (c, a)]
    · simp
    · intro q _ hq
      apply Finsupp.single_eq_of_ne
      intro h
      exact hq (Prod.ext (congrArg Prod.fst h).symm (Sum.inl.inj (congrArg Prod.snd h)).symm)
    · simp
  · exact Finset.sum_eq_zero fun q _ ↦ Finsupp.single_eq_of_ne (by simp)

private lemma htr_base_nonmem {k : Type*} [Field k] {t : ℕ} (ht : 1 ≤ t) (r : ℕ) :
    monomial (htrAlpha t r) (1 : k) ∉ (HtrGraph t r).edgeIdeal k ^ t := by
  intro hmem; obtain ⟨u, v, hadj, hle⟩ := mem_edgeIdeal_pow_iff_exists_edges.mp hmem
  have h_inl : ∀ w : Fin t → Fin (t - 1) × (Fin 3 ⊕ (Fin 3 × Fin r × Fin 2)),
      (∀ i, w i = u i ∨ w i = v i) → ∀ i, ∃ c a, w i = (c, .inl a) := fun w hw i ↦ by
    rcases hwi : w i with ⟨c, a | ⟨a, idx, b⟩⟩
    · exact ⟨c, a, rfl⟩
    · exfalso
      have h1 : 1 ≤ ((∑ j : Fin t, (Finsupp.single (u j) (1 : ℕ) +
          Finsupp.single (v j) (1 : ℕ))) : _ →₀ ℕ) (w i) := by
        rw [finsupp_sum_apply_eq]
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
        rcases hw i with h | h <;> simp [h, Finsupp.single_apply]
      have := (h1.trans (hle (w i))).trans_eq (hwi ▸ (htrAlpha_apply t r c a).2 idx b); omega
  have hcard_lt : Fintype.card (Fin (t - 1)) < Fintype.card (Fin t) := by simp; omega
  obtain ⟨i₁, i₂, hne, hfst⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin t ↦ (u i).1) hcard_lt
  set c := (u i₁).1
  have h_two : ∀ i : Fin t, (u i).1 = c →
      ∑ a : Fin 3, ((Finsupp.single (u i) (1 : ℕ) + Finsupp.single (v i) 1) : _ →₀ ℕ)
        (c, .inl a) = 2 := by
    intro i hic
    obtain ⟨c₁, a₁, ha₁⟩ := h_inl u (fun _ ↦ .inl rfl) i
    obtain ⟨c₂, a₂, ha₂⟩ := h_inl v (fun _ ↦ .inr rfl) i
    have hc₁ : c₁ = c := (congrArg Prod.fst ha₁).symm.trans hic
    have hc₂ : c₂ = c := (congrArg Prod.fst ha₂).symm.trans ((hadj i).1.symm.trans hic)
    subst hc₁ hc₂; simp only [ha₁, ha₂, Finsupp.add_apply, Finsupp.single_apply,
      Finset.sum_add_distrib]
    simp
  have hc_sum : 4 ≤ ∑ a : Fin 3, htrAlpha t r (c, .inl a) :=
    calc 4 = 2 + 2 := rfl
      _ = ∑ a : Fin 3, (((Finsupp.single (u i₁) (1 : ℕ) + Finsupp.single (v i₁) 1) : _ →₀ ℕ)
            (c, .inl a) + ((Finsupp.single (u i₂) (1 : ℕ) + Finsupp.single (v i₂) 1) : _ →₀ ℕ)
            (c, .inl a)) := by rw [Finset.sum_add_distrib, h_two i₁ rfl, h_two i₂ hfst.symm]
      _ ≤ ∑ a : Fin 3, ((∑ j : Fin t, (Finsupp.single (u j) (1 : ℕ) +
            Finsupp.single (v j) 1)) : _ →₀ ℕ) (c, .inl a) := Finset.sum_le_sum fun a _ ↦ by
          rw [finsupp_sum_apply_eq]
          exact Finset.add_le_sum
            (f := fun j ↦ ((Finsupp.single (u j) (1 : ℕ) + Finsupp.single (v j) 1) : _ →₀ ℕ)
              (c, .inl a))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₁) (Finset.mem_univ i₂) hne
      _ ≤ ∑ a : Fin 3, htrAlpha t r (c, .inl a) := Finset.sum_le_sum fun a _ ↦ hle (c, .inl a)
  have hsum3 : ∑ a : Fin 3, htrAlpha t r (c, .inl a) = 3 := by
    simp [fun a ↦ (htrAlpha_apply t r c a).1]
  omega

/-- For any fixed `t ≥ 3` and `r ≥ 1`, there exists a finite simple graph `G` such that
`vNumber (G.edgeIdeal k ^ t) + (r - 1) ≤ vNumber (G.edgeIdeal k ^ t).integralClosureIdeal`. -/
theorem thm_integral_larger_arbitrarily {k : Type*} [Field k] {t r : ℕ}
    (ht : 3 ≤ t) (hr : 1 ≤ r) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      vNumber (G.edgeIdeal k ^ t) + (r - 1) ≤
        vNumber (G.edgeIdeal k ^ t).integralClosureIdeal := by
  classical
  let V := Fin (t - 1) × (Fin 3 ⊕ (Fin 3 × Fin r × Fin 2))
  let G := HtrGraph t r; let I := G.edgeIdeal k; let J := (I ^ t).integralClosureIdeal
  let α₀ := htrAlpha t r
  have hα₀_deg : α₀.degree = 3 * (t - 1) := by
    rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp only [smul_eq_mul, mul_one]; rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
    have h1 : ∀ c, ∑ a : Fin 3, α₀ (c, .inl a) = 3 := fun c ↦ by
      simp [α₀, fun a ↦ (htrAlpha_apply t r c a).1]
    have h0 : ∀ c, ∑ x : Fin 3 × Fin r × Fin 2, α₀ (c, .inr x) = 0 := fun c ↦
      Finset.sum_eq_zero fun ⟨a, i, b⟩ _ ↦ (htrAlpha_apply t r c a).2 i b
    simp [h1, h0]; ring
  have hvI_le : vNumber (I ^ t) ≤ 3 * (t - 1) := by
    let Pmax : Ideal (MvPolynomial V k) := coordVarIdeal k Set.univ
    have hcol : (I ^ t).colon ({monomial α₀ (1 : k)} : Set (MvPolynomial V k)) = Pmax := by
      refine le_antisymm (fun f hf ↦ ?_) ?_
      · have hcolMon :=
          ((isMonomialIdeal_edgeIdeal (R := k) G).pow t).isMonomialIdeal_colon_singleton_monomial α₀
        rw [(isMonomialIdeal_coordVarIdeal k Set.univ).mem_iff]; intro β hβ
        have hβ_col := hcolMon.mem_iff.mp hf β hβ
        rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul] at hβ_col
        have hβ_ne : β ≠ 0 := by
          rintro rfl; rw [zero_add] at hβ_col; exact htr_base_nonmem (by omega) r hβ_col
        obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp hβ_ne
        rw [mem_coordVarIdeal_iff]; intro m hm
        rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hm
        subst hm; exact ⟨x, Set.mem_univ _, hx⟩
      · rw [show Pmax = coordVarIdeal k Set.univ from rfl, coordVarIdeal_def, Ideal.span_le]
        rintro _ ⟨x, -, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
          one_mul]
        let c := x.1; let s_oth := Finset.univ.erase c
        let e_oth : Fin (t - 1) → V × V := fun c' ↦ ((c', .inl 0), (c', .inl 1))
        have h_oth_mem := finset_edges_mem_pow (R := k) s_oth e_oth
          (fun c' _ ↦ show G.Adj (e_oth c').1 (e_oth c').2 from ⟨rfl, by simp [e_oth, HtrAdj]⟩)
        have hs_card : s_oth.card = t - 2 := by
          have := Finset.card_erase_of_mem (Finset.mem_univ c)
          simp only [Finset.card_univ, Fintype.card_fin] at this; omega
        let Lc : List (V × V) := match x.2 with
          | .inl a => [((c, .inl a), (c, .inl (a + 1))), ((c, .inl a), (c, .inl (a + 2)))]
          | .inr (a, _, _) => [(x, (c, .inl a)), ((c, .inl (a + 1)), (c, .inl (a + 2)))]
        have hLc_adj : ∀ e ∈ Lc, G.Adj e.1 e.2 := by
          intro e he; rcases hx2 : x.2 with a | ⟨a, i, b⟩ <;>
            simp only [Lc, hx2, List.mem_cons, List.not_mem_nil, or_false] at he
          · rcases he with rfl | rfl <;> exact ⟨rfl, by fin_cases a <;> simp [HtrAdj]⟩
          · rcases he with rfl | rfl
            · exact ⟨rfl, by rw [hx2]; simp [HtrAdj]⟩
            · exact ⟨rfl, by fin_cases a <;> simp [HtrAdj]⟩
        have hLc_len : Lc.length = 2 := by
          rcases hx2 : x.2 with a | ⟨a, i, b⟩ <;> simp [Lc, hx2]
        have hpow : I ^ t = I ^ Lc.length * I ^ s_oth.card := by
          rw [← pow_add, hLc_len, hs_card]; congr 1; omega
        have htot : monomial (((Lc.map fun e ↦ Finsupp.single e.1 (1 : ℕ) +
            Finsupp.single e.2 1).sum : V →₀ ℕ) + ∑ c' ∈ s_oth,
              (Finsupp.single (e_oth c').1 (1 : ℕ) + Finsupp.single (e_oth c').2 1)) (1 : k) ∈
            I ^ t := by
          rw [hpow, ← one_mul (1 : k), ← monomial_mul_monomial]
          exact Ideal.mul_mem_mul (list_edges_mem_pow Lc hLc_adj) h_oth_mem
        refine monomial_one_mem_of_le (fun w ↦ ?_) htot
        have list_sum_app : ∀ (L : List (V →₀ ℕ)) (z : V), L.sum z = (L.map (· z)).sum := by
          intro L z; induction L with | nil => simp | cons hd tl ih => simp [ih]
        rw [Finsupp.add_apply, list_sum_app, finsupp_sum_apply_eq]
        rcases w with ⟨cw, aw | ⟨aw, iw, bw⟩⟩
        · by_cases hcw : cw = c
          · subst hcw
            have h0 : (∑ c' ∈ s_oth, ((Finsupp.single (e_oth c').1 (1 : ℕ) +
                Finsupp.single (e_oth c').2 1 : V →₀ ℕ) (c, .inl aw))) = 0 :=
              Finset.sum_eq_zero fun c' hc' ↦ by
                have hne : c' ≠ c := Finset.ne_of_mem_erase hc'
                simp [e_oth, Finsupp.add_apply,
                  show (c', Sum.inl 0) ≠ (c, Sum.inl aw) from fun h ↦ hne (congrArg Prod.fst h),
                  show (c', Sum.inl 1) ≠ (c, Sum.inl aw) from fun h ↦ hne (congrArg Prod.fst h)]
            dsimp only [α₀]
            rw [h0, add_zero, Finsupp.add_apply, (htrAlpha_apply t r c aw).1]
            have hcongr : ∀ a b : Fin 3,
                ((c, (Sum.inl a : Fin 3 ⊕ (Fin 3 × Fin r × Fin 2))) = (c, Sum.inl b)) =
                  (a = b) := fun a b ↦
              propext ⟨fun h ↦ Sum.inl.inj (congrArg Prod.snd h), fun h ↦ by rw [h]⟩
            rcases hx2 : x.2 with ax | ⟨ax, ix, bx⟩
            · have hx_eq : x = (c, .inl ax) := Prod.ext rfl hx2
              simp only [Lc, hx_eq, List.map_cons, List.map_nil, List.sum_cons,
                List.sum_nil, add_zero, Finsupp.add_apply, Finsupp.single_apply, hcongr]
              have hdec : ∀ a b : Fin 3,
                  ((if a = b then 1 else 0) + (if a + 1 = b then 1 else 0)) +
                    ((if a = b then 1 else 0) + (if a + 2 = b then 1 else 0)) ≤
                      (if a = b then 1 else 0) + 1 := by
                decide
              exact hdec ax aw
            · have hne : x ≠ (c, Sum.inl aw) := fun h ↦ by
                have h2 := congrArg Prod.snd h; rw [hx2] at h2; cases h2
              simp only [Lc, hx2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                add_zero, Finsupp.add_apply, Finsupp.single_apply, hne, ↓reduceIte, hcongr]
              have hdec : ∀ a b : Fin 3,
                  (if a = b then 1 else 0) +
                    ((if a + 1 = b then 1 else 0) + if a + 2 = b then 1 else 0) ≤ 1 := by
                decide
              have := hdec ax aw; omega
          · have hc0 : ((Lc.map fun e ↦ Finsupp.single e.1 (1 : ℕ) +
                Finsupp.single e.2 1).map (· (cw, .inl aw))).sum = 0 := by
              rcases hx2 : x.2 with ax | ⟨ax, ix, bx⟩
              · have h1 : ((c, Sum.inl ax) : V) ≠ (cw, Sum.inl aw) :=
                  fun h ↦ hcw (congrArg Prod.fst h).symm
                have h2 : ((c, Sum.inl (ax + 1)) : V) ≠ (cw, Sum.inl aw) :=
                  fun h ↦ hcw (congrArg Prod.fst h).symm
                have h3 : ((c, Sum.inl (ax + 2)) : V) ≠ (cw, Sum.inl aw) :=
                  fun h ↦ hcw (congrArg Prod.fst h).symm
                simp [Lc, hx2, Finsupp.add_apply, h1, h2, h3]
              · have h1 : x ≠ (cw, Sum.inl aw) := fun h ↦ hcw (congrArg Prod.fst h).symm
                have h2 : ((c, Sum.inl ax) : V) ≠ (cw, Sum.inl aw) :=
                  fun h ↦ hcw (congrArg Prod.fst h).symm
                have h3 : ((c, Sum.inl (ax + 1)) : V) ≠ (cw, Sum.inl aw) :=
                  fun h ↦ hcw (congrArg Prod.fst h).symm
                have h4 : ((c, Sum.inl (ax + 2)) : V) ≠ (cw, Sum.inl aw) :=
                  fun h ↦ hcw (congrArg Prod.fst h).symm
                simp [Lc, hx2, Finsupp.add_apply, h1, h2, h3, h4]
            have hcw' : cw ∈ s_oth := Finset.mem_erase.mpr ⟨hcw, Finset.mem_univ _⟩
            rw [hc0, zero_add, Finset.sum_eq_single cw (fun c' _ hne ↦ by
                simp [e_oth, Finsupp.add_apply,
                  show (c', Sum.inl 0) ≠ (cw, Sum.inl aw) from fun h ↦ hne (congrArg Prod.fst h),
                  show (c', Sum.inl 1) ≠ (cw, Sum.inl aw) from fun h ↦ hne (congrArg Prod.fst h)])
              (fun h ↦ False.elim (h hcw'))]
            dsimp only [α₀]
            rw [Finsupp.add_apply, Finsupp.add_apply, (htrAlpha_apply t r cw aw).1]
            fin_cases aw <;> simp [e_oth, Finsupp.single_apply, Fin.ext_iff]
        · have hoth0 : (∑ c' ∈ s_oth, ((Finsupp.single (e_oth c').1 (1 : ℕ) +
              Finsupp.single (e_oth c').2 1 : V →₀ ℕ) (cw, .inr (aw, iw, bw)))) = 0 :=
            Finset.sum_eq_zero fun c' _ ↦ by
              dsimp only [e_oth]
              rw [Finsupp.add_apply,
                Finsupp.single_eq_of_ne (fun h ↦ by have hs := congrArg Prod.snd h; cases hs),
                Finsupp.single_eq_of_ne (fun h ↦ by have hs := congrArg Prod.snd h; cases hs),
                add_zero]
          dsimp only [α₀]
          rw [hoth0, add_zero, Finsupp.add_apply, (htrAlpha_apply t r cw aw).2 iw bw, add_zero]
          rcases hx2 : x.2 with ax | ⟨ax, ix, bx⟩
          · have hne : x ≠ (cw, Sum.inr (aw, iw, bw)) := fun h ↦ by
              have h2 := congrArg Prod.snd h; rw [hx2] at h2; cases h2
            have h1 : (c, Sum.inl ax) ≠ (cw, Sum.inr (aw, iw, bw)) :=
              fun h ↦ by have hs := congrArg Prod.snd h; cases hs
            have h2' : (c, Sum.inl (ax + 1)) ≠ (cw, Sum.inr (aw, iw, bw)) :=
              fun h ↦ by have hs := congrArg Prod.snd h; cases hs
            have h3 : (c, Sum.inl (ax + 2)) ≠ (cw, Sum.inr (aw, iw, bw)) :=
              fun h ↦ by have hs := congrArg Prod.snd h; cases hs
            simp only [Lc, hx2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero, Finsupp.add_apply, Finsupp.single_apply, hne, h1, h2', h3, ↓reduceIte,
              le_rfl]
          · simp only [Lc, hx2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero, Finsupp.add_apply, Finsupp.single_apply]
            have h1 : (c, Sum.inl ax) ≠ (cw, Sum.inr (aw, iw, bw)) :=
              fun h ↦ by have hs := congrArg Prod.snd h; cases hs
            have h2' : (c, Sum.inl (ax + 1)) ≠ (cw, Sum.inr (aw, iw, bw)) :=
              fun h ↦ by have hs := congrArg Prod.snd h; cases hs
            have h3 : (c, Sum.inl (ax + 2)) ≠ (cw, Sum.inr (aw, iw, bw)) :=
              fun h ↦ by have hs := congrArg Prod.snd h; cases hs
            rw [ite_eq_right h1, ite_eq_right h2', ite_eq_right h3]
            by_cases hxx : x = (cw, .inr (aw, iw, bw)) <;> simp [hxx]
    have hPass : Pmax ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I ^ t) := by
      rw [← Ideal.ideal_associatedPrimes_eq_quotient, Submodule.AssociatePrimes.mem_iff,
        Submodule.isAssociatedPrime_iff]
      exact ⟨isPrime_coordVarIdeal k Set.univ, monomial α₀ 1, hcol.symm⟩
    exact (vNumber_le_localVNumber hPass).trans
      ((localVNumber_le_of_monomial hcol).trans_eq hα₀_deg)
  let triEdge : Fin (t - 1) × Fin 3 → G.edgeSet := fun ⟨c, a⟩ ↦
    ⟨s((c, .inl a), (c, .inl (a + 1))), ⟨rfl, by fin_cases a <;> simp [HtrAdj]⟩⟩
  have htri_inj : Function.Injective triEdge := fun ⟨c₁, a₁⟩ ⟨c₂, a₂⟩ h ↦ by
    rcases Sym2.eq_iff.mp (congrArg (fun x : G.edgeSet ↦ (x.1 : Sym2 V)) h) with
      ⟨ha, _⟩ | ⟨ha, hb⟩
    · have hc : c₁ = c₂ := congrArg Prod.fst ha; subst hc
      exact Prod.ext rfl (Sum.inl.inj (congrArg Prod.snd ha))
    · have hc : c₁ = c₂ := congrArg Prod.fst ha; subst hc
      have ha' := Sum.inl.inj (congrArg Prod.snd ha); have hb' := Sum.inl.inj (congrArg Prod.snd hb)
      exfalso; fin_cases a₁ <;> fin_cases a₂ <;> revert ha' hb' <;> decide
  have hα₀_J : monomial α₀ (1 : k) ∈ J := by
    let z : G.edgeSet → ℝ := fun e ↦ if e ∈ Finset.univ.image triEdge then 1 / 2 else 0
    have hz : IsFracMatching G α₀ z := by
      refine (isFracMatching_iff G α₀ z).mpr
        ⟨fun e ↦ by dsimp only [z]; split_ifs <;> norm_num, fun v ↦ ?_⟩
      have _ : Fintype {e : G.edgeSet // v ∈ (e : Sym2 V)} := Fintype.ofFinite _
      rw [finsum_eq_sum_of_fintype]
      rcases v with ⟨c, a | ⟨a, i, b⟩⟩
      · have hle2 : ((Finset.univ : Finset {e : G.edgeSet // (c, .inl a) ∈ (e : Sym2 V)}).filter
            fun e ↦ e.1 ∈ Finset.univ.image triEdge).card ≤ 2 := by
          have hsub : (Finset.univ.filter fun e : {e : G.edgeSet // (c, .inl a) ∈ (e : Sym2 V)} ↦
              e.1 ∈ Finset.univ.image triEdge).image (·.1) ⊆
              ({triEdge (c, a), triEdge (c, a + 2)} : Finset G.edgeSet) := by
            intro e he; obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
            obtain ⟨⟨c₁, a₁⟩, -, hp⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he').2
            have hva := e'.2
            rw [← congrArg (fun x : G.edgeSet ↦ (x.1 : Sym2 V)) hp, Sym2.mem_iff] at hva
            rcases hva with ha' | hb'
            · have hc : c = c₁ := congrArg Prod.fst ha'; subst hc
              have ha'' : a = a₁ := Sum.inl.inj (congrArg Prod.snd ha'); subst ha''
              rw [← hp]; exact Finset.mem_insert_self _ _
            · have hc : c = c₁ := congrArg Prod.fst hb'; subst hc
              have hb'' : a = a₁ + 1 := Sum.inl.inj (congrArg Prod.snd hb')
              have ha₁ : a₁ = a + 2 := by
                fin_cases a <;> fin_cases a₁ <;> first | rfl | exact absurd hb'' (by decide)
              subst ha₁; rw [← hp]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rw [← Finset.card_image_of_injOn (fun _ _ _ _ h ↦ Subtype.ext h)]
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset _)
          (fun e : {e : G.edgeSet // (c, .inl a) ∈ (e : Sym2 V)} ↦
            e.1 ∈ Finset.univ.image triEdge)]
        have hsum1 : ∑ e ∈ Finset.univ.filter (fun e : {e : G.edgeSet //
            (c, .inl a) ∈ (e : Sym2 V)} ↦ e.1 ∈ Finset.univ.image triEdge), z e.1 =
            ((Finset.univ.filter fun e : {e : G.edgeSet // (c, .inl a) ∈ (e : Sym2 V)} ↦
              e.1 ∈ Finset.univ.image triEdge).card : ℝ) * (1 / 2) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun e he ↦ ite_eq_left (Finset.mem_filter.mp he).2
        have hsum0 : ∑ e ∈ Finset.univ.filter (fun e : {e : G.edgeSet //
            (c, .inl a) ∈ (e : Sym2 V)} ↦ e.1 ∉ Finset.univ.image triEdge), z e.1 = 0 :=
          Finset.sum_eq_zero fun e he ↦ ite_eq_right (Finset.mem_filter.mp he).2
        rw [hsum1, hsum0, add_zero]; dsimp only [α₀]
        rw [(htrAlpha_apply t r c a).1, Nat.cast_one]
        have : ((Finset.univ.filter fun e : {e : G.edgeSet // (c, .inl a) ∈ (e : Sym2 V)} ↦
            e.1 ∈ Finset.univ.image triEdge).card : ℝ) ≤ 2 := by exact_mod_cast hle2
        linarith
      · have h0 : ∀ e : {e : G.edgeSet // (c, .inr (a, i, b)) ∈ (e : Sym2 V)}, z e.1 = 0 :=
          fun e ↦ ite_eq_right fun he ↦ by
            obtain ⟨⟨c₁, a₁⟩, -, hp⟩ := Finset.mem_image.mp he
            have hv := e.2
            rw [← congrArg (fun x : G.edgeSet ↦ (x.1 : Sym2 V)) hp, Sym2.mem_iff] at hv
            rcases hv with h | h <;> simp at h
        rw [Finset.sum_eq_zero fun e _ ↦ h0 e]; dsimp only [α₀]
        rw [(htrAlpha_apply t r c a).2 i b]; simp
    have hsum : ∑ᶠ e : G.edgeSet, z e = (3 * (t - 1) : ℕ) * (1 / 2 : ℝ) := by
      have _ : Fintype G.edgeSet := Fintype.ofFinite _; rw [finsum_eq_sum_of_fintype]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Finset.univ.image triEdge)]
      have h1 : ∑ e ∈ Finset.univ.filter (· ∈ Finset.univ.image triEdge), z e =
          ((Finset.univ.image triEdge).card : ℝ) * (1 / 2) := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun e he ↦ ite_eq_left he
      have h0 : ∑ e ∈ Finset.univ.filter (· ∉ Finset.univ.image triEdge), z e = 0 :=
        Finset.sum_eq_zero fun e he ↦ ite_eq_right (Finset.mem_filter.mp he).2
      rw [h1, h0, add_zero, Finset.card_image_of_injective _ htri_inj]; simp; ring
    refine (lem_criterion_int G t α₀).mpr (le_trans ?_ (le_fracMatchingNum_of_isFracMatching hz))
    rw [hsum]; have : (2 * t : ℝ) ≤ 3 * ((t - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * t ≤ 3 * (t - 1))
    push_cast; linarith
  have hvJ_ge : 3 * (t - 1) + (r - 1) ≤ vNumber J := by
    have hJ_ne : J ≠ ⊤ := fun htop ↦ by
      have hle := (lem_criterion_int G t 0).mp (htop ▸ Submodule.mem_top)
      have hy1 : (fun _ : V ↦ (1 : ℝ)) ∈ coveringPolyhedron G :=
        mem_coveringPolyhedron_iff.mpr ⟨fun _ ↦ zero_le_one, fun _ _ _ ↦ by norm_num⟩
      have h0 : fracMatchingNum G ⇑(0 : V →₀ ℕ) ≤ 0 :=
        (fracMatchingNum_le_sum_covering (a := ⇑(0 : V →₀ ℕ)) hy1).trans_eq (by simp)
      have : (3 : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    obtain ⟨P, hP_ass, -, β, hβ_deg, hcol⟩ := exists_isAssociatedPrime_vNumber_eq
      ((isMonomialIdeal_edgeIdeal (R := k) G).isMonomialIdeal_integralClosureIdeal_pow t) hJ_ne
    have hP_prime : P.IsPrime := hP_ass.isPrime
    have hI_le_P : I ≤ P := hP_prime.le_of_pow_le (n := t)
      ((Ideal.le_integralClosureIdeal (I ^ t)).trans
        ((Ideal.le_colon (S := {monomial β (1 : k)})).trans hcol.le))
    have hβ_notJ : monomial β (1 : k) ∉ J := fun hmem ↦ hP_prime.one_notMem
      (hcol ▸ Submodule.mem_colon_singleton.mpr (by rw [smul_eq_mul, one_mul]; exact hmem))
    have hnot_le : ¬ α₀ ≤ β := fun hle ↦ hβ_notJ (monomial_one_mem_of_le hle hα₀_J)
    obtain ⟨c₀, a₀, hc₀⟩ : ∃ c a, β (c, .inl a) = 0 := by
      by_contra! hall; apply hnot_le; intro v
      rcases v with ⟨c, a | ⟨a, i, b⟩⟩
      · dsimp only [α₀]; rw [(htrAlpha_apply t r c a).1]
        exact Nat.one_le_iff_ne_zero.mpr (hall c a)
      · dsimp only [α₀]; rw [(htrAlpha_apply t r c a).2 i b]; exact Nat.zero_le _
    let K : Finset (Fin (t - 1) × Fin 3) :=
      Finset.univ.filter fun ca ↦ β (ca.1, .inl ca.2) = 0
    have hK_ne : 1 ≤ K.card := Finset.card_pos.mpr ⟨(c₀, a₀), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hc₀⟩⟩
    have hK_branch : ∀ ca ∈ K, ∀ i : Fin r,
        1 ≤ β (ca.1, .inr (ca.2, i, 0)) + β (ca.1, .inr (ca.2, i, 1)) := by
      rintro ⟨c, a⟩ hca i; by_contra! h0
      dsimp only at h0
      have hu0 : β (c, .inr (a, i, 0)) = 0 := by omega
      have hu1 : β (c, .inr (a, i, 1)) = 0 := by omega
      have ha0 : β (c, .inl a) = 0 := (Finset.mem_filter.mp hca).2
      have hmulP : X (c, .inr (a, i, 0)) * X (c, .inr (a, i, 1)) ∈ P :=
        hI_le_P (mul_X_mem_edgeIdeal_of_adj k (by simp [G, HtrGraph, HtrAdj]))
      have hw : ∃ w ∈ ({(c, .inr (a, i, 0)), (c, .inr (a, i, 1))} : Set V),
          (X w : MvPolynomial V k) ∈ P := by
        rcases hP_prime.mem_or_mem hmulP with h0' | h1'
        · exact ⟨_, Set.mem_insert _ _, h0'⟩
        · exact ⟨_, Set.mem_insert_of_mem _ (Set.mem_singleton _), h1'⟩
      obtain ⟨w, hw_mem, hwP⟩ := hw
      have hwJ : monomial (β + Finsupp.single w (1 : ℕ)) (1 : k) ∈ J := by
        rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
          one_mul, add_comm] at hwP
        exact hwP
      obtain ⟨z, hz, hz_eq⟩ := exists_isFracMatching_eq G (β + Finsupp.single w (1 : ℕ))
      rw [isFracMatching_iff] at hz
      have hz_w0 : ∀ e : G.edgeSet, w ∈ (e : Sym2 V) → z e = 0 := fun ⟨e, he⟩ hwe ↦ by
        induction e using Sym2.ind with | _ u v =>
        have hadj_uv : G.Adj u v := he
        obtain ⟨v', hv'e, hv'ne, hadj⟩ : ∃ v', v' ∈ s(u, v) ∧ v' ≠ w ∧ G.Adj w v' := by
          rcases Sym2.mem_iff.mp hwe with rfl | rfl
          · exact ⟨v, Sym2.mem_mk_right _ _, hadj_uv.ne.symm, hadj_uv⟩
          · exact ⟨u, Sym2.mem_mk_left _ _, hadj_uv.ne, hadj_uv.symm⟩
        have hv'0 : (β + Finsupp.single w (1 : ℕ) : V →₀ ℕ) v' = 0 := by
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hv'ne, add_zero]
          rcases hw_mem with rfl | rfl
          · rcases v' with ⟨cv', av' | ⟨av', iv', bv'⟩⟩
            · rcases hadj with ⟨rfl, h⟩; change av' = a at h; subst h; exact ha0
            · rcases hadj with ⟨rfl, rfl, rfl, hne⟩
              have : bv' = 1 := by fin_cases bv' <;> simp_all
              subst this; exact hu1
          · rcases v' with ⟨cv', av' | ⟨av', iv', bv'⟩⟩
            · rcases hadj with ⟨rfl, h⟩; change av' = a at h; subst h; exact ha0
            · rcases hadj with ⟨rfl, rfl, rfl, hne⟩
              have : bv' = 0 := by fin_cases bv' <;> simp_all
              subst this; exact hu0
        have _ : Fintype {e : G.edgeSet // v' ∈ (e : Sym2 V)} := Fintype.ofFinite _
        have hle0 := hz.2 v'
        change (∑ᶠ e : {e : G.edgeSet // v' ∈ (e : Sym2 V)}, z e.1) ≤
          (((β + Finsupp.single w (1 : ℕ) : V →₀ ℕ) v' : ℕ) : ℝ) at hle0
        rw [hv'0, Nat.cast_zero, finsum_eq_sum_of_fintype] at hle0
        have hge0 := Finset.single_le_sum (fun e' _ ↦ hz.1 e'.1)
          (Finset.mem_univ (⟨⟨s(u, v), he⟩, hv'e⟩ : {e : G.edgeSet // v' ∈ (e : Sym2 V)}))
        linarith [hz.1 ⟨s(u, v), he⟩]
      have hzβ : IsFracMatching G β z := by
        refine (isFracMatching_iff G β z).mpr ⟨hz.1, fun v ↦ ?_⟩
        by_cases hvw : v = w
        · subst hvw; have _ : Fintype {e : G.edgeSet // v ∈ (e : Sym2 V)} := Fintype.ofFinite _
          rw [finsum_eq_sum_of_fintype, Finset.sum_eq_zero fun e _ ↦ hz_w0 e.1 e.2]
          exact Nat.cast_nonneg _
        · have hv' := hz.2 v
          simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hvw] using hv'
      have hge_t : (t : ℝ) ≤ fracMatchingNum G β :=
        ((lem_criterion_int G t (β + Finsupp.single w (1 : ℕ))).mp hwJ).trans_eq hz_eq.symm |>.trans
          (le_fracMatchingNum_of_isFracMatching hzβ)
      exact hβ_notJ ((lem_criterion_int G t β).mpr hge_t)
    have hdeg_ge : 3 * (t - 1) + (r - 1) ≤ β.degree := by
      rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp only [smul_eq_mul, mul_one]
      have hsplit : ∑ v : V, β v = (∑ ca : Fin (t - 1) × Fin 3, β (ca.1, .inl ca.2)) +
          ∑ ca : Fin (t - 1) × Fin 3, ∑ i : Fin r,
            (β (ca.1, .inr (ca.2, i, 0)) + β (ca.1, .inr (ca.2, i, 1))) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        rw [Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun c _ ↦
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ Fin.sum_univ_two _)
      have h1 : 3 * (t - 1) - K.card ≤ ∑ ca : Fin (t - 1) × Fin 3, β (ca.1, .inl ca.2) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ K)]
        have hnot : (Finset.univ.filter fun ca ↦ ca ∉ K).card ≤
            ∑ ca ∈ Finset.univ.filter (· ∉ K), β (ca.1, .inl ca.2) := by
          calc (Finset.univ.filter fun ca ↦ ca ∉ K).card
              = ∑ _ca ∈ Finset.univ.filter (· ∉ K), 1 := by
                  simp only [Finset.sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ ca ∈ Finset.univ.filter (· ∉ K), β (ca.1, .inl ca.2) :=
              Finset.sum_le_sum fun ca hca ↦ Nat.one_le_iff_ne_zero.mpr (by
                simpa [K] using (Finset.mem_filter.mp hca).2)
        have hcard := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (t - 1) × Fin 3))) (p := (· ∈ K))
        have hk : Finset.univ.filter (· ∈ K) = K := by ext; simp
        rw [hk, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
        omega
      have h2 : K.card * r ≤ ∑ ca : Fin (t - 1) × Fin 3, ∑ i : Fin r,
          (β (ca.1, .inr (ca.2, i, 0)) + β (ca.1, .inr (ca.2, i, 1))) := by
        calc K.card * r = ∑ _ca ∈ K, r := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ ca ∈ K, ∑ i : Fin r,
              (β (ca.1, .inr (ca.2, i, 0)) + β (ca.1, .inr (ca.2, i, 1))) :=
            Finset.sum_le_sum fun ca hca ↦
              calc r = ∑ _i : Fin r, 1 := by simp
                _ ≤ ∑ i : Fin r, (β (ca.1, .inr (ca.2, i, 0)) + β (ca.1, .inr (ca.2, i, 1))) :=
                  Finset.sum_le_sum fun i _ ↦ hK_branch ca hca i
          _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ K)
      have hK_le : K.card ≤ 3 * (t - 1) := by
        have := Finset.card_le_univ K; simp [Fintype.card_prod] at this; omega
      have hmul : K.card + (r - 1) ≤ K.card * r := by
        obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        have : 1 * r' ≤ K.card * r' := Nat.mul_le_mul_right r' hK_ne
        simp only [Nat.succ_sub_one, Nat.mul_succ]; omega
      rw [hsplit]; omega
    exact hβ_deg ▸ hdeg_ge
  let e := Fintype.equivFin V
  refine ⟨Fintype.card V, G.comap e.symm, ?_⟩
  have hiso : G ≃g G.comap e.symm := ⟨e, fun {u v} ↦ by simp⟩
  rw [← (vNumber_edgeIdeal_pow_eq_of_iso hiso t).1, ← (vNumber_edgeIdeal_pow_eq_of_iso hiso t).2]
  exact (Nat.add_le_add_right hvI_le (r - 1)).trans hvJ_ge

end IntegralLargerArbitrarily

end Papers.arxiv_2610_31901

end
