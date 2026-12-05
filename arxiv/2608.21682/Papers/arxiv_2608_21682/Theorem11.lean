module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daheng Ju, "A new kind of anti-foundation
   axioms", arXiv:2608.21682 (v1), https://arxiv.org/abs/2608.21682v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21682.MinimalExtensionality

/-!
# Theorem 11 and Corollary 7: Minimal Extensionality

This module completes the minimal extensionality characterization (Theorem 11 and Corollary 7)
from Section 5 of Daheng Ju, *A new kind of anti-foundation axioms* (`arXiv:2608.21682`,
`main.tex:576–610`), building on `Papers.arxiv_2608_21682.MinimalExtensionality`:

1. **Theorem 11 `(II) → (I)`**: `isGraphSimExt_simMaxRel_of_isGraphExt_of_isQuasiWFGraph` — every
   extensional and quasi-well-founded APG is $\sim_{\mathrm{M}}$-extensional (`main.tex:603–605`).
2. **Theorem 11 (TFAE and equivalences)**: `thm11_tfae`, `isGraphSimExt_simMaxRel_iff`, and
   `isGraphSimExt_simMaxPrimeRel_iff` (`main.tex:576–589`).
3. **Corollary 7**: `cor7_min_extensionality_simMaxRel`, `cor7_min_extensionality_simMaxPrimeRel`,
   and `cor7_min_extensionality_simMaxPrimeRel_formula` — $\sim_{\mathrm{M}}$-extensionality and
   $\sim_{\mathrm{M}}'$-extensionality give the minimum $\sim$-extensionality induced by a
   definable regular graph relation $\sim$ having the set property (`main.tex:574,608–610`).

## Main declarations

* `Papers.arxiv_2608_21682.isGraphSimExt_simMaxRel_of_isGraphExt_of_isQuasiWFGraph`
* `Papers.arxiv_2608_21682.thm11_tfae`
* `Papers.arxiv_2608_21682.isGraphSimExt_simMaxRel_iff`
* `Papers.arxiv_2608_21682.isGraphSimExt_simMaxPrimeRel_iff`
* `Papers.arxiv_2608_21682.cor7_min_extensionality_simMaxRel`
* `Papers.arxiv_2608_21682.cor7_min_extensionality_simMaxPrimeRel`
* `Papers.arxiv_2608_21682.cor7_min_extensionality_simMaxPrimeRel_formula`

## Source correspondence

* `main.tex` (`arXiv:2608.21682`): Section 5 (`574–610`).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2608_21682

open FirstOrder FirstOrder.Language

section Theorem11AndCor7

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

private lemma bad_vertex_step {g s b u : V}
    (hext : IsGraphExt hV g) (hqwf : IsQuasiWFGraph hV g)
    (hiso_ext : IsGraphIsoExt hV g) (hs : IsDescClosedAPGSet hV s)
    (hreg : IsRegularRelOn hV b s) (hcond1 : RelSetPropCond1On hV b s)
    (hcond2 : RelSetPropCond2On hV b s)
    (hu : u ∈ₛ graphVert hV g) (hu_s : descSubgraph hV g u ∈ₛ s)
    (hu_nre : ¬ IsRelSimExtOn hV b (descSubgraph hV g u)) :
    ∃ u' : V, u' ∈ₛ graphVert hV g ∧ u' ≠ u ∧ ReachableInGraph hV g u u' ∧
      descSubgraph hV g u' ∈ₛ s ∧ ¬ IsRelSimExtOn hV b (descSubgraph hV g u') := by
  have hg := hext.1
  let gu := descSubgraph hV g u
  have hgu : IsAPG hV gu := isAPG_descSubgraph hV hg.isDirectedGraph hu
  have hqw_u : IsQuasiWFGraph hV gu := isQuasiWFGraph_descSubgraph hV hqwf hu
  have hpp : HasParentlessPoint hV gu := (hasParentlessPoint_iff hV).mpr fun hp ↦
    hu_nre (isGraphIso_qNat_one_imp_isRelSimExtOn hV
      (isGraphIso_qNat_one_of_isQuasiWFGraph_of_hasParent hV hqw_u hp))
  have hgu_ext : IsGraphExt hV gu := isGraphExt_descSubgraph hV hext hu
  have hnonroot : ∃ d₁ e₁ : V, d₁ ∈ₛ graphVert hV gu ∧ d₁ ≠ u ∧ e₁ ∈ₛ graphVert hV gu ∧
      e₁ ≠ u ∧ d₁ ≠ e₁ ∧ kuratowskiPair hV (descSubgraph hV g d₁) (descSubgraph hV g e₁) ∈ₛ b := by
    by_contra hno; push Not at hno
    have hnd : ¬ (IsAPG hV gu ∧ ∀ a₁ a₂ : V, a₁ ∈ₛ graphVert hV gu → a₂ ∈ₛ graphVert hV gu →
        kuratowskiPair hV (descSubgraph hV gu a₁) (descSubgraph hV gu a₂) ∈ₛ b → a₁ = a₂) :=
      fun h ↦ hu_nre ((isRelSimExtOn_iff hV).mpr h)
    obtain ⟨d, e, hd, he, hmem, hdne⟩ : ∃ d e : V, d ∈ₛ graphVert hV gu ∧
        e ∈ₛ graphVert hV gu ∧
        kuratowskiPair hV (descSubgraph hV gu d) (descSubgraph hV gu e) ∈ₛ b ∧ d ≠ e := by
      by_contra hnone; push Not at hnone; exact hnd ⟨hgu, hnone⟩
    have fix_pair : ∀ x : V, x ∈ₛ graphVert hV gu → x ≠ u →
        kuratowskiPair hV gu (descSubgraph hV g x) ∈ₛ b → False := fun x hx hxne hxm ↦ by
      have hsub_eq := descSubgraph_descSubgraph hV hg.isDirectedGraph hu hx
      rw [← hsub_eq] at hxm
      have hnap : ¬ approxRel hV gu (descSubgraph hV gu x) := fun hap ↦
        not_isGraphExt_of_isStarGraph hV
          ((isStarGraph_iff_hasParentlessPoint_exists_approxRel hV).mpr
            ⟨hpp, x, hx, by rwa [graphPoint_descSubgraph], hap⟩) hgu_ext
      have hxne' : x ≠ graphPoint hV gu := by rwa [graphPoint_descSubgraph]
      obtain ⟨d₁, e₁, hd₁, hd₁ne, he₁, he₁ne, hdene, hm₁⟩ :=
        (relSetPropCond2On_iff hV).mp hcond2 gu x hu_s hpp hx hxne' hnap hxm
      rw [graphPoint_descSubgraph] at hd₁ne he₁ne
      rw [descSubgraph_descSubgraph hV hg.isDirectedGraph hu hd₁,
        descSubgraph_descSubgraph hV hg.isDirectedGraph hu he₁] at hm₁
      exact hno d₁ e₁ hd₁ hd₁ne he₁ he₁ne hdene hm₁
    rw [descSubgraph_descSubgraph hV hg.isDirectedGraph hu hd,
      descSubgraph_descSubgraph hV hg.isDirectedGraph hu he] at hmem
    by_cases hdu : d = u
    · rw [hdu] at hmem; exact fix_pair e he (hdu ▸ hdne).symm hmem
    · by_cases heu : e = u
      · rw [heu] at hmem; exact fix_pair d hd hdu (hreg.2.1.symm hmem)
      · exact hno d e hd hdu he heu hdne hmem
  obtain ⟨d₁, e₁, hd₁_sub, hd₁_ne, he₁_sub, he₁_ne, hdene, hmem⟩ := hnonroot
  have hd₁_g := (setMem_graphVert_descSubgraph_iff hV).mp hd₁_sub
  have he₁_g := (setMem_graphVert_descSubgraph_iff hV).mp he₁_sub
  have hd₁_s : descSubgraph hV g d₁ ∈ₛ s := by
    rw [← descSubgraph_descSubgraph hV hg.isDirectedGraph hu hd₁_sub]
    exact ((isDescClosedAPGSet_iff hV).mp hs gu hu_s).2 d₁ hd₁_sub
  have he₁_s : descSubgraph hV g e₁ ∈ₛ s := by
    rw [← descSubgraph_descSubgraph hV hg.isDirectedGraph hu he₁_sub]
    exact ((isDescClosedAPGSet_iff hV).mp hs gu hu_s).2 e₁ he₁_sub
  have hniso : ¬ IsGraphIso hV (descSubgraph hV g d₁) (descSubgraph hV g e₁) := fun hi ↦
    hdene (hiso_ext.2 d₁ e₁ hd₁_g.1 he₁_g.1 hi)
  exact ((relSetPropCond1On_iff hV).mp hcond1 _ _ hd₁_s he₁_s hniso hmem).elim
    (fun h ↦ ⟨d₁, hd₁_g.1, hd₁_ne, hd₁_g.2, hd₁_s, h⟩)
    (fun h ↦ ⟨e₁, he₁_g.1, he₁_ne, he₁_g.2, he₁_s, h⟩)

/-- **Theorem 11 `(II) → (I)`**: every extensional, quasi-well-founded APG is
$\sim_{\mathrm{M}}$-extensional (`main.tex:603–605`). -/
theorem isGraphSimExt_simMaxRel_of_isGraphExt_of_isQuasiWFGraph {g : V}
    (hext : IsGraphExt hV g) (hqwf : IsQuasiWFGraph hV g) :
    IsGraphSimExt hV (simMaxRel hV) g := by
  have hg := hext.1
  by_contra hn_sim
  have hiso_ext := isGraphIso_of_isGraphExt_of_isQuasiWFGraph hV hext hqwf
  obtain ⟨b₀, c₀, hb₀, hc₀, hsim₀, hbc₀⟩ : ∃ b₀ c₀ : V, b₀ ∈ₛ graphVert hV g ∧
      c₀ ∈ₛ graphVert hV g ∧ simMaxRel hV (descSubgraph hV g b₀) (descSubgraph hV g c₀) ∧
      b₀ ≠ c₀ := by
    by_contra hno; push Not at hno; exact hn_sim ⟨hg, hno⟩
  obtain ⟨hgb₀, hgc₀, b, hreg, hcond1, hcond2, hmem₀⟩ := (simMaxRel_iff hV).mp hsim₀
  let s := unionSet hV (descSubgraphSet hV (descSubgraph hV g b₀))
    (descSubgraphSet hV (descSubgraph hV g c₀))
  have hs : IsDescClosedAPGSet hV s := isDescClosedAPGSet_union_descSubgraphSet hV hgb₀ hgc₀
  have hP_Bad : FODefOn V (fun xs : Fin 4 → V ↦ ∃ dg : V,
      dg = descSubgraph hV (xs 0) (xs 3) ∧ dg ∈ₛ xs 1 ∧ ¬ IsRelSimExtOn hV (xs 2) dg) :=
    ((((UniformFODef.eq_descSubgraph (4 : Fin 5) 0 3).foDefOn V hV).and
      ((FODefOn.of_mem (4 : Fin 5) 1).and
        (((UniformFODef.isRelSimExtOn (2 : Fin 5) 4).foDefOn V hV).not))).ex).congr
      fun _ ↦ exists_congr fun _ ↦ Iff.rfl
  let Bad := FODefOn.sepSet hV hP_Bad ![g, s, b] (graphVert hV g)
  have hBad_iff : ∀ u : V, u ∈ₛ Bad ↔
      u ∈ₛ graphVert hV g ∧ descSubgraph hV g u ∈ₛ s ∧ ¬ IsRelSimExtOn hV b (descSubgraph hV g u) :=
    fun u ↦ by
      dsimp only [Bad]; rw [FODefOn.setMem_sepSet_iff]
      exact and_congr_right fun _ ↦
        ⟨fun ⟨dg, hd, h1, h2⟩ ↦ by change dg = descSubgraph hV g u at hd; subst hd; exact ⟨h1, h2⟩,
         fun h ↦ ⟨descSubgraph hV g u, rfl, h⟩⟩
  have hb₀_s : descSubgraph hV g b₀ ∈ₛ s :=
    (setMem_unionSet_iff hV).mpr (Or.inl (mem_descSubgraphSet_self hV hgb₀))
  have hc₀_s : descSubgraph hV g c₀ ∈ₛ s :=
    (setMem_unionSet_iff hV).mpr (Or.inr (mem_descSubgraphSet_self hV hgc₀))
  have hu₀ : ∃ u₀ : V, u₀ ∈ₛ Bad :=
    ((relSetPropCond1On_iff hV).mp hcond1 _ _ hb₀_s hc₀_s
      (fun hi ↦ hbc₀ (hiso_ext.2 b₀ c₀ hb₀ hc₀ hi)) hmem₀).elim
      (fun h ↦ ⟨b₀, (hBad_iff b₀).mpr ⟨hb₀, hb₀_s, h⟩⟩)
      (fun h ↦ ⟨c₀, (hBad_iff c₀).mpr ⟨hc₀, hc₀_s, h⟩⟩)
  let W := powersetSet hV (cartProd hV (omegaSet hV) (graphVert hV g))
  let Amb := cartProd hV (omegaSet hV) (cartProd hV (omegaSet hV) W)
  have hP_A : FODefOn V (fun xs : Fin 3 → V ↦ ∃ m kp k p u v : V,
      xs 2 = kuratowskiPair hV m kp ∧ kp = kuratowskiPair hV k p ∧
      m ∈ₛ k ∧ IsGraphPath hV (xs 0) k u v p ∧ v ∈ₛ xs 1) :=
    (((FODefOn.eq_kuratowskiPair hV (2 : Fin 9) 3 4).and
      ((FODefOn.eq_kuratowskiPair hV (4 : Fin 9) 5 6).and ((FODefOn.of_mem (3 : Fin 9) 5).and
        (((FODefOn.of_formula (BoundedFormula.isGraphPathB (0 : Fin 9) 5 7 8 6)).congr
            fun xs ↦ BoundedFormula.realize_isGraphPathB hV 0 5 7 8 6 Empty.elim xs).and
          (FODefOn.of_mem (8 : Fin 9) 1))))).ex.ex.ex.ex.ex.ex).congr fun _ ↦
      exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
        exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ Iff.rfl
  let A := FODefOn.sepSet hV hP_A ![g, Bad] Amb
  have hA_sub : ∀ q : V, q ∈ₛ A → ∃ m k p : V,
      q = kuratowskiPair hV m (kuratowskiPair hV k p) ∧ m ∈ₛ k ∧ k ∈ₛ omegaSet hV ∧
        ∃ u v : V, IsGraphPath hV g k u v p ∧ v ∈ₛ Bad := fun q hq ↦ by
    dsimp only [A] at hq; rw [FODefOn.setMem_sepSet_iff] at hq
    obtain ⟨hq_amb, m', kp', k', p', u, v, e1, e2, hm, hp, hv⟩ := hq
    obtain ⟨m, kp, _, hkp, hm_eq⟩ := (setMem_cartProd_iff hV).mp hq_amb
    obtain ⟨k, p, hk, _, hkp_eq⟩ := (setMem_cartProd_iff hV).mp hkp
    change q = kuratowskiPair hV m' kp' at e1; change kp' = kuratowskiPair hV k' p' at e2
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp (hm_eq.symm.trans e1)
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp (hkp_eq.symm.trans e2)
    exact ⟨m, k, p, hm_eq.trans (congrArg (kuratowskiPair hV m) hkp_eq), hm, hk, u, v, hp, hv⟩
  have hA_mem : ∀ {m k p : V}, kuratowskiPair hV m (kuratowskiPair hV k p) ∈ₛ A ↔
      m ∈ₛ k ∧ k ∈ₛ omegaSet hV ∧ ∃ u v : V, IsGraphPath hV g k u v p ∧ v ∈ₛ Bad := by
    intro m k p
    refine ⟨fun hq ↦ by
        obtain ⟨m', k', p', e, hm, hk, hp⟩ := hA_sub _ hq
        obtain ⟨rfl, e'⟩ := (kuratowskiPair_inj hV).mp e
        obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp e'
        exact ⟨hm, hk, hp⟩,
      fun ⟨hm, hk, u, v, hp, hv⟩ ↦ by
        have hmω := (isTransitiveSet_omegaSet hV).mem_trans hk hm
        have hp_w : p ∈ₛ W := (setMem_powersetSet_iff hV).mpr fun z hz ↦ by
          obtain ⟨i, w, hi, hw, rfl⟩ := ((isMapInto_iff hV).mp hp.2.1).1 z hz
          exact (setMem_cartProd_iff hV).mpr ⟨i, w,
            (isTransitiveSet_omegaSet hV).mem_trans (succSet_mem_omegaSet hV hk) hi, hw, rfl⟩
        dsimp only [A]; rw [FODefOn.setMem_sepSet_iff]
        refine ⟨(setMem_cartProd_iff hV).mpr ⟨m, kuratowskiPair hV k p, hmω,
            (setMem_cartProd_iff hV).mpr ⟨k, p, hk, hp_w, rfl⟩, rfl⟩,
          m, kuratowskiPair hV k p, k, p, u, v, rfl, rfl, hm, hp, hv⟩⟩
  have hBad_next : ∀ u : V, u ∈ₛ Bad → ∃ k p v : V,
      kuratowskiPair hV (emptySet hV) (kuratowskiPair hV k p) ∈ₛ A ∧
      IsGraphPath hV g k u v p ∧ v ∈ₛ Bad := fun u hu ↦ by
    obtain ⟨hu_v, hu_s, hu_nre⟩ := (hBad_iff u).mp hu
    obtain ⟨u', hu'_v, hne, hreach, hu'_s, hu'_nre⟩ :=
      bad_vertex_step hV hext hqwf hiso_ext hs hreg hcond1 hcond2 hu_v hu_s hu_nre
    obtain ⟨k, p, hp⟩ := (reachableInGraph_iff hV).mp hreach
    have hk_ne : k ≠ emptySet hV := fun hk0 ↦ hne (by rw [← hp.2.2.1, ← hk0, hp.2.2.2.1])
    have h0k : emptySet hV ∈ₛ k := by
      rcases mem_omegaSet_trichotomy hV (emptySet_mem_omegaSet hV) hp.1 with h | h | h
      · exact h
      · exact (hk_ne h.symm).elim
      · exact (not_setMem_emptySet hV _ h).elim
    have hu'_bad : u' ∈ₛ Bad := (hBad_iff u').mpr ⟨hu'_v, hu'_s, hu'_nre⟩
    exact ⟨k, p, u', hA_mem.mpr ⟨h0k, hp.1, u, u', hp, hu'_bad⟩, hp, hu'_bad⟩
  obtain ⟨u₀, hu₀_bad⟩ := hu₀
  obtain ⟨k₀, p₀, v₀, ha₀, hp₀, hv₀_bad⟩ := hBad_next u₀ hu₀_bad
  have hP_R_right : FODefOn V (fun xs : Fin 13 → V ↦ xs 11 = xs 5 ∧ xs 7 = xs 12 ∧
      ∃ v : V, kuratowskiPair hV (xs 5) v ∈ₛ xs 6 ∧ kuratowskiPair hV (xs 12) v ∈ₛ xs 10) :=
    (FODefOn.of_eq 11 5).and ((FODefOn.of_eq 7 12).and
      ((((FODefOn.mem_kuratowskiPair hV (6 : Fin 14) 5 13).and
        (FODefOn.mem_kuratowskiPair hV (10 : Fin 14) 12 13)).ex).congr
        fun _ ↦ exists_congr fun _ ↦ Iff.rfl))
  have hP_R : FODefOn V (fun xs : Fin 1 → V ↦ ∃ q₁ q₂ m₁ kp₁ k₁ p₁ m₂ kp₂ k₂ p₂ sm₁ z : V,
      xs 0 = kuratowskiPair hV q₁ q₂ ∧ q₁ = kuratowskiPair hV m₁ kp₁ ∧
      kp₁ = kuratowskiPair hV k₁ p₁ ∧ q₂ = kuratowskiPair hV m₂ kp₂ ∧
      kp₂ = kuratowskiPair hV k₂ p₂ ∧ sm₁ = succSet hV m₁ ∧ z = emptySet hV ∧
      ((sm₁ ∈ₛ k₁ ∧ m₂ = sm₁ ∧ k₂ = k₁ ∧ p₂ = p₁) ∨
        (sm₁ = k₁ ∧ m₂ = z ∧ ∃ v : V,
          kuratowskiPair hV k₁ v ∈ₛ p₁ ∧ kuratowskiPair hV z v ∈ₛ p₂))) :=
    (((FODefOn.eq_kuratowskiPair hV (0 : Fin 13) 1 2).and
      ((FODefOn.eq_kuratowskiPair hV (1 : Fin 13) 3 4).and
      ((FODefOn.eq_kuratowskiPair hV (4 : Fin 13) 5 6).and
      ((FODefOn.eq_kuratowskiPair hV (2 : Fin 13) 7 8).and
      ((FODefOn.eq_kuratowskiPair hV (8 : Fin 13) 9 10).and
      ((FODefOn.eq_succSet hV (11 : Fin 13) 3).and
      ((FODefOn.eq_emptySet hV (12 : Fin 13)).and
      (((FODefOn.of_mem (11 : Fin 13) 5).and
        ((FODefOn.of_eq 7 11).and ((FODefOn.of_eq 9 5).and (FODefOn.of_eq 10 6)))).or
        hP_R_right)))))))).ex.ex.ex.ex.ex.ex.ex.ex.ex.ex.ex.ex).congr
      fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
        exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
        exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
        exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ Iff.rfl
  let R := FODefOn.sepSet hV hP_R ![] (cartProd hV A A)
  have hR_mem : ∀ m₁ k₁ p₁ m₂ k₂ p₂ : V,
      kuratowskiPair hV (kuratowskiPair hV m₁ (kuratowskiPair hV k₁ p₁))
        (kuratowskiPair hV m₂ (kuratowskiPair hV k₂ p₂)) ∈ₛ R ↔
        kuratowskiPair hV m₁ (kuratowskiPair hV k₁ p₁) ∈ₛ A ∧
        kuratowskiPair hV m₂ (kuratowskiPair hV k₂ p₂) ∈ₛ A ∧
        ((succSet hV m₁ ∈ₛ k₁ ∧ m₂ = succSet hV m₁ ∧ k₂ = k₁ ∧ p₂ = p₁) ∨
          (succSet hV m₁ = k₁ ∧ m₂ = emptySet hV ∧ ∃ v : V,
            kuratowskiPair hV k₁ v ∈ₛ p₁ ∧ kuratowskiPair hV (emptySet hV) v ∈ₛ p₂)) :=
    fun m₁' k₁' p₁' m₂' k₂' p₂' ↦ by
      dsimp only [R]; rw [mem_cartProd_sep]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, fun h ↦
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h⟩⟩
      rintro ⟨q₁, q₂, m₁, kp₁, k₁, p₁, m₂, kp₂, k₂, p₂, sm₁, z,
        e0, e1, e2, e3, e4, hsm, hz, hor⟩
      change kuratowskiPair hV _ _ = kuratowskiPair hV q₁ q₂ at e0
      change q₁ = kuratowskiPair hV m₁ kp₁ at e1; change kp₁ = kuratowskiPair hV k₁ p₁ at e2
      change q₂ = kuratowskiPair hV m₂ kp₂ at e3; change kp₂ = kuratowskiPair hV k₂ p₂ at e4
      change sm₁ = succSet hV m₁ at hsm; change z = emptySet hV at hz
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp e0
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp e1
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp e2
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp e3
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp e4
      subst hsm; subst hz; exact hor
  have hserial : ∀ q : V, q ∈ₛ A → ∃ q' : V, q' ∈ₛ A ∧ kuratowskiPair hV q q' ∈ₛ R := by
    intro q hq
    obtain ⟨m, k, p, rfl, hm, hk, u, v, hp, hv_bad⟩ := hA_sub q hq
    rcases omegaSet_succ_mem_or_eq hV hk hm with hsm | hsm
    · have hq' : kuratowskiPair hV (succSet hV m) (kuratowskiPair hV k p) ∈ₛ A :=
        hA_mem.mpr ⟨hsm, hk, u, v, hp, hv_bad⟩
      exact ⟨_, hq', (hR_mem m k p (succSet hV m) k p).mpr
        ⟨hq, hq', Or.inl ⟨hsm, rfl, rfl, rfl⟩⟩⟩
    · obtain ⟨k', p', v', hq', hp', _⟩ := hBad_next v hv_bad
      refine ⟨_, hq', (hR_mem m k p (emptySet hV) k' p').mpr
        ⟨hq, hq', Or.inr ⟨hsm, rfl, v, ?_, ?_⟩⟩⟩
      · exact hp.2.2.2.1 ▸ (fnApp_mem_of_isMapInto hV hp.2.1
          ((setMem_succSet_iff hV).mpr (Or.inr rfl))).1
      · exact hp'.2.2.1 ▸ (fnApp_mem_of_isMapInto hV hp'.2.1
          (omegaSet_zero_mem_succ hV hp'.1)).1
  obtain ⟨h, hh_map, _, hh_step⟩ := exists_omega_chain_of_total hV ha₀ hserial
  have hP_f : FODefOn V (fun xs : Fin 3 → V ↦ ∃ st m kp k p : V,
      kuratowskiPair hV (xs 1) st ∈ₛ xs 0 ∧ st = kuratowskiPair hV m kp ∧
      kp = kuratowskiPair hV k p ∧ kuratowskiPair hV m (xs 2) ∈ₛ p) :=
    (((FODefOn.mem_kuratowskiPair hV (0 : Fin 8) 1 3).and
      ((FODefOn.eq_kuratowskiPair hV (3 : Fin 8) 4 5).and
      ((FODefOn.eq_kuratowskiPair hV (5 : Fin 8) 6 7).and
       (FODefOn.mem_kuratowskiPair hV (7 : Fin 8) 4 2)))).ex.ex.ex.ex.ex).congr
      fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
        exists_congr fun _ ↦ exists_congr fun _ ↦ Iff.rfl
  obtain ⟨f, hf_map, hf_p⟩ := exists_omegaSeq_of_FODef hV hP_f ![h] (graphVert hV g) fun n hn ↦ by
    obtain ⟨m, k, p, heq, hm, _, _, _, hp, _⟩ := hA_sub _ (fnApp_mem_of_isMapInto hV hh_map hn).2
    have hm_s : m ∈ₛ succSet hV k := (setMem_succSet_iff hV).mpr (Or.inl hm)
    refine ⟨fnApp hV p m, (fnApp_mem_of_isMapInto hV hp.2.1 hm_s).2,
      ⟨fnApp hV h n, m, kuratowskiPair hV k p, k, p,
        (fnApp_mem_of_isMapInto hV hh_map hn).1, heq, rfl,
        (fnApp_mem_of_isMapInto hV hp.2.1 hm_s).1⟩,
      fun y' ⟨st', m', kp', k', p', hst', e1', e2', hm'⟩ ↦ ?_⟩
    change kuratowskiPair hV n st' ∈ₛ h at hst'
    change kuratowskiPair hV m' y' ∈ₛ p' at hm'
    have hst_eq := (isMapInto_isFn hV hh_map).2 n _ _ hst'
      (fnApp_mem_of_isMapInto hV hh_map hn).1
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp ((hst_eq.trans heq).symm.trans e1')
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp e2'
    exact (fnApp_eq_of_mem hV (isMapInto_isFn hV hp.2.1) hm').symm
  have hf_val : ∀ {n m k p : V}, n ∈ₛ omegaSet hV →
      fnApp hV h n = kuratowskiPair hV m (kuratowskiPair hV k p) →
      fnApp hV f n = fnApp hV p m := fun {n m k p} hn heq ↦ by
    obtain ⟨st', m', kp', k', p', hst', e1', e2', hm'⟩ := hf_p n hn
    change kuratowskiPair hV n st' ∈ₛ h at hst'
    change kuratowskiPair hV m' (fnApp hV f n) ∈ₛ p' at hm'
    have hst_eq := fnApp_eq_of_mem hV (isMapInto_isFn hV hh_map) hst'
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp (heq.symm.trans (hst_eq.trans e1'))
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp e2'
    obtain ⟨_, _, _, _, hp, _⟩ :=
      hA_mem.mp (heq ▸ (fnApp_mem_of_isMapInto hV hh_map hn).2)
    exact (fnApp_eq_of_mem hV (isMapInto_isFn hV hp.2.1) hm').symm
  have hf_inf : IsInfGraphPath hV g f := (isInfGraphPath_iff hV).mpr ⟨hf_map, fun n hn ↦ by
    have hsn := succSet_mem_omegaSet hV hn
    obtain ⟨m₁, k₁, p₁, h1, hm₁, _, _, _, hp₁, _⟩ :=
      hA_sub _ (fnApp_mem_of_isMapInto hV hh_map hn).2
    obtain ⟨m₂, k₂, p₂, h2, _, _, _, _, hp₂, _⟩ :=
      hA_sub _ (fnApp_mem_of_isMapInto hV hh_map hsn).2
    have hst := hh_step n hn; rw [h1, h2, hR_mem] at hst
    rw [hf_val hn h1, hf_val hsn h2]
    rcases hst.2.2 with ⟨_, rfl, rfl, rfl⟩ | ⟨hsm, rfl, v, hv₁, hv₂⟩
    · exact hp₁.2.2.2.2 m₁ hm₁
    · have hv_eq := (fnApp_eq_of_mem hV (isMapInto_isFn hV hp₁.2.1) hv₁).trans
        (fnApp_eq_of_mem hV (isMapInto_isFn hV hp₂.2.1) hv₂).symm
      rw [← hsm] at hv_eq; rw [← hv_eq]; exact hp₁.2.2.2.2 m₁ hm₁⟩
  have hf_hits_bad : ∀ N : V, N ∈ₛ omegaSet hV →
      ∃ t : V, t ∈ₛ omegaSet hV ∧ (N ∈ₛ t ∨ N = t) ∧ fnApp hV f t ∈ₛ Bad := fun N hN ↦ by
    obtain ⟨m₀, k₀, p₀, hN_eq, hm₀, hk₀, u, v, hp₀, hv_bad⟩ :=
      hA_sub _ (fnApp_mem_of_isMapInto hV hh_map hN).2
    have hk₀_ne : k₀ ≠ emptySet hV := fun hk0 ↦ not_setMem_emptySet hV m₀ (hk0 ▸ hm₀)
    obtain ⟨j₀, hj₀, hkj⟩ := (omegaSet_zero_or_succ hV hk₀).resolve_left hk₀_ne
    let P_ind : (Fin 8 → V) → Prop := fun xs ↦
      ((xs 1 ∈ₛ xs 7 ∨ xs 1 = xs 7) ∧ xs 7 ∈ₛ xs 2) →
      (∃ t y : V, t ∈ₛ omegaSet hV ∧ (xs 0 ∈ₛ t ∨ xs 0 = t) ∧
        kuratowskiPair hV t y ∈ₛ xs 5 ∧ y ∈ₛ xs 6) ∨
      (∃ t kp₁ kp₂ : V, t ∈ₛ omegaSet hV ∧ (xs 0 ∈ₛ t ∨ xs 0 = t) ∧
        kp₂ = kuratowskiPair hV (xs 2) (xs 3) ∧ kp₁ = kuratowskiPair hV (xs 7) kp₂ ∧
        kuratowskiPair hV t kp₁ ∈ₛ xs 4)
    have hP_ind : FODefOn V P_ind := by
      have hguard : FODefOn V (fun xs : Fin 8 → V ↦
          (xs 1 ∈ₛ xs 7 ∨ xs 1 = xs 7) ∧ xs 7 ∈ₛ xs 2) :=
        ((FODefOn.of_mem 1 7).or (FODefOn.of_eq 1 7)).and (FODefOn.of_mem 7 2)
      have hleft : FODefOn V (fun xs : Fin 8 → V ↦
          ∃ t y : V, t ∈ₛ omegaSet hV ∧ (xs 0 ∈ₛ t ∨ xs 0 = t) ∧
            kuratowskiPair hV t y ∈ₛ xs 5 ∧ y ∈ₛ xs 6) :=
        ((((UniformFODef.mem_omegaSet (8 : Fin 10)).foDefOn V hV).and
          (((FODefOn.of_mem (0 : Fin 10) 8).or (FODefOn.of_eq 0 8)).and
            ((FODefOn.mem_kuratowskiPair hV 5 8 9).and
              (FODefOn.of_mem 9 6)))).ex.ex).congr
          fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ Iff.rfl
      have hright : FODefOn V (fun xs : Fin 8 → V ↦
          ∃ t kp₁ kp₂ : V, t ∈ₛ omegaSet hV ∧ (xs 0 ∈ₛ t ∨ xs 0 = t) ∧
            kp₂ = kuratowskiPair hV (xs 2) (xs 3) ∧ kp₁ = kuratowskiPair hV (xs 7) kp₂ ∧
            kuratowskiPair hV t kp₁ ∈ₛ xs 4) :=
        ((((UniformFODef.mem_omegaSet (8 : Fin 11)).foDefOn V hV).and
          (((FODefOn.of_mem (0 : Fin 11) 8).or (FODefOn.of_eq 0 8)).and
            ((FODefOn.eq_kuratowskiPair hV 10 2 3).and
              ((FODefOn.eq_kuratowskiPair hV 9 7 10).and
                (FODefOn.mem_kuratowskiPair hV 4 8 9))))).ex.ex.ex).congr
          fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ Iff.rfl
      exact hguard.imp (hleft.or hright)
    have hP_snoc : ∀ x : V, P_ind (Fin.snoc ![N, m₀, k₀, p₀, h, f, Bad] x) ↔
        ((m₀ ∈ₛ x ∨ m₀ = x) ∧ x ∈ₛ k₀) →
        (∃ t y : V, t ∈ₛ omegaSet hV ∧ (N ∈ₛ t ∨ N = t) ∧
          kuratowskiPair hV t y ∈ₛ f ∧ y ∈ₛ Bad) ∨
        (∃ t kp₁ kp₂ : V, t ∈ₛ omegaSet hV ∧ (N ∈ₛ t ∨ N = t) ∧
          kp₂ = kuratowskiPair hV k₀ p₀ ∧ kp₁ = kuratowskiPair hV x kp₂ ∧
          kuratowskiPair hV t kp₁ ∈ₛ h) := fun x ↦ by simp [P_ind]
    have hind := omegaSet_induction hV hP_ind ![N, m₀, k₀, p₀, h, f, Bad]
      ((hP_snoc (emptySet hV)).mpr fun ⟨hm, _⟩ ↦ by
        have hm0 : m₀ = emptySet hV := hm.resolve_left (not_setMem_emptySet hV _)
        exact Or.inr ⟨N, kuratowskiPair hV (emptySet hV) (kuratowskiPair hV k₀ p₀),
          kuratowskiPair hV k₀ p₀, hN, Or.inr rfl, rfl, rfl,
          hm0 ▸ hN_eq ▸ (fnApp_mem_of_isMapInto hV hh_map hN).1⟩)
      (fun j _ ih ↦ (hP_snoc (succSet hV j)).mpr fun ⟨hm_sj, hsj_k⟩ ↦ by
        rw [hP_snoc j] at ih
        rcases hm_sj with hm_s | rfl
        · have hm_j' : m₀ ∈ₛ j ∨ m₀ = j := (setMem_succSet_iff hV).mp hm_s
          have hj_k := (mem_omegaSet_isTransitiveSet hV hk₀).mem_trans hsj_k
            ((setMem_succSet_iff hV).mpr (Or.inr rfl))
          rcases ih ⟨hm_j', hj_k⟩ with ⟨t, y, ht, hNt, hfty, hy⟩ |
              ⟨t, kp₁, kp₂, ht, hNt, e2, e1, hht⟩
          · exact Or.inl ⟨t, y, ht, hNt, hfty, hy⟩
          · subst e2; subst e1
            have hht_eq := fnApp_eq_of_mem hV (isMapInto_isFn hV hh_map) hht
            have hst_ω := succSet_mem_omegaSet hV ht
            obtain ⟨m', k', p', hst_eq, _, _, _, _, _, _⟩ :=
              hA_sub _ (fnApp_mem_of_isMapInto hV hh_map hst_ω).2
            have hrel := hh_step t ht; rw [hht_eq, hst_eq, hR_mem] at hrel
            rcases hrel.2.2 with ⟨_, rfl, rfl, rfl⟩ | ⟨hjk, _, _⟩
            · exact Or.inr ⟨succSet hV t, _, _, hst_ω, Or.inl ((setMem_succSet_iff hV).mpr hNt),
                rfl, rfl, hst_eq ▸ (fnApp_mem_of_isMapInto hV hh_map hst_ω).1⟩
            · exact (mem_omegaSet_notMem_self hV hk₀ (hjk ▸ hsj_k)).elim
        · exact Or.inr ⟨N, kuratowskiPair hV (succSet hV j) (kuratowskiPair hV k₀ p₀),
            kuratowskiPair hV k₀ p₀, hN, Or.inr rfl, rfl, rfl,
            hN_eq ▸ (fnApp_mem_of_isMapInto hV hh_map hN).1⟩)
      j₀ hj₀
    rw [hP_snoc j₀] at hind
    have hj₀_k : j₀ ∈ₛ k₀ := hkj ▸ (setMem_succSet_iff hV).mpr (Or.inr rfl)
    have hm₀_j : m₀ ∈ₛ j₀ ∨ m₀ = j₀ := (setMem_succSet_iff hV).mp (hkj ▸ hm₀)
    rcases hind ⟨hm₀_j, hj₀_k⟩ with ⟨t, y, ht, hNt, hfty, hy⟩ |
        ⟨t, kp₁, kp₂, ht, hNt, e2, e1, hht⟩
    · exact ⟨t, ht, hNt, (fnApp_eq_of_mem hV (isMapInto_isFn hV hf_map) hfty) ▸ hy⟩
    · subst e2; subst e1
      have hht_eq := fnApp_eq_of_mem hV (isMapInto_isFn hV hh_map) hht
      have hst_ω := succSet_mem_omegaSet hV ht
      obtain ⟨m', k', p', hst_eq, _, _, _, _, _, _⟩ :=
        hA_sub _ (fnApp_mem_of_isMapInto hV hh_map hst_ω).2
      have hrel := hh_step t ht; rw [hht_eq, hst_eq, hR_mem] at hrel
      rcases hrel.2.2 with ⟨hsj_k, _⟩ | ⟨_, rfl, w, hw₁, hw₂⟩
      · exact (mem_omegaSet_notMem_self hV hk₀ (hkj ▸ hsj_k)).elim
      · have hft_eq : fnApp hV f (succSet hV t) = fnApp hV p₀ k₀ := by
          rw [hf_val hst_ω hst_eq]
          obtain ⟨_, _, _, _, hp', _⟩ :=
            hA_mem.mp (hst_eq ▸ (fnApp_mem_of_isMapInto hV hh_map hst_ω).2)
          exact (fnApp_eq_of_mem hV (isMapInto_isFn hV hp'.2.1) hw₂).trans
            (fnApp_eq_of_mem hV (isMapInto_isFn hV hp₀.2.1) hw₁).symm
        refine ⟨succSet hV t, hst_ω, Or.inl ((setMem_succSet_iff hV).mpr hNt), ?_⟩
        rw [hft_eq, hp₀.2.2.2.1]; exact hv_bad
  rcases (isQuasiWFGraph_iff hV).mp hqwf with hwf | ⟨_, ⟨q, ⟨hq_v, hq_iso⟩, _⟩, hstab⟩
  · exact ((isWFGraph_iff hV).mp hwf).2 ⟨f, hf_inf⟩
  · obtain ⟨N, hN, hN_eq⟩ := hstab q hq_v hq_iso f hf_inf
    obtain ⟨t, ht, hNt, ht_bad⟩ := hf_hits_bad N hN
    rw [hN_eq t ht hNt] at ht_bad
    exact ((hBad_iff q).mp ht_bad).2.2 (isGraphIso_qNat_one_imp_isRelSimExtOn hV hq_iso)

/-- **Theorem 11 (TFAE)** (`main.tex:576–589`): for any APG `g`, the following are mutually
equivalent: (I) `g` is $\sim_{\mathrm{M}}$-extensional; (II) `g` is extensional and
quasi-well-founded; (III) `g` is $\sim_{\mathrm{M}}'$-extensional. -/
theorem thm11_tfae {g : V} :
    List.TFAE [IsGraphSimExt hV (simMaxRel hV) g,
      IsGraphExt hV g ∧ IsQuasiWFGraph hV g,
      IsGraphSimExt hV (simMaxPrimeRel hV) g] := by
  have h13 : IsGraphSimExt hV (simMaxRel hV) g → IsGraphSimExt hV (simMaxPrimeRel hV) g :=
    isGraphSimExt_simMaxPrimeRel_of_simMaxRel hV
  have h32 : IsGraphSimExt hV (simMaxPrimeRel hV) g → IsGraphExt hV g ∧ IsQuasiWFGraph hV g :=
    isGraphExt_and_isQuasiWFGraph_of_isGraphSimExt_simMaxPrimeRel hV
  have h21 : IsGraphExt hV g ∧ IsQuasiWFGraph hV g → IsGraphSimExt hV (simMaxRel hV) g :=
    fun ⟨he, hq⟩ ↦ isGraphSimExt_simMaxRel_of_isGraphExt_of_isQuasiWFGraph hV he hq
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl)
  exacts [Iff.rfl, ⟨fun h ↦ h32 (h13 h), h21⟩, ⟨h13, fun h ↦ h21 (h32 h)⟩,
    ⟨h21, fun h ↦ h32 (h13 h)⟩, Iff.rfl, ⟨fun h ↦ h13 (h21 h), h32⟩,
    ⟨fun h ↦ h21 (h32 h), h13⟩, ⟨h32, fun h ↦ h13 (h21 h)⟩, Iff.rfl]

/-- **Theorem 11 `(I) ↔ (II)`**: `g` is $\sim_{\mathrm{M}}$-extensional if and only if `g` is
extensional and quasi-well-founded. -/
theorem isGraphSimExt_simMaxRel_iff {g : V} :
    IsGraphSimExt hV (simMaxRel hV) g ↔ IsGraphExt hV g ∧ IsQuasiWFGraph hV g :=
  (thm11_tfae hV (g := g)).out 1 2

/-- **Theorem 11 `(III) ↔ (II)`**: `g` is $\sim_{\mathrm{M}}'$-extensional if and only if `g` is
extensional and quasi-well-founded. -/
theorem isGraphSimExt_simMaxPrimeRel_iff {g : V} :
    IsGraphSimExt hV (simMaxPrimeRel hV) g ↔ IsGraphExt hV g ∧ IsQuasiWFGraph hV g :=
  (thm11_tfae hV (g := g)).out 3 2

/-- **Theorem 11 / Corollary 7 ($\sim_{\mathrm{M}}$ form)** (`main.tex:574`):
$\sim_{\mathrm{M}}$-extensionality is the minimum $\sim$-extensionality induced by a definable
regular graph relation $\sim$ having the set property. -/
theorem cor7_min_extensionality_simMaxRel {sim : V → V → Prop}
    (hdef : FODefOn V (fun xs : Fin 2 → V ↦ sim (xs 0) (xs 1)))
    (hreg : IsRegularGraphRel hV sim) (hsp : HasSetProperty hV sim)
    {g : V} (hext : IsGraphSimExt hV (simMaxRel hV) g) :
    IsGraphSimExt hV sim g :=
  ⟨hext.1, fun a₁ a₂ h₁ h₂ hsim ↦ hext.2 a₁ a₂ h₁ h₂
    (le_simMaxRel_of_hasSetProperty hV hdef hreg hsp hsim)⟩

/-- **Corollary 7** (`main.tex:608–610`): $\sim_{\mathrm{M}}'$-extensionality is the minimum
$\sim$-extensionality induced by a definable regular graph relation $\sim$ having the set
property. -/
theorem cor7_min_extensionality_simMaxPrimeRel {sim : V → V → Prop}
    (hdef : FODefOn V (fun xs : Fin 2 → V ↦ sim (xs 0) (xs 1)))
    (hreg : IsRegularGraphRel hV sim) (hsp : HasSetProperty hV sim)
    {g : V} (hext : IsGraphSimExt hV (simMaxPrimeRel hV) g) :
    IsGraphSimExt hV sim g :=
  cor7_min_extensionality_simMaxRel hV hdef hreg hsp
    (((thm11_tfae hV (g := g)).out 3 1).mp hext)

/-- **Corollary 7 (first-order formula form)** (`main.tex:608–610`): for every formula
$\varphi(x, y)$ defining a regular graph relation with the set property, every
$\sim_{\mathrm{M}}'$-extensional APG is $\varphi$-extensional. -/
theorem cor7_min_extensionality_simMaxPrimeRel_formula
    (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ))
    (hsp : HasSetProperty hV (semGraphRel hV φ))
    {g : V} (hext : IsGraphSimExt hV (simMaxPrimeRel hV) g) :
    IsGraphSimExt hV (semGraphRel hV φ) g :=
  cor7_min_extensionality_simMaxPrimeRel hV
    ((FODefOn.of_formula φ).congr fun xs ↦ by
      rw [show xs = ![xs 0, xs 1] from funext fun i ↦ by fin_cases i <;> rfl,
        ← semGraphRel_iff hV φ]
      exact Iff.rfl)
    hreg hsp hext

end Theorem11AndCor7

end Papers.arxiv_2608_21682
