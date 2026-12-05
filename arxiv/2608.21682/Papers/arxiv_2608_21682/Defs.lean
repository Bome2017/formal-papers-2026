module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daheng Ju, "A new kind of anti-foundation
   axioms", arXiv:2608.21682 (v1), https://arxiv.org/abs/2608.21682v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Arithmetic.FirstOrderProof
public import PaperLib.SetTheory.AntiFoundation.ClassicalAxioms

/-!
# Question 1, Root-Extended Isomorphism Fact 1, and Bisimulation Lemmas 1–2

This module formalizes Question 1 from Section 1 and the core graph-relation results from
Section 2 of Daheng Ju, *A new kind of anti-foundation axioms* (`arXiv:2608.21682`), prior to
class-model absoluteness and the Scott-quotient construction:

1. **Question 1 (finitary arithmetic)**: `Question1`, `question1_iff` (`main.tex` lines 101–103).
2. **Fact 1 (1)–(3)** (`main.tex` lines 155–162):
   - `isGraphSimExt_starIso_iff` and `fafa_iff_isAFASim_starIso`: $\cong^*$-extensionality is
     equivalent to extensionality plus $\cong$-extensionality, and $\mathrm{FAFA} \iff
     \mathrm{AFA}^{\cong^*}$.
   - `starIso_iff_transGen`, `isRegularGraphRel_starIso`, and `starIso_le_of_isRegularGraphRel`:
     $\cong^*$ is the transitive closure on APGs of ${\approx} \cup {\cong}$ and hence the minimum
     regular graph relation.
   - `isBisimGraphRel_starIso` and `starIso_le_of_isRegularBisim`: $\cong^*$ is a bisimulation and
     hence the minimum regular bisimulation.
3. **Lemma 1 and Lemma 2** (`main.tex` lines 171–189):
   - `isGraphIso_of_isBisimGraphRel` (Lemma 1): for a regular bisimulation $\sim$,
     $\sim$-equivalent $\sim$-extensional APGs are isomorphic.
   - `approxRel_descSubgraph_of_isBisimGraphRel` (Lemma 2): if $\sim$ is a regular bisimulation
     and $G$ has a parentless point and is quasi-$\sim$-extensional, then $G \sim G[a] \implies G
     \approx G[a]$ for every $a \in V_G \setminus \{p_G\}$.

## Main declarations

* `Papers.arxiv_2608_21682.Question1`, `question1_iff`
* `Papers.arxiv_2608_21682.isGraphSimExt_starIso_iff`, `fafa_iff_isAFASim_starIso`
* `Papers.arxiv_2608_21682.starIso_iff_transGen`, `isRegularGraphRel_starIso`,
  `starIso_le_of_isRegularGraphRel`
* `Papers.arxiv_2608_21682.isBisimGraphRel_starIso`, `starIso_le_of_isRegularBisim`
* `Papers.arxiv_2608_21682.isGraphIso_of_isBisimGraphRel`,
  `approxRel_descSubgraph_of_isBisimGraphRel`

## Source correspondence

* `main.tex` (`arXiv:2608.21682`):
  * Question 1 (`main.tex:101-103`): `Question1`, `question1_iff`.
  * Definition 1 (`main.tex:126-133`): `FirstOrder.Language.IsRegularGraphRel` (re-exported via
    upstream `PaperLib.SetTheory.AntiFoundation.ClassicalAxioms`).
  * Definition 2 (`main.tex:142-149`): `FirstOrder.Language.IsBisimGraphRel`.
  * Fact 1(1)–(3) (`main.tex:155-162`): `isGraphSimExt_starIso_iff`, `fafa_iff_isAFASim_starIso`,
    `starIso_iff_transGen`, `isRegularGraphRel_starIso`, `starIso_le_of_isRegularGraphRel`,
    `isBisimGraphRel_starIso`, `starIso_le_of_isRegularBisim`.
  * Lemma 1 (`main.tex:171-179`): `isGraphIso_of_isBisimGraphRel`.
  * Lemma 2 (`main.tex:181-189`): `approxRel_descSubgraph_of_isBisimGraphRel`.

## Formalization Notes

None.
-/

public section

namespace FirstOrder.Language.Theory
export PaperLib.FirstOrder.Language.Theory (HilbertProves IsSyntacticallyConsistent)
end FirstOrder.Language.Theory

universe u

namespace Papers.arxiv_2608_21682

open FirstOrder FirstOrder.Language

/-! ### 1. Question 1 (Section 1, `main.tex:101-103`) -/

/-- **Question 1** (`main.tex:101-103`, finitary/syntactic provability formulation):
Does every $\mathcal{L}_\in$-formula $\varphi(x, y)$ such that $\mathrm{ZFC}^- \vdash$ "$\varphi$
is a regular graph relation" and $\mathrm{ZFC}^- + \mathrm{AFA}^\varphi$ is syntactically
consistent relative to $\mathrm{ZFC}^-$ admit a formula $\psi(x, y)$ such that
$\mathrm{ZFC}^- \vdash$ "$\psi$ is a regular bisimulation and
$\mathrm{AFA}^\varphi \leftrightarrow \mathrm{AFA}^\psi$"? -/
def Question1 : Prop :=
  ∀ φ : Language.set.BoundedFormula Empty 2,
    zfcMinusTheory.HilbertProves (isRegularGraphRelSentence φ) →
    (zfcMinusTheory.IsSyntacticallyConsistent →
      Theory.IsSyntacticallyConsistent (insert (afaSimSentence φ) zfcMinusTheory)) →
    ∃ ψ : Language.set.BoundedFormula Empty 2,
      zfcMinusTheory.HilbertProves
        (isRegularGraphRelSentence ψ ⊓
          (isBisimGraphRelSentence ψ ⊓ (afaSimSentence φ).iff (afaSimSentence ψ)))

@[simp]
theorem question1_iff :
    Question1 ↔
      ∀ φ : Language.set.BoundedFormula Empty 2,
        zfcMinusTheory.HilbertProves (isRegularGraphRelSentence φ) →
        (zfcMinusTheory.IsSyntacticallyConsistent →
          Theory.IsSyntacticallyConsistent (insert (afaSimSentence φ) zfcMinusTheory)) →
        ∃ ψ : Language.set.BoundedFormula Empty 2,
          zfcMinusTheory.HilbertProves
            (isRegularGraphRelSentence ψ ⊓
              (isBisimGraphRelSentence ψ ⊓ (afaSimSentence φ).iff (afaSimSentence ψ))) :=
  Iff.rfl

/-! ### 2. Fact 1 (1)–(3) on $\cong^*$ (`main.tex:155-162`) -/

section Fact1AndLemmas

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- One-step generating relation `approxRel hV g g' ∨ IsGraphIso hV g g'` for Fact 1(2). -/
def approxOrIso (g g' : V) : Prop :=
  approxRel hV g g' ∨ IsGraphIso hV g g'

@[simp]
theorem approxOrIso_iff {g g' : V} :
    approxOrIso hV g g' ↔ approxRel hV g g' ∨ IsGraphIso hV g g' :=
  Iff.rfl

private lemma starIso_refl {g : V} (hg : IsAPG hV g) : starIso hV g g :=
  ⟨hg, hg, isGraphIso_refl hV (isAPG_rootExt hV hg)⟩

private lemma starIso_symm {g g' : V} (h : starIso hV g g') : starIso hV g' g :=
  ⟨h.2.1, h.1, isGraphIso_symm hV h.2.2⟩

private lemma starIso_trans {g₁ g₂ g₃ : V} (h₁₂ : starIso hV g₁ g₂) (h₂₃ : starIso hV g₂ g₃) :
    starIso hV g₁ g₃ :=
  ⟨h₁₂.1, h₂₃.2.1, isGraphIso_trans hV h₁₂.2.2 h₂₃.2.2⟩

private lemma descSubgraph_rootExt_child {g a : V} (hg : IsAPG hV g)
    (ha : a ∈ₛ graphChildren hV (rootExt hV g) (graphPoint hV (rootExt hV g))) :
    ∃ a₀ : V, a₀ ∈ₛ graphChildren hV g (graphPoint hV g) ∧
      descSubgraph hV (rootExt hV g) a = descSubgraph hV g a₀ := by
  obtain ⟨_, hbwd⟩ := (approxRel_rootExt hV hg).2.2
  obtain ⟨a₀, ha₀, heq⟩ := hbwd a ha
  exact ⟨a₀, ha₀, heq.symm⟩

private lemma child_rootExt_of_child {g a : V} (hg : IsAPG hV g)
    (ha : a ∈ₛ graphChildren hV g (graphPoint hV g)) :
    ∃ a' : V, a' ∈ₛ graphChildren hV (rootExt hV g) (graphPoint hV (rootExt hV g)) ∧
      descSubgraph hV (rootExt hV g) a' = descSubgraph hV g a := by
  obtain ⟨a', ha', heq⟩ := (approxRel_rootExt hV hg).2.2.1 a ha
  exact ⟨a', ha', heq.symm⟩

private lemma nonroot_mem_desc_iff_of_hasParentlessPoint {h : V} (hh : IsAPG hV h)
    (hph : HasParentlessPoint hV h) (u : V) :
    (u ∈ₛ graphVert hV h ∧ u ≠ graphPoint hV h) ↔
      ∃ c : V, c ∈ₛ graphChildren hV h (graphPoint hV h) ∧
        u ∈ₛ graphVert hV (descSubgraph hV h c) := by
  constructor
  · rintro ⟨hu, hune⟩
    obtain ⟨n, v, hn, hvMap, hv0, hvn, hvEdge⟩ := hh.reachable hu
    have hn_ne : n ≠ emptySet hV := fun h0 ↦ hune (by rw [← hvn, h0, hv0])
    have h0_in_n : emptySet hV ∈ₛ n := by
      rcases mem_omegaSet_trichotomy hV (emptySet_mem_omegaSet hV) hn with hm | hm | hm
      · exact hm
      · exact (hn_ne hm.symm).elim
      · exact (not_setMem_emptySet hV _ hm).elim
    let s0 := succSet hV (emptySet hV)
    have hs0_mem : s0 ∈ₛ succSet hV n := by
      rcases omegaSet_succ_mem_or_eq hV hn h0_in_n with hm | hm
      · exact (setMem_succSet_iff hV).mpr (Or.inl hm)
      · exact (setMem_succSet_iff hV).mpr (Or.inr hm)
    let c := fnApp hV v s0
    have hc_v : c ∈ₛ graphVert hV h := (fnApp_mem_of_isMapInto hV hvMap hs0_mem).2
    have hc_ch : c ∈ₛ graphChildren hV h (graphPoint hV h) := by
      refine (setMem_graphChildren_iff hV).mpr ⟨hc_v, ?_⟩
      have hed := hvEdge (emptySet hV) h0_in_n
      rwa [hv0] at hed
    obtain ⟨m, hm, rfl⟩ := (omegaSet_zero_or_succ hV hn).resolve_left hn_ne
    have hP_shift : FODefOn V (fun xs : Fin 3 → V ↦
        ∃ y sk : V, sk = succSet hV (xs 1) ∧ kuratowskiPair hV sk y ∈ₛ xs 0 ∧
          xs 2 = kuratowskiPair hV (xs 1) y) :=
      ((FODefOn.eq_succSet hV 4 1).and
        ((FODefOn.mem_kuratowskiPair hV 0 4 3).and
          (FODefOn.eq_kuratowskiPair hV 2 1 3))).ex.ex
    let w := FODefOn.imageSet hV hP_shift ![v] (succSet hV m)
      (fun k _ p₁ p₂ h1 h2 ↦ by
        obtain ⟨y₁, sk₁, hsk₁, hmem₁, hp₁⟩ := h1
        obtain ⟨y₂, sk₂, hsk₂, hmem₂, hp₂⟩ := h2
        change sk₁ = succSet hV k at hsk₁
        change sk₂ = succSet hV k at hsk₂
        change kuratowskiPair hV sk₁ y₁ ∈ₛ v at hmem₁
        change kuratowskiPair hV sk₂ y₂ ∈ₛ v at hmem₂
        change p₁ = kuratowskiPair hV k y₁ at hp₁
        change p₂ = kuratowskiPair hV k y₂ at hp₂
        subst hsk₁; subst hsk₂
        have hy : y₁ = y₂ := (isMapInto_isFn hV hvMap).2 _ y₁ y₂ hmem₁ hmem₂
        rw [hp₁, hp₂, hy])
    have hw_mem : ∀ k y : V, kuratowskiPair hV k y ∈ₛ w ↔
        k ∈ₛ succSet hV m ∧ kuratowskiPair hV (succSet hV k) y ∈ₛ v := by
      intro k y
      dsimp only [w]
      rw [FODefOn.setMem_imageSet_iff]
      constructor
      · rintro ⟨k', hk', y', sk, hsk, hmem, hp⟩
        change sk = succSet hV k' at hsk
        change kuratowskiPair hV sk y' ∈ₛ v at hmem
        change kuratowskiPair hV k y = kuratowskiPair hV k' y' at hp
        obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp hp
        exact ⟨hk', hsk ▸ hmem⟩
      · rintro ⟨hk, hmem⟩
        exact ⟨k, hk, y, succSet hV k, rfl, hmem, rfl⟩
    have hsk_in : ∀ k : V, k ∈ₛ succSet hV m → succSet hV k ∈ₛ succSet hV (succSet hV m) := by
      intro k hk
      rcases (setMem_succSet_iff hV).mp hk with hkm | rfl
      · rcases omegaSet_succ_mem_or_eq hV hm hkm with hs | hs
        · exact (setMem_succSet_iff hV).mpr (Or.inl ((setMem_succSet_iff hV).mpr (Or.inl hs)))
        · exact (setMem_succSet_iff hV).mpr (Or.inl ((setMem_succSet_iff hV).mpr (Or.inr hs)))
      · exact (setMem_succSet_iff hV).mpr (Or.inr rfl)
    have hw_map : IsMapInto hV w (succSet hV m) (graphVert hV h) := by
      refine (isMapInto_iff hV).mpr ⟨fun p hp_w ↦ ?_, fun k hk ↦ ?_⟩
      · dsimp only [w] at hp_w
        obtain ⟨k, hk, y, sk, hsk, hmem, hp⟩ := (FODefOn.setMem_imageSet_iff (hV := hV)).mp hp_w
        change sk = succSet hV k at hsk
        change kuratowskiPair hV sk y ∈ₛ v at hmem
        change p = kuratowskiPair hV k y at hp
        obtain ⟨_, y', _, hy', heq⟩ := ((isMapInto_iff hV).mp hvMap).1 _ hmem
        exact ⟨k, y, hk, ((kuratowskiPair_inj hV).mp heq).2 ▸ hy', hp⟩
      · have hmem := (fnApp_mem_of_isMapInto hV hvMap (hsk_in k hk)).1
        refine ⟨fnApp hV v (succSet hV k), (hw_mem k _).mpr ⟨hk, hmem⟩, fun y hy ↦ ?_⟩
        exact (isMapInto_isFn hV hvMap).2 _ y _ ((hw_mem k y).mp hy).2 hmem
    have hw_app : ∀ k : V, k ∈ₛ succSet hV m →
        fnApp hV w k = fnApp hV v (succSet hV k) := fun k hk ↦
      fnApp_eq_of_mem hV (isMapInto_isFn hV hw_map)
        ((hw_mem k _).mpr ⟨hk, (fnApp_mem_of_isMapInto hV hvMap (hsk_in k hk)).1⟩)
    refine ⟨c, hc_ch, (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hu, m, w, hm, hw_map, ?_, ?_,
        fun k hk ↦ ?_⟩⟩
    · exact hw_app (emptySet hV) (omegaSet_zero_mem_succ hV hm)
    · rw [hw_app m ((setMem_succSet_iff hV).mpr (Or.inr rfl)), hvn]
    · have hk_s : k ∈ₛ succSet hV m := (setMem_succSet_iff hV).mpr (Or.inl hk)
      have hsk_s : succSet hV k ∈ₛ succSet hV m := by
        rcases omegaSet_succ_mem_or_eq hV hm hk with hs | hs
        · exact (setMem_succSet_iff hV).mpr (Or.inl hs)
        · exact (setMem_succSet_iff hV).mpr (Or.inr hs)
      rw [hw_app k hk_s, hw_app (succSet hV k) hsk_s]
      exact hvEdge (succSet hV k) (by
        rcases omegaSet_succ_mem_or_eq hV hm hk with hs | hs
        · exact (setMem_succSet_iff hV).mpr (Or.inl hs)
        · exact (setMem_succSet_iff hV).mpr (Or.inr hs))
  · rintro ⟨c, hc, hu_sub⟩
    have hu_v : u ∈ₛ graphVert hV h := ((setMem_graphVert_descSubgraph_iff hV).mp hu_sub).1
    refine ⟨hu_v, fun hueq ↦ ?_⟩
    subst hueq
    obtain ⟨_, n, v, hn, hvMap, hv0, hvn, hvEdge⟩ :=
      (setMem_graphVert_descSubgraph_iff hV).mp hu_sub
    by_cases hn0 : n = emptySet hV
    · have hcp : c = graphPoint hV h := by rw [← hv0, ← hn0, hvn]
      rw [hcp] at hc
      exact (hasParentlessPoint_iff hV).mp hph
        ⟨graphPoint hV h, hh.point_mem, ((setMem_graphChildren_iff hV).mp hc).2⟩
    · obtain ⟨m, hm, rfl⟩ := (omegaSet_zero_or_succ hV hn).resolve_left hn0
      have hm_in : m ∈ₛ succSet hV m := (setMem_succSet_iff hV).mpr (Or.inr rfl)
      have hm_s : m ∈ₛ succSet hV (succSet hV m) := (setMem_succSet_iff hV).mpr (Or.inl hm_in)
      have hed := hvEdge m hm_in
      rw [hvn] at hed
      exact (hasParentlessPoint_iff hV).mp hph
        ⟨fnApp hV v m, (fnApp_mem_of_isMapInto hV hvMap hm_s).2, hed⟩

private lemma descSubgraph_eq_point_eq {g₁ c₁ g₂ c₂ : V}
    (heq : descSubgraph hV g₁ c₁ = descSubgraph hV g₂ c₂) : c₁ = c₂ := by
  have hp := congrArg (graphPoint hV) heq
  simpa only [graphPoint_descSubgraph] using hp

private lemma approxRel_children_eq {g g' : V} (hap : approxRel hV g g') :
    graphChildren hV g (graphPoint hV g) = graphChildren hV g' (graphPoint hV g') := by
  obtain ⟨_, _, hfwd, hbwd⟩ := hap
  refine ext_of_model hV fun c ↦ ⟨fun hc ↦ ?_, fun hc' ↦ ?_⟩
  · obtain ⟨c', hc', heq⟩ := hfwd c hc
    exact (descSubgraph_eq_point_eq hV heq) ▸ hc'
  · obtain ⟨c₀, hc₀, heq⟩ := hbwd c hc'
    exact (descSubgraph_eq_point_eq hV heq) ▸ hc₀

private lemma approxRel_descSubgraph_eq {g g' : V} (hap : approxRel hV g g')
    {c : V} (hc : c ∈ₛ graphChildren hV g (graphPoint hV g)) :
    descSubgraph hV g c = descSubgraph hV g' c := by
  obtain ⟨c', _, heq⟩ := hap.2.2.1 c hc
  have hcc' : c = c' := by
    have hp := congrArg (graphPoint hV) heq
    rw [graphPoint_descSubgraph, graphPoint_descSubgraph] at hp
    exact hp
  subst hcc'
  exact heq

private lemma approxRel_nonroot_vert_iff {g g' : V}
    (hp : HasParentlessPoint hV g) (hp' : HasParentlessPoint hV g')
    (hap : approxRel hV g g') (u : V) :
    (u ∈ₛ graphVert hV g ∧ u ≠ graphPoint hV g) ↔
      (u ∈ₛ graphVert hV g' ∧ u ≠ graphPoint hV g') := by
  have hch_eq := approxRel_children_eq hV hap
  rw [nonroot_mem_desc_iff_of_hasParentlessPoint hV hap.1 hp u,
    nonroot_mem_desc_iff_of_hasParentlessPoint hV hap.2.1 hp' u]
  exact exists_congr fun c ↦
    ⟨fun ⟨hc, hu⟩ ↦ ⟨hch_eq ▸ hc, approxRel_descSubgraph_eq hV hap hc ▸ hu⟩,
    fun ⟨hc', hu'⟩ ↦
      have hc : c ∈ₛ graphChildren hV g (graphPoint hV g) := hch_eq.symm ▸ hc'
      ⟨hc, (approxRel_descSubgraph_eq hV hap hc).symm ▸ hu'⟩⟩

private lemma isGraphIso_of_hasParentlessPoint_approxRel_edge {g g' : V}
    (hg : IsAPG hV g) (hg' : IsAPG hV g')
    (hp : HasParentlessPoint hV g) (hp' : HasParentlessPoint hV g')
    (hch_eq : graphChildren hV g (graphPoint hV g) = graphChildren hV g' (graphPoint hV g'))
    (hsub_eq : ∀ c : V, c ∈ₛ graphChildren hV g (graphPoint hV g) →
      descSubgraph hV g c = descSubgraph hV g' c)
    (hnonroot_eq : ∀ u : V,
      (u ∈ₛ graphVert hV g ∧ u ≠ graphPoint hV g) ↔
        (u ∈ₛ graphVert hV g' ∧ u ≠ graphPoint hV g'))
    (f : V) (hf_pt : fnApp hV f (graphPoint hV g) = graphPoint hV g')
    (hf_ne : ∀ x : V, x ∈ₛ graphVert hV g → x ≠ graphPoint hV g → fnApp hV f x = x)
    {a b : V} (ha : a ∈ₛ graphVert hV g) (hb : b ∈ₛ graphVert hV g) :
    kuratowskiPair hV a b ∈ₛ graphEdge hV g ↔
      kuratowskiPair hV (fnApp hV f a) (fnApp hV f b) ∈ₛ graphEdge hV g' := by
  by_cases hap_eq : a = graphPoint hV g
  · subst hap_eq
    rw [hf_pt]
    by_cases hbp_eq : b = graphPoint hV g
    · subst hbp_eq
      rw [hf_pt]
      exact ⟨fun hed ↦ False.elim ((hasParentlessPoint_iff hV).mp hp ⟨_, ha, hed⟩),
        fun hed ↦ False.elim ((hasParentlessPoint_iff hV).mp hp' ⟨_, hg'.point_mem, hed⟩)⟩
    · rw [hf_ne b hb hbp_eq]
      have hb' : b ∈ₛ graphVert hV g' := ((hnonroot_eq b).mp ⟨hb, hbp_eq⟩).1
      have h1 : kuratowskiPair hV (graphPoint hV g) b ∈ₛ graphEdge hV g ↔
          b ∈ₛ graphChildren hV g (graphPoint hV g) :=
        ⟨fun hed ↦ (setMem_graphChildren_iff hV).mpr ⟨hb, hed⟩,
          fun hc ↦ ((setMem_graphChildren_iff hV).mp hc).2⟩
      have h2 : kuratowskiPair hV (graphPoint hV g') b ∈ₛ graphEdge hV g' ↔
          b ∈ₛ graphChildren hV g' (graphPoint hV g') :=
        ⟨fun hed ↦ (setMem_graphChildren_iff hV).mpr ⟨hb', hed⟩,
          fun hc ↦ ((setMem_graphChildren_iff hV).mp hc).2⟩
      rw [h1, h2, hch_eq]
  · rw [hf_ne a ha hap_eq]
    obtain ⟨c, hc, ha_sub⟩ :=
      (nonroot_mem_desc_iff_of_hasParentlessPoint hV hg hp a).mp ⟨ha, hap_eq⟩
    have ha_sub' : a ∈ₛ graphVert hV (descSubgraph hV g' c) := hsub_eq c hc ▸ ha_sub
    by_cases hbp_eq : b = graphPoint hV g
    · subst hbp_eq
      rw [hf_pt]
      have hav' : a ∈ₛ graphVert hV g' :=
        ((setMem_graphVert_descSubgraph_iff hV).mp ha_sub').1
      exact ⟨fun hed ↦ False.elim ((hasParentlessPoint_iff hV).mp hp ⟨a, ha, hed⟩),
        fun hed ↦ False.elim ((hasParentlessPoint_iff hV).mp hp' ⟨a, hav', hed⟩)⟩
    · rw [hf_ne b hb hbp_eq]
      constructor
      · intro hed
        have hb_sub : b ∈ₛ graphVert hV (descSubgraph hV g c) :=
          (setMem_graphVert_descSubgraph_iff hV).mpr
            ⟨hb, reachableInGraph_step hV
              ((setMem_graphVert_descSubgraph_iff hV).mp ha_sub).2 hb hed⟩
        have hed_sub : kuratowskiPair hV a b ∈ₛ graphEdge hV (descSubgraph hV g c) :=
          (kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mpr ⟨hed, ha_sub, hb_sub⟩
        rw [hsub_eq c hc] at hed_sub
        exact ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mp hed_sub).1
      · intro hed'
        have hb' : b ∈ₛ graphVert hV g' := ((hnonroot_eq b).mp ⟨hb, hbp_eq⟩).1
        have hb_sub' : b ∈ₛ graphVert hV (descSubgraph hV g' c) :=
          (setMem_graphVert_descSubgraph_iff hV).mpr
            ⟨hb', reachableInGraph_step hV
              ((setMem_graphVert_descSubgraph_iff hV).mp ha_sub').2 hb' hed'⟩
        have hed_sub' : kuratowskiPair hV a b ∈ₛ graphEdge hV (descSubgraph hV g' c) :=
          (kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mpr ⟨hed', ha_sub', hb_sub'⟩
        rw [← hsub_eq c hc] at hed_sub'
        exact ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mp hed_sub').1

/-- Two APGs with parentless points satisfying `approxRel` are isomorphic (`G ≅ G'`). -/
private lemma isGraphIso_of_hasParentlessPoint_approxRel {g g' : V}
    (hp : HasParentlessPoint hV g) (hp' : HasParentlessPoint hV g')
    (hap : approxRel hV g g') : IsGraphIso hV g g' := by
  have hg := hap.1
  have hg' := hap.2.1
  have hch_eq := approxRel_children_eq hV hap
  have hsub_eq : ∀ c : V, c ∈ₛ graphChildren hV g (graphPoint hV g) →
      descSubgraph hV g c = descSubgraph hV g' c := fun c hc ↦ approxRel_descSubgraph_eq hV hap hc
  have hnonroot_eq : ∀ u : V,
      (u ∈ₛ graphVert hV g ∧ u ≠ graphPoint hV g) ↔
        (u ∈ₛ graphVert hV g' ∧ u ≠ graphPoint hV g') :=
    approxRel_nonroot_vert_iff hV hp hp' hap
  let nonroot := sdiffSet hV (graphVert hV g) (singletonSet hV (graphPoint hV g))
  let f := insertSet hV (kuratowskiPair hV (graphPoint hV g) (graphPoint hV g')) (idFn hV nonroot)
  have hf_mem : ∀ x y : V, kuratowskiPair hV x y ∈ₛ f ↔
      (x = graphPoint hV g ∧ y = graphPoint hV g') ∨
        (x ∈ₛ graphVert hV g ∧ x ≠ graphPoint hV g ∧ y = x) := by
    intro x y
    rw [setMem_insertSet_iff, kuratowskiPair_inj, setMem_idFn_iff]
    refine or_congr_right ⟨?_, fun ⟨hx, hxne, hy⟩ ↦
      ⟨x, (setMem_sdiffSet_iff hV).mpr ⟨hx, fun hs ↦ hxne ((setMem_singletonSet_iff hV).mp hs)⟩,
        by rw [hy]⟩⟩
    rintro ⟨z, hz, heq⟩
    obtain ⟨hzv, hzne⟩ := (setMem_sdiffSet_iff hV).mp hz
    rw [setMem_singletonSet_iff] at hzne
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq
    exact ⟨hzv, hzne, rfl⟩
  have hf_map : IsMapInto hV f (graphVert hV g) (graphVert hV g') := by
    refine (isMapInto_iff hV).mpr ⟨fun p hpf ↦ ?_, fun x hx ↦ ?_⟩
    · rcases (setMem_insertSet_iff hV).mp hpf with rfl | hid
      · exact ⟨_, _, hg.point_mem, hg'.point_mem, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := (setMem_idFn_iff hV).mp hid
        obtain ⟨hzv, hzne⟩ := (setMem_sdiffSet_iff hV).mp hz
        rw [setMem_singletonSet_iff] at hzne
        exact ⟨z, z, hzv, ((hnonroot_eq z).mp ⟨hzv, hzne⟩).1, rfl⟩
    · by_cases hxp : x = graphPoint hV g
      · subst hxp
        refine ⟨graphPoint hV g', (hf_mem _ _).mpr (Or.inl ⟨rfl, rfl⟩), fun y hy ↦ ?_⟩
        rcases (hf_mem _ y).mp hy with ⟨_, rfl⟩ | ⟨_, hne, _⟩
        · rfl
        · exact (hne rfl).elim
      · refine ⟨x, (hf_mem x x).mpr (Or.inr ⟨hx, hxp, rfl⟩), fun y hy ↦ ?_⟩
        rcases (hf_mem x y).mp hy with ⟨h1, _⟩ | ⟨_, _, hy_eq⟩
        · exact (hxp h1).elim
        · exact hy_eq
  have hf_app_pt : fnApp hV f (graphPoint hV g) = graphPoint hV g' :=
    fnApp_eq_of_mem hV (isMapInto_isFn hV hf_map) ((hf_mem _ _).mpr (Or.inl ⟨rfl, rfl⟩))
  have hf_app_ne : ∀ x : V, x ∈ₛ graphVert hV g → x ≠ graphPoint hV g → fnApp hV f x = x :=
    fun x hx hxne ↦ fnApp_eq_of_mem hV (isMapInto_isFn hV hf_map)
      ((hf_mem x x).mpr (Or.inr ⟨hx, hxne, rfl⟩))
  have hf_bij : IsBijInto hV f (graphVert hV g) (graphVert hV g') := by
    refine (isBijInto_iff_fnApp hV).mpr ⟨hf_map, fun x₁ x₂ hx₁ hx₂ heq ↦ ?_, fun y hy ↦ ?_⟩
    · by_cases h1 : x₁ = graphPoint hV g
      · by_cases h2 : x₂ = graphPoint hV g
        · exact h1.trans h2.symm
        · rw [h1, hf_app_pt, hf_app_ne x₂ hx₂ h2] at heq
          exact (((hnonroot_eq x₂).mp ⟨hx₂, h2⟩).2 heq.symm).elim
      · by_cases h2 : x₂ = graphPoint hV g
        · rw [h2, hf_app_pt, hf_app_ne x₁ hx₁ h1] at heq
          exact (((hnonroot_eq x₁).mp ⟨hx₁, h1⟩).2 heq).elim
        · rwa [hf_app_ne x₁ hx₁ h1, hf_app_ne x₂ hx₂ h2] at heq
    · by_cases hyp : y = graphPoint hV g'
      · exact ⟨graphPoint hV g, hg.point_mem, hyp ▸ hf_app_pt⟩
      · obtain ⟨hyg, hyne⟩ := (hnonroot_eq y).mpr ⟨hy, hyp⟩
        exact ⟨y, hyg, hf_app_ne y hyg hyne⟩
  exact ⟨hg, hg', f, hf_bij, hf_app_pt, fun a b ha hb ↦
    isGraphIso_of_hasParentlessPoint_approxRel_edge hV hg hg' hp hp' hch_eq hsub_eq hnonroot_eq
      f hf_app_pt hf_app_ne ha hb⟩

private lemma starIso_of_approxRel {g g' : V} (hap : approxRel hV g g') : starIso hV g g' := by
  have hg := hap.1
  have hg' := hap.2.1
  have hap_star : approxRel hV (rootExt hV g) (rootExt hV g') :=
    approxRel_trans hV (approxRel_symm hV (approxRel_rootExt hV hg))
      (approxRel_trans hV hap (approxRel_rootExt hV hg'))
  exact ⟨hg, hg', isGraphIso_of_hasParentlessPoint_approxRel hV
    (hasParentlessPoint_rootExt hV hg) (hasParentlessPoint_rootExt hV hg') hap_star⟩

private lemma starIso_of_isGraphIso {g g' : V} (hiso : IsGraphIso hV g g') : starIso hV g g' := by
  obtain ⟨hg, hg', f, hf⟩ := hiso
  refine ⟨hg, hg', ?_⟩
  have hpar_iff : HasParent hV g (graphPoint hV g) ↔ HasParent hV g' (graphPoint hV g') := by
    constructor
    · rintro ⟨u, hu, hed⟩
      exact ⟨fnApp hV f u, (fnApp_mem_of_isMapInto hV hf.1.isMapInto hu).2,
        hf.2.1 ▸ (hf.2.2 u (graphPoint hV g) hu hg.point_mem).mp hed⟩
    · rintro ⟨u', hu', hed'⟩
      obtain ⟨u, hu, hfu⟩ := (isSurjOnto_iff_fnApp hV hf.1.isMapInto).mp hf.1.isSurjOnto u' hu'
      refine ⟨u, hu, (hf.2.2 u (graphPoint hV g) hu hg.point_mem).mpr ?_⟩
      rwa [hfu, hf.2.1]
  by_cases hp : HasParent hV g (graphPoint hV g)
  · have hp' : HasParent hV g' (graphPoint hV g') := hpar_iff.mp hp
    let pS := freshElem hV (graphVert hV g)
    let pS' := freshElem hV (graphVert hV g')
    have hpS_not : ¬ (pS ∈ₛ graphVert hV g) := freshElem_not_setMem hV _
    have hpS'_not : ¬ (pS' ∈ₛ graphVert hV g') := freshElem_not_setMem hV _
    have hpt_ext : graphPoint hV (rootExt hV g) = pS := by
      rw [rootExt_of_hasParent hV hp, graphPoint_mkGraph]
    have hpt_ext' : graphPoint hV (rootExt hV g') = pS' := by
      rw [rootExt_of_hasParent hV hp', graphPoint_mkGraph]
    have hv_ext : ∀ z : V, z ∈ₛ graphVert hV (rootExt hV g) ↔ z ∈ₛ graphVert hV g ∨ z = pS := by
      intro z; rw [rootExt_of_hasParent hV hp, graphVert_mkGraph, setMem_unionSet_iff,
        setMem_singletonSet_iff]
    have hv_ext' : ∀ z : V,
        z ∈ₛ graphVert hV (rootExt hV g') ↔ z ∈ₛ graphVert hV g' ∨ z = pS' := by
      intro z; rw [rootExt_of_hasParent hV hp', graphVert_mkGraph, setMem_unionSet_iff,
        setMem_singletonSet_iff]
    have he_ext : ∀ u w : V, kuratowskiPair hV u w ∈ₛ graphEdge hV (rootExt hV g) ↔
        kuratowskiPair hV u w ∈ₛ graphEdge hV g ∨
          (u = pS ∧ w ∈ₛ graphChildren hV g (graphPoint hV g)) := by
      intro u w
      rw [rootExt_of_hasParent hV hp, graphEdge_mkGraph, setMem_unionSet_iff, setMem_cartProd_iff]
      refine or_congr_right ⟨?_, fun ⟨hu, hw⟩ ↦
        ⟨_, w, (setMem_singletonSet_iff hV).mpr hu, hw, rfl⟩⟩
      rintro ⟨x, y, hx, hy, heq⟩
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq
      exact ⟨(setMem_singletonSet_iff hV).mp hx, hy⟩
    have he_ext' : ∀ u w : V, kuratowskiPair hV u w ∈ₛ graphEdge hV (rootExt hV g') ↔
        kuratowskiPair hV u w ∈ₛ graphEdge hV g' ∨
          (u = pS' ∧ w ∈ₛ graphChildren hV g' (graphPoint hV g')) := by
      intro u w
      rw [rootExt_of_hasParent hV hp', graphEdge_mkGraph, setMem_unionSet_iff,
        setMem_cartProd_iff]
      refine or_congr_right ⟨?_, fun ⟨hu, hw⟩ ↦
        ⟨_, w, (setMem_singletonSet_iff hV).mpr hu, hw, rfl⟩⟩
      rintro ⟨x, y, hx, hy, heq⟩
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq
      exact ⟨(setMem_singletonSet_iff hV).mp hx, hy⟩
    let fS := insertSet hV (kuratowskiPair hV pS pS') f
    have hfS_map : IsMapInto hV fS (graphVert hV (rootExt hV g))
        (graphVert hV (rootExt hV g')) := by
      refine (isMapInto_iff hV).mpr ⟨fun p hpfS ↦ ?_, fun x hx ↦ ?_⟩
      · rcases (setMem_insertSet_iff hV).mp hpfS with rfl | hpf
        · exact ⟨pS, pS', (hv_ext pS).mpr (Or.inr rfl), (hv_ext' pS').mpr (Or.inr rfl), rfl⟩
        · obtain ⟨u, w, hu, hw, rfl⟩ := ((isMapInto_iff hV).mp hf.1.isMapInto).1 p hpf
          exact ⟨u, w, (hv_ext u).mpr (Or.inl hu), (hv_ext' w).mpr (Or.inl hw), rfl⟩
      · rcases (hv_ext x).mp hx with hxg | rfl
        · refine ⟨fnApp hV f x, (setMem_insertSet_iff hV).mpr
            (Or.inr (fnApp_mem_of_isMapInto hV hf.1.isMapInto hxg).1), fun y hy ↦ ?_⟩
          rcases (setMem_insertSet_iff hV).mp hy with heq | hpf
          · exact False.elim (hpS_not (((kuratowskiPair_inj hV).mp heq).1 ▸ hxg))
          · exact (isMapInto_isFn hV hf.1.isMapInto).2 x y _ hpf
              (fnApp_mem_of_isMapInto hV hf.1.isMapInto hxg).1
        · refine ⟨pS', (setMem_insertSet_iff hV).mpr (Or.inl rfl), fun y hy ↦ ?_⟩
          rcases (setMem_insertSet_iff hV).mp hy with heq | hpf
          · exact ((kuratowskiPair_inj hV).mp heq).2
          · obtain ⟨u, _, hu, _, heq⟩ := ((isMapInto_iff hV).mp hf.1.isMapInto).1 _ hpf
            exact False.elim (hpS_not (((kuratowskiPair_inj hV).mp heq).1 ▸ hu))
    have hfS_pt : fnApp hV fS pS = pS' :=
      fnApp_eq_of_mem hV (isMapInto_isFn hV hfS_map) ((setMem_insertSet_iff hV).mpr (Or.inl rfl))
    have hfS_vert : ∀ x : V, x ∈ₛ graphVert hV g → fnApp hV fS x = fnApp hV f x := fun x hx ↦
      fnApp_eq_of_mem hV (isMapInto_isFn hV hfS_map) ((setMem_insertSet_iff hV).mpr
        (Or.inr (fnApp_mem_of_isMapInto hV hf.1.isMapInto hx).1))
    have hfS_bij : IsBijInto hV fS (graphVert hV (rootExt hV g))
        (graphVert hV (rootExt hV g')) := by
      refine (isBijInto_iff_fnApp hV).mpr ⟨hfS_map, fun x₁ x₂ hx₁ hx₂ heq ↦ ?_, fun y hy ↦ ?_⟩
      · rcases (hv_ext x₁).mp hx₁ with h1 | rfl <;> rcases (hv_ext x₂).mp hx₂ with h2 | rfl
        · rw [hfS_vert x₁ h1, hfS_vert x₂ h2] at heq
          exact (isInjOn_iff_fnApp hV hf.1.isMapInto).mp hf.1.isInjOn x₁ x₂ h1 h2 heq
        · rw [hfS_vert x₁ h1, hfS_pt] at heq
          exact False.elim (hpS'_not (heq ▸ (fnApp_mem_of_isMapInto hV hf.1.isMapInto h1).2))
        · rw [hfS_pt, hfS_vert x₂ h2] at heq
          exact False.elim (hpS'_not (heq.symm ▸ (fnApp_mem_of_isMapInto hV hf.1.isMapInto h2).2))
        · rfl
      · rcases (hv_ext' y).mp hy with hy' | rfl
        · obtain ⟨x, hx, hfx⟩ := (isSurjOnto_iff_fnApp hV hf.1.isMapInto).mp hf.1.isSurjOnto y hy'
          exact ⟨x, (hv_ext x).mpr (Or.inl hx), by rw [hfS_vert x hx, hfx]⟩
        · exact ⟨pS, (hv_ext pS).mpr (Or.inr rfl), hfS_pt⟩
    refine ⟨isAPG_rootExt hV hg, isAPG_rootExt hV hg', fS, hfS_bij, ?_, fun a b ha hb ↦ ?_⟩
    · rw [hpt_ext, hpt_ext', hfS_pt]
    · rw [he_ext, he_ext']
      rcases (hv_ext a).mp ha with hag | rfl <;> rcases (hv_ext b).mp hb with hbg | rfl
      · rw [hfS_vert a hag, hfS_vert b hbg]
        refine or_congr (hf.2.2 a b hag hbg) ⟨fun ⟨h1, _⟩ ↦ False.elim (hpS_not (h1 ▸ hag)),
          fun ⟨h1, _⟩ ↦ False.elim (hpS'_not
            (h1 ▸ (fnApp_mem_of_isMapInto hV hf.1.isMapInto hag).2))⟩
      · rw [hfS_vert a hag, hfS_pt]
        constructor
        · rintro (hed | ⟨h1, _⟩)
          · exact False.elim (hpS_not (hg.edge_mem hed).2)
          · exact False.elim (hpS_not (h1 ▸ hag))
        · rintro (hed' | ⟨h1, _⟩)
          · exact False.elim (hpS'_not (hg'.edge_mem hed').2)
          · exact False.elim (hpS'_not (h1 ▸ (fnApp_mem_of_isMapInto hV hf.1.isMapInto hag).2))
      · rw [hfS_pt, hfS_vert b hbg]
        constructor
        · rintro (hed | ⟨_, hch⟩)
          · exact False.elim (hpS_not (hg.edge_mem hed).1)
          · right
            refine ⟨rfl, (setMem_graphChildren_iff hV).mpr
              ⟨(fnApp_mem_of_isMapInto hV hf.1.isMapInto hbg).2, ?_⟩⟩
            rw [← hf.2.1]
            exact (hf.2.2 (graphPoint hV g) b hg.point_mem hbg).mp
              ((setMem_graphChildren_iff hV).mp hch).2
        · rintro (hed' | ⟨_, hch'⟩)
          · exact False.elim (hpS'_not (hg'.edge_mem hed').1)
          · right
            refine ⟨rfl, (setMem_graphChildren_iff hV).mpr ⟨hbg, ?_⟩⟩
            have hed' := ((setMem_graphChildren_iff hV).mp hch').2
            rw [← hf.2.1] at hed'
            exact (hf.2.2 (graphPoint hV g) b hg.point_mem hbg).mpr hed'
      · rw [hfS_pt]
        constructor
        · rintro (hed | ⟨_, hch⟩)
          · exact False.elim (hpS_not (hg.edge_mem hed).1)
          · exact False.elim (hpS_not ((setMem_graphChildren_iff hV).mp hch).1)
        · rintro (hed' | ⟨_, hch'⟩)
          · exact False.elim (hpS'_not (hg'.edge_mem hed').1)
          · exact False.elim (hpS'_not ((setMem_graphChildren_iff hV).mp hch').1)
  · have hp' : ¬ HasParent hV g' (graphPoint hV g') := mt hpar_iff.mpr hp
    rw [rootExt_of_not_hasParent hV hp, rootExt_of_not_hasParent hV hp']
    exact ⟨hg, hg', f, hf⟩

/-- **Fact 1(2), regularity part** (`main.tex:159`): $\cong^*$ (`starIso hV`) is a regular graph
relation on APGs. -/
theorem isRegularGraphRel_starIso : IsRegularGraphRel hV (starIso hV) :=
  ⟨fun _ _ h ↦ ⟨h.1, h.2.1⟩, fun _ hg ↦ starIso_refl hV hg,
    fun _ _ h ↦ starIso_symm hV h, fun _ _ _ h1 h2 ↦ starIso_trans hV h1 h2,
    fun _ _ hap ↦ starIso_of_approxRel hV hap, fun _ _ hiso ↦ starIso_of_isGraphIso hV hiso⟩

/-- **Fact 1(2), minimality part** (`main.tex:159`): $\cong^*$ is contained in every regular graph
relation `sim` on `V`. -/
theorem starIso_le_of_isRegularGraphRel {sim : V → V → Prop} (hreg : IsRegularGraphRel hV sim)
    {g g' : V} (h : starIso hV g g') : sim g g' := by
  obtain ⟨hg, hg', hiso⟩ := h
  exact hreg.trans (hreg.of_approxRel (approxRel_rootExt hV hg))
    (hreg.trans (hreg.of_isGraphIso hiso)
      (hreg.symm (hreg.of_approxRel (approxRel_rootExt hV hg'))))

/-- **Fact 1(2), transitive-closure characterization** (`main.tex:159`): for all `g, g' : V`,
`starIso hV g g'` holds if and only if `(g, g')` lies in `Relation.TransGen (approxOrIso hV)`. -/
theorem starIso_iff_transGen {g g' : V} :
    starIso hV g g' ↔ Relation.TransGen (approxOrIso hV) g g' := by
  constructor
  · rintro ⟨hg, hg', hiso⟩
    exact Relation.TransGen.tail
      (Relation.TransGen.tail (Relation.TransGen.single (Or.inl (approxRel_rootExt hV hg)))
        (Or.inr hiso))
      (Or.inl (approxRel_symm hV (approxRel_rootExt hV hg')))
  · intro htg
    induction htg with
    | single hstep =>
      rcases hstep with hap | hiso
      · exact starIso_of_approxRel hV hap
      · exact starIso_of_isGraphIso hV hiso
    | tail _ hstep ih =>
      rcases hstep with hap | hiso
      · exact starIso_trans hV ih (starIso_of_approxRel hV hap)
      · exact starIso_trans hV ih (starIso_of_isGraphIso hV hiso)

/-- **Fact 1(1)** (`main.tex:158`): an APG `g` is $\cong^*$-extensional if and only if `g` is both
extensional and $\cong$-extensional. -/
theorem isGraphSimExt_starIso_iff {g : V} :
    IsGraphSimExt hV (starIso hV) g ↔ IsGraphExt hV g ∧ IsGraphIsoExt hV g := by
  constructor
  · intro hext
    exact ⟨isGraphExt_of_isGraphSimExt hV (isRegularGraphRel_starIso hV) hext,
      isGraphIsoExt_of_isGraphSimExt hV (isRegularGraphRel_starIso hV) hext⟩
  · rintro ⟨hext, hiso_ext⟩
    refine ⟨hext.1, fun a₁ a₂ ha₁ ha₂ hstar ↦ ?_⟩
    obtain ⟨hg₁, hg₂, hiso_root⟩ := hstar
    have hbisim_iso := isBisimGraphRel_isGraphIso hV
    obtain ⟨hfwd, hbwd⟩ := hbisim_iso.2 _ _ hiso_root
    have ha₁_sub : a₁ ∈ₛ graphVert hV (descSubgraph hV g a₁) :=
      (setMem_graphVert_descSubgraph_iff hV).mpr ⟨ha₁, reachableInGraph_self hV ha₁⟩
    have ha₂_sub : a₂ ∈ₛ graphVert hV (descSubgraph hV g a₂) :=
      (setMem_graphVert_descSubgraph_iff hV).mpr ⟨ha₂, reachableInGraph_self hV ha₂⟩
    refine hext.2 a₁ a₂ ha₁ ha₂ (ext_of_model hV fun c ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩)
    · have hc₁ : c ∈ₛ graphChildren hV (descSubgraph hV g a₁)
          (graphPoint hV (descSubgraph hV g a₁)) := by
        rwa [graphPoint_descSubgraph, graphChildren_descSubgraph hV ha₁_sub]
      obtain ⟨c_r, hc_r, hsub_c⟩ := child_rootExt_of_child hV hg₁ hc₁
      obtain ⟨d_r, hd_r, hiso_cd⟩ := hfwd c_r hc_r
      obtain ⟨d, hd₂, hsub_d⟩ := descSubgraph_rootExt_child hV hg₂ hd_r
      rw [hsub_c, hsub_d] at hiso_cd
      have hc_v1 : c ∈ₛ graphVert hV (descSubgraph hV g a₁) :=
        ((setMem_graphChildren_iff hV).mp hc₁).1
      have hd_v2 : d ∈ₛ graphVert hV (descSubgraph hV g a₂) :=
        ((setMem_graphChildren_iff hV).mp hd₂).1
      rw [descSubgraph_descSubgraph hV hext.1.isDirectedGraph ha₁ hc_v1,
        descSubgraph_descSubgraph hV hext.1.isDirectedGraph ha₂ hd_v2] at hiso_cd
      have hcd : c = d := hiso_ext.2 c d
        ((setMem_graphVert_descSubgraph_iff hV).mp hc_v1).1
        ((setMem_graphVert_descSubgraph_iff hV).mp hd_v2).1 hiso_cd
      subst hcd
      rwa [graphPoint_descSubgraph, graphChildren_descSubgraph hV ha₂_sub] at hd₂
    · have hc₂ : c ∈ₛ graphChildren hV (descSubgraph hV g a₂)
          (graphPoint hV (descSubgraph hV g a₂)) := by
        rwa [graphPoint_descSubgraph, graphChildren_descSubgraph hV ha₂_sub]
      obtain ⟨c_r, hc_r, hsub_c⟩ := child_rootExt_of_child hV hg₂ hc₂
      obtain ⟨d_r, hd_r, hiso_dc⟩ := hbwd c_r hc_r
      obtain ⟨d, hd₁, hsub_d⟩ := descSubgraph_rootExt_child hV hg₁ hd_r
      rw [hsub_d, hsub_c] at hiso_dc
      have hd_v1 : d ∈ₛ graphVert hV (descSubgraph hV g a₁) :=
        ((setMem_graphChildren_iff hV).mp hd₁).1
      have hc_v2 : c ∈ₛ graphVert hV (descSubgraph hV g a₂) :=
        ((setMem_graphChildren_iff hV).mp hc₂).1
      rw [descSubgraph_descSubgraph hV hext.1.isDirectedGraph ha₁ hd_v1,
        descSubgraph_descSubgraph hV hext.1.isDirectedGraph ha₂ hc_v2] at hiso_dc
      have hdc : d = c := hiso_ext.2 d c
        ((setMem_graphVert_descSubgraph_iff hV).mp hd_v1).1
        ((setMem_graphVert_descSubgraph_iff hV).mp hc_v2).1 hiso_dc
      subst hdc
      rwa [graphPoint_descSubgraph, graphChildren_descSubgraph hV ha₁_sub] at hd₁

/-- **Fact 1(1), corollary** (`main.tex:158`): $\mathrm{FAFA}$ is equivalent to
$\mathrm{AFA}^{\cong^*}$. -/
theorem fafa_iff_isAFASim_starIso : FAFA hV ↔ IsAFASim hV (starIso hV) :=
  forall_congr' fun _ ↦
    imp_congr_right fun _ ↦ iff_congr Iff.rfl (isGraphSimExt_starIso_iff hV).symm

/-- **Fact 1(3)** (`main.tex:160`): $\cong^*$ is a bisimulation on APGs. -/
theorem isBisimGraphRel_starIso : IsBisimGraphRel hV (starIso hV) := by
  refine ⟨fun _ _ h ↦ ⟨h.1, h.2.1⟩, fun g g' ⟨hg, hg', hiso⟩ ↦ ?_⟩
  obtain ⟨hfwd, hbwd⟩ := (isBisimGraphRel_isGraphIso hV).2 _ _ hiso
  refine ⟨fun a ha ↦ ?_, fun b' hb' ↦ ?_⟩
  · obtain ⟨a_r, ha_r, hsub_a⟩ := child_rootExt_of_child hV hg ha
    obtain ⟨a'_r, ha'_r, hiso_sub⟩ := hfwd a_r ha_r
    obtain ⟨a', ha', hsub_a'⟩ := descSubgraph_rootExt_child hV hg' ha'_r
    rw [hsub_a, hsub_a'] at hiso_sub
    exact ⟨a', ha', starIso_of_isGraphIso hV hiso_sub⟩
  · obtain ⟨b'_r, hb'_r, hsub_b'⟩ := child_rootExt_of_child hV hg' hb'
    obtain ⟨b_r, hb_r, hiso_sub⟩ := hbwd b'_r hb'_r
    obtain ⟨b, hb, hsub_b⟩ := descSubgraph_rootExt_child hV hg hb_r
    rw [hsub_b, hsub_b'] at hiso_sub
    exact ⟨b, hb, starIso_of_isGraphIso hV hiso_sub⟩

/-- **Fact 1(3), minimality** (`main.tex:160`): $\cong^*$ is the minimum regular bisimulation. -/
theorem starIso_le_of_isRegularBisim {sim : V → V → Prop}
    (hreg : IsRegularGraphRel hV sim)
    {g g' : V} (h : starIso hV g g') : sim g g' :=
  starIso_le_of_isRegularGraphRel hV hreg h

/-! ### 3. Lemma 1 and Lemma 2 (`main.tex:171-189`) -/

private lemma omegaSet_mem_of_succ_mem_succ {k n : V} (_hk : k ∈ₛ omegaSet hV)
    (hn : n ∈ₛ omegaSet hV) (hsk : succSet hV k ∈ₛ succSet hV n) : k ∈ₛ n := by
  rcases (setMem_succSet_iff hV).mp hsk with hlt | heq
  · exact (mem_omegaSet_isTransitiveSet hV hn).mem_trans hlt
      ((setMem_succSet_iff hV).mpr (Or.inr rfl))
  · exact heq ▸ (setMem_succSet_iff hV).mpr (Or.inr rfl)

/-- Propagation of a first-order definable bisimulation along internal finite paths: if `sim` is
first-order definable on `V` (`FODefOn V`) and `IsBisimGraphRel hV sim`, then `sim g g'` implies
that for every `a ∈ V_g` there exists `a' ∈ V_{g'}` with `sim (g[a]) (g'[a'])`. -/
private lemma bisim_exists_descSubgraph {sim : V → V → Prop}
    (hdef : FODefOn V (fun xs : Fin 2 → V ↦ sim (xs 0) (xs 1)))
    (hbisim : IsBisimGraphRel hV sim) {g g' : V} (hgg' : sim g g')
    {a : V} (ha : a ∈ₛ graphVert hV g) :
    ∃ a' : V, a' ∈ₛ graphVert hV g' ∧ sim (descSubgraph hV g a) (descSubgraph hV g' a') := by
  obtain ⟨hg, hg'⟩ := hbisim.1 g g' hgg'
  obtain ⟨n, v, hn, hvMap, hv0, hvn, hvEdge⟩ := hg.reachable ha
  let ps : Fin 5 → V := ![v, g, g', succSet hV n, graphVert hV g']
  let P : (Fin 6 → V) → Prop := fun xs ↦
    xs 5 ∈ₛ xs 3 →
      ∃ a' y d₁ d₂ : V, a' ∈ₛ xs 4 ∧ kuratowskiPair hV (xs 5) y ∈ₛ xs 0 ∧
        d₁ = descSubgraph hV (xs 1) y ∧ d₂ = descSubgraph hV (xs 2) a' ∧ sim d₁ d₂
  have hP_def : FODefOn V P :=
    (FODefOn.of_mem 5 3).imp
      (((FODefOn.of_mem 6 4).and
        ((FODefOn.mem_kuratowskiPair hV 0 5 7).and
          (((UniformFODef.eq_descSubgraph 8 1 7).foDefOn V hV).and
            (((UniformFODef.eq_descSubgraph 9 2 6).foDefOn V hV).and
              (hdef.relabel ![8, 9]))))).ex.ex.ex.ex)
  have h0 : P (Fin.snoc ps (emptySet hV)) := by
    intro _
    have hmem0 := (fnApp_mem_of_isMapInto hV hvMap (omegaSet_zero_mem_succ hV hn)).1
    refine ⟨graphPoint hV g', fnApp hV v (emptySet hV),
      descSubgraph hV g (fnApp hV v (emptySet hV)),
      descSubgraph hV g' (graphPoint hV g'), ?_, ?_, rfl, rfl, ?_⟩
    · exact hg'.point_mem
    · exact hmem0
    · rw [hv0, descSubgraph_point hV hg, descSubgraph_point hV hg']
      exact hgg'
  have hstep : ∀ k : V, k ∈ₛ omegaSet hV →
      P (Fin.snoc ps k) → P (Fin.snoc ps (succSet hV k)) := by
    intro k hk ih hsk_in
    have hsk_in' : succSet hV k ∈ₛ succSet hV n := hsk_in
    have hkn : k ∈ₛ n := omegaSet_mem_of_succ_mem_succ hV hk hn hsk_in'
    have hk_sn : k ∈ₛ succSet hV n := (setMem_succSet_iff hV).mpr (Or.inl hkn)
    obtain ⟨b', y, d₁, d₂, hb'v, hky, hd₁, hd₂, hsim_b⟩ := ih hk_sn
    change b' ∈ₛ graphVert hV g' at hb'v
    change kuratowskiPair hV k y ∈ₛ v at hky
    change d₁ = descSubgraph hV g y at hd₁
    change d₂ = descSubgraph hV g' b' at hd₂
    have hy_eq : y = fnApp hV v k :=
      (fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hky).symm
    subst hy_eq; subst hd₁; subst hd₂
    have hvk_v : fnApp hV v k ∈ₛ graphVert hV g := (fnApp_mem_of_isMapInto hV hvMap hk_sn).2
    have hvsk_v : fnApp hV v (succSet hV k) ∈ₛ graphVert hV g :=
      (fnApp_mem_of_isMapInto hV hvMap hsk_in').2
    have hch_g : fnApp hV v (succSet hV k) ∈ₛ
        graphChildren hV (descSubgraph hV g (fnApp hV v k))
          (graphPoint hV (descSubgraph hV g (fnApp hV v k))) := by
      rw [graphPoint_descSubgraph, graphChildren_descSubgraph hV
        ((setMem_graphVert_descSubgraph_iff hV).mpr ⟨hvk_v, reachableInGraph_self hV hvk_v⟩)]
      exact (setMem_graphChildren_iff hV).mpr ⟨hvsk_v, hvEdge k hkn⟩
    obtain ⟨c', hc', hsim_c⟩ := (hbisim.2 _ _ hsim_b).1 _ hch_g
    have hb'_sub : b' ∈ₛ graphVert hV (descSubgraph hV g' b') :=
      (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hb'v, reachableInGraph_self hV hb'v⟩
    change c' ∈ₛ graphChildren hV (descSubgraph hV g' b')
      (graphPoint hV (descSubgraph hV g' b')) at hc'
    rw [graphPoint_descSubgraph, graphChildren_descSubgraph hV hb'_sub] at hc'
    have hc'v : c' ∈ₛ graphVert hV g' := ((setMem_graphChildren_iff hV).mp hc').1
    have hvk_sub : fnApp hV v (succSet hV k) ∈ₛ
        graphVert hV (descSubgraph hV g (fnApp hV v k)) :=
      (setMem_graphVert_descSubgraph_iff hV).mpr
        ⟨hvsk_v, reachableInGraph_of_edge hV hvk_v hvsk_v (hvEdge k hkn)⟩
    have hc'_sub : c' ∈ₛ graphVert hV (descSubgraph hV g' b') :=
      (setMem_graphVert_descSubgraph_iff hV).mpr
        ⟨hc'v, reachableInGraph_of_edge hV hb'v hc'v ((setMem_graphChildren_iff hV).mp hc').2⟩
    rw [descSubgraph_descSubgraph hV hg.isDirectedGraph hvk_v hvk_sub,
      descSubgraph_descSubgraph hV hg'.isDirectedGraph hb'v hc'_sub] at hsim_c
    exact ⟨c', fnApp hV v (succSet hV k), descSubgraph hV g (fnApp hV v (succSet hV k)),
      descSubgraph hV g' c', hc'v,
      (fnApp_mem_of_isMapInto hV hvMap hsk_in').1, rfl, rfl, hsim_c⟩
  have hres := omegaSet_induction hV hP_def ps h0 hstep n hn
  obtain ⟨a', y, d₁, d₂, ha', hny, hd₁, hd₂, hsim⟩ :=
    hres ((setMem_succSet_iff hV).mpr (Or.inr rfl))
  change a' ∈ₛ graphVert hV g' at ha'
  change kuratowskiPair hV n y ∈ₛ v at hny
  change d₁ = descSubgraph hV g y at hd₁
  change d₂ = descSubgraph hV g' a' at hd₂
  subst hd₁; subst hd₂
  have hy_eq : y = a := (fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hny).symm.trans hvn
  exact ⟨a', ha', hy_eq ▸ hsim⟩

private lemma isBisimGraphRel_symm {sim : V → V → Prop}
    (hbisim : IsBisimGraphRel hV sim) :
    IsBisimGraphRel hV (fun x y ↦ sim y x) := by
  refine ⟨fun x y hxy ↦ ⟨(hbisim.1 y x hxy).2, (hbisim.1 y x hxy).1⟩, fun g g' hgg' ↦ ?_⟩
  obtain ⟨hfwd, hbwd⟩ := hbisim.2 g' g hgg'
  exact ⟨fun a ha ↦ by obtain ⟨a', ha', hs⟩ := hbwd a ha; exact ⟨a', ha', hs⟩,
    fun b' hb' ↦ by obtain ⟨b, hb, hs⟩ := hfwd b' hb'; exact ⟨b, hb, hs⟩⟩

/-- **Lemma 1** (`main.tex:171-179`): If `sim` is a first-order definable regular bisimulation on
`V` and `g, g'` are `sim`-extensional APGs with `sim g g'`, then `g ≅ g'`. -/
theorem isGraphIso_of_isBisimGraphRel {sim : V → V → Prop}
    (hdef : FODefOn V (fun xs : Fin 2 → V ↦ sim (xs 0) (xs 1)))
    (hreg : IsRegularGraphRel hV sim) (hbisim : IsBisimGraphRel hV sim) {g g' : V}
    (hext : IsGraphSimExt hV sim g) (hext' : IsGraphSimExt hV sim g') (hgg' : sim g g') :
    IsGraphIso hV g g' := by
  have hg := hext.1
  have hg' := hext'.1
  let Q : (Fin 3 → V) → Prop := fun xs ↦
    ∃ a a' d₁ d₂ : V,
      xs 2 = kuratowskiPair hV a a' ∧
      d₁ = descSubgraph hV (xs 0) a ∧
      d₂ = descSubgraph hV (xs 1) a' ∧
      sim d₁ d₂
  have hQ_def : FODefOn V Q :=
    ((FODefOn.eq_kuratowskiPair hV 2 3 4).and
      (((UniformFODef.eq_descSubgraph 5 0 3).foDefOn V hV).and
        (((UniformFODef.eq_descSubgraph 6 1 4).foDefOn V hV).and
          (hdef.relabel ![5, 6])))).ex.ex.ex.ex
  let f := FODefOn.sepSet hV hQ_def ![g, g']
    (cartProd hV (graphVert hV g) (graphVert hV g'))
  have hf_mem : ∀ a a' : V, kuratowskiPair hV a a' ∈ₛ f ↔
      a ∈ₛ graphVert hV g ∧ a' ∈ₛ graphVert hV g' ∧
        sim (descSubgraph hV g a) (descSubgraph hV g' a') := by
    intro a a'
    dsimp only [f]
    rw [FODefOn.setMem_sepSet_iff, setMem_cartProd_iff]
    constructor
    · rintro ⟨⟨x, y, hx, hy, hp⟩, a₁, a₂, d₁, d₂, hp', hd₁, hd₂, hsim⟩
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp hp
      change kuratowskiPair hV a a' = kuratowskiPair hV a₁ a₂ at hp'
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp hp'
      change d₁ = descSubgraph hV g a at hd₁
      change d₂ = descSubgraph hV g' a' at hd₂
      exact ⟨hx, hy, hd₁ ▸ hd₂ ▸ hsim⟩
    · rintro ⟨ha, ha', hsim⟩
      exact ⟨⟨a, a', ha, ha', rfl⟩,
        ⟨a, a', descSubgraph hV g a, descSubgraph hV g' a', rfl, rfl, rfl, hsim⟩⟩
  have hf_map : IsMapInto hV f (graphVert hV g) (graphVert hV g') := by
    refine (isMapInto_iff hV).mpr ⟨fun p hpf ↦ ?_, fun a ha ↦ ?_⟩
    · dsimp only [f] at hpf
      rw [FODefOn.setMem_sepSet_iff, setMem_cartProd_iff] at hpf
      exact hpf.1
    · obtain ⟨a', ha', hsim_a⟩ := bisim_exists_descSubgraph hV hdef hbisim hgg' ha
      refine ⟨a', (hf_mem a a').mpr ⟨ha, ha', hsim_a⟩, fun y hy ↦ ?_⟩
      have hsy := ((hf_mem a y).mp hy).2.2
      exact hext'.2 y a' ((hf_mem a y).mp hy).2.1 ha' (hreg.trans (hreg.symm hsy) hsim_a)
  have hf_bij : IsBijInto hV f (graphVert hV g) (graphVert hV g') := by
    refine (isBijInto_iff_fnApp hV).mpr ⟨hf_map, fun a₁ a₂ ha₁ ha₂ heq ↦ ?_, fun a' ha' ↦ ?_⟩
    · have h1 := ((hf_mem a₁ (fnApp hV f a₁)).mp
        (fnApp_mem_of_isMapInto hV hf_map ha₁).1).2.2
      have h2 := ((hf_mem a₂ (fnApp hV f a₂)).mp
        (fnApp_mem_of_isMapInto hV hf_map ha₂).1).2.2
      rw [heq] at h1
      exact hext.2 a₁ a₂ ha₁ ha₂ (hreg.trans h1 (hreg.symm h2))
    · obtain ⟨a, ha, hsim_sym⟩ := bisim_exists_descSubgraph hV (hdef.relabel ![1, 0])
        (isBisimGraphRel_symm hV hbisim) hgg' ha'
      have hmem : kuratowskiPair hV a a' ∈ₛ f :=
        (hf_mem a a').mpr ⟨ha, ha', hsim_sym⟩
      exact ⟨a, ha, fnApp_eq_of_mem hV (isMapInto_isFn hV hf_map) hmem⟩
  have hf_pt : fnApp hV f (graphPoint hV g) = graphPoint hV g' := by
    apply fnApp_eq_of_mem hV (isMapInto_isFn hV hf_map)
    refine (hf_mem _ _).mpr ⟨hg.point_mem, hg'.point_mem, ?_⟩
    rwa [descSubgraph_point hV hg, descSubgraph_point hV hg']
  refine ⟨hg, hg', f, hf_bij, hf_pt, fun a b ha hb ↦ ?_⟩
  have ha_sub : a ∈ₛ graphVert hV (descSubgraph hV g a) :=
    (setMem_graphVert_descSubgraph_iff hV).mpr ⟨ha, reachableInGraph_self hV ha⟩
  have hfa_v : fnApp hV f a ∈ₛ graphVert hV g' :=
    (fnApp_mem_of_isMapInto hV hf_map ha).2
  have hfa_sub : fnApp hV f a ∈ₛ graphVert hV (descSubgraph hV g' (fnApp hV f a)) :=
    (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hfa_v, reachableInGraph_self hV hfa_v⟩
  have hsim_a : sim (descSubgraph hV g a) (descSubgraph hV g' (fnApp hV f a)) :=
    ((hf_mem a _).mp (fnApp_mem_of_isMapInto hV hf_map ha).1).2.2
  constructor
  · intro hed
    have hb_ch : b ∈ₛ graphChildren hV (descSubgraph hV g a)
        (graphPoint hV (descSubgraph hV g a)) := by
      rw [graphPoint_descSubgraph, graphChildren_descSubgraph hV ha_sub]
      exact (setMem_graphChildren_iff hV).mpr ⟨hb, hed⟩
    obtain ⟨b', hb'_ch, hsim_b'⟩ := (hbisim.2 _ _ hsim_a).1 b hb_ch
    change b' ∈ₛ graphChildren hV (descSubgraph hV g' (fnApp hV f a))
      (graphPoint hV (descSubgraph hV g' (fnApp hV f a))) at hb'_ch
    rw [graphPoint_descSubgraph, graphChildren_descSubgraph hV hfa_sub] at hb'_ch
    have hb'v : b' ∈ₛ graphVert hV g' := ((setMem_graphChildren_iff hV).mp hb'_ch).1
    have hed' : kuratowskiPair hV (fnApp hV f a) b' ∈ₛ graphEdge hV g' :=
      ((setMem_graphChildren_iff hV).mp hb'_ch).2
    have hb_sub : b ∈ₛ graphVert hV (descSubgraph hV g a) :=
      (setMem_graphVert_descSubgraph_iff hV).mpr
        ⟨hb, reachableInGraph_of_edge hV ha hb hed⟩
    have hb'_sub : b' ∈ₛ graphVert hV (descSubgraph hV g' (fnApp hV f a)) :=
      (setMem_graphVert_descSubgraph_iff hV).mpr
        ⟨hb'v, reachableInGraph_of_edge hV hfa_v hb'v hed'⟩
    rw [descSubgraph_descSubgraph hV hg.isDirectedGraph ha hb_sub,
      descSubgraph_descSubgraph hV hg'.isDirectedGraph hfa_v hb'_sub] at hsim_b'
    have hfb_eq : fnApp hV f b = b' :=
      fnApp_eq_of_mem hV (isMapInto_isFn hV hf_map) ((hf_mem b b').mpr ⟨hb, hb'v, hsim_b'⟩)
    rwa [hfb_eq]
  · intro hed'
    have hfb_v : fnApp hV f b ∈ₛ graphVert hV g' :=
      (fnApp_mem_of_isMapInto hV hf_map hb).2
    have hfb_ch : fnApp hV f b ∈ₛ graphChildren hV (descSubgraph hV g' (fnApp hV f a))
        (graphPoint hV (descSubgraph hV g' (fnApp hV f a))) := by
      rw [graphPoint_descSubgraph, graphChildren_descSubgraph hV hfa_sub]
      exact (setMem_graphChildren_iff hV).mpr ⟨hfb_v, hed'⟩
    obtain ⟨c, hc_ch, hsim_c⟩ := (hbisim.2 _ _ hsim_a).2 (fnApp hV f b) hfb_ch
    change c ∈ₛ graphChildren hV (descSubgraph hV g a)
      (graphPoint hV (descSubgraph hV g a)) at hc_ch
    rw [graphPoint_descSubgraph, graphChildren_descSubgraph hV ha_sub] at hc_ch
    have hcv : c ∈ₛ graphVert hV g := ((setMem_graphChildren_iff hV).mp hc_ch).1
    have hed_c : kuratowskiPair hV a c ∈ₛ graphEdge hV g :=
      ((setMem_graphChildren_iff hV).mp hc_ch).2
    have hc_sub : c ∈ₛ graphVert hV (descSubgraph hV g a) :=
      (setMem_graphVert_descSubgraph_iff hV).mpr
        ⟨hcv, reachableInGraph_of_edge hV ha hcv hed_c⟩
    have hfb_sub : fnApp hV f b ∈ₛ graphVert hV (descSubgraph hV g' (fnApp hV f a)) :=
      (setMem_graphVert_descSubgraph_iff hV).mpr
        ⟨hfb_v, reachableInGraph_of_edge hV hfa_v hfb_v hed'⟩
    rw [descSubgraph_descSubgraph hV hg.isDirectedGraph ha hc_sub,
      descSubgraph_descSubgraph hV hg'.isDirectedGraph hfa_v hfb_sub] at hsim_c
    have hsim_b : sim (descSubgraph hV g b) (descSubgraph hV g' (fnApp hV f b)) :=
      ((hf_mem b _).mp (fnApp_mem_of_isMapInto hV hf_map hb).1).2.2
    have hcb : c = b := hext.2 c b hcv hb (hreg.trans hsim_c (hreg.symm hsim_b))
    rwa [← hcb]

/-- **Lemma 2** (`main.tex:181-189`): If `sim` is a regular bisimulation and `g` has a
parentless point and is quasi-`sim`-extensional, then for every `a ∈ V_g \ {p_g}`,
`sim g (g[a]) → approxRel hV g (g[a])`. -/
theorem approxRel_descSubgraph_of_isBisimGraphRel {sim : V → V → Prop}
    (_hreg : IsRegularGraphRel hV sim) (hbisim : IsBisimGraphRel hV sim) {g a : V}
    (hp : HasParentlessPoint hV g) (hq : IsQuasiSimExt hV sim g)
    (ha : a ∈ₛ graphVert hV g) (_hane : a ≠ graphPoint hV g)
    (hsim : sim g (descSubgraph hV g a)) :
    approxRel hV g (descSubgraph hV g a) := by
  have hg := hq.1
  have ha_sub : a ∈ₛ graphVert hV (descSubgraph hV g a) :=
    (setMem_graphVert_descSubgraph_iff hV).mpr ⟨ha, reachableInGraph_self hV ha⟩
  refine (approxRel_iff hV).mpr
    ⟨hg, isAPG_descSubgraph hV hg.isDirectedGraph ha, fun b hb ↦ ?_, fun b' hb' ↦ ?_⟩
  · have hbv : b ∈ₛ graphVert hV g := ((setMem_graphChildren_iff hV).mp hb).1
    have hbed : kuratowskiPair hV (graphPoint hV g) b ∈ₛ graphEdge hV g :=
      ((setMem_graphChildren_iff hV).mp hb).2
    have hbne : b ≠ graphPoint hV g := fun heq ↦
      (hasParentlessPoint_iff hV).mp hp ⟨graphPoint hV g, hg.point_mem, heq ▸ hbed⟩
    obtain ⟨b', hb'_ch, hsim_b'⟩ := (hbisim.2 _ _ hsim).1 b hb
    change b' ∈ₛ graphChildren hV (descSubgraph hV g a)
      (graphPoint hV (descSubgraph hV g a)) at hb'_ch
    have hb'_ch' := hb'_ch
    rw [graphPoint_descSubgraph, graphChildren_descSubgraph hV ha_sub] at hb'_ch'
    have hb'v : b' ∈ₛ graphVert hV g := ((setMem_graphChildren_iff hV).mp hb'_ch').1
    have hb'ed : kuratowskiPair hV a b' ∈ₛ graphEdge hV g :=
      ((setMem_graphChildren_iff hV).mp hb'_ch').2
    have hb'ne : b' ≠ graphPoint hV g := fun heq ↦
      (hasParentlessPoint_iff hV).mp hp ⟨a, ha, heq ▸ hb'ed⟩
    have hb'_sub : b' ∈ₛ graphVert hV (descSubgraph hV g a) :=
      (setMem_graphVert_descSubgraph_iff hV).mpr
        ⟨hb'v, reachableInGraph_of_edge hV ha hb'v hb'ed⟩
    rw [descSubgraph_descSubgraph hV hg.isDirectedGraph ha hb'_sub] at hsim_b'
    have hbb' : b = b' := hq.2 b b' hbv hbne hb'v hb'ne hsim_b'
    subst hbb'
    exact ⟨b, hb'_ch, (descSubgraph_descSubgraph hV hg.isDirectedGraph ha hb'_sub).symm⟩
  · have hb'_ch' := hb'
    change b' ∈ₛ graphChildren hV (descSubgraph hV g a)
      (graphPoint hV (descSubgraph hV g a)) at hb'_ch'
    rw [graphPoint_descSubgraph, graphChildren_descSubgraph hV ha_sub] at hb'_ch'
    have hb'v : b' ∈ₛ graphVert hV g := ((setMem_graphChildren_iff hV).mp hb'_ch').1
    have hb'ed : kuratowskiPair hV a b' ∈ₛ graphEdge hV g :=
      ((setMem_graphChildren_iff hV).mp hb'_ch').2
    have hb'ne : b' ≠ graphPoint hV g := fun heq ↦
      (hasParentlessPoint_iff hV).mp hp ⟨a, ha, heq ▸ hb'ed⟩
    have hb'_sub : b' ∈ₛ graphVert hV (descSubgraph hV g a) :=
      (setMem_graphVert_descSubgraph_iff hV).mpr
        ⟨hb'v, reachableInGraph_of_edge hV ha hb'v hb'ed⟩
    obtain ⟨b, hb_ch, hsim_b⟩ := (hbisim.2 _ _ hsim).2 b' hb'
    have hbv : b ∈ₛ graphVert hV g := ((setMem_graphChildren_iff hV).mp hb_ch).1
    have hbed : kuratowskiPair hV (graphPoint hV g) b ∈ₛ graphEdge hV g :=
      ((setMem_graphChildren_iff hV).mp hb_ch).2
    have hbne : b ≠ graphPoint hV g := fun heq ↦
      (hasParentlessPoint_iff hV).mp hp ⟨graphPoint hV g, hg.point_mem, heq ▸ hbed⟩
    rw [descSubgraph_descSubgraph hV hg.isDirectedGraph ha hb'_sub] at hsim_b
    have hbb' : b = b' := hq.2 b b' hbv hbne hb'v hb'ne hsim_b
    subst hbb'
    exact ⟨b, hb_ch, (descSubgraph_descSubgraph hV hg.isDirectedGraph ha hb'_sub).symm⟩

end Fact1AndLemmas

end Papers.arxiv_2608_21682
