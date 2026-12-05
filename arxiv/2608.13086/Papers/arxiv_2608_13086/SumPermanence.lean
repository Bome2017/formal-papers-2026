module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongqiang Yang, Nada Wu, "Axioms of
   Continuous Separation", arXiv:2608.13086, https://arxiv.org/abs/2608.13086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13086.Defs
public import Papers.arxiv_2608_13086.OptVietoris
public import Papers.arxiv_2608_13086.Basic
public import Papers.arxiv_2608_13086.Extensions

/-!
# Topological Sum Permanence for Continuous Separation

This module formalizes Theorem `sum` of Yang and Wu ("Axioms of Continuous Separation", §2): a
topological sum $\bigoplus_{s \in S} X_s$ is $CT_i$ ($i = 1, 2, 3$) if and only if each summand
$X_s$ is $CT_i$, any finite topological sum of $CT_4$-spaces is $CT_4$, and any $CT_4$ topological
sum has $CT_4$ summands. The full converse for $i = 4$ (finiteness of $S$ for nonempty summands)
is completed in `CT3NotCT4.lean` as a corollary of Theorem `non-T4`.

## Main declarations

- `Papers.arxiv_2608_13086.t1Space_sigma`: $T_1$ permanence under topological sums.
- `Papers.arxiv_2608_13086.ct1Space_sigma_iff`, `ct2Space_sigma_iff`, `ct3Space_sigma_iff`:
  Theorem `sum` for $i = 1, 2, 3$.
- `Papers.arxiv_2608_13086.ct4Space_sigma_of_finite`, `ct4Space_of_sigma`:
  Theorem `sum` ($i = 4$ forward direction and summand necessity).

## Source correspondence

- `Axioms-of-contiuous-separation_2.tex` (`arXiv:2608.13086`):
  - Theorem `sum` (L285–323): `ct1Space_sigma_iff`, `ct2Space_sigma_iff`, `ct3Space_sigma_iff`,
    `ct4Space_sigma_of_finite`, `ct4Space_of_sigma`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13086

open Filter Function Set TopologicalSpace Topology

/-! ### Topological Sum Permanence (`sum`) -/

section TopologicalSum

private lemma isClopen_range_sigmaMk {S : Type*} {X : S → Type*} [∀ s, TopologicalSpace (X s)]
    (s : S) : IsClopen (Set.range (Sigma.mk s : X s → Σ t, X t)) := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_sigma_iff]
    intro t
    by_cases h : t = s
    · subst h; convert isOpen_empty using 1; ext x; simp
    · convert isOpen_univ using 1; ext x; simp [h]
  · rw [isOpen_sigma_iff]
    intro t
    by_cases h : t = s
    · subst h; convert isOpen_univ using 1; ext x; simp
    · convert isOpen_empty using 1; ext x; simp [h]

private lemma isClosedEmbedding_sigmaMk {S : Type*} {X : S → Type*}
    [∀ s, TopologicalSpace (X s)] (s : S) :
    Topology.IsClosedEmbedding (Sigma.mk s : X s → Σ t, X t) :=
  ⟨Topology.IsOpenEmbedding.sigmaMk.isEmbedding, (isClopen_range_sigmaMk s).isClosed⟩

private noncomputable def restrictSigma {S : Type*} {X : S → Type*}
    [∀ s, TopologicalSpace (X s)] (s : S) (A : VietorisCloseds (Σ t, X t)) :
    OptVietorisCloseds (X s) :=
  OptVietorisCloseds.ofIsClosed (A.isClosed.preimage (continuous_sigmaMk (i := s)))

private lemma coe_restrictSigma {S : Type*} {X : S → Type*} [∀ s, TopologicalSpace (X s)]
    (s : S) (A : VietorisCloseds (Σ t, X t)) :
    (restrictSigma s A : Set (X s)) = Sigma.mk s ⁻¹' (A : Set (Σ t, X t)) :=
  OptVietorisCloseds.coe_ofIsClosed _

private lemma continuous_restrictSigma {S : Type*} {X : S → Type*} [∀ s, TopologicalSpace (X s)]
    (s : S) : Continuous (restrictSigma s (X := X)) := by
  rw [OptVietorisCloseds.continuous_iff_upper_lower]
  intro V hV
  have heV : IsOpen ((Sigma.mk s : X s → Σ t, X t) '' V) :=
    (Topology.IsOpenEmbedding.sigmaMk).isOpenMap V hV
  constructor
  · have hpre : restrictSigma s ⁻¹' OptVietorisCloseds.upperOpen V =
        NonemptyCloseds.VietorisSubspace.upperOpen
          (((Sigma.mk s : X s → Σ t, X t) '' V) ∪
            (Set.range (Sigma.mk s : X s → Σ t, X t))ᶜ) := by
      ext B
      simp only [Set.mem_preimage, OptVietorisCloseds.mem_upperOpen_iff, coe_restrictSigma,
        NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff]
      constructor
      · intro hsub ⟨t, y⟩ hmem
        by_cases hts : t = s
        · subst hts; exact Or.inl ⟨y, hsub hmem, rfl⟩
        · exact Or.inr fun ⟨z, hz⟩ ↦ hts (Sigma.ext_iff.mp hz).1.symm
      · rintro hsub x hx
        rcases hsub hx with ⟨z, hzV, hEq⟩ | hnot
        · obtain rfl := sigma_mk_injective hEq; exact hzV
        · exact absurd ⟨x, rfl⟩ hnot
    rw [hpre]
    exact NonemptyCloseds.VietorisSubspace.isOpen_upperOpen
      (heV.union (isClopen_range_sigmaMk s).isClosed.isOpen_compl)
  · have hpre : restrictSigma s ⁻¹' OptVietorisCloseds.lowerOpen V =
        NonemptyCloseds.VietorisSubspace.lowerOpen ((Sigma.mk s : X s → Σ t, X t) '' V) := by
      ext B
      simp only [Set.mem_preimage, OptVietorisCloseds.mem_lowerOpen_iff, coe_restrictSigma,
        NonemptyCloseds.VietorisSubspace.mem_lowerOpen_iff]
      constructor
      · rintro ⟨x, hxB, hxV⟩; exact ⟨⟨s, x⟩, hxB, ⟨x, hxV, rfl⟩⟩
      · rintro ⟨⟨t, y⟩, hyB, ⟨x, hxV, hEq⟩⟩
        obtain ⟨rfl, rfl⟩ := Sigma.ext_iff.mp hEq; exact ⟨x, hyB, hxV⟩
    rw [hpre]
    exact NonemptyCloseds.VietorisSubspace.isOpen_lowerOpen heV

private lemma isOpen_sigmaFst_eq {S : Type*} {X : S → Type*} [∀ s, TopologicalSpace (X s)]
    (s₀ : S) : IsOpen (Sigma.fst ⁻¹' ({s₀} : Set S) : Set (Σ t, X t)) := by
  rw [isOpen_sigma_iff]
  intro t
  by_cases hts : t = s₀
  · subst hts; convert isOpen_univ using 1; ext x; simp
  · convert isOpen_empty using 1; ext x; simp [hts]

private lemma sigma_eq_mk_cast {S : Type*} {X : S → Type*} {s₀ : S} {a : Σ s, X s}
    (ha : a.1 = s₀) : a = ⟨s₀, cast (congrArg X ha) a.2⟩ := by
  rcases a with ⟨s, x⟩; subst ha; rfl

private lemma continuous_sigmaCast {U S : Type*} [TopologicalSpace U] {X : S → Type*}
    [∀ s, TopologicalSpace (X s)] (s₀ : S) (f : U → Σ s, X s) (hf : Continuous f)
    (hs : ∀ u, (f u).1 = s₀) :
    Continuous (fun u ↦ cast (congrArg X (hs u)) (f u).2) := by
  have hcomp : (Sigma.mk s₀ : X s₀ → Σ t, X t) ∘
      (fun u ↦ cast (congrArg X (hs u)) (f u).2) = f := by
    ext1 u; exact (sigma_eq_mk_cast (hs u)).symm
  exact (isClosedEmbedding_sigmaMk s₀).isEmbedding.continuous_iff.mpr (by rw [hcomp]; exact hf)

private lemma restrictSigma_none_not_mem {S : Type*} {X : S → Type*} [∀ s, TopologicalSpace (X s)]
    {s : S} {A : VietorisCloseds (Σ t, X t)} (hA : restrictSigma s A = ⟨none⟩) {y : X s} :
    ⟨s, y⟩ ∉ (A : Set (Σ t, X t)) := fun hy ↦ by
  have hy' : y ∈ (restrictSigma s A : Set (X s)) := by simpa [coe_restrictSigma] using hy
  rw [hA, ← OptVietorisCloseds.empty_def, OptVietorisCloseds.coe_empty] at hy'
  exact hy'

private lemma mem_of_restrictSigma_some {S : Type*} {X : S → Type*} [∀ s, TopologicalSpace (X s)]
    {s : S} {A : VietorisCloseds (Σ t, X t)} {A₀ : VietorisCloseds (X s)}
    (hA : restrictSigma s A = ⟨some A₀⟩) {y : X s} :
    y ∈ (A₀ : Set (X s)) ↔ ⟨s, y⟩ ∈ (A : Set (Σ t, X t)) := by
  have hcoe : (A₀ : Set (X s)) = Sigma.mk s ⁻¹' (A : Set (Σ t, X t)) := by
    rw [← OptVietorisCloseds.coe_ofCloseds A₀, OptVietorisCloseds.ofCloseds_def, ← hA,
      coe_restrictSigma]
  rw [hcoe, Set.mem_preimage]

private lemma disjoint_of_disjoint_restrictSigma {S : Type*} {X : S → Type*}
    [∀ s, TopologicalSpace (X s)] {s : S} {A B : VietorisCloseds (Σ t, X t)}
    {A₀ B₀ : VietorisCloseds (X s)} (hdisj : Disjoint (A : Set (Σ t, X t)) B)
    (hA : restrictSigma s A = ⟨some A₀⟩) (hB : restrictSigma s B = ⟨some B₀⟩) :
    Disjoint (A₀ : Set (X s)) B₀ :=
  Set.disjoint_left.mpr fun _ hzA hzB ↦ Set.disjoint_left.mp hdisj
    ((mem_of_restrictSigma_some hA).mp hzA) ((mem_of_restrictSigma_some hB).mp hzB)

private lemma notMem_restrictSigma {S : Type*} {X : S → Type*} [∀ s, TopologicalSpace (X s)]
    (p : pointClosed (Σ t, X t)) :
    p.1.1.2 ∉ (restrictSigma p.1.1.1 p.1.2 : Set (X p.1.1.1)) := by
  simpa [coe_restrictSigma] using mem_pointClosed_iff.mp p.2

private lemma disjoint_restrictSigma {S : Type*} {X : S → Type*} [∀ s, TopologicalSpace (X s)]
    (s : S) (p : T4Pairs (Σ t, X t)) :
    Disjoint (restrictSigma s p.1.1 : Set (X s)) (restrictSigma s p.1.2) := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  exact Set.disjoint_left.mp (mem_t4Pairs_iff.mp p.2)
    (by simpa [coe_restrictSigma] using hxA) (by simpa [coe_restrictSigma] using hxB)

private lemma extendCT3_restrict_ofCloseds {X : Type*} [TopologicalSpace X] [T1Space X]
    [Nonempty X] (φ : T3Pairs X → VietorisCloseds X × VietorisCloseds X) {x : X}
    {B : OptVietorisCloseds X} {B₀ : VietorisCloseds X} (hB : B = ⟨some B₀⟩)
    (hx : x ∉ (B : Set X)) (hx₀ : x ∉ (B₀ : Set X)) :
    extendCT3Map X φ ⟨(x, B), mem_extT3Pairs_iff.mpr hx⟩ =
      (OptVietorisCloseds.ofCloseds
        (φ ⟨(VietorisCloseds.singleton x, B₀), mem_t3Pairs_iff.mpr
          ⟨by simpa using hx₀, x, VietorisCloseds.coe_singleton x⟩⟩).1,
       OptVietorisCloseds.ofCloseds
        (φ ⟨(VietorisCloseds.singleton x, B₀), mem_t3Pairs_iff.mpr
          ⟨by simpa using hx₀, x, VietorisCloseds.coe_singleton x⟩⟩).2) := by
  have heq : (⟨(x, B), mem_extT3Pairs_iff.mpr hx⟩ : ExtT3Pairs X) =
      ⟨(x, OptVietorisCloseds.ofCloseds B₀), mem_extT3Pairs_iff.mpr
        (by simpa [OptVietorisCloseds.coe_ofCloseds] using hx₀)⟩ :=
    Subtype.ext (Prod.ext rfl hB)
  rw [heq, extendCT3Map_ofCloseds φ x B₀ hx₀]

private lemma extendCT3_restrict_empty {X : Type*} [TopologicalSpace X] [T1Space X] [Nonempty X]
    (φ : T3Pairs X → VietorisCloseds X × VietorisCloseds X) {x : X} {B : OptVietorisCloseds X}
    (hB : B = ⟨none⟩) (hx : x ∉ (B : Set X)) :
    extendCT3Map X φ ⟨(x, B), mem_extT3Pairs_iff.mpr hx⟩ =
      (OptVietorisCloseds.empty, OptVietorisCloseds.ofCloseds ⊤) := by
  have heq : (⟨(x, B), mem_extT3Pairs_iff.mpr hx⟩ : ExtT3Pairs X) =
      ⟨(x, OptVietorisCloseds.empty), by simp⟩ :=
    Subtype.ext (Prod.ext rfl (hB.trans OptVietorisCloseds.empty_def.symm))
  rw [heq, extendCT3Map_empty]

private lemma extendCT4_restrict_ofCloseds {X : Type*} [TopologicalSpace X] [Nonempty X]
    (φ : T4Pairs X → VietorisCloseds X × VietorisCloseds X) {A B : OptVietorisCloseds X}
    {A₀ B₀ : VietorisCloseds X} (hA : A = ⟨some A₀⟩) (hB : B = ⟨some B₀⟩)
    (hAB : Disjoint (A : Set X) B) (hAB₀ : Disjoint (A₀ : Set X) B₀) :
    extendCT4Map X φ ⟨(A, B), mem_extT4Pairs_iff.mpr hAB⟩ =
      (OptVietorisCloseds.ofCloseds (φ ⟨(A₀, B₀), mem_t4Pairs_iff.mpr hAB₀⟩).1,
       OptVietorisCloseds.ofCloseds (φ ⟨(A₀, B₀), mem_t4Pairs_iff.mpr hAB₀⟩).2) := by
  have heq : (⟨(A, B), mem_extT4Pairs_iff.mpr hAB⟩ : ExtT4Pairs X) =
      ⟨(OptVietorisCloseds.ofCloseds A₀, OptVietorisCloseds.ofCloseds B₀), mem_extT4Pairs_iff.mpr
        (by simpa [OptVietorisCloseds.coe_ofCloseds] using hAB₀)⟩ :=
    Subtype.ext (Prod.ext hA hB)
  rw [heq, extendCT4Map_ofCloseds φ A₀ B₀ hAB₀]

private lemma extendCT4_restrict_none_some {X : Type*} [TopologicalSpace X] [Nonempty X]
    (φ : T4Pairs X → VietorisCloseds X × VietorisCloseds X) {A B : OptVietorisCloseds X}
    {B₀ : VietorisCloseds X} (hA : A = ⟨none⟩) (hB : B = ⟨some B₀⟩)
    (hAB : Disjoint (A : Set X) B) :
    extendCT4Map X φ ⟨(A, B), mem_extT4Pairs_iff.mpr hAB⟩ =
      (OptVietorisCloseds.ofCloseds ⊤, OptVietorisCloseds.empty) := by
  have heq : (⟨(A, B), mem_extT4Pairs_iff.mpr hAB⟩ : ExtT4Pairs X) =
      ⟨(OptVietorisCloseds.empty, OptVietorisCloseds.ofCloseds B₀), by simp⟩ :=
    Subtype.ext (Prod.ext (hA.trans OptVietorisCloseds.empty_def.symm) hB)
  rw [heq, extendCT4Map_empty_left]

private lemma extendCT4_restrict_some_none {X : Type*} [TopologicalSpace X] [Nonempty X]
    (φ : T4Pairs X → VietorisCloseds X × VietorisCloseds X) {A B : OptVietorisCloseds X}
    {A₀ : VietorisCloseds X} (hA : A = ⟨some A₀⟩) (hB : B = ⟨none⟩)
    (hAB : Disjoint (A : Set X) B) :
    extendCT4Map X φ ⟨(A, B), mem_extT4Pairs_iff.mpr hAB⟩ =
      (OptVietorisCloseds.empty, OptVietorisCloseds.ofCloseds ⊤) := by
  have heq : (⟨(A, B), mem_extT4Pairs_iff.mpr hAB⟩ : ExtT4Pairs X) =
      ⟨(OptVietorisCloseds.ofCloseds A₀, OptVietorisCloseds.empty), by simp⟩ :=
    Subtype.ext (Prod.ext hA (hB.trans OptVietorisCloseds.empty_def.symm))
  rw [heq, extendCT4Map_empty_right]

private lemma extendCT4_restrict_none_none {X : Type*} [TopologicalSpace X] [Nonempty X]
    (φ : T4Pairs X → VietorisCloseds X × VietorisCloseds X) {A B : OptVietorisCloseds X}
    (hA : A = ⟨none⟩) (hB : B = ⟨none⟩) (hAB : Disjoint (A : Set X) B) :
    extendCT4Map X φ ⟨(A, B), mem_extT4Pairs_iff.mpr hAB⟩ =
      (OptVietorisCloseds.ofCloseds ⊤, OptVietorisCloseds.ofCloseds ⊤) := by
  have heq : (⟨(A, B), mem_extT4Pairs_iff.mpr hAB⟩ : ExtT4Pairs X) =
      ⟨(OptVietorisCloseds.empty, OptVietorisCloseds.empty), by simp⟩ :=
    Subtype.ext (Prod.ext (hA.trans OptVietorisCloseds.empty_def.symm)
      (hB.trans OptVietorisCloseds.empty_def.symm))
  rw [heq, extendCT4Map_empty_both]

/-- A topological sum of $T_1$-spaces is $T_1$. -/
theorem t1Space_sigma {S : Type*} {X : S → Type*} [∀ s, TopologicalSpace (X s)]
    [∀ s, T1Space (X s)] : T1Space (Σ s, X s) := by
  refine ⟨fun ⟨s, x⟩ ↦ ?_⟩
  rw [← isOpen_compl_iff, isOpen_sigma_iff]
  intro t
  by_cases h : t = s
  · subst h; convert (isClosed_singleton (x := x)).isOpen_compl using 1; ext y; simp
  · convert isOpen_univ using 1; ext y; simp [h]

/-- Theorem `sum` ($i = 1$): $\bigoplus_{s \in S} X_s$ is $CT_1$ if and only if each $X_s$ is
$CT_1$. -/
theorem ct1Space_sigma_iff {S : Type*} {X : S → Type*} [∀ s, TopologicalSpace (X s)] :
    CT1Space (Σ s, X s) ↔ ∀ s, CT1Space (X s) := by
  constructor
  · intro h s
    have : CT1Space (Σ t, X t) := h
    have : T1Space (Σ t, X t) := ct1Space_to_t1Space _
    have hsub : CT1Space (Set.range (Sigma.mk s : X s → Σ t, X t)) :=
      ct1Space_of_isClopen _ (isClopen_range_sigmaMk s)
    exact @ct1Space_of_homeomorph _ _ _ _
      (Topology.IsOpenEmbedding.sigmaMk (i := s)).toHomeomorph.symm hsub
  · intro h
    have : ∀ s, T1Space (X s) := fun s ↦ @ct1Space_to_t1Space (X s) _ (h s)
    have : T1Space (Σ s, X s) := t1Space_sigma
    exact ct1Space_of_t1Space

/-- Theorem `sum` ($i = 3$): $\bigoplus_{s \in S} X_s$ is $CT_3$ if and only if each $X_s$ is
$CT_3$. -/
theorem ct3Space_sigma_iff {S : Type*} {X : S → Type*} [∀ s, TopologicalSpace (X s)]
    [∀ s, Nonempty (X s)] [∀ s, T1Space (X s)] :
    @CT3Space (Σ s, X s) _ t1Space_sigma ↔ ∀ s, CT3Space (X s) := by
  have : T1Space (Σ s, X s) := t1Space_sigma
  constructor
  · intro h s
    have hsub : CT3Space (Set.range (Sigma.mk s : X s → Σ t, X t)) :=
      @ct3Space_of_isClopen _ _ t1Space_sigma h _ (isClopen_range_sigmaMk s)
    exact @ct3Space_of_homeomorph _ _ _ _
      (Topology.IsOpenEmbedding.sigmaMk (i := s)).toHomeomorph.symm _ _ hsub
  · intro h
    choose φ hφ using fun s ↦ (ct3Space_iff (X s)).mp (h s)
    rw [ct3Space_iff_pointClosed]
    simp only [isCT3MapPoint_iff]
    let complOpt (s : S) : OptVietorisCloseds (Σ t, X t) :=
      OptVietorisCloseds.ofIsClosed (isClopen_range_sigmaMk s).isOpen.isClosed_compl
    let pieceOpt (p : pointClosed (Σ t, X t)) :
        OptVietorisCloseds (Σ t, X t) × OptVietorisCloseds (Σ t, X t) :=
      let s₀ := p.1.1.1
      let ext := extendCT3Map (X s₀) (φ s₀)
        ⟨(p.1.1.2, restrictSigma s₀ p.1.2), mem_extT3Pairs_iff.mpr
          (by simpa [coe_restrictSigma] using mem_pointClosed_iff.mp p.2)⟩
      ((closedEmbPushOpt (isClosedEmbedding_sigmaMk s₀) ext.1).union (complOpt s₀),
       closedEmbPushOpt (isClosedEmbedding_sigmaMk s₀) ext.2)
    have hpiece_cont : Continuous pieceOpt := by
      rw [continuous_iff_continuousAt]
      intro p₀
      let s₀ := p₀.1.1.1
      let U : Set (pointClosed (Σ t, X t)) := {p | p.1.1.1 = s₀}
      have hUopen : IsOpen U :=
        (isOpen_sigmaFst_eq s₀).preimage (continuous_fst.comp continuous_subtype_val)
      have hfst : Continuous (fun p : U ↦ cast (congrArg X p.2) p.1.1.1.2) :=
        continuous_sigmaCast s₀ (fun p : U ↦ p.1.1.1)
          (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) fun p ↦ p.2
      let liftU : U → ExtT3Pairs (X s₀) := fun p ↦
        ⟨(cast (congrArg X p.2) p.1.1.1.2, restrictSigma s₀ p.1.1.2), by
          rw [mem_extT3Pairs_iff, coe_restrictSigma, Set.mem_preimage,
            ← sigma_eq_mk_cast p.2]
          exact mem_pointClosed_iff.mp p.1.2⟩
      have hext_cont : Continuous (fun p : U ↦ extendCT3Map (X s₀) (φ s₀) (liftU p)) :=
        (continuous_extendCT3Map (hφ s₀)).comp (Continuous.subtype_mk (hfst.prodMk
          ((continuous_restrictSigma s₀).comp
            (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))) _)
      let g : U → OptVietorisCloseds (Σ t, X t) × OptVietorisCloseds (Σ t, X t) := fun p ↦
        ((closedEmbPushOpt (isClosedEmbedding_sigmaMk s₀)
            (extendCT3Map (X s₀) (φ s₀) (liftU p)).1).union (complOpt s₀),
         closedEmbPushOpt (isClosedEmbedding_sigmaMk s₀)
            (extendCT3Map (X s₀) (φ s₀) (liftU p)).2)
      have hg_cont : Continuous g :=
        (OptVietorisCloseds.continuous_union.comp
          (((continuous_closedEmbPushOpt (isClosedEmbedding_sigmaMk s₀)).comp
            (continuous_fst.comp hext_cont)).prodMk continuous_const)).prodMk
          ((continuous_closedEmbPushOpt (isClosedEmbedding_sigmaMk s₀)).comp
            (continuous_snd.comp hext_cont))
      have hOn : ContinuousOn pieceOpt U := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine hg_cont.congr fun p ↦ ?_
        rcases p with ⟨⟨⟨⟨t, x⟩, B⟩, hmem⟩, hts⟩
        change t = s₀ at hts; subst hts; rfl
      exact hOn.continuousAt (hUopen.mem_nhds rfl)
    have hne1 : ∀ p : pointClosed (Σ t, X t), ((pieceOpt p).1 : Set (Σ t, X t)).Nonempty := by
      intro p
      obtain ⟨⟨t, y⟩, hyB⟩ := p.1.2.nonempty
      refine ⟨⟨t, y⟩, ?_⟩
      simp only [pieceOpt, OptVietorisCloseds.coe_union, Set.mem_union,
        coe_closedEmbPushOpt, Set.mem_image, complOpt, OptVietorisCloseds.coe_ofIsClosed,
        Set.mem_compl_iff, Set.mem_range, not_exists]
      by_cases hts : t = p.1.1.1
      · subst hts; left; refine ⟨y, ?_, rfl⟩
        cases hopt' : (restrictSigma p.1.1.1 p.1.2).toOption with
        | none =>
          exact absurd hyB (restrictSigma_none_not_mem (congrArg OptVietorisCloseds.mk hopt'))
        | some B₀ =>
          have hopt := congrArg OptVietorisCloseds.mk hopt'
          have hy₀ := (mem_of_restrictSigma_some hopt).mpr hyB
          have hx₀ : p.1.1.2 ∉ (B₀ : Set (X p.1.1.1)) := fun hmem ↦
            (mem_pointClosed_iff.mp p.2) ((mem_of_restrictSigma_some hopt).mp hmem)
          have hsep := (isCT3Map_iff.mp (hφ p.1.1.1)).2
            ⟨(VietorisCloseds.singleton p.1.1.2, B₀), mem_t3Pairs_iff.mpr
              ⟨by simpa using hx₀, p.1.1.2, VietorisCloseds.coe_singleton _⟩⟩
          rw [extendCT3_restrict_ofCloseds (φ p.1.1.1) hopt (notMem_restrictSigma p) hx₀]
          have hy1 : y ∈ ((φ p.1.1.1 _).1 : Set (X p.1.1.1)) :=
            (hsep.1 ▸ Set.mem_univ _).resolve_right (Set.disjoint_left.mp hsep.2.2 hy₀)
          simpa [OptVietorisCloseds.coe_ofCloseds] using hy1
      · right; intro z hz; exact hts (Sigma.ext_iff.mp hz).1.symm
    have hne2 : ∀ p : pointClosed (Σ t, X t), ((pieceOpt p).2 : Set (Σ t, X t)).Nonempty := by
      intro p
      refine ⟨p.1.1, ?_⟩
      simp only [pieceOpt, coe_closedEmbPushOpt, Set.mem_image]
      refine ⟨p.1.1.2, ?_, rfl⟩
      cases hopt' : (restrictSigma p.1.1.1 p.1.2).toOption with
      | none =>
        rw [extendCT3_restrict_empty (φ p.1.1.1) (congrArg OptVietorisCloseds.mk hopt')
          (notMem_restrictSigma p)]
        simp [OptVietorisCloseds.coe_ofCloseds, VietorisCloseds.coe_top]
      | some B₀ =>
        have hopt := congrArg OptVietorisCloseds.mk hopt'
        have hx₀ : p.1.1.2 ∉ (B₀ : Set (X p.1.1.1)) := fun hmem ↦
          (mem_pointClosed_iff.mp p.2) ((mem_of_restrictSigma_some hopt).mp hmem)
        rw [extendCT3_restrict_ofCloseds (φ p.1.1.1) hopt (notMem_restrictSigma p) hx₀]
        have hsep := (isCT3Map_iff.mp (hφ p.1.1.1)).2
          ⟨(VietorisCloseds.singleton p.1.1.2, B₀), mem_t3Pairs_iff.mpr
            ⟨by simpa using hx₀, p.1.1.2, VietorisCloseds.coe_singleton _⟩⟩
        have hx1 : p.1.1.2 ∉ ((φ p.1.1.1 _).1 : Set (X p.1.1.1)) :=
          Set.disjoint_left.mp hsep.2.1 (by simp)
        simpa [OptVietorisCloseds.coe_ofCloseds] using
          (hsep.1 ▸ Set.mem_univ _).resolve_left hx1
    refine ⟨fun p ↦ (extractCloseds (fun q ↦ (pieceOpt q).1) hne1 p,
        extractCloseds (fun q ↦ (pieceOpt q).2) hne2 p),
      (continuous_extractCloseds (continuous_fst.comp hpiece_cont) hne1).prodMk
        (continuous_extractCloseds (continuous_snd.comp hpiece_cont) hne2), fun p ↦ ?_⟩
    cases hopt' : (restrictSigma p.1.1.1 p.1.2).toOption with
    | none =>
      have hopt := congrArg OptVietorisCloseds.mk hopt'
      have heq := extendCT3_restrict_empty (φ p.1.1.1) hopt (notMem_restrictSigma p)
      refine ⟨?_, ?_, ?_⟩
      · ext ⟨t, y⟩
        simp only [coe_extractCloseds, pieceOpt, OptVietorisCloseds.coe_union,
          coe_closedEmbPushOpt, complOpt, OptVietorisCloseds.coe_ofIsClosed, Set.mem_union,
          Set.mem_image, Set.mem_compl_iff, Set.mem_range, not_exists, Set.mem_univ, iff_true]
        rw [heq]
        by_cases hts : t = p.1.1.1
        · subst hts; right
          exact ⟨y, by simp [OptVietorisCloseds.coe_ofCloseds, VietorisCloseds.coe_top], rfl⟩
        · left; right; intro z hz; exact hts (Sigma.ext_iff.mp hz).1.symm
      · rw [← SetLike.mem_coe]
        simp only [coe_extractCloseds, pieceOpt, OptVietorisCloseds.coe_union,
          coe_closedEmbPushOpt, complOpt, OptVietorisCloseds.coe_ofIsClosed, Set.mem_union,
          Set.mem_image, Set.mem_compl_iff, Set.mem_range]
        rw [heq]
        rintro (⟨y, hy, _⟩ | hnot)
        · simp at hy
        · exact hnot ⟨p.1.1.2, rfl⟩
      · rw [Set.disjoint_left]
        rintro ⟨t, y⟩ hyB hy2
        simp only [coe_extractCloseds, pieceOpt, coe_closedEmbPushOpt, Set.mem_image] at hy2
        obtain ⟨z, -, hEq⟩ := hy2
        obtain rfl := (Sigma.ext_iff.mp hEq).1
        exact restrictSigma_none_not_mem hopt hyB
    | some B₀ =>
      have hopt := congrArg OptVietorisCloseds.mk hopt'
      have hx₀ : p.1.1.2 ∉ (B₀ : Set (X p.1.1.1)) := fun hmem ↦
        (mem_pointClosed_iff.mp p.2) ((mem_of_restrictSigma_some hopt).mp hmem)
      have heq := extendCT3_restrict_ofCloseds (φ p.1.1.1) hopt (notMem_restrictSigma p) hx₀
      have hsep := (isCT3Map_iff.mp (hφ p.1.1.1)).2
        ⟨(VietorisCloseds.singleton p.1.1.2, B₀), mem_t3Pairs_iff.mpr
          ⟨by simpa using hx₀, p.1.1.2, VietorisCloseds.coe_singleton _⟩⟩
      refine ⟨?_, ?_, ?_⟩
      · ext ⟨t, y⟩
        simp only [coe_extractCloseds, pieceOpt, OptVietorisCloseds.coe_union,
          coe_closedEmbPushOpt, complOpt, OptVietorisCloseds.coe_ofIsClosed, Set.mem_union,
          Set.mem_image, Set.mem_compl_iff, Set.mem_range, not_exists, Set.mem_univ, iff_true]
        rw [heq]
        by_cases hts : t = p.1.1.1
        · subst hts
          rcases hsep.1 ▸ Set.mem_univ y with hy1 | hy2
          · left; left; exact ⟨y, by simpa [OptVietorisCloseds.coe_ofCloseds] using hy1, rfl⟩
          · right; exact ⟨y, by simpa [OptVietorisCloseds.coe_ofCloseds] using hy2, rfl⟩
        · left; right; intro z hz; exact hts (Sigma.ext_iff.mp hz).1.symm
      · rw [← SetLike.mem_coe]
        simp only [coe_extractCloseds, pieceOpt, OptVietorisCloseds.coe_union,
          coe_closedEmbPushOpt, complOpt, OptVietorisCloseds.coe_ofIsClosed, Set.mem_union,
          Set.mem_image, Set.mem_compl_iff, Set.mem_range]
        rw [heq]
        rintro (⟨y, hy, hEq⟩ | hnot)
        · obtain rfl := sigma_mk_injective hEq
          exact Set.disjoint_left.mp hsep.2.1
            ((VietorisCloseds.coe_singleton p.1.1.2).symm ▸ Set.mem_singleton p.1.1.2)
            (by simpa [OptVietorisCloseds.coe_ofCloseds] using hy)
        · exact hnot ⟨p.1.1.2, rfl⟩
      · rw [Set.disjoint_left]
        rintro ⟨t, y⟩ hyB hy2
        simp only [coe_extractCloseds, pieceOpt, coe_closedEmbPushOpt, Set.mem_image] at hy2
        rw [heq] at hy2
        obtain ⟨z, hz, hEq⟩ := hy2
        obtain ⟨rfl, rfl⟩ := Sigma.ext_iff.mp hEq
        have hyB₀ := (mem_of_restrictSigma_some hopt).mpr hyB
        exact Set.disjoint_left.mp hsep.2.2 hyB₀
          (by simpa [OptVietorisCloseds.coe_ofCloseds] using hz)

/-- Theorem `sum` ($i = 2$): $\bigoplus_{s \in S} X_s$ is $CT_2$ if and only if each $X_s$ is
$CT_2$. -/
theorem ct2Space_sigma_iff {S : Type*} {X : S → Type*} [∀ s, TopologicalSpace (X s)]
    [∀ s, T1Space (X s)] :
    @CT2Space (Σ s, X s) _ t1Space_sigma ↔ ∀ s, CT2Space (X s) := by
  classical
  have : T1Space (Σ s, X s) := t1Space_sigma
  constructor
  · intro h s
    have hsub : CT2Space (Set.range (Sigma.mk s : X s → Σ t, X t)) :=
      @ct2Space_of_isClopen _ _ t1Space_sigma h _ (isClopen_range_sigmaMk s)
    exact @ct2Space_of_homeomorph _ _ _ _
      (Topology.IsOpenEmbedding.sigmaMk (i := s)).toHomeomorph.symm _ _ hsub
  · intro h
    choose φ hφ using fun s ↦ (ct2Space_iff_offDiag (X s)).mp (h s)
    rw [ct2Space_iff_offDiag]
    simp only [isCT2MapOffDiag_iff]
    let rangeOpt (s : S) : OptVietorisCloseds (Σ t, X t) :=
      OptVietorisCloseds.ofIsClosed (isClopen_range_sigmaMk s).isClosed
    let complOpt (s : S) : OptVietorisCloseds (Σ t, X t) :=
      OptVietorisCloseds.ofIsClosed (isClopen_range_sigmaMk s).isOpen.isClosed_compl
    let pieceOpt (p : offDiag (Σ t, X t)) :
        OptVietorisCloseds (Σ t, X t) × OptVietorisCloseds (Σ t, X t) :=
      if hsame : p.1.1.1 = p.1.2.1 then
        let s₀ := p.1.1.1
        let q : offDiag (X s₀) := ⟨(p.1.1.2, cast (congrArg X hsame.symm) p.1.2.2),
          mem_offDiag_iff.mpr fun heq ↦ (mem_offDiag_iff.mp p.2)
            (Sigma.ext hsame (by dsimp only at heq; exact (heq_of_eq heq).trans (cast_heq _ _)))⟩
        let res := φ s₀ q
        ((closedEmbPushOpt (isClosedEmbedding_sigmaMk s₀)
            (OptVietorisCloseds.ofCloseds res.1)).union (complOpt s₀),
         closedEmbPushOpt (isClosedEmbedding_sigmaMk s₀) (OptVietorisCloseds.ofCloseds res.2))
      else
        (complOpt p.1.1.1, rangeOpt p.1.1.1)
    have hpiece_cont : Continuous pieceOpt := by
      rw [continuous_iff_continuousAt]
      intro p₀
      by_cases hsame₀ : p₀.1.1.1 = p₀.1.2.1
      · let s₀ := p₀.1.1.1
        let U : Set (offDiag (Σ t, X t)) := {p | p.1.1.1 = s₀ ∧ p.1.2.1 = s₀}
        have hUopen : IsOpen U :=
          (((isOpen_sigmaFst_eq s₀).preimage continuous_fst).inter
            ((isOpen_sigmaFst_eq s₀).preimage continuous_snd)).preimage continuous_subtype_val
        have hf1 : Continuous (fun p : U ↦ cast (congrArg X p.2.1) p.1.1.1.2) :=
          continuous_sigmaCast s₀ (fun p : U ↦ p.1.1.1)
            (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) fun p ↦ p.2.1
        have hf2 : Continuous (fun p : U ↦ cast (congrArg X p.2.2) p.1.1.2.2) :=
          continuous_sigmaCast s₀ (fun p : U ↦ p.1.1.2)
            (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) fun p ↦ p.2.2
        let liftU : U → offDiag (X s₀) := fun p ↦
          ⟨(cast (congrArg X p.2.1) p.1.1.1.2, cast (congrArg X p.2.2) p.1.1.2.2),
            mem_offDiag_iff.mpr fun heq ↦ (mem_offDiag_iff.mp p.1.2)
              ((sigma_eq_mk_cast p.2.1).trans
                ((congrArg (Sigma.mk s₀) heq).trans (sigma_eq_mk_cast p.2.2).symm))⟩
        have hlift_cont : Continuous liftU := Continuous.subtype_mk (hf1.prodMk hf2) _
        have hφ_cont : Continuous (fun p : U ↦ φ s₀ (liftU p)) :=
          (isCT2MapOffDiag_iff.mp (hφ s₀)).1.comp hlift_cont
        let g : U → OptVietorisCloseds (Σ t, X t) × OptVietorisCloseds (Σ t, X t) := fun p ↦
          ((closedEmbPushOpt (isClosedEmbedding_sigmaMk s₀)
              (OptVietorisCloseds.ofCloseds (φ s₀ (liftU p)).1)).union (complOpt s₀),
           closedEmbPushOpt (isClosedEmbedding_sigmaMk s₀)
              (OptVietorisCloseds.ofCloseds (φ s₀ (liftU p)).2))
        have hg_cont : Continuous g :=
          (OptVietorisCloseds.continuous_union.comp
            (((continuous_closedEmbPushOpt (isClosedEmbedding_sigmaMk s₀)).comp
              (OptVietorisCloseds.continuous_ofCloseds.comp
                (continuous_fst.comp hφ_cont))).prodMk continuous_const)).prodMk
            ((continuous_closedEmbPushOpt (isClosedEmbedding_sigmaMk s₀)).comp
              (OptVietorisCloseds.continuous_ofCloseds.comp (continuous_snd.comp hφ_cont)))
        have hOn : ContinuousOn pieceOpt U := by
          rw [continuousOn_iff_continuous_domRestrict]
          refine hg_cont.congr fun p ↦ ?_
          rcases p with ⟨⟨⟨⟨t₁, x₁⟩, ⟨t₂, x₂⟩⟩, hne⟩, h1, h2⟩
          change t₁ = s₀ at h1; change t₂ = s₀ at h2
          subst h1; subst h2
          simp only [Set.domRestrict_apply, pieceOpt, g, liftU, cast_eq, ↓reduceDIte]
        exact hOn.continuousAt (hUopen.mem_nhds ⟨rfl, hsame₀.symm⟩)
      · let s₀ := p₀.1.1.1
        let t₀ := p₀.1.2.1
        let U : Set (offDiag (Σ t, X t)) := {p | p.1.1.1 = s₀ ∧ p.1.2.1 = t₀}
        have hUopen : IsOpen U :=
          (((isOpen_sigmaFst_eq s₀).preimage continuous_fst).inter
            ((isOpen_sigmaFst_eq t₀).preimage continuous_snd)).preimage continuous_subtype_val
        have hOn : ContinuousOn pieceOpt U := by
          rw [continuousOn_iff_continuous_domRestrict]
          refine (continuous_const (y := (complOpt s₀, rangeOpt s₀))).congr fun p ↦ ?_
          rcases p with ⟨p, h1, h2⟩
          have hdiff : p.1.1.1 ≠ p.1.2.1 := by rw [h1, h2]; exact hsame₀
          rw [Set.domRestrict_apply]
          dsimp only [pieceOpt]
          rw [dite_eq_right (fun h ↦ hdiff h), h1]
        exact hOn.continuousAt (hUopen.mem_nhds ⟨rfl, rfl⟩)
    have hne1 : ∀ p : offDiag (Σ t, X t), ((pieceOpt p).1 : Set (Σ t, X t)).Nonempty := fun p ↦ by
      refine ⟨p.1.2, ?_⟩
      by_cases hsame : p.1.1.1 = p.1.2.1
      · rcases p with ⟨⟨⟨s₁, x₁⟩, ⟨s₂, x₂⟩⟩, hne⟩
        change s₁ = s₂ at hsame; subst hsame
        simp only [pieceOpt, ↓reduceDIte, OptVietorisCloseds.coe_union, Set.mem_union,
          coe_closedEmbPushOpt, Set.mem_image, OptVietorisCloseds.coe_ofCloseds]
        left; refine ⟨x₂, ?_, rfl⟩
        have hsep := (isCT2MapOffDiag_iff.mp (hφ s₁)).2 ⟨(x₁, x₂),
          mem_offDiag_iff.mpr fun heq ↦ (mem_offDiag_iff.mp hne) (congrArg (Sigma.mk s₁) heq)⟩
        exact (hsep.1 ▸ Set.mem_univ x₂).resolve_right hsep.2.2
      · simp only [pieceOpt, hsame, ↓reduceDIte, complOpt, OptVietorisCloseds.coe_ofIsClosed,
          Set.mem_compl_iff, Set.mem_range]
        rintro ⟨y, hy⟩; exact hsame (Sigma.ext_iff.mp hy).1
    have hne2 : ∀ p : offDiag (Σ t, X t), ((pieceOpt p).2 : Set (Σ t, X t)).Nonempty := fun p ↦ by
      refine ⟨p.1.1, ?_⟩
      by_cases hsame : p.1.1.1 = p.1.2.1
      · rcases p with ⟨⟨⟨s₁, x₁⟩, ⟨s₂, x₂⟩⟩, hne⟩
        change s₁ = s₂ at hsame; subst hsame
        simp only [pieceOpt, ↓reduceDIte, coe_closedEmbPushOpt, Set.mem_image,
          OptVietorisCloseds.coe_ofCloseds]
        refine ⟨x₁, ?_, rfl⟩
        have hsep := (isCT2MapOffDiag_iff.mp (hφ s₁)).2 ⟨(x₁, x₂),
          mem_offDiag_iff.mpr fun heq ↦ (mem_offDiag_iff.mp hne) (congrArg (Sigma.mk s₁) heq)⟩
        exact (hsep.1 ▸ Set.mem_univ x₁).resolve_left hsep.2.1
      · simp [pieceOpt, hsame, rangeOpt, OptVietorisCloseds.coe_ofIsClosed]
    refine ⟨fun p ↦ (extractCloseds (fun q ↦ (pieceOpt q).1) hne1 p,
        extractCloseds (fun q ↦ (pieceOpt q).2) hne2 p),
      (continuous_extractCloseds (continuous_fst.comp hpiece_cont) hne1).prodMk
        (continuous_extractCloseds (continuous_snd.comp hpiece_cont) hne2), fun p ↦ ?_⟩
    by_cases hsame : p.1.1.1 = p.1.2.1
    · rcases p with ⟨⟨⟨s₁, x₁⟩, ⟨s₂, x₂⟩⟩, hne⟩
      change s₁ = s₂ at hsame; subst hsame
      have hsep := (isCT2MapOffDiag_iff.mp (hφ s₁)).2 ⟨(x₁, x₂),
        mem_offDiag_iff.mpr fun heq ↦ (mem_offDiag_iff.mp hne) (congrArg (Sigma.mk s₁) heq)⟩
      refine ⟨?_, ?_, ?_⟩
      · ext ⟨t, y⟩
        simp only [coe_extractCloseds, pieceOpt, ↓reduceDIte, OptVietorisCloseds.coe_union,
          coe_closedEmbPushOpt, OptVietorisCloseds.coe_ofCloseds, complOpt,
          OptVietorisCloseds.coe_ofIsClosed, Set.mem_union, Set.mem_image, Set.mem_compl_iff,
          Set.mem_range, not_exists, Set.mem_univ, iff_true]
        by_cases hts : t = s₁
        · subst hts
          rcases hsep.1 ▸ Set.mem_univ y with hy1 | hy2
          · left; left; exact ⟨y, hy1, rfl⟩
          · right; exact ⟨y, hy2, rfl⟩
        · left; right; intro z hz; exact hts (Sigma.ext_iff.mp hz).1.symm
      · rw [← SetLike.mem_coe]
        simp only [coe_extractCloseds, pieceOpt, ↓reduceDIte, OptVietorisCloseds.coe_union,
          coe_closedEmbPushOpt, OptVietorisCloseds.coe_ofCloseds, complOpt,
          OptVietorisCloseds.coe_ofIsClosed, Set.mem_union, Set.mem_image, Set.mem_compl_iff,
          Set.mem_range]
        rintro (⟨y, hy, hEq⟩ | hnot)
        · obtain rfl := sigma_mk_injective hEq; exact hsep.2.1 hy
        · exact hnot ⟨x₁, rfl⟩
      · rw [← SetLike.mem_coe]
        simp only [coe_extractCloseds, pieceOpt, ↓reduceDIte, coe_closedEmbPushOpt,
          OptVietorisCloseds.coe_ofCloseds, Set.mem_image]
        rintro ⟨y, hy, hEq⟩
        obtain rfl := sigma_mk_injective hEq; exact hsep.2.2 hy
    · refine ⟨?_, ?_, ?_⟩
      · ext ⟨t, y⟩
        simp only [coe_extractCloseds, pieceOpt, hsame, ↓reduceDIte, complOpt, rangeOpt,
          OptVietorisCloseds.coe_ofIsClosed, Set.mem_union, Set.mem_compl_iff, Set.mem_range,
          Set.mem_univ, iff_true]
        by_cases hts : t = p.1.1.1
        · subst hts; right; exact ⟨y, rfl⟩
        · left; rintro ⟨z, hz⟩; exact hts (Sigma.ext_iff.mp hz).1.symm
      · rw [← SetLike.mem_coe]
        simp only [coe_extractCloseds, pieceOpt, hsame, ↓reduceDIte, complOpt,
          OptVietorisCloseds.coe_ofIsClosed, Set.mem_compl_iff, Set.mem_range]
        intro hnot; exact hnot ⟨p.1.1.2, rfl⟩
      · rw [← SetLike.mem_coe]
        simp only [coe_extractCloseds, pieceOpt, hsame, ↓reduceDIte, rangeOpt,
          OptVietorisCloseds.coe_ofIsClosed, Set.mem_range]
        rintro ⟨y, hy⟩; exact hsame (Sigma.ext_iff.mp hy).1

/-- Theorem `sum` ($i = 4$, forward direction): a finite topological sum of $CT_4$-spaces is
$CT_4$. (The converse, that any $CT_4$ topological sum of nonempty spaces has finite index set, is
proved in `CT3NotCT4.lean` as a corollary of Theorem `non-T4`.) -/
theorem ct4Space_sigma_of_finite {S : Type*} [Finite S] {X : S → Type*}
    [∀ s, TopologicalSpace (X s)] [∀ s, Nonempty (X s)] [∀ s, T1Space (X s)]
    (h : ∀ s, CT4Space (X s)) :
    @CT4Space (Σ s, X s) _ t1Space_sigma := by
  have : T1Space (Σ s, X s) := t1Space_sigma
  choose φ hφ using fun s ↦ (ct4Space_iff (X s)).mp (h s)
  rw [ct4Space_iff]
  simp only [isCT4Map_iff]
  let pieceMap (s : S) (p : T4Pairs (Σ t, X t)) :
      OptVietorisCloseds (Σ t, X t) × OptVietorisCloseds (Σ t, X t) :=
    let res := extendCT4Map (X s) (φ s)
      ⟨(restrictSigma s p.1.1, restrictSigma s p.1.2),
        mem_extT4Pairs_iff.mpr (disjoint_restrictSigma s p)⟩
    (closedEmbPushOpt (isClosedEmbedding_sigmaMk s) res.1,
     closedEmbPushOpt (isClosedEmbedding_sigmaMk s) res.2)
  have hpiece_cont : ∀ s, Continuous (pieceMap s) := fun s ↦ by
    have harg : Continuous (fun p : T4Pairs (Σ t, X t) ↦
        (⟨(restrictSigma s p.1.1, restrictSigma s p.1.2),
          mem_extT4Pairs_iff.mpr (disjoint_restrictSigma s p)⟩ : ExtT4Pairs (X s))) :=
      Continuous.subtype_mk (((continuous_restrictSigma s).comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
        ((continuous_restrictSigma s).comp (continuous_snd.comp continuous_subtype_val))) _
    exact ((continuous_closedEmbPushOpt (isClosedEmbedding_sigmaMk s)).prodMap
      (continuous_closedEmbPushOpt (isClosedEmbedding_sigmaMk s))).comp
      ((continuous_extendCT4Map (hφ s)).comp harg)
  let totalOpt (p : T4Pairs (Σ t, X t)) :
      OptVietorisCloseds (Σ t, X t) × OptVietorisCloseds (Σ t, X t) :=
    (OptVietorisCloseds.iUnion (fun s ↦ (pieceMap s p).1),
     OptVietorisCloseds.iUnion (fun s ↦ (pieceMap s p).2))
  have htotal_cont : Continuous totalOpt :=
    (OptVietorisCloseds.continuous_iUnion fun s ↦ continuous_fst.comp (hpiece_cont s)).prodMk
      (OptVietorisCloseds.continuous_iUnion fun s ↦ continuous_snd.comp (hpiece_cont s))
  have hne1 : ∀ p : T4Pairs (Σ t, X t), ((totalOpt p).1 : Set (Σ t, X t)).Nonempty := fun p ↦ by
    obtain ⟨⟨s, y⟩, hyB⟩ := p.1.2.nonempty
    refine ⟨⟨s, y⟩, ?_⟩
    simp only [totalOpt, OptVietorisCloseds.coe_iUnion, Set.mem_iUnion, pieceMap,
      coe_closedEmbPushOpt, Set.mem_image]
    refine ⟨s, y, ?_, rfl⟩
    cases hA' : (restrictSigma s p.1.1).toOption with
    | none =>
      cases hB' : (restrictSigma s p.1.2).toOption with
      | none => exact absurd hyB (restrictSigma_none_not_mem (congrArg OptVietorisCloseds.mk hB'))
      | some B₀ =>
        rw [extendCT4_restrict_none_some (φ s) (congrArg OptVietorisCloseds.mk hA')
          (congrArg OptVietorisCloseds.mk hB') (disjoint_restrictSigma s p)]
        simp [OptVietorisCloseds.coe_ofCloseds, VietorisCloseds.coe_top]
    | some A₀ =>
      cases hB' : (restrictSigma s p.1.2).toOption with
      | none => exact absurd hyB (restrictSigma_none_not_mem (congrArg OptVietorisCloseds.mk hB'))
      | some B₀ =>
        have hA := congrArg OptVietorisCloseds.mk hA'
        have hB := congrArg OptVietorisCloseds.mk hB'
        have hdisjAB := disjoint_of_disjoint_restrictSigma (mem_t4Pairs_iff.mp p.2) hA hB
        have hsep := (isCT4Map_iff.mp (hφ s)).2 ⟨(A₀, B₀), mem_t4Pairs_iff.mpr hdisjAB⟩
        rw [extendCT4_restrict_ofCloseds (φ s) hA hB (disjoint_restrictSigma s p) hdisjAB]
        have hy1 := (hsep.1 ▸ Set.mem_univ y).resolve_right
          (Set.disjoint_left.mp hsep.2.2 ((mem_of_restrictSigma_some hB).mpr hyB))
        simpa [OptVietorisCloseds.coe_ofCloseds] using hy1
  have hne2 : ∀ p : T4Pairs (Σ t, X t), ((totalOpt p).2 : Set (Σ t, X t)).Nonempty := fun p ↦ by
    obtain ⟨⟨s, y⟩, hyA⟩ := p.1.1.nonempty
    refine ⟨⟨s, y⟩, ?_⟩
    simp only [totalOpt, OptVietorisCloseds.coe_iUnion, Set.mem_iUnion, pieceMap,
      coe_closedEmbPushOpt, Set.mem_image]
    refine ⟨s, y, ?_, rfl⟩
    cases hA' : (restrictSigma s p.1.1).toOption with
    | none => exact absurd hyA (restrictSigma_none_not_mem (congrArg OptVietorisCloseds.mk hA'))
    | some A₀ =>
      cases hB' : (restrictSigma s p.1.2).toOption with
      | none =>
        rw [extendCT4_restrict_some_none (φ s) (congrArg OptVietorisCloseds.mk hA')
          (congrArg OptVietorisCloseds.mk hB') (disjoint_restrictSigma s p)]
        simp [OptVietorisCloseds.coe_ofCloseds, VietorisCloseds.coe_top]
      | some B₀ =>
        have hA := congrArg OptVietorisCloseds.mk hA'
        have hB := congrArg OptVietorisCloseds.mk hB'
        have hdisjAB := disjoint_of_disjoint_restrictSigma (mem_t4Pairs_iff.mp p.2) hA hB
        have hsep := (isCT4Map_iff.mp (hφ s)).2 ⟨(A₀, B₀), mem_t4Pairs_iff.mpr hdisjAB⟩
        rw [extendCT4_restrict_ofCloseds (φ s) hA hB (disjoint_restrictSigma s p) hdisjAB]
        have hy2 := (hsep.1 ▸ Set.mem_univ y).resolve_left
          (Set.disjoint_left.mp hsep.2.1 ((mem_of_restrictSigma_some hA).mpr hyA))
        simpa [OptVietorisCloseds.coe_ofCloseds] using hy2
  refine ⟨fun p ↦ (extractCloseds (fun q ↦ (totalOpt q).1) hne1 p,
      extractCloseds (fun q ↦ (totalOpt q).2) hne2 p),
    (continuous_extractCloseds (continuous_fst.comp htotal_cont) hne1).prodMk
      (continuous_extractCloseds (continuous_snd.comp htotal_cont) hne2), fun p ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨s, y⟩
    simp only [coe_extractCloseds, totalOpt, OptVietorisCloseds.coe_iUnion, Set.mem_union,
      Set.mem_iUnion, pieceMap, coe_closedEmbPushOpt, Set.mem_image, Set.mem_univ, iff_true]
    cases hA' : (restrictSigma s p.1.1).toOption with
    | none =>
      cases hB' : (restrictSigma s p.1.2).toOption with
      | none =>
        left; refine ⟨s, y, ?_, rfl⟩
        rw [extendCT4_restrict_none_none (φ s) (congrArg OptVietorisCloseds.mk hA')
          (congrArg OptVietorisCloseds.mk hB') (disjoint_restrictSigma s p)]
        simp [OptVietorisCloseds.coe_ofCloseds, VietorisCloseds.coe_top]
      | some B₀ =>
        left; refine ⟨s, y, ?_, rfl⟩
        rw [extendCT4_restrict_none_some (φ s) (congrArg OptVietorisCloseds.mk hA')
          (congrArg OptVietorisCloseds.mk hB') (disjoint_restrictSigma s p)]
        simp [OptVietorisCloseds.coe_ofCloseds, VietorisCloseds.coe_top]
    | some A₀ =>
      cases hB' : (restrictSigma s p.1.2).toOption with
      | none =>
        right; refine ⟨s, y, ?_, rfl⟩
        rw [extendCT4_restrict_some_none (φ s) (congrArg OptVietorisCloseds.mk hA')
          (congrArg OptVietorisCloseds.mk hB') (disjoint_restrictSigma s p)]
        simp [OptVietorisCloseds.coe_ofCloseds, VietorisCloseds.coe_top]
      | some B₀ =>
        have hA := congrArg OptVietorisCloseds.mk hA'
        have hB := congrArg OptVietorisCloseds.mk hB'
        have hdisjAB := disjoint_of_disjoint_restrictSigma (mem_t4Pairs_iff.mp p.2) hA hB
        have hsep := (isCT4Map_iff.mp (hφ s)).2 ⟨(A₀, B₀), mem_t4Pairs_iff.mpr hdisjAB⟩
        rcases hsep.1 ▸ Set.mem_univ y with hy1 | hy2
        · left; refine ⟨s, y, ?_, rfl⟩
          rw [extendCT4_restrict_ofCloseds (φ s) hA hB (disjoint_restrictSigma s p) hdisjAB]
          simpa [OptVietorisCloseds.coe_ofCloseds] using hy1
        · right; refine ⟨s, y, ?_, rfl⟩
          rw [extendCT4_restrict_ofCloseds (φ s) hA hB (disjoint_restrictSigma s p) hdisjAB]
          simpa [OptVietorisCloseds.coe_ofCloseds] using hy2
  · rw [Set.disjoint_left]
    rintro ⟨s, y⟩ hyA hy1
    simp only [coe_extractCloseds, totalOpt, OptVietorisCloseds.coe_iUnion, Set.mem_iUnion,
      pieceMap, coe_closedEmbPushOpt, Set.mem_image] at hy1
    obtain ⟨t, z, hz, hEq⟩ := hy1
    obtain ⟨rfl, rfl⟩ := Sigma.ext_iff.mp hEq
    cases hA' : (restrictSigma t p.1.1).toOption with
    | none => exact restrictSigma_none_not_mem (congrArg OptVietorisCloseds.mk hA') hyA
    | some A₀ =>
      cases hB' : (restrictSigma t p.1.2).toOption with
      | none =>
        rw [extendCT4_restrict_some_none (φ t) (congrArg OptVietorisCloseds.mk hA')
          (congrArg OptVietorisCloseds.mk hB') (disjoint_restrictSigma t p)] at hz
        simp at hz
      | some B₀ =>
        have hA := congrArg OptVietorisCloseds.mk hA'
        have hB := congrArg OptVietorisCloseds.mk hB'
        have hdisjAB := disjoint_of_disjoint_restrictSigma (mem_t4Pairs_iff.mp p.2) hA hB
        rw [extendCT4_restrict_ofCloseds (φ t) hA hB (disjoint_restrictSigma t p) hdisjAB] at hz
        have hz' : z ∈ ((φ t ⟨(A₀, B₀), mem_t4Pairs_iff.mpr hdisjAB⟩).1 : Set (X t)) := by
          simpa [OptVietorisCloseds.coe_ofCloseds] using hz
        exact Set.disjoint_left.mp
          ((isCT4Map_iff.mp (hφ t)).2 ⟨(A₀, B₀), mem_t4Pairs_iff.mpr hdisjAB⟩).2.1
          ((mem_of_restrictSigma_some hA).mpr hyA) hz'
  · rw [Set.disjoint_left]
    rintro ⟨s, y⟩ hyB hy2
    simp only [coe_extractCloseds, totalOpt, OptVietorisCloseds.coe_iUnion, Set.mem_iUnion,
      pieceMap, coe_closedEmbPushOpt, Set.mem_image] at hy2
    obtain ⟨t, z, hz, hEq⟩ := hy2
    obtain ⟨rfl, rfl⟩ := Sigma.ext_iff.mp hEq
    cases hB' : (restrictSigma t p.1.2).toOption with
    | none => exact restrictSigma_none_not_mem (congrArg OptVietorisCloseds.mk hB') hyB
    | some B₀ =>
      cases hA' : (restrictSigma t p.1.1).toOption with
      | none =>
        rw [extendCT4_restrict_none_some (φ t) (congrArg OptVietorisCloseds.mk hA')
          (congrArg OptVietorisCloseds.mk hB') (disjoint_restrictSigma t p)] at hz
        simp at hz
      | some A₀ =>
        have hA := congrArg OptVietorisCloseds.mk hA'
        have hB := congrArg OptVietorisCloseds.mk hB'
        have hdisjAB := disjoint_of_disjoint_restrictSigma (mem_t4Pairs_iff.mp p.2) hA hB
        rw [extendCT4_restrict_ofCloseds (φ t) hA hB (disjoint_restrictSigma t p) hdisjAB] at hz
        have hz' : z ∈ ((φ t ⟨(A₀, B₀), mem_t4Pairs_iff.mpr hdisjAB⟩).2 : Set (X t)) := by
          simpa [OptVietorisCloseds.coe_ofCloseds] using hz
        exact Set.disjoint_left.mp
          ((isCT4Map_iff.mp (hφ t)).2 ⟨(A₀, B₀), mem_t4Pairs_iff.mpr hdisjAB⟩).2.2
          ((mem_of_restrictSigma_some hB).mpr hyB) hz'

/-- Theorem `sum` ($i = 4$, per-summand necessity): if $\bigoplus_{s \in S} X_s$ is $CT_4$, then
each $X_s$ is $CT_4$. -/
theorem ct4Space_of_sigma {S : Type*} {X : S → Type*} [∀ s, TopologicalSpace (X s)]
    [∀ s, T1Space (X s)] (h : @CT4Space (Σ s, X s) _ t1Space_sigma) (s : S) : CT4Space (X s) := by
  have : T1Space (Σ t, X t) := t1Space_sigma
  have hsub : CT4Space (Set.range (Sigma.mk s : X s → Σ t, X t)) :=
    @ct4Space_of_isClopen _ _ t1Space_sigma h _ (isClopen_range_sigmaMk s)
  exact @ct4Space_of_homeomorph _ _ _ _
    (Topology.IsOpenEmbedding.sigmaMk (i := s)).toHomeomorph.symm _ _ hsub

end TopologicalSum

end Papers.arxiv_2608_13086
