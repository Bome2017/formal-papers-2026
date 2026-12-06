module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, Filip Jankovec, "The
   pairwise Stone space of an S4 De Morgan algebra", arXiv:2608.03679,
   https://arxiv.org/abs/2608.03679. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03679.Representation

/-!
# Algebraic Realization and Relational Isomorphism of $\mathbf{PS4D}$-Spaces

This module formalizes the bitopological algebraic realization and relational isomorphism theorems
for $\mathbf{PS4D}$-spaces and pairwise De Morgan Stone spaces from Joseph McDonald and Filip
Jankovec, *The pairwise Stone space of an S4 De Morgan algebra* (`arXiv:2608.03679v1`), strictly
inside `namespace Papers.«arxiv-2608.03679»`:

- **Point-evaluation prime filters and surjectivity**:
  - `ps4dEval` and `dmEval` sending each point $x \in X$ to the prime filter
    $\psi_X(x) = \{U \in \tau_1 \cap \delta_2 \mid x \in U\}$ in
    $\mathcal{S}_0(\mathcal{A}_0(X))$.
  - Injectivity (`ps4dEval_injective`, `dmEval_injective`) via biclopen separation of distinct
    points (`exists_biclopen₁₂_sep_of_ne`).
  - Surjectivity (`exists_ps4dEval_eq_and_inter_eq_singleton`, `ps4dEval_surjective`,
    `dmEval_surjective`) by forming
    $G = \{H \in \tau_2 \cap \delta_1 \mid X \setminus H \notin F\}$ and applying pairwise
    compactness and pairwise Hausdorffness to obtain $\bigcap(F \cup G) = \{x\}$ with
    $\psi_X(x) = F$.
- **Bihomeomorphisms and relational/involution isomorphisms**:
  - Bicontinuity (`ps4dEval_bicontinuous`, `dmEval_bicontinuous`) and algebraic realization
    bihomeomorphisms `ps4dRealizationHomeomorph` and `dmRealizationHomeomorph`.
  - Relational equivalence $x R y \iff \psi_X(x) R_{\mathcal{A}_0(X)} \psi_X(y)$
    (`ps4dEval_rel_iff`) and involution equivariance
    $\psi_X(g(x)) = g_{\mathcal{A}_0(X)}(\psi_X(x))$ (`ps4dEval_map_g`, `dmEval_map_g`).
  - Mutually inverse bundled frame morphisms `ps4dEvalFrameHom` / `ps4dEvalSymmFrameHom` and
    `dmEvalFrameHom` / `dmEvalSymmFrameHom`.

## Main declarations

- `Papers.«arxiv-2608.03679».ps4dEval`, `exists_ps4dEval_eq_and_inter_eq_singleton`,
  `ps4dEval_bijective`, `ps4dRealizationHomeomorph`: point-evaluation bijection and
  bihomeomorphism $X \simeq_{\mathrm{bitop}} \mathcal{S}_0(\mathcal{A}_0(X))$ for
  $\mathbf{PS4D}$-spaces.
- `Papers.«arxiv-2608.03679».ps4dEval_rel_iff`, `ps4dEval_map_g`, `ps4dEvalFrameHom`,
  `ps4dEvalSymmFrameHom`: relational and involution isomorphism and mutually inverse
  $\mathbf{PS4D}$ frame morphisms.
- `Papers.«arxiv-2608.03679».dmEval`, `dmEval_bijective`, `dmRealizationHomeomorph`,
  `dmEval_map_g`, `dmEvalFrameHom`, `dmEvalSymmFrameHom`: algebraic realization bihomeomorphism
  and frame isomorphism for pairwise De Morgan Stone spaces.

## Source correspondence

Formalizes Section 4.1 (Theorem 4.2 and Theorem 4.3)
and the pairwise De Morgan Stone realization underlying
Section 4.2 Theorem 4.16 of `main.tex` (`arXiv:2608.03679v1`).
-/

public section

namespace Papers.arxiv_2608_03679

open BitopologicalSpace InvolutionLattice

/-! ### Pairwise Stone point-evaluation core -/

section PairwiseStoneCore

private def biclopenPointSpectrum {X : Type*} (B : BitopologicalSpace X) (x : X) :
    Spectrum (Biclopen₁₂ B) where
  toPFilter :=
    Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {U : Biclopen₁₂ B | x ∈ U})
        ⟨⊤, trivial⟩
        (fun U hxU V hxV ↦ ⟨U ⊓ V, ⟨hxU, hxV⟩, inf_le_left, inf_le_right⟩)
        (fun hUV hxU ↦ hUV hxU)
  isPrime' := by
    rw [Order.PFilter.isPrime_iff]
    refine ⟨fun U V hVU hxU hxV ↦ hxU (hVU hxV),
      ⟨⊥, fun h ↦ Biclopen₁₂.notMem_bot (B := B) (x := x) h⟩,
      fun U hxU V hxV ↦ ⟨U ⊔ V, fun h ↦ h.elim hxU hxV, le_sup_left, le_sup_right⟩⟩

private lemma mem_biclopenPointSpectrum_iff {X : Type*} {B : BitopologicalSpace X}
    {x : X} {U : Biclopen₁₂ B} :
    U ∈ biclopenPointSpectrum B x ↔ x ∈ U :=
  Iff.rfl

private lemma biclopenPointSpectrum_injective {X : Type*} {B : BitopologicalSpace X}
    (hB : B.IsPairwiseStoneSpace) : Function.Injective (biclopenPointSpectrum B) := by
  intro x y hxy
  by_contra hne
  obtain ⟨U, hsep⟩ :=
    exists_biclopen₁₂_sep_of_ne hB.pairwiseZeroDimensional hB.pairwiseHausdorff hne
  have hiff : x ∈ U ↔ y ∈ U := by
    simpa [mem_biclopenPointSpectrum_iff] using SetLike.ext_iff.mp hxy U
  rcases hsep with ⟨hxU, hyU⟩ | ⟨hyU, hxU⟩
  · exact hyU (hiff.mp hxU)
  · exact hxU (hiff.mpr hyU)

private theorem exists_unique_mem_biclopen_filter {X : Type*} {B : BitopologicalSpace X}
    (hB : B.IsPairwiseStoneSpace) (F : Spectrum (Biclopen₁₂ B)) :
    ∃ x : X, biclopenPointSpectrum B x = F ∧
      {y : X | (∀ U ∈ F, y ∈ (U : Set X)) ∧
        ∀ H : Set X, ∀ hH : B.IsBiclopen₂₁ H,
          (⟨Hᶜ, (isBiclopen₁₂_compl_iff.mpr hH).1, (isBiclopen₁₂_compl_iff.mpr hH).2⟩ :
            Biclopen₁₂ B) ∉ F → y ∈ H} = {x} := by
  classical
  let Gidx := {U : Biclopen₁₂ B // U ∉ F}
  let Fidx := {U : Biclopen₁₂ B // U ∈ F}
  let interSet : Set X :=
    {y : X | (∀ U ∈ F, y ∈ (U : Set X)) ∧
      ∀ H : Set X, ∀ hH : B.IsBiclopen₂₁ H,
        (⟨Hᶜ, (isBiclopen₁₂_compl_iff.mpr hH).1, (isBiclopen₁₂_compl_iff.mpr hH).2⟩ :
          Biclopen₁₂ B) ∉ F → y ∈ H}
  have hne : interSet.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    let cov : Fidx ⊕ Gidx → Set X :=
      Sum.elim (fun u ↦ (u.1 : Set X)ᶜ) (fun v ↦ (v.1 : Set X))
    have hopen : ∀ i : Fidx ⊕ Gidx, B.IsOpen₁ (cov i) ∨ B.IsOpen₂ (cov i) := by
      rintro (u | v)
      · exact Or.inr (isOpen₂_compl_iff.mpr u.1.isClosed₂)
      · exact Or.inl v.1.isOpen₁
    have hcov : Set.univ ⊆ ⋃ i, cov i := by
      intro y _
      have hy : y ∉ interSet := by simp [hempty]
      simp only [interSet, Set.mem_ofPred, not_and_or] at hy
      rcases hy with hF | hG
      · push Not at hF
        obtain ⟨U, hUF, hyU⟩ := hF
        exact Set.mem_iUnion.mpr ⟨Sum.inl ⟨U, hUF⟩, hyU⟩
      · push Not at hG
        obtain ⟨H, hH, hHcF, hyH⟩ := hG
        let U : Biclopen₁₂ B :=
          ⟨Hᶜ, (isBiclopen₁₂_compl_iff.mpr hH).1, (isBiclopen₁₂_compl_iff.mpr hH).2⟩
        exact Set.mem_iUnion.mpr ⟨Sum.inr ⟨U, hHcF⟩, hyH⟩
    obtain ⟨s, hs⟩ := hB.pairwiseCompact.elim_finite_subcover cov hopen hcov
    let sF : Finset (Biclopen₁₂ B) :=
      s.biUnion (Sum.elim (fun u ↦ {u.1}) (fun _ ↦ ∅))
    let sG : Finset (Biclopen₁₂ B) :=
      s.biUnion (Sum.elim (fun _ ↦ ∅) (fun v ↦ {v.1}))
    have hsF_mem : sF.inf id ∈ F := by
      rw [Spectrum.finsetInf_mem_iff]
      intro U hU
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hU
      rcases i with u | v
      · obtain rfl : U = u.1 := Finset.mem_singleton.mp hi
        exact u.2
      · simp at hi
    have hle : sF.inf id ≤ sG.sup id := by
      intro y hy
      obtain ⟨i, his, hyi⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
      rcases i with u | v
      · have hu_sF : u.1 ∈ sF :=
          Finset.mem_biUnion.mpr ⟨Sum.inl u, his, Finset.mem_singleton_self u.1⟩
        have hyu : y ∈ u.1 := (Finset.inf_le (f := id) hu_sF : sF.inf id ≤ u.1) hy
        exact False.elim (hyi hyu)
      · have hv_sG : v.1 ∈ sG :=
          Finset.mem_biUnion.mpr ⟨Sum.inr v, his, Finset.mem_singleton_self v.1⟩
        exact (Finset.le_sup (f := id) hv_sG : v.1 ≤ sG.sup id) hyi
    obtain ⟨V, hVsG, hVF⟩ := Spectrum.finsetSup_mem_iff.mp (F.mem_of_le hle hsF_mem)
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hVsG
    rcases i with u | v
    · simp at hi
    · obtain rfl : V = v.1 := Finset.mem_singleton.mp hi
      exact v.2 hVF
  obtain ⟨x, hx⟩ := hne
  have heval_of_mem : ∀ y ∈ interSet, biclopenPointSpectrum B y = F := by
    intro y hy
    ext U
    refine ⟨fun hyU ↦ ?_, fun hUF ↦ hy.1 U hUF⟩
    by_contra hUF
    have hUc : B.IsBiclopen₂₁ (U : Set X)ᶜ := isBiclopen₂₁_compl_iff.mpr U.isBiclopen₁₂
    have hUcc :
        (⟨((U : Set X)ᶜ)ᶜ, (isBiclopen₁₂_compl_iff.mpr hUc).1,
            (isBiclopen₁₂_compl_iff.mpr hUc).2⟩ : Biclopen₁₂ B) = U :=
      SetLike.coe_injective (compl_compl (U : Set X))
    have hnot :
        (⟨((U : Set X)ᶜ)ᶜ, (isBiclopen₁₂_compl_iff.mpr hUc).1,
            (isBiclopen₁₂_compl_iff.mpr hUc).2⟩ : Biclopen₁₂ B) ∉ F := by
      rwa [hUcc]
    exact hy.2 (U : Set X)ᶜ hUc hnot hyU
  refine ⟨x, heval_of_mem x hx,
    Set.Subset.antisymm (fun y hy ↦ ?_) (Set.singleton_subset_iff.mpr hx)⟩
  exact Set.mem_singleton_iff.mpr
    (biclopenPointSpectrum_injective hB ((heval_of_mem y hy).trans (heval_of_mem x hx).symm))

end PairwiseStoneCore

/-! ### Algebraic realization and relational isomorphism for $\mathbf{PS4D}$-spaces -/

section PS4DRealization

variable {X : Type*} {B : BitopologicalSpace X} {g : X → X} {R : X → X → Prop}

/-- Evaluation map $\psi_X : X \to \mathrm{Spectrum}(\mathcal{A}_0(X))$ on a
$\mathbf{PS4D}$-space, sending $x \in X$ to the prime filter
$\{U \in \tau_1 \cap \delta_2 \mid x \in U\}$. -/
def ps4dEval (hX : PS4DSpace B g R) (x : X) : Spectrum (DualS4Algebra B g R hX) where
  toPFilter :=
    Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {U : DualS4Algebra B g R hX | x ∈ U})
        ⟨⊤, trivial⟩
        (fun U hxU V hxV ↦ ⟨U ⊓ V, ⟨hxU, hxV⟩, inf_le_left, inf_le_right⟩)
        (fun hUV hxU ↦ hUV hxU)
  isPrime' := by
    rw [Order.PFilter.isPrime_iff]
    refine ⟨fun U V hVU hxU hxV ↦ hxU (hVU hxV),
      ⟨⊥, fun h ↦ DualS4Algebra.notMem_bot (hX := hX) (x := x) h⟩,
      fun U hxU V hxV ↦ ⟨U ⊔ V, fun h ↦ h.elim hxU hxV, le_sup_left, le_sup_right⟩⟩

/-- Membership characterization for `ps4dEval`: $U \in \psi_X(x) \iff x \in U$. -/
@[simp, grind =]
lemma mem_ps4dEval_iff (hX : PS4DSpace B g R) {x : X} {U : DualS4Algebra B g R hX} :
    U ∈ ps4dEval hX x ↔ x ∈ U := by rfl

/-- The evaluation map `ps4dEval hX` on any $\mathbf{PS4D}$-space is injective. -/
theorem ps4dEval_injective (hX : PS4DSpace B g R) : Function.Injective (ps4dEval hX) := by
  intro x y hxy
  refine biclopenPointSpectrum_injective hX.isPairwiseStone ?_
  ext U
  simpa [mem_biclopenPointSpectrum_iff] using
    SetLike.ext_iff.mp hxy (⟨U⟩ : DualS4Algebra B g R hX)

private def toBiclopenSpectrumS4 (hX : PS4DSpace B g R)
    (F : Spectrum (DualS4Algebra B g R hX)) : Spectrum (Biclopen₁₂ B) where
  toPFilter :=
    Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {U : Biclopen₁₂ B | (⟨U⟩ : DualS4Algebra B g R hX) ∈ F})
        ⟨⊤, F.top_mem⟩
        (fun U hU V hV ↦ ⟨U ⊓ V, F.inf_mem_iff.mpr ⟨hU, hV⟩, inf_le_left, inf_le_right⟩)
        (fun hUV hU ↦ F.mem_of_le hUV hU)
  isPrime' := by
    rw [Order.PFilter.isPrime_iff]
    refine ⟨fun U V hVU hU hV ↦ hU (F.mem_of_le hVU hV), ⟨⊥, F.bot_notMem⟩,
      fun U hU V hV ↦ ⟨U ⊔ V, fun h ↦ (F.sup_mem_iff.mp h).elim hU hV,
        le_sup_left, le_sup_right⟩⟩

/-- For every prime filter $F \in \mathrm{Spectrum}(\mathcal{A}_0(X))$ on a $\mathbf{PS4D}$-space,
with $G = \{H \in \tau_2 \cap \delta_1 \mid X \setminus H \notin F\}$, there exists $x \in X$ such
that $\psi_X(x) = F$ and $\bigcap (F \cup G) = \{x\}$. -/
theorem exists_ps4dEval_eq_and_inter_eq_singleton (hX : PS4DSpace B g R)
    (F : Spectrum (DualS4Algebra B g R hX)) :
    ∃ x : X, ps4dEval hX x = F ∧
      {y : X | (∀ U ∈ F, y ∈ (U : Set X)) ∧
        ∀ H : Set X, ∀ hH : B.IsBiclopen₂₁ H,
          (⟨⟨Hᶜ, (isBiclopen₁₂_compl_iff.mpr hH).1, (isBiclopen₁₂_compl_iff.mpr hH).2⟩⟩ :
            DualS4Algebra B g R hX) ∉ F → y ∈ H} = {x} := by
  obtain ⟨x, hxF, hinter⟩ :=
    exists_unique_mem_biclopen_filter hX.isPairwiseStone (toBiclopenSpectrumS4 hX F)
  refine ⟨x, ?_, ?_⟩
  · ext U
    exact SetLike.ext_iff.mp hxF U.toBiclopen
  · rw [← hinter]
    ext y
    refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun U hU ↦ h₁ ⟨U⟩ hU, fun H hH hnot ↦ h₂ H hH hnot⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨fun U hU ↦ h₁ U.toBiclopen hU, fun H hH hnot ↦ h₂ H hH hnot⟩⟩

/-- The evaluation map `ps4dEval hX` on any $\mathbf{PS4D}$-space is surjective. -/
theorem ps4dEval_surjective (hX : PS4DSpace B g R) : Function.Surjective (ps4dEval hX) :=
  fun F ↦ let ⟨x, hx, _⟩ := exists_ps4dEval_eq_and_inter_eq_singleton hX F; ⟨x, hx⟩

/-- The evaluation map `ps4dEval hX` on any $\mathbf{PS4D}$-space is bijective. -/
theorem ps4dEval_bijective (hX : PS4DSpace B g R) : Function.Bijective (ps4dEval hX) :=
  ⟨ps4dEval_injective hX, ps4dEval_surjective hX⟩

/-- Preimage of `phiPlus U` under `ps4dEval hX` equals `U`. -/
@[simp]
theorem preimage_ps4dEval_phiPlus (hX : PS4DSpace B g R) (U : DualS4Algebra B g R hX) :
    ps4dEval hX ⁻¹' phiPlus U = (U : Set X) := by
  ext x
  exact mem_ps4dEval_iff hX

/-- Preimage of `phiMinus U` under `ps4dEval hX` equals `Uᶜ`. -/
@[simp]
theorem preimage_ps4dEval_phiMinus (hX : PS4DSpace B g R) (U : DualS4Algebra B g R hX) :
    ps4dEval hX ⁻¹' phiMinus U = (U : Set X)ᶜ := by
  ext x
  simp [mem_ps4dEval_iff hX]

/-- `ps4dEval hX` is bicontinuous from `B` to `spectrumBitop (DualS4Algebra B g R hX)`. -/
theorem ps4dEval_bicontinuous (hX : PS4DSpace B g R) :
    B.Bicontinuous (spectrumBitop (DualS4Algebra B g R hX)) (ps4dEval hX) := by
  refine ⟨?_, ?_⟩
  · refine (@continuous_generateFrom_iff X (Spectrum (DualS4Algebra B g R hX)) (ps4dEval hX)
      B.top₁ (Set.range phiPlus)).mpr ?_
    rintro _ ⟨U, rfl⟩
    rw [preimage_ps4dEval_phiPlus]
    exact U.isOpen₁
  · refine (@continuous_generateFrom_iff X (Spectrum (DualS4Algebra B g R hX)) (ps4dEval hX)
      B.top₂ (Set.range phiMinus)).mpr ?_
    rintro _ ⟨U, rfl⟩
    rw [preimage_ps4dEval_phiMinus]
    exact isOpen₂_compl_iff.mpr U.isClosed₂

/-- Algebraic realization bihomeomorphism
$X \simeq_{\mathrm{bitop}} \mathcal{S}_0(\mathcal{A}_0(X))$ for any $\mathbf{PS4D}$-space
$(X; g, R, \tau_1, \tau_2)$. -/
noncomputable def ps4dRealizationHomeomorph (hX : PS4DSpace B g R) :
    BitopHomeomorph B (spectrumBitop (DualS4Algebra B g R hX)) :=
  bihomeomorphOfBiclopenImage
    hX.isPairwiseStone.pairwiseZeroDimensional
    (Equiv.ofBijective (ps4dEval hX) (ps4dEval_bijective hX))
    (ps4dEval_bicontinuous hX)
    (fun U hU ↦ by
      let U' : DualS4Algebra B g R hX := ⟨⟨U, hU.1, hU.2⟩⟩
      have hpre : ps4dEval hX ⁻¹' phiPlus U' = U := preimage_ps4dEval_phiPlus hX U'
      change (spectrumBitop _).IsOpen₁ (ps4dEval hX '' U)
      rw [← hpre, (ps4dEval_surjective hX).image_preimage]
      exact isOpen₁_phiPlus U')
    (fun V hV ↦ by
      have hVc : B.IsBiclopen₁₂ Vᶜ := isBiclopen₁₂_compl_iff.mpr hV
      let U' : DualS4Algebra B g R hX := ⟨⟨Vᶜ, hVc.1, hVc.2⟩⟩
      have hpre : ps4dEval hX ⁻¹' phiMinus U' = V :=
        (preimage_ps4dEval_phiMinus hX U').trans (compl_compl V)
      change (spectrumBitop _).IsOpen₂ (ps4dEval hX '' V)
      rw [← hpre, (ps4dEval_surjective hX).image_preimage]
      exact isOpen₂_phiMinus U')

/-- Forward evaluation of `ps4dRealizationHomeomorph` agrees with `ps4dEval`. -/
@[simp, grind =]
lemma ps4dRealizationHomeomorph_apply (hX : PS4DSpace B g R) (x : X) :
    ps4dRealizationHomeomorph hX x = ps4dEval hX x := by
  rw [← BitopHomeomorph.coe_toEquiv]
  exact Equiv.ofBijective_apply (ps4dEval hX) (ps4dEval_bijective hX) x

/-- Relational isomorphism property of `ps4dEval`: $x R y \iff \psi_X(x) R_{\mathcal{A}_0(X)}
\psi_X(y)$ for all $x, y \in X$. -/
theorem ps4dEval_rel_iff (hX : PS4DSpace B g R) (x y : X) :
    R x y ↔ spectrumRel (ps4dEval hX x) (ps4dEval hX y) := by
  refine ⟨fun hxy U hxU ↦ ⟨x, hxU, hxy⟩, fun hrel ↦ ?_⟩
  by_contra hnot
  obtain ⟨U, hU, hxU, hyRU⟩ := hX.sep_not_rel hnot
  let U' : DualS4Algebra B g R hX := ⟨⟨U, hU.1, hU.2⟩⟩
  exact hyRU (hrel (a := U') hxU)

/-- Involution equivariance of `ps4dEval`:
$\psi_X(g(x)) = g_{\mathcal{A}_0(X)}(\psi_X(x))$ for all $x \in X$. -/
theorem ps4dEval_map_g (hX : PS4DSpace B g R) (x : X) :
    ps4dEval hX (g x) = spectrumInv (ps4dEval hX x) := by
  ext U
  simp [DualS4Algebra.mem_inv_iff, mem_ps4dEval_iff hX]

/-- Bundled $\mathbf{PS4D}$ frame morphism $\psi_X : X \to \mathcal{S}_0(\mathcal{A}_0(X))$. -/
def ps4dEvalFrameHom (hX : PS4DSpace B g R) :
    PS4DFrameHom B g R (spectrumBitop (DualS4Algebra B g R hX)) spectrumInv spectrumRel where
  toFun := ps4dEval hX
  bicontinuous' := ps4dEval_bicontinuous hX
  map_g' := ps4dEval_map_g hX
  preimage_relImage' W _ := by
    ext y
    simp only [Set.mem_preimage, mem_relImage_iff]
    refine ⟨fun ⟨F, hFW, hFy⟩ ↦ ?_, fun ⟨x, hxW, hxy⟩ ↦
      ⟨ps4dEval hX x, hxW, (ps4dEval_rel_iff hX x y).mp hxy⟩⟩
    obtain ⟨x, rfl⟩ := ps4dEval_surjective hX F
    exact ⟨x, hFW, (ps4dEval_rel_iff hX x y).mpr hFy⟩

/-- Pointwise evaluation of `ps4dEvalFrameHom` agrees with `ps4dEval`. -/
@[simp, grind =]
lemma ps4dEvalFrameHom_apply (hX : PS4DSpace B g R) (x : X) :
    ps4dEvalFrameHom hX x = ps4dEval hX x := by rfl

/-- Inverse bundled $\mathbf{PS4D}$ frame morphism
$\psi_X^{-1} : \mathcal{S}_0(\mathcal{A}_0(X)) \to X$. -/
noncomputable def ps4dEvalSymmFrameHom (hX : PS4DSpace B g R) :
    PS4DFrameHom (spectrumBitop (DualS4Algebra B g R hX)) spectrumInv spectrumRel B g R where
  toFun := (ps4dRealizationHomeomorph hX).symm
  bicontinuous' := (ps4dRealizationHomeomorph hX).bicontinuous_invFun
  map_g' F := EquivLike.injective (ps4dRealizationHomeomorph hX) <| by
    rw [BitopHomeomorph.apply_symm_apply, ps4dRealizationHomeomorph_apply,
      ps4dEval_map_g, ← ps4dRealizationHomeomorph_apply, BitopHomeomorph.apply_symm_apply]
  preimage_relImage' U _ := by
    let e := ps4dRealizationHomeomorph hX
    ext G
    simp only [Set.mem_preimage, mem_relImage_iff]
    refine ⟨fun ⟨x, hxU, hxG⟩ ↦ ?_, fun ⟨F, hFU, hFG⟩ ↦ ?_⟩
    · refine ⟨e x, by rwa [e.symm_apply_apply], ?_⟩
      have hxG' : spectrumRel (e x) (e (e.symm G)) := by
        simpa only [e, ps4dRealizationHomeomorph_apply] using
          (ps4dEval_rel_iff hX x (e.symm G)).mp hxG
      rwa [e.apply_symm_apply] at hxG'
    · refine ⟨e.symm F, hFU, (ps4dEval_rel_iff hX (e.symm F) (e.symm G)).mpr ?_⟩
      simpa only [e, ← ps4dRealizationHomeomorph_apply, BitopHomeomorph.apply_symm_apply]
        using hFG

/-- Pointwise evaluation of `ps4dEvalSymmFrameHom` agrees with
`(ps4dRealizationHomeomorph hX).symm`. -/
@[simp, grind =]
lemma ps4dEvalSymmFrameHom_apply (hX : PS4DSpace B g R)
    (F : Spectrum (DualS4Algebra B g R hX)) :
    ps4dEvalSymmFrameHom hX F = (ps4dRealizationHomeomorph hX).symm F := by rfl

/-- Left inverse identity $\psi_X^{-1} \circ \psi_X = \mathrm{id}_X$ in `PS4DFrameHom`. -/
@[simp]
theorem ps4dEvalSymmFrameHom_comp_ps4dEvalFrameHom (hX : PS4DSpace B g R) :
    (ps4dEvalSymmFrameHom hX).comp (ps4dEvalFrameHom hX) = PS4DFrameHom.id B g R := by
  ext x
  simp only [PS4DFrameHom.comp_apply, ps4dEvalFrameHom_apply hX, ps4dEvalSymmFrameHom_apply hX,
    ← ps4dRealizationHomeomorph_apply, BitopHomeomorph.symm_apply_apply, PS4DFrameHom.id_apply]

/-- Right inverse identity
$\psi_X \circ \psi_X^{-1} = \mathrm{id}_{\mathcal{S}_0(\mathcal{A}_0(X))}$ in `PS4DFrameHom`. -/
@[simp]
theorem ps4dEvalFrameHom_comp_ps4dEvalSymmFrameHom (hX : PS4DSpace B g R) :
    (ps4dEvalFrameHom hX).comp (ps4dEvalSymmFrameHom hX) =
      PS4DFrameHom.id (spectrumBitop (DualS4Algebra B g R hX)) spectrumInv spectrumRel := by
  ext F
  simp only [PS4DFrameHom.comp_apply, ps4dEvalSymmFrameHom_apply hX, ps4dEvalFrameHom_apply hX,
    ← ps4dRealizationHomeomorph_apply, BitopHomeomorph.apply_symm_apply, PS4DFrameHom.id_apply]

end PS4DRealization

/-! ### Algebraic realization for pairwise De Morgan Stone spaces -/

section DeMorganRealization

variable {X : Type*} {B : BitopologicalSpace X} {g : X → X}

/-- Evaluation map $\psi_X : X \to \mathrm{Spectrum}(\mathcal{A}_0(X))$ on a pairwise De Morgan
Stone space, sending $x \in X$ to the prime filter
$\{U \in \tau_1 \cap \delta_2 \mid x \in U\}$. -/
def dmEval (hX : PairwiseDeMorganStoneSpace B g) (x : X) : Spectrum (DualDMAlgebra B g hX) where
  toPFilter :=
    Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {U : DualDMAlgebra B g hX | x ∈ U})
        ⟨⊤, trivial⟩
        (fun U hxU V hxV ↦ ⟨U ⊓ V, ⟨hxU, hxV⟩, inf_le_left, inf_le_right⟩)
        (fun hUV hxU ↦ hUV hxU)
  isPrime' := by
    rw [Order.PFilter.isPrime_iff]
    refine ⟨fun U V hVU hxU hxV ↦ hxU (hVU hxV),
      ⟨⊥, fun h ↦ DualDMAlgebra.notMem_bot (hX := hX) (x := x) h⟩,
      fun U hxU V hxV ↦ ⟨U ⊔ V, fun h ↦ h.elim hxU hxV, le_sup_left, le_sup_right⟩⟩

/-- Membership characterization for `dmEval`: $U \in \psi_X(x) \iff x \in U$. -/
@[simp, grind =]
lemma mem_dmEval_iff (hX : PairwiseDeMorganStoneSpace B g) {x : X} {U : DualDMAlgebra B g hX} :
    U ∈ dmEval hX x ↔ x ∈ U := by rfl

/-- The evaluation map `dmEval hX` on any pairwise De Morgan Stone space is injective. -/
theorem dmEval_injective (hX : PairwiseDeMorganStoneSpace B g) :
    Function.Injective (dmEval hX) := by
  intro x y hxy
  refine biclopenPointSpectrum_injective hX.isPairwiseStone ?_
  ext U
  simpa [mem_biclopenPointSpectrum_iff] using
    SetLike.ext_iff.mp hxy (⟨U⟩ : DualDMAlgebra B g hX)

private def toBiclopenSpectrumDM (hX : PairwiseDeMorganStoneSpace B g)
    (F : Spectrum (DualDMAlgebra B g hX)) : Spectrum (Biclopen₁₂ B) where
  toPFilter :=
    Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {U : Biclopen₁₂ B | (⟨U⟩ : DualDMAlgebra B g hX) ∈ F})
        ⟨⊤, F.top_mem⟩
        (fun U hU V hV ↦ ⟨U ⊓ V, F.inf_mem_iff.mpr ⟨hU, hV⟩, inf_le_left, inf_le_right⟩)
        (fun hUV hU ↦ F.mem_of_le hUV hU)
  isPrime' := by
    rw [Order.PFilter.isPrime_iff]
    refine ⟨fun U V hVU hU hV ↦ hU (F.mem_of_le hVU hV), ⟨⊥, F.bot_notMem⟩,
      fun U hU V hV ↦ ⟨U ⊔ V, fun h ↦ (F.sup_mem_iff.mp h).elim hU hV,
        le_sup_left, le_sup_right⟩⟩

/-- The evaluation map `dmEval hX` on any pairwise De Morgan Stone space is surjective. -/
theorem dmEval_surjective (hX : PairwiseDeMorganStoneSpace B g) :
    Function.Surjective (dmEval hX) := by
  intro F
  obtain ⟨x, hxF, _⟩ :=
    exists_unique_mem_biclopen_filter hX.isPairwiseStone (toBiclopenSpectrumDM hX F)
  refine ⟨x, ?_⟩
  ext U
  exact SetLike.ext_iff.mp hxF U.toBiclopen

/-- The evaluation map `dmEval hX` on any pairwise De Morgan Stone space is bijective. -/
theorem dmEval_bijective (hX : PairwiseDeMorganStoneSpace B g) :
    Function.Bijective (dmEval hX) :=
  ⟨dmEval_injective hX, dmEval_surjective hX⟩

/-- Preimage of `phiPlus U` under `dmEval hX` equals `U`. -/
@[simp]
theorem preimage_dmEval_phiPlus (hX : PairwiseDeMorganStoneSpace B g) (U : DualDMAlgebra B g hX) :
    dmEval hX ⁻¹' phiPlus U = (U : Set X) := by
  ext x
  exact mem_dmEval_iff hX

/-- Preimage of `phiMinus U` under `dmEval hX` equals `Uᶜ`. -/
@[simp]
theorem preimage_dmEval_phiMinus (hX : PairwiseDeMorganStoneSpace B g)
    (U : DualDMAlgebra B g hX) : dmEval hX ⁻¹' phiMinus U = (U : Set X)ᶜ := by
  ext x
  simp [mem_dmEval_iff hX]

/-- `dmEval hX` is bicontinuous from `B` to `spectrumBitop (DualDMAlgebra B g hX)`. -/
theorem dmEval_bicontinuous (hX : PairwiseDeMorganStoneSpace B g) :
    B.Bicontinuous (spectrumBitop (DualDMAlgebra B g hX)) (dmEval hX) := by
  refine ⟨?_, ?_⟩
  · refine (@continuous_generateFrom_iff X (Spectrum (DualDMAlgebra B g hX)) (dmEval hX)
      B.top₁ (Set.range phiPlus)).mpr ?_
    rintro _ ⟨U, rfl⟩
    rw [preimage_dmEval_phiPlus]
    exact U.isOpen₁
  · refine (@continuous_generateFrom_iff X (Spectrum (DualDMAlgebra B g hX)) (dmEval hX)
      B.top₂ (Set.range phiMinus)).mpr ?_
    rintro _ ⟨U, rfl⟩
    rw [preimage_dmEval_phiMinus]
    exact isOpen₂_compl_iff.mpr U.isClosed₂

/-- Algebraic realization bihomeomorphism
$X \simeq_{\mathrm{bitop}} \mathcal{S}_0(\mathcal{A}_0(X))$ for any pairwise De Morgan Stone space
$(X; g, \tau_1, \tau_2)$. -/
noncomputable def dmRealizationHomeomorph (hX : PairwiseDeMorganStoneSpace B g) :
    BitopHomeomorph B (spectrumBitop (DualDMAlgebra B g hX)) :=
  bihomeomorphOfBiclopenImage
    hX.isPairwiseStone.pairwiseZeroDimensional
    (Equiv.ofBijective (dmEval hX) (dmEval_bijective hX))
    (dmEval_bicontinuous hX)
    (fun U hU ↦ by
      let U' : DualDMAlgebra B g hX := ⟨⟨U, hU.1, hU.2⟩⟩
      have hpre : dmEval hX ⁻¹' phiPlus U' = U := preimage_dmEval_phiPlus hX U'
      change (spectrumBitop _).IsOpen₁ (dmEval hX '' U)
      rw [← hpre, (dmEval_surjective hX).image_preimage]
      exact isOpen₁_phiPlus U')
    (fun V hV ↦ by
      have hVc : B.IsBiclopen₁₂ Vᶜ := isBiclopen₁₂_compl_iff.mpr hV
      let U' : DualDMAlgebra B g hX := ⟨⟨Vᶜ, hVc.1, hVc.2⟩⟩
      have hpre : dmEval hX ⁻¹' phiMinus U' = V :=
        (preimage_dmEval_phiMinus hX U').trans (compl_compl V)
      change (spectrumBitop _).IsOpen₂ (dmEval hX '' V)
      rw [← hpre, (dmEval_surjective hX).image_preimage]
      exact isOpen₂_phiMinus U')

/-- Forward evaluation of `dmRealizationHomeomorph` agrees with `dmEval`. -/
@[simp, grind =]
lemma dmRealizationHomeomorph_apply (hX : PairwiseDeMorganStoneSpace B g) (x : X) :
    dmRealizationHomeomorph hX x = dmEval hX x := by
  rw [← BitopHomeomorph.coe_toEquiv]
  exact Equiv.ofBijective_apply (dmEval hX) (dmEval_bijective hX) x

/-- Involution equivariance of `dmEval`: $\psi_X(g(x)) = g_{\mathcal{A}_0(X)}(\psi_X(x))$ for all
$x \in X$. -/
theorem dmEval_map_g (hX : PairwiseDeMorganStoneSpace B g) (x : X) :
    dmEval hX (g x) = spectrumInv (dmEval hX x) := by
  ext U
  simp [DualDMAlgebra.mem_inv_iff, mem_dmEval_iff hX]

/-- Bundled pairwise De Morgan frame morphism $\psi_X : X \to \mathcal{S}_0(\mathcal{A}_0(X))$. -/
def dmEvalFrameHom (hX : PairwiseDeMorganStoneSpace B g) :
    PairwiseDMFrameHom B g (spectrumBitop (DualDMAlgebra B g hX)) spectrumInv where
  toFun := dmEval hX
  bicontinuous' := dmEval_bicontinuous hX
  map_g' := dmEval_map_g hX

/-- Pointwise evaluation of `dmEvalFrameHom` agrees with `dmEval`. -/
@[simp, grind =]
lemma dmEvalFrameHom_apply (hX : PairwiseDeMorganStoneSpace B g) (x : X) :
    dmEvalFrameHom hX x = dmEval hX x := by rfl

/-- Inverse bundled pairwise De Morgan frame morphism
$\psi_X^{-1} : \mathcal{S}_0(\mathcal{A}_0(X)) \to X$. -/
noncomputable def dmEvalSymmFrameHom (hX : PairwiseDeMorganStoneSpace B g) :
    PairwiseDMFrameHom (spectrumBitop (DualDMAlgebra B g hX)) spectrumInv B g where
  toFun := (dmRealizationHomeomorph hX).symm
  bicontinuous' := (dmRealizationHomeomorph hX).bicontinuous_invFun
  map_g' F := EquivLike.injective (dmRealizationHomeomorph hX) <| by
    rw [BitopHomeomorph.apply_symm_apply, dmRealizationHomeomorph_apply,
      dmEval_map_g, ← dmRealizationHomeomorph_apply, BitopHomeomorph.apply_symm_apply]

/-- Pointwise evaluation of `dmEvalSymmFrameHom` agrees with
`(dmRealizationHomeomorph hX).symm`. -/
@[simp, grind =]
lemma dmEvalSymmFrameHom_apply (hX : PairwiseDeMorganStoneSpace B g)
    (F : Spectrum (DualDMAlgebra B g hX)) :
    dmEvalSymmFrameHom hX F = (dmRealizationHomeomorph hX).symm F := by rfl

/-- Left inverse identity $\psi_X^{-1} \circ \psi_X = \mathrm{id}_X$ in `PairwiseDMFrameHom`. -/
@[simp]
theorem dmEvalSymmFrameHom_comp_dmEvalFrameHom (hX : PairwiseDeMorganStoneSpace B g) :
    (dmEvalSymmFrameHom hX).comp (dmEvalFrameHom hX) = PairwiseDMFrameHom.id B g := by
  ext x
  simp only [PairwiseDMFrameHom.comp_apply, dmEvalFrameHom_apply hX, dmEvalSymmFrameHom_apply hX,
    ← dmRealizationHomeomorph_apply, BitopHomeomorph.symm_apply_apply, PairwiseDMFrameHom.id_apply]

/-- Right inverse identity
$\psi_X \circ \psi_X^{-1} = \mathrm{id}_{\mathcal{S}_0(\mathcal{A}_0(X))}$ in
`PairwiseDMFrameHom`. -/
@[simp]
theorem dmEvalFrameHom_comp_dmEvalSymmFrameHom (hX : PairwiseDeMorganStoneSpace B g) :
    (dmEvalFrameHom hX).comp (dmEvalSymmFrameHom hX) =
      PairwiseDMFrameHom.id (spectrumBitop (DualDMAlgebra B g hX)) spectrumInv := by
  ext F
  simp only [PairwiseDMFrameHom.comp_apply, dmEvalSymmFrameHom_apply hX, dmEvalFrameHom_apply hX,
    ← dmRealizationHomeomorph_apply, BitopHomeomorph.apply_symm_apply, PairwiseDMFrameHom.id_apply]

end DeMorganRealization

end Papers.arxiv_2608_03679
