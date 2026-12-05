module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziano Dalmonte, Jim de Groot,
   "Intuitionistic Monotone Modal Logic: Proof Theory and Semantics", arXiv:2606.31870,
   https://arxiv.org/abs/2606.31870, DOI: https://doi.org/10.4204/EPTCS.447.16. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31870.Semantics

import Mathlib.Order.Zorn

/-!
# Canonical Segment Model and Completeness for $\mathsf{IM} \oplus \mathrm{Ax}$

This module formalizes Section 2.3 of Dalmonte and de Groot (`arXiv:2606.31870`):
$\mathrm{Ax}$-prime theories, the Lindenbaum lemma, $\mathrm{Ax}$-segments, canonical box and
diamond-refuting segment families $\mathscr{B}_\Phi$ and $\mathscr{D}_{\Phi,\psi}$ (Lemma 2.9),
segment
frame-condition lemmas (Lemma 2.10), the $\Box\top$-extension lemma
(Lemma 2.11), the canonical constructive neighbourhood model
$\mathfrak{M}_{\mathrm{Ax}}$, the Truth Lemma, and soundness and completeness
of $\mathsf{IM} \oplus \mathrm{Ax}$ for every
$\mathrm{Ax} \subseteq \{\mathsf{N}, \mathsf{P}, \mathsf{T}, \mathsf{D}, \mathsf{K}\}$.

## Main declarations

- `Papers.arxiv_2606_31870.IsPrimeTheory`, `Papers.arxiv_2606_31870.PrimeTheory`,
  `Papers.arxiv_2606_31870.exists_primeTheory_extension`: $\mathrm{Ax}$-prime theories and
  Lindenbaum's lemma.
- `Papers.arxiv_2606_31870.IsSegment`, `Papers.arxiv_2606_31870.Segment`,
  `Papers.arxiv_2606_31870.tildeSet`, `Papers.arxiv_2606_31870.segB`,
  `Papers.arxiv_2606_31870.segD`, `Papers.arxiv_2606_31870.isSegment_segB`,
  `Papers.arxiv_2606_31870.isSegment_segD`: segments and Lemma 2.9.
- `Papers.arxiv_2606_31870.segB_nonempty_of_N`, `Papers.arxiv_2606_31870.segD_nonempty_of_N`,
  `Papers.arxiv_2606_31870.segB_not_empty_mem_of_P`,
  `Papers.arxiv_2606_31870.segD_not_empty_mem_of_P`, `Papers.arxiv_2606_31870.segB_mem_of_T`,
  `Papers.arxiv_2606_31870.segD_mem_of_T`, `Papers.arxiv_2606_31870.segB_inter_nonempty_of_D`,
  `Papers.arxiv_2606_31870.segD_inter_nonempty_of_D`,
  `Papers.arxiv_2606_31870.segB_inter_mem_of_K`,
  `Papers.arxiv_2606_31870.segD_inter_mem_of_K`,
  `Papers.arxiv_2606_31870.exists_primeTheory_boxTop_not_diam`: Lemmas 2.10 and 2.11.
- `Papers.arxiv_2606_31870.CanonicalWorld`, `Papers.arxiv_2606_31870.canonicalFrame`,
  `Papers.arxiv_2606_31870.canonicalModel`,
  `Papers.arxiv_2606_31870.canonicalFrame_isContinual`,
  `Papers.arxiv_2606_31870.canonicalFrame_satisfiesExtFrameConds`,
  `Papers.arxiv_2606_31870.canonicalModel_forces_iff`,
  `Papers.arxiv_2606_31870.semValid_imExt_iff_imExtProves`,
  `Papers.arxiv_2606_31870.frameClassValid_imExt_iff_imExtProves`: canonical model, Truth Lemma,
  and completeness theorems.

## Source correspondence

- `calculus_IM_revision.tex` (Section 2.3):
  `IsPrimeTheory`, `PrimeTheory`, `exists_primeTheory_extension`, `IsSegment`, `Segment`,
  `tildeSet`, `segB`, `segD`, `isSegment_segB`, `isSegment_segD`, `segB_nonempty_of_N`,
  `segD_nonempty_of_N`, `segB_not_empty_mem_of_P`, `segD_not_empty_mem_of_P`, `segB_mem_of_T`,
  `segD_mem_of_T`, `segB_inter_nonempty_of_D`, `segD_inter_nonempty_of_D`, `segB_inter_mem_of_K`,
  `segD_inter_mem_of_K`, `exists_primeTheory_boxTop_not_diam`, `IsCanonicalPair`, `CanonicalWorld`,
  `canonicalFrame`, `canonicalVal`, `canonicalModel`, `canonicalFrame_isContinual`,
  `canonicalFrame_satisfiesExtFrameConds`, `canonicalModel_forces_iff`,
  `semValid_imExt_iff_imExtProves`, `frameClassValid_imExt_iff_imExtProves`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31870

universe u

/-! ### Prime Theories and Lindenbaum Lemma -/

section PrimeTheories

variable {P : Type u}

/-- An $\mathrm{Ax}$-prime theory is consistent, deductively closed, and disjunctively prime. -/
structure IsPrimeTheory (Ax : Set ExtAxiom) (Φ : Set (Formula P)) : Prop where
  /-- Consistency: $\Phi \not\vdash_{\mathrm{Ax}} \bot$. -/
  consistent : ¬ IMExtEntails Ax Φ .bot
  /-- Deductive closure: $\Phi \vdash_{\mathrm{Ax}} \varphi \implies \varphi \in \Phi$. -/
  closed : ∀ φ : Formula P, IMExtEntails Ax Φ φ → φ ∈ Φ
  /-- Disjunctive primality. -/
  prime : ∀ φ ψ : Formula P, φ.or ψ ∈ Φ → φ ∈ Φ ∨ ψ ∈ Φ

/-- Type $\mathrm{PF}_{\mathrm{Ax}}$ of $\mathrm{Ax}$-prime theories over `P`. -/
abbrev PrimeTheory (Ax : Set ExtAxiom) (P : Type u) : Type u :=
  {Φ : Set (Formula P) // IsPrimeTheory Ax Φ}

private lemma exists_mem_chain_of_list_subset_sUnion {c : Set (Set (Formula P))}
    (hc : IsChain (· ⊆ ·) c) (hc_ne : c.Nonempty) :
    ∀ l : List (Formula P), (∀ χ ∈ l, χ ∈ ⋃₀ c) → ∃ Θ ∈ c, ∀ χ ∈ l, χ ∈ Θ
  | [], _ => let ⟨Θ₀, hΘ₀⟩ := hc_ne; ⟨Θ₀, hΘ₀, fun _ h ↦ absurd h List.not_mem_nil⟩
  | χ :: l, hl => by
    obtain ⟨Θ₁, hΘ₁, hχ⟩ := hl χ List.mem_cons_self
    obtain ⟨Θ₂, hΘ₂, hlΘ₂⟩ :=
      exists_mem_chain_of_list_subset_sUnion hc hc_ne l fun η hη ↦ hl η (List.mem_cons_of_mem χ hη)
    rcases hc.total hΘ₁ hΘ₂ with hsub | hsub
    · exact ⟨Θ₂, hΘ₂, fun η hη ↦ (List.mem_cons.mp hη).elim (· ▸ hsub hχ) (hlΘ₂ η)⟩
    · exact ⟨Θ₁, hΘ₁, fun η hη ↦ (List.mem_cons.mp hη).elim (· ▸ hχ) fun hm ↦ hsub (hlΘ₂ η hm)⟩

/-- Lindenbaum lemma: any set `Φ` not entailing `ψ` extends to an $\mathrm{Ax}$-prime theory `Φ'`
omitting `ψ`. -/
theorem exists_primeTheory_extension {Ax : Set ExtAxiom} {Φ : Set (Formula P)} {ψ : Formula P}
    (h : ¬ IMExtEntails Ax Φ ψ) : ∃ Φ' : PrimeTheory Ax P, Φ ⊆ Φ'.1 ∧ ψ ∉ Φ'.1 := by
  let S : Set (Set (Formula P)) := {Θ | Φ ⊆ Θ ∧ ¬ IMExtEntails Ax Θ ψ}
  have hS_chain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc_chain hc_ne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨Θ₀, hΘ₀⟩ := hc_ne; exact (hcS hΘ₀).1.trans (Set.subset_sUnion_of_mem hΘ₀)
    · intro hent
      rw [imExtEntails_def, entails_def] at hent
      rcases hent with ⟨l, hl, hprov⟩
      obtain ⟨Θ, hΘ, hlΘ⟩ := exists_mem_chain_of_list_subset_sUnion hc_chain hc_ne l hl
      exact (hcS hΘ).2 ((imExtEntails_def Ax Θ ψ).mpr ((entails_def _ Θ ψ).mpr ⟨l, hlΘ, hprov⟩))
  obtain ⟨M, hΦM, hM⟩ := zorn_subset_nonempty S hS_chain Φ ⟨Set.Subset.rfl, h⟩
  have hM_not : ¬ IMExtEntails Ax M ψ := hM.prop.2
  have h_ins : ∀ {χ : Formula P}, χ ∉ M → IMExtEntails Ax (insert χ M) ψ := fun {χ} hχ ↦ by
    by_contra hnot
    exact hχ ((hM.2 ⟨hΦM.trans (Set.subset_insert χ M), hnot⟩ (Set.subset_insert χ M))
      (Set.mem_insert χ M))
  refine ⟨⟨M, ⟨fun hb ↦ hM_not ((imExtEntails_def Ax M ψ).mpr
      (entails_efq ((imExtEntails_def Ax M .bot).mp hb))),
    fun φ hφ ↦ ?_, fun φ₁ φ₂ hor ↦ ?_⟩⟩,
    hΦM, fun hψ ↦ hM_not ((imExtEntails_def Ax M ψ).mpr (entails_hyp hψ))⟩
  · by_contra hnot
    exact hM_not ((imExtEntails_def Ax M ψ).mpr
      (entails_cut ((imExtEntails_def Ax M φ).mp hφ)
        ((imExtEntails_def Ax (insert φ M) ψ).mp (h_ins hnot))))
  · by_contra hnot; push Not at hnot
    exact hM_not ((imExtEntails_def Ax M ψ).mpr
      (entails_or_elim (entails_hyp hor)
        ((imExtEntails_def Ax (insert φ₁ M) ψ).mp (h_ins hnot.1))
        ((imExtEntails_def Ax (insert φ₂ M) ψ).mp (h_ins hnot.2))))

section PrimeTheoryAPI

variable {Ax : Set ExtAxiom}

/-- Every theorem of $\mathsf{IM} \oplus \mathrm{Ax}$ belongs to every prime theory. -/
theorem PrimeTheory.mem_of_prov (Φ : PrimeTheory Ax P) {φ : Formula P} (h : IMExtProves Ax φ) :
    φ ∈ Φ.1 :=
  Φ.2.closed φ ((imExtEntails_def Ax Φ.1 φ).mpr (entails_of_prov ((imExtProves_def Ax φ).mp h)))

/-- Modus ponens inside an $\mathrm{Ax}$-prime theory. -/
theorem PrimeTheory.mem_of_imp_mem (Φ : PrimeTheory Ax P) {φ ψ : Formula P}
    (himp : IMExtProves Ax (φ.imp ψ)) (hφ : φ ∈ Φ.1) : ψ ∈ Φ.1 :=
  Φ.2.closed ψ ((imExtEntails_def Ax Φ.1 ψ).mpr
    (entails_mp (entails_of_prov ((imExtProves_def Ax _).mp himp)) (entails_hyp hφ)))

private lemma PrimeTheory.mem_ext (Φ : PrimeTheory Ax P) {a : ExtAxiom} (ha : a ∈ Ax)
    {χ : Formula P} (hχ : χ ∈ (extAxiomInstances a : Set (Formula P))) : χ ∈ Φ.1 :=
  Φ.mem_of_prov ((imExtProves_def Ax _).mpr
    (HilbertProv.ax (extAxiomSet_subset_imExtAxioms Ax (mem_extAxiomSet_iff.mpr ⟨a, ha, hχ⟩))))

@[simp] theorem PrimeTheory.and_mem_iff (Φ : PrimeTheory Ax P) (φ ψ : Formula P) :
    φ.and ψ ∈ Φ.1 ↔ φ ∈ Φ.1 ∧ ψ ∈ Φ.1 := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have hent := (entails_and_iff (E := imExtAxioms Ax) (Φ := Φ.1) (φ := φ) (ψ := ψ)).mp
      (entails_hyp h)
    exact ⟨Φ.2.closed φ ((imExtEntails_def Ax Φ.1 φ).mpr hent.1),
      Φ.2.closed ψ ((imExtEntails_def Ax Φ.1 ψ).mpr hent.2)⟩
  · exact Φ.2.closed (φ.and ψ) ((imExtEntails_def Ax Φ.1 _).mpr
      (entails_and_iff.mpr ⟨entails_hyp h₁, entails_hyp h₂⟩))

@[simp] theorem PrimeTheory.bot_notMem (Φ : PrimeTheory Ax P) : (Formula.bot : Formula P) ∉ Φ.1 :=
  fun h ↦ Φ.2.consistent ((imExtEntails_def Ax Φ.1 .bot).mpr (entails_hyp h))

@[simp] theorem PrimeTheory.top_mem (Φ : PrimeTheory Ax P) : (Formula.top : Formula P) ∈ Φ.1 :=
  Φ.mem_of_prov ((imExtProves_def Ax _).mpr HilbertProv.top_prov)

end PrimeTheoryAPI

end PrimeTheories

/-! ### Segments and Canonical Frame Properties -/

section Segments

variable {P : Type u}

/-- An $\mathrm{Ax}$-segment is a pair $(\Phi, \mathscr{N})$ satisfying box and diamond
coherence. -/
structure IsSegment (Ax : Set ExtAxiom) (Φ : PrimeTheory Ax P)
    (𝒩 : Set (Set (PrimeTheory Ax P))) : Prop where
  /-- Box coherence. -/
  box_mem : ∀ φ : Formula P, φ.box ∈ Φ.1 → ∃ U ∈ 𝒩, ∀ Ψ ∈ U, φ ∈ Ψ.1
  /-- Diamond coherence. -/
  diam_mem : ∀ φ : Formula P, φ.diam ∈ Φ.1 → ∀ U ∈ 𝒩, ∃ Ψ ∈ U, φ ∈ Ψ.1

/-- Bundled $\mathrm{Ax}$-segment $(\Phi, \mathscr{N})$. -/
@[ext] structure Segment (Ax : Set ExtAxiom) (P : Type u) : Type u where
  /-- Underlying prime theory $\Phi$. -/
  theory : PrimeTheory Ax P
  /-- Neighbourhood family $\mathscr{N}$. -/
  neighs : Set (Set (PrimeTheory Ax P))
  /-- Segment coherence property. -/
  isSegment : IsSegment Ax theory neighs

/-- Truth set $\tilde{\varphi} = \{\Phi \in \mathrm{PF}_{\mathrm{Ax}} \mid \varphi \in \Phi\}$. -/
def tildeSet (Ax : Set ExtAxiom) (φ : Formula P) : Set (PrimeTheory Ax P) :=
  {Φ : PrimeTheory Ax P | φ ∈ Φ.1}

/-- Definitional expansion of `tildeSet`. -/
theorem tildeSet_def (Ax : Set ExtAxiom) (φ : Formula P) :
    tildeSet Ax φ = {Φ : PrimeTheory Ax P | φ ∈ Φ.1} := by rfl

@[simp, grind =] theorem mem_tildeSet_iff {Ax : Set ExtAxiom} {φ : Formula P}
    {Φ : PrimeTheory Ax P} : Φ ∈ tildeSet Ax φ ↔ φ ∈ Φ.1 := by
  rw [tildeSet_def]; rfl

@[simp, grind =] theorem tildeSet_and (Ax : Set ExtAxiom) (φ ψ : Formula P) :
    tildeSet Ax (φ.and ψ) = tildeSet Ax φ ∩ tildeSet Ax ψ := by ext Φ; simp

@[simp] theorem tildeSet_top (Ax : Set ExtAxiom) :
    (tildeSet Ax (Formula.top : Formula P)) = Set.univ := by ext Φ; simp

private theorem imExtProves_imp_of_tildeSet_subset {Ax : Set ExtAxiom} {φ ψ : Formula P}
    (h : tildeSet Ax φ ⊆ tildeSet Ax ψ) : IMExtProves Ax (φ.imp ψ) := by
  rw [imExtProves_def, ← entails_singleton_iff]; by_contra hnot
  have hnot' : ¬ IMExtEntails Ax {φ} ψ := fun hent ↦ hnot ((imExtEntails_def Ax {φ} ψ).mp hent)
  obtain ⟨Ψ, hΨ_sub, hΨ_not⟩ := exists_primeTheory_extension hnot'
  exact hΨ_not (mem_tildeSet_iff.mp (h (mem_tildeSet_iff.mpr (hΨ_sub (Set.mem_singleton φ)))))

private theorem imExtProves_monBox_of_tildeSet_subset {Ax : Set ExtAxiom} {φ ψ : Formula P}
    (h : tildeSet Ax φ ⊆ tildeSet Ax ψ) : IMExtProves Ax (φ.box.imp ψ.box) :=
  (imExtProves_def Ax _).mpr
    (HilbertProv.monBox ((imExtProves_def Ax _).mp (imExtProves_imp_of_tildeSet_subset h)))

private theorem imExtProves_monDiam_of_tildeSet_subset {Ax : Set ExtAxiom} {φ ψ : Formula P}
    (h : tildeSet Ax φ ⊆ tildeSet Ax ψ) : IMExtProves Ax (φ.diam.imp ψ.diam) :=
  (imExtProves_def Ax _).mpr
    (HilbertProv.monDiam ((imExtProves_def Ax _).mp (imExtProves_imp_of_tildeSet_subset h)))

private theorem imExtProves_axCBox {Ax : Set ExtAxiom} (hK : .K ∈ Ax) (φ χ : Formula P) :
    IMExtProves Ax (axCBox φ χ) := by
  rw [imExtProves_def, axCBox_def]
  have hKax : HilbertProv (imExtAxioms Ax) (axK χ (φ.and χ)) :=
    HilbertProv.ax (extAxiomSet_subset_imExtAxioms Ax
      ((axK_mem_extAxiomSet_iff χ (φ.and χ)).mpr hK))
  rw [axK_def, axKBox_def] at hKax
  exact HilbertProv.uncurry (HilbertProv.imp_trans
    (HilbertProv.monBox (HilbertProv.axAndIntro φ χ)) (HilbertProv.and_elimL hKax))

/-- Canonical box segment family $\mathscr{B}_\Phi := \{\tilde{\varphi} \mid \Box \varphi \in
\Phi\}$. -/
def segB (Ax : Set ExtAxiom) (Φ : PrimeTheory Ax P) : Set (Set (PrimeTheory Ax P)) :=
  {U | ∃ φ : Formula P, φ.box ∈ Φ.1 ∧ U = tildeSet Ax φ}

/-- Definitional expansion of `segB`. -/
theorem segB_def (Ax : Set ExtAxiom) (Φ : PrimeTheory Ax P) :
    segB Ax Φ = {U | ∃ φ : Formula P, φ.box ∈ Φ.1 ∧ U = tildeSet Ax φ} := by rfl

@[simp, grind =] theorem mem_segB_iff {Ax : Set ExtAxiom} {Φ : PrimeTheory Ax P}
    {U : Set (PrimeTheory Ax P)} :
    U ∈ segB Ax Φ ↔ ∃ φ : Formula P, φ.box ∈ Φ.1 ∧ U = tildeSet Ax φ := by
  rw [segB_def]; rfl

/-- Canonical diamond-refuting segment family $\mathscr{D}_{\Phi,\psi}$, branching on whether
$\mathsf{K} \in \mathrm{Ax}$. -/
noncomputable def segD (Ax : Set ExtAxiom) (Φ : PrimeTheory Ax P) (ψ : Formula P) :
    Set (Set (PrimeTheory Ax P)) := by
  classical
  exact if .K ∈ Ax then segB Ax Φ ∪ {(tildeSet Ax ψ)ᶜ} ∪
      {U | ∃ φ : Formula P, φ.box ∈ Φ.1 ∧ U = tildeSet Ax φ ∩ (tildeSet Ax ψ)ᶜ}
  else segB Ax Φ ∪ {(tildeSet Ax ψ)ᶜ}

/-- Definitional expansion of `segD`. -/
theorem segD_def (Ax : Set ExtAxiom) (Φ : PrimeTheory Ax P) (ψ : Formula P) :
    segD Ax Φ ψ = @ite _ (.K ∈ Ax) (Classical.propDecidable (.K ∈ Ax))
      (segB Ax Φ ∪ {(tildeSet Ax ψ)ᶜ} ∪
        {U | ∃ φ : Formula P, φ.box ∈ Φ.1 ∧ U = tildeSet Ax φ ∩ (tildeSet Ax ψ)ᶜ})
      (segB Ax Φ ∪ {(tildeSet Ax ψ)ᶜ}) := by rfl

/-- Value of `segD` when `.K ∈ Ax`. -/
theorem segD_eq_of_mem_K {Ax : Set ExtAxiom} (hK : .K ∈ Ax) (Φ : PrimeTheory Ax P)
    (ψ : Formula P) : segD Ax Φ ψ = segB Ax Φ ∪ {(tildeSet Ax ψ)ᶜ} ∪
      {U | ∃ φ : Formula P, φ.box ∈ Φ.1 ∧ U = tildeSet Ax φ ∩ (tildeSet Ax ψ)ᶜ} := by
  classical rw [segD_def]; split_ifs; rfl

/-- Value of `segD` when `.K ∉ Ax`. -/
theorem segD_eq_of_not_mem_K {Ax : Set ExtAxiom} (hK : .K ∉ Ax) (Φ : PrimeTheory Ax P)
    (ψ : Formula P) : segD Ax Φ ψ = segB Ax Φ ∪ {(tildeSet Ax ψ)ᶜ} := by
  classical rw [segD_def]; split_ifs; rfl

/-- Inclusion $\mathscr{B}_\Phi \subseteq \mathscr{D}_{\Phi,\psi}$. -/
theorem segB_subset_segD (Ax : Set ExtAxiom) (Φ : PrimeTheory Ax P) (ψ : Formula P) :
    segB Ax Φ ⊆ segD Ax Φ ψ := by
  by_cases hK : .K ∈ Ax
  · rw [segD_eq_of_mem_K hK]; exact Set.subset_union_left.trans Set.subset_union_left
  · rw [segD_eq_of_not_mem_K hK]; exact Set.subset_union_left

/-- The complement $\tilde{\psi}^c$ always belongs to $\mathscr{D}_{\Phi,\psi}$. -/
theorem compl_tildeSet_mem_segD (Ax : Set ExtAxiom) (Φ : PrimeTheory Ax P) (ψ : Formula P) :
    (tildeSet Ax ψ)ᶜ ∈ segD Ax Φ ψ := by
  by_cases hK : .K ∈ Ax
  · rw [segD_eq_of_mem_K hK]; exact Set.mem_union_left _ (Set.mem_union_right _ rfl)
  · rw [segD_eq_of_not_mem_K hK]; exact Set.mem_union_right _ rfl

/-- Lemma 2.9, part 1: $(\Phi, \mathscr{B}_\Phi)$ is an $\mathrm{Ax}$-segment
for every prime theory $\Phi$. -/
theorem isSegment_segB (Ax : Set ExtAxiom) (Φ : PrimeTheory Ax P) :
    IsSegment Ax Φ (segB Ax Φ) := by
  refine ⟨fun φ hφ ↦
      ⟨tildeSet Ax φ, mem_segB_iff.mpr ⟨φ, hφ, rfl⟩, fun _ h ↦ mem_tildeSet_iff.mp h⟩,
    fun χ hχ U hU ↦ ?_⟩
  rcases mem_segB_iff.mp hU with ⟨φ, hφ, rfl⟩
  by_contra hnot; push Not at hnot
  have hprov := imExtProves_imp_of_tildeSet_subset (Ax := Ax) (φ := φ.and χ) (ψ := .bot)
    (by rw [tildeSet_and]; exact fun Ψ ⟨h1, h2⟩ ↦
      False.elim (hnot Ψ h1 (mem_tildeSet_iff.mp h2)))
  have hstr : IMExtProves Ax ((φ.box.and χ.diam).imp .bot) := (imExtProves_def Ax _).mpr
    (HilbertProv.str (wmAxioms_subset_imAxioms.trans (imAxioms_subset_imExtAxioms Ax))
      ((imExtProves_def Ax _).mp hprov))
  exact Φ.bot_notMem (Φ.mem_of_imp_mem hstr ((Φ.and_mem_iff φ.box χ.diam).mpr ⟨hφ, hχ⟩))

/-- Lemma 2.9, part 2: whenever $\Diamond \psi \notin \Phi$,
$(\Phi, \mathscr{D}_{\Phi,\psi})$ is an $\mathrm{Ax}$-segment. -/
theorem isSegment_segD {Ax : Set ExtAxiom} {Φ : PrimeTheory Ax P} {ψ : Formula P}
    (hψ : ψ.diam ∉ Φ.1) : IsSegment Ax Φ (segD Ax Φ ψ) := by
  refine ⟨fun φ hφ ↦ ⟨tildeSet Ax φ, segB_subset_segD Ax Φ ψ (mem_segB_iff.mpr ⟨φ, hφ, rfl⟩),
      fun _ h ↦ mem_tildeSet_iff.mp h⟩,
    fun χ hχ U hU ↦ ?_⟩
  have hCompl : ∃ Ψ ∈ (tildeSet Ax ψ)ᶜ, χ ∈ Ψ.1 := by
    by_contra hnot; push Not at hnot
    exact hψ (Φ.mem_of_imp_mem (imExtProves_monDiam_of_tildeSet_subset
      fun Ψ h1 ↦ by
        rw [mem_tildeSet_iff] at h1 ⊢
        by_contra h2; exact hnot Ψ (by simpa using h2) h1) hχ)
  by_cases hK : .K ∈ Ax
  · rw [segD_eq_of_mem_K hK, Set.mem_union, Set.mem_union, Set.mem_singleton_iff] at hU
    rcases hU with (hB | rfl) | ⟨φ, hφ, rfl⟩
    · exact (isSegment_segB Ax Φ).diam_mem χ hχ U hB
    · exact hCompl
    · by_contra hnot; push Not at hnot
      have hsub : tildeSet Ax (φ.and χ) ⊆ tildeSet Ax ψ := by
        rw [tildeSet_and]
        intro Ψ ⟨h1, h2⟩
        rw [mem_tildeSet_iff] at h2 ⊢
        by_contra h3
        exact hnot Ψ ⟨h1, by simpa using h3⟩ h2
      have hKax : HilbertProv (imExtAxioms Ax) (axK χ ψ) :=
        HilbertProv.ax (extAxiomSet_subset_imExtAxioms Ax ((axK_mem_extAxiomSet_iff χ ψ).mpr hK))
      rw [axK_def] at hKax
      have hKdiam : HilbertProv (imExtAxioms Ax) (axKDiam χ ψ) := HilbertProv.and_elimR hKax
      rw [axKDiam_def] at hKdiam
      have hstep : IMExtProves Ax ((φ.box.and χ.diam).imp ψ.diam) := (imExtProves_def Ax _).mpr
        (HilbertProv.uncurry (HilbertProv.imp_trans (HilbertProv.monBox (HilbertProv.curry
          ((imExtProves_def Ax _).mp (imExtProves_imp_of_tildeSet_subset hsub)))) hKdiam))
      exact hψ (Φ.mem_of_imp_mem hstep ((Φ.and_mem_iff φ.box χ.diam).mpr ⟨hφ, hχ⟩))
  · rw [segD_eq_of_not_mem_K hK, Set.mem_union, Set.mem_singleton_iff] at hU
    exact hU.elim ((isSegment_segB Ax Φ).diam_mem χ hχ U) (fun h ↦ h ▸ hCompl)

section SegmentProperties

variable {Ax : Set ExtAxiom} {Φ : PrimeTheory Ax P}

private theorem segment_not_empty_mem_of_diamTop {𝒩 : Set (Set (PrimeTheory Ax P))}
    (hseg : IsSegment Ax Φ 𝒩) (hDiam : Formula.top.diam ∈ Φ.1) : ∅ ∉ 𝒩 := fun hEmp ↦ by
  obtain ⟨Ψ, hΨ, _⟩ := hseg.diam_mem Formula.top hDiam ∅ hEmp; exact Set.notMem_empty Ψ hΨ

/-- Lemma 2.10(1) for $\mathscr{B}_\Phi$ under $\mathsf{N} \in \mathrm{Ax}$. -/
theorem segB_nonempty_of_N (hN : .N ∈ Ax) (Φ : PrimeTheory Ax P) : (segB Ax Φ).Nonempty :=
  ⟨tildeSet Ax Formula.top, mem_segB_iff.mpr
    ⟨Formula.top, Φ.mem_ext hN (by simp [axN_def]), rfl⟩⟩

/-- Lemma 2.10(1) for $\mathscr{D}_{\Phi,\psi}$ under $\mathsf{N} \in \mathrm{Ax}$. -/
theorem segD_nonempty_of_N (hN : .N ∈ Ax) (Φ : PrimeTheory Ax P) (ψ : Formula P) :
    (segD Ax Φ ψ).Nonempty := (segB_nonempty_of_N hN Φ).mono (segB_subset_segD Ax Φ ψ)

/-- Lemma 2.10(2) for $\mathscr{B}_\Phi$ under $\mathsf{P} \in \mathrm{Ax}$. -/
theorem segB_not_empty_mem_of_P (hP : .P ∈ Ax) (Φ : PrimeTheory Ax P) : ∅ ∉ segB Ax Φ :=
  segment_not_empty_mem_of_diamTop (isSegment_segB Ax Φ) (Φ.mem_ext hP (by simp [axP_def]))

/-- Lemma 2.10(2) for $\mathscr{D}_{\Phi,\psi}$ under $\mathsf{P} \in \mathrm{Ax}$. -/
theorem segD_not_empty_mem_of_P (hP : .P ∈ Ax) {ψ : Formula P} (hψ : ψ.diam ∉ Φ.1) :
    ∅ ∉ segD Ax Φ ψ :=
  segment_not_empty_mem_of_diamTop (isSegment_segD hψ) (Φ.mem_ext hP (by simp [axP_def]))

/-- Lemma 2.10(3) for $\mathscr{B}_\Phi$ under $\mathsf{T} \in \mathrm{Ax}$. -/
theorem segB_mem_of_T (hT : .T ∈ Ax) (Φ : PrimeTheory Ax P) : ∀ U ∈ segB Ax Φ, Φ ∈ U := by
  intro U hU; rcases mem_segB_iff.mp hU with ⟨φ, hφ, rfl⟩
  rw [mem_tildeSet_iff]
  have hTφ : HilbertProv (imExtAxioms Ax) (axT φ) :=
    HilbertProv.ax (extAxiomSet_subset_imExtAxioms Ax ((axT_mem_extAxiomSet_iff φ).mpr hT))
  rw [axT_def, axTBox_def] at hTφ
  exact Φ.mem_of_imp_mem ((imExtProves_def Ax _).mpr (HilbertProv.and_elimL hTφ)) hφ

/-- Lemma 2.10(3) for $\mathscr{D}_{\Phi,\psi}$ under $\mathsf{T} \in \mathrm{Ax}$. -/
theorem segD_mem_of_T (hT : .T ∈ Ax) {ψ : Formula P} (hψ : ψ.diam ∉ Φ.1) :
    ∀ U ∈ segD Ax Φ ψ, Φ ∈ U := by
  have hNotψ : Φ ∈ (tildeSet Ax ψ)ᶜ := by
    rw [Set.mem_compl_iff, mem_tildeSet_iff]
    intro hmem
    have hTψ : HilbertProv (imExtAxioms Ax) (axT ψ) :=
      HilbertProv.ax (extAxiomSet_subset_imExtAxioms Ax ((axT_mem_extAxiomSet_iff ψ).mpr hT))
    rw [axT_def, axTDiam_def] at hTψ
    exact hψ (Φ.mem_of_imp_mem ((imExtProves_def Ax _).mpr (HilbertProv.and_elimR hTψ)) hmem)
  intro U hU; by_cases hK : .K ∈ Ax
  · rw [segD_eq_of_mem_K hK, Set.mem_union, Set.mem_union, Set.mem_singleton_iff] at hU
    rcases hU with (hB | rfl) | ⟨φ, hφ, rfl⟩
    · exact segB_mem_of_T hT Φ U hB
    · exact hNotψ
    · exact ⟨segB_mem_of_T hT Φ (tildeSet Ax φ) (mem_segB_iff.mpr ⟨φ, hφ, rfl⟩), hNotψ⟩
  · rw [segD_eq_of_not_mem_K hK, Set.mem_union, Set.mem_singleton_iff] at hU
    rcases hU with hB | rfl
    · exact segB_mem_of_T hT Φ U hB
    · exact hNotψ

/-- Lemma 2.10(5) for $\mathscr{B}_\Phi$ under $\mathsf{K} \in \mathrm{Ax}$. -/
theorem segB_inter_mem_of_K (hK : .K ∈ Ax) (Φ : PrimeTheory Ax P) :
    ∀ U₁ ∈ segB Ax Φ, ∀ U₂ ∈ segB Ax Φ, U₁ ∩ U₂ ∈ segB Ax Φ := by
  intro U₁ h₁ U₂ h₂
  rcases mem_segB_iff.mp h₁ with ⟨φ₁, hφ₁, rfl⟩
  rcases mem_segB_iff.mp h₂ with ⟨φ₂, hφ₂, rfl⟩
  have hcbox := imExtProves_axCBox hK φ₁ φ₂
  rw [axCBox_def] at hcbox
  exact mem_segB_iff.mpr ⟨φ₁.and φ₂, Φ.mem_of_imp_mem hcbox
    ((Φ.and_mem_iff φ₁.box φ₂.box).mpr ⟨hφ₁, hφ₂⟩), (tildeSet_and Ax φ₁ φ₂).symm⟩

/-- Lemma 2.10(5) for $\mathscr{D}_{\Phi,\psi}$ under $\mathsf{K} \in \mathrm{Ax}$. -/
theorem segD_inter_mem_of_K (hK : .K ∈ Ax) (Φ : PrimeTheory Ax P) (ψ : Formula P) :
    ∀ U₁ ∈ segD Ax Φ ψ, ∀ U₂ ∈ segD Ax Φ ψ, U₁ ∩ U₂ ∈ segD Ax Φ ψ := by
  rw [segD_eq_of_mem_K hK]
  have mem_C : (tildeSet Ax ψ)ᶜ ∈ segB Ax Φ ∪ {(tildeSet Ax ψ)ᶜ} ∪
      {U | ∃ χ : Formula P, χ.box ∈ Φ.1 ∧ U = tildeSet Ax χ ∩ (tildeSet Ax ψ)ᶜ} :=
    Set.mem_union_left _ (Set.mem_union_right _ rfl)
  have mem_BC : ∀ {χ : Formula P}, χ.box ∈ Φ.1 → tildeSet Ax χ ∩ (tildeSet Ax ψ)ᶜ ∈
      segB Ax Φ ∪ {(tildeSet Ax ψ)ᶜ} ∪
        {U | ∃ χ : Formula P, χ.box ∈ Φ.1 ∧ U = tildeSet Ax χ ∩ (tildeSet Ax ψ)ᶜ} :=
    fun hχ ↦ Set.mem_union_right _ ⟨_, hχ, rfl⟩
  have and_box : ∀ {φ₁ φ₂ : Formula P}, φ₁.box ∈ Φ.1 → φ₂.box ∈ Φ.1 →
      (φ₁.and φ₂).box ∈ Φ.1 := fun {φ₁ φ₂} h₁ h₂ ↦ by
    have hcbox := imExtProves_axCBox hK φ₁ φ₂
    rw [axCBox_def] at hcbox
    exact Φ.mem_of_imp_mem hcbox ((Φ.and_mem_iff φ₁.box φ₂.box).mpr ⟨h₁, h₂⟩)
  intro U₁ hU₁ U₂ hU₂
  rw [Set.mem_union, Set.mem_union, Set.mem_singleton_iff, mem_segB_iff] at hU₁ hU₂
  rcases hU₁ with (⟨φ₁, hφ₁, rfl⟩ | rfl) | ⟨φ₁, hφ₁, rfl⟩ <;>
    rcases hU₂ with (⟨φ₂, hφ₂, rfl⟩ | rfl) | ⟨φ₂, hφ₂, rfl⟩
  · exact Set.mem_union_left _ (Set.mem_union_left _
      (segB_inter_mem_of_K hK Φ _ (mem_segB_iff.mpr ⟨φ₁, hφ₁, rfl⟩)
        _ (mem_segB_iff.mpr ⟨φ₂, hφ₂, rfl⟩)))
  · exact mem_BC hφ₁
  · rw [← Set.inter_assoc, ← tildeSet_and]; exact mem_BC (and_box hφ₁ hφ₂)
  · rw [Set.inter_comm]; exact mem_BC hφ₂
  · rw [Set.inter_self]; exact mem_C
  · rw [Set.inter_left_comm, Set.inter_self]; exact mem_BC hφ₂
  · rw [Set.inter_right_comm, ← tildeSet_and]; exact mem_BC (and_box hφ₁ hφ₂)
  · rw [Set.inter_assoc, Set.inter_self]; exact mem_BC hφ₁
  · rw [Set.inter_inter_inter_comm, Set.inter_self, ← tildeSet_and]; exact mem_BC (and_box hφ₁ hφ₂)

/-- Lemma 2.10(4) for $\mathscr{B}_\Phi$ under $\mathsf{D} \in \mathrm{Ax}$. -/
theorem segB_inter_nonempty_of_D (hD : .D ∈ Ax) (Φ : PrimeTheory Ax P) :
    ∀ U₁ ∈ segB Ax Φ, ∀ U₂ ∈ segB Ax Φ, (U₁ ∩ U₂).Nonempty := by
  intro U₁ h₁ U₂ h₂
  rcases mem_segB_iff.mp h₁ with ⟨φ, hφ, rfl⟩
  rcases mem_segB_iff.mp h₂ with ⟨χ, hχ, rfl⟩
  have hDχ : HilbertProv (imExtAxioms Ax) (axD χ) :=
    HilbertProv.ax (extAxiomSet_subset_imExtAxioms Ax ((axD_mem_extAxiomSet_iff χ).mpr hD))
  rw [axD_def] at hDχ
  obtain ⟨Ψ, hΨ₁, hΨ₂⟩ := (isSegment_segB Ax Φ).diam_mem χ
    (Φ.mem_of_imp_mem ((imExtProves_def Ax _).mpr hDχ) hχ)
    (tildeSet Ax φ) (mem_segB_iff.mpr ⟨φ, hφ, rfl⟩)
  exact ⟨Ψ, hΨ₁, mem_tildeSet_iff.mpr hΨ₂⟩

/-- Lemma 2.10(4) for $\mathscr{D}_{\Phi,\psi}$ under $\mathsf{D} \in \mathrm{Ax}$. -/
theorem segD_inter_nonempty_of_D (hD : .D ∈ Ax) {ψ : Formula P} (hψ : ψ.diam ∉ Φ.1) :
    ∀ U₁ ∈ segD Ax Φ ψ, ∀ U₂ ∈ segD Ax Φ ψ, (U₁ ∩ U₂).Nonempty := by
  have hTopDiam : Formula.top.diam ∈ Φ.1 := by
    have hp := imExtProves_mono (Set.singleton_subset_iff.mpr hD) (im_d_proves_p (P := P))
    rw [axP_def] at hp
    exact Φ.mem_of_prov hp
  by_cases hK : .K ∈ Ax
  · intro U₁ hU₁ U₂ hU₂
    obtain ⟨Ψ, hΨ, _⟩ := (isSegment_segD hψ).diam_mem Formula.top hTopDiam (U₁ ∩ U₂)
      (segD_inter_mem_of_K hK Φ ψ U₁ hU₁ U₂ hU₂)
    exact ⟨Ψ, hΨ⟩
  · have hBC : ∀ {φ : Formula P}, φ.box ∈ Φ.1 →
        (tildeSet Ax φ ∩ (tildeSet Ax ψ)ᶜ).Nonempty := fun {φ} hφ ↦ by
      by_contra hnot; rw [Set.not_nonempty_iff_eq_empty] at hnot
      have hsub : tildeSet Ax φ ⊆ tildeSet Ax ψ := fun Ψ hΨ ↦ by
        by_contra hΨψ; have hm : Ψ ∈ tildeSet Ax φ ∩ (tildeSet Ax ψ)ᶜ := ⟨hΨ, hΨψ⟩
        rw [hnot] at hm; exact hm
      have hDψ : HilbertProv (imExtAxioms Ax) (axD ψ) :=
        HilbertProv.ax (extAxiomSet_subset_imExtAxioms Ax ((axD_mem_extAxiomSet_iff ψ).mpr hD))
      rw [axD_def] at hDψ
      exact hψ (Φ.mem_of_imp_mem ((imExtProves_def Ax _).mpr hDψ)
        (Φ.mem_of_imp_mem (imExtProves_monBox_of_tildeSet_subset hsub) hφ))
    rw [segD_eq_of_not_mem_K hK]; intro U₁ hU₁ U₂ hU₂
    rw [Set.mem_union, Set.mem_singleton_iff, mem_segB_iff] at hU₁ hU₂
    rcases hU₁ with ⟨φ₁, hφ₁, rfl⟩ | rfl <;> rcases hU₂ with ⟨φ₂, hφ₂, rfl⟩ | rfl
    · exact segB_inter_nonempty_of_D hD Φ _ (mem_segB_iff.mpr ⟨φ₁, hφ₁, rfl⟩)
        _ (mem_segB_iff.mpr ⟨φ₂, hφ₂, rfl⟩)
    · exact hBC hφ₁
    · rw [Set.inter_comm]; exact hBC hφ₂
    · rw [Set.inter_self]
      obtain ⟨Ψ, hΨ, _⟩ := (isSegment_segD hψ).diam_mem Formula.top hTopDiam _
        (compl_tildeSet_mem_segD Ax Φ ψ)
      exact ⟨Ψ, hΨ⟩

end SegmentProperties

/-- Lemma 2.11: if $\Diamond \varphi \notin \Phi$, then $\Phi$
extends to an $\mathrm{Ax}$-prime theory $\Phi'$ with $\Box \top \in \Phi'$ and
$\Diamond \varphi \notin \Phi'$. -/
theorem exists_primeTheory_boxTop_not_diam {Ax : Set ExtAxiom} (Φ : PrimeTheory Ax P)
    {φ : Formula P} (hDiam : φ.diam ∉ Φ.1) :
    ∃ Φ' : PrimeTheory Ax P, Φ.1 ⊆ Φ'.1 ∧ Formula.top.box ∈ Φ'.1 ∧ φ.diam ∉ Φ'.1 := by
  have hnot : ¬ IMExtEntails Ax (insert Formula.top.box Φ.1) φ.diam := by
    intro hent; rw [imExtEntails_def, entails_deduction_iff] at hent
    have hax : HilbertProv (imExtAxioms Ax) ((Formula.top.box.imp φ.diam).imp φ.diam) := by
      rw [← axIDiam_def]
      exact HilbertProv.ax (imAxioms_subset_imExtAxioms Ax (axIDiam_mem_imAxioms φ))
    exact hDiam (Φ.2.closed φ.diam ((imExtEntails_def Ax Φ.1 φ.diam).mpr
      (entails_mp (entails_of_prov hax) hent)))
  obtain ⟨Φ', hsub, hΦ'Diam⟩ := exists_primeTheory_extension hnot
  exact ⟨Φ', (Set.subset_insert Formula.top.box Φ.1).trans hsub,
    hsub (Set.mem_insert Formula.top.box Φ.1), hΦ'Diam⟩

end Segments

/-! ### Canonical Model, Truth Lemma, and Completeness -/

section CanonicalModel

variable {P : Type u}

/-- Predicate characterizing pairs $(\Phi, \mathscr{N})$ belonging to $W_{\mathrm{Ax}}$. -/
def IsCanonicalPair (Ax : Set ExtAxiom) (Φ : PrimeTheory Ax P)
    (𝒩 : Set (Set (PrimeTheory Ax P))) : Prop :=
  𝒩 = segB Ax Φ ∨ (Formula.top.box ∈ Φ.1 ∧ ∃ ψ : Formula P, ψ.diam ∉ Φ.1 ∧ 𝒩 = segD Ax Φ ψ)

/-- Definitional expansion of `IsCanonicalPair`. -/
theorem isCanonicalPair_def (Ax : Set ExtAxiom) (Φ : PrimeTheory Ax P)
    (𝒩 : Set (Set (PrimeTheory Ax P))) :
    IsCanonicalPair Ax Φ 𝒩 = (𝒩 = segB Ax Φ ∨
      (Formula.top.box ∈ Φ.1 ∧ ∃ ψ : Formula P, ψ.diam ∉ Φ.1 ∧ 𝒩 = segD Ax Φ ψ)) := by rfl

@[simp, grind =] theorem isCanonicalPair_iff (Ax : Set ExtAxiom) (Φ : PrimeTheory Ax P)
    (𝒩 : Set (Set (PrimeTheory Ax P))) :
    IsCanonicalPair Ax Φ 𝒩 ↔ (𝒩 = segB Ax Φ ∨
      (Formula.top.box ∈ Φ.1 ∧ ∃ ψ : Formula P, ψ.diam ∉ Φ.1 ∧ 𝒩 = segD Ax Φ ψ)) := by rfl

/-- Canonical world carrier $W_{\mathrm{Ax}}$. -/
@[ext] structure CanonicalWorld (Ax : Set ExtAxiom) (P : Type u) : Type u where
  /-- Underlying prime theory $\Phi$. -/
  theory : PrimeTheory Ax P
  /-- Canonical neighbourhood family $\mathscr{N}$. -/
  neighs : Set (Set (PrimeTheory Ax P))
  /-- Membership witness in $W_{\mathrm{Ax}}$. -/
  isCanonical : IsCanonicalPair Ax theory neighs

/-- Preorder on `CanonicalWorld Ax P` given by inclusion of underlying prime theories. -/
instance CanonicalWorld.instPreorder (Ax : Set ExtAxiom) (P : Type u) :
    Preorder (CanonicalWorld Ax P) where
  le w₁ w₂ := w₁.theory.1 ⊆ w₂.theory.1
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁₂ h₂₃ := h₁₂.trans h₂₃

@[simp, grind =] theorem CanonicalWorld.le_iff {Ax : Set ExtAxiom}
    {w₁ w₂ : CanonicalWorld Ax P} : w₁ ≤ w₂ ↔ w₁.theory.1 ⊆ w₂.theory.1 := by rfl

/-- Every canonical world induces an $\mathrm{Ax}$-segment. -/
theorem CanonicalWorld.isSegment {Ax : Set ExtAxiom} (w : CanonicalWorld Ax P) :
    IsSegment Ax w.theory w.neighs :=
  w.isCanonical.elim (fun hB ↦ hB ▸ isSegment_segB Ax w.theory)
    (fun ⟨_, _, hψ, hD⟩ ↦ hD ▸ isSegment_segD hψ)

/-- Canonical world $(\Phi, \mathscr{B}_\Phi)$ associated with a prime theory `Φ`. -/
def canonicalWorldB (Ax : Set ExtAxiom) (Φ : PrimeTheory Ax P) : CanonicalWorld Ax P :=
  ⟨Φ, segB Ax Φ, Or.inl rfl⟩

@[simp, grind =] theorem canonicalWorldB_theory (Ax : Set ExtAxiom) (Φ : PrimeTheory Ax P) :
    (canonicalWorldB Ax Φ).theory = Φ := by rfl
@[simp, grind =] theorem canonicalWorldB_neighs (Ax : Set ExtAxiom) (Φ : PrimeTheory Ax P) :
    (canonicalWorldB Ax Φ).neighs = segB Ax Φ := by rfl

/-- Canonical world $(\Phi, \mathscr{D}_{\Phi,\psi})$ when $\Box \top \in \Phi$ and
$\Diamond \psi \notin \Phi$. -/
noncomputable def canonicalWorldD (Ax : Set ExtAxiom) (Φ : PrimeTheory Ax P)
    (hBox : Formula.top.box ∈ Φ.1) {ψ : Formula P} (hDiam : ψ.diam ∉ Φ.1) : CanonicalWorld Ax P :=
  ⟨Φ, segD Ax Φ ψ, Or.inr ⟨hBox, ψ, hDiam, rfl⟩⟩

@[simp, grind =] theorem canonicalWorldD_theory (Ax : Set ExtAxiom) (Φ : PrimeTheory Ax P)
    (hBox : Formula.top.box ∈ Φ.1) {ψ : Formula P} (hDiam : ψ.diam ∉ Φ.1) :
    (canonicalWorldD Ax Φ hBox hDiam).theory = Φ := by rfl
@[simp, grind =] theorem canonicalWorldD_neighs (Ax : Set ExtAxiom) (Φ : PrimeTheory Ax P)
    (hBox : Formula.top.box ∈ Φ.1) {ψ : Formula P} (hDiam : ψ.diam ∉ Φ.1) :
    (canonicalWorldD Ax Φ hBox hDiam).neighs = segD Ax Φ ψ := by rfl

/-- Canonical constructive neighbourhood frame $\mathfrak{F}_{\mathrm{Ax}}$. -/
def canonicalFrame (Ax : Set ExtAxiom) (P : Type u) :
    ConstructiveNbhFrame (CanonicalWorld Ax P) where
  neigh w := {S : Set (CanonicalWorld Ax P) | ∃ U ∈ w.neighs, S = {v | v.theory ∈ U}}

/-- Definitional expansion of `canonicalFrame`. -/
theorem canonicalFrame_def (Ax : Set ExtAxiom) (P : Type u) :
    canonicalFrame Ax P =
      ⟨fun w ↦ {S : Set (CanonicalWorld Ax P) | ∃ U ∈ w.neighs, S = {v | v.theory ∈ U}}⟩ := by
  rfl

@[simp, grind =] theorem mem_canonicalFrame_neigh_iff {Ax : Set ExtAxiom}
    {w : CanonicalWorld Ax P} {S : Set (CanonicalWorld Ax P)} :
    S ∈ (canonicalFrame Ax P).neigh w ↔ ∃ U ∈ w.neighs, S = {v | v.theory ∈ U} := by
  rw [canonicalFrame_def]; rfl

/-- Canonical persistent valuation $V_{\mathrm{Ax}}$. -/
def canonicalVal (Ax : Set ExtAxiom) (P : Type u) (p : P) : UpperSet (CanonicalWorld Ax P) :=
  ⟨{w : CanonicalWorld Ax P | Formula.var p ∈ w.theory.1}, fun _ _ hle hw ↦ hle hw⟩

/-- Definitional expansion of `canonicalVal`. -/
theorem canonicalVal_def (Ax : Set ExtAxiom) (P : Type u) (p : P) :
    canonicalVal Ax P p =
      ⟨{w : CanonicalWorld Ax P | Formula.var p ∈ w.theory.1}, fun _ _ hle hw ↦ hle hw⟩ := by
  rfl

@[simp, grind =] theorem mem_canonicalVal_iff {Ax : Set ExtAxiom} {p : P}
    {w : CanonicalWorld Ax P} : w ∈ canonicalVal Ax P p ↔ Formula.var p ∈ w.theory.1 := by
  rw [canonicalVal_def]; rfl

/-- Canonical constructive neighbourhood model $\mathfrak{M}_{\mathrm{Ax}}$. -/
def canonicalModel (Ax : Set ExtAxiom) (P : Type u) :
    ConstructiveNbhModel P (CanonicalWorld Ax P) where
  frame := canonicalFrame Ax P
  val := canonicalVal Ax P

@[simp, grind =] theorem canonicalModel_frame (Ax : Set ExtAxiom) (P : Type u) :
    (canonicalModel Ax P).frame = canonicalFrame Ax P := by rfl
@[simp, grind =] theorem canonicalModel_val (Ax : Set ExtAxiom) (P : Type u) :
    (canonicalModel Ax P).val = canonicalVal Ax P := by rfl

/-- The canonical frame $\mathfrak{F}_{\mathrm{Ax}}$ is continual. -/
theorem canonicalFrame_isContinual (Ax : Set ExtAxiom) (P : Type u) :
    (canonicalFrame Ax P).IsContinual := by
  rw [isContinual_iff]
  intro w v hne hwv
  rcases hne with ⟨_, hmem⟩
  rcases mem_canonicalFrame_neigh_iff.mp hmem with ⟨U, hU, _⟩
  have hwBox : Formula.top.box ∈ w.theory.1 := by
    rcases w.isCanonical with hB | ⟨hBox, _⟩
    · rw [hB, mem_segB_iff] at hU; rcases hU with ⟨φ, hφ, _⟩
      exact w.theory.mem_of_imp_mem ((imExtProves_def Ax _).mpr
        (HilbertProv.monBox (HilbertProv.imp_top φ))) hφ
    · exact hBox
  have hSubB : segB Ax v.theory ⊆ v.neighs := by
    rcases v.isCanonical with hB | ⟨_, ψ, _, hD⟩
    · rw [hB]
    · rw [hD]; exact segB_subset_segD Ax v.theory ψ
  exact ⟨_, mem_canonicalFrame_neigh_iff.mpr
    ⟨_, hSubB (mem_segB_iff.mpr ⟨Formula.top, CanonicalWorld.le_iff.mp hwv hwBox, rfl⟩), rfl⟩⟩

/-- The canonical frame $\mathfrak{F}_{\mathrm{Ax}}$ satisfies `SatisfiesExtFrameConds Ax`. -/
theorem canonicalFrame_satisfiesExtFrameConds (Ax : Set ExtAxiom) (P : Type u) :
    SatisfiesExtFrameConds Ax (canonicalFrame Ax P) where
  continual := canonicalFrame_isContinual Ax P
  nonempty_of_N hN w := by
    obtain ⟨U, hU⟩ : w.neighs.Nonempty := w.isCanonical.elim
      (fun hB ↦ hB ▸ segB_nonempty_of_N hN w.theory)
      (fun ⟨_, ψ, _, hD⟩ ↦ hD ▸ segD_nonempty_of_N hN w.theory ψ)
    exact ⟨{v | v.theory ∈ U}, mem_canonicalFrame_neigh_iff.mpr ⟨U, hU, rfl⟩⟩
  not_empty_mem_of_P hP w := by
    intro hEmp
    rcases mem_canonicalFrame_neigh_iff.mp hEmp with ⟨U, hU, hEmpty⟩
    have hnot : ∅ ∉ w.neighs := w.isCanonical.elim
      (fun hB ↦ hB ▸ segB_not_empty_mem_of_P hP w.theory)
      (fun ⟨_, _, hψ, hD⟩ ↦ hD ▸ segD_not_empty_mem_of_P hP hψ)
    obtain ⟨Ψ, hΨ⟩ := Set.nonempty_iff_ne_empty.mpr fun h ↦ hnot (h ▸ hU)
    have hmem : canonicalWorldB Ax Ψ ∈ ({v : CanonicalWorld Ax P | v.theory ∈ U}) := hΨ
    rw [← hEmpty] at hmem; exact hmem
  mem_of_T hT w S hS := by
    rcases mem_canonicalFrame_neigh_iff.mp hS with ⟨U, hU, rfl⟩
    exact w.isCanonical.elim (fun hB ↦ segB_mem_of_T hT w.theory U (hB ▸ hU))
      (fun ⟨_, _, hψ, hD⟩ ↦ segD_mem_of_T hT hψ U (hD ▸ hU))
  inter_nonempty_of_D hD w S₁ hS₁ S₂ hS₂ := by
    rcases mem_canonicalFrame_neigh_iff.mp hS₁ with ⟨U₁, hU₁, rfl⟩
    rcases mem_canonicalFrame_neigh_iff.mp hS₂ with ⟨U₂, hU₂, rfl⟩
    obtain ⟨Ψ, hΨ₁, hΨ₂⟩ : (U₁ ∩ U₂).Nonempty := w.isCanonical.elim
      (fun hB ↦ segB_inter_nonempty_of_D hD w.theory U₁ (hB ▸ hU₁) U₂ (hB ▸ hU₂))
      (fun ⟨_, _, hψ, hDm⟩ ↦ segD_inter_nonempty_of_D hD hψ U₁ (hDm ▸ hU₁) U₂ (hDm ▸ hU₂))
    exact ⟨canonicalWorldB Ax Ψ, hΨ₁, hΨ₂⟩
  inter_mem_of_K hK w S₁ hS₁ S₂ hS₂ := by
    rcases mem_canonicalFrame_neigh_iff.mp hS₁ with ⟨U₁, hU₁, rfl⟩
    rcases mem_canonicalFrame_neigh_iff.mp hS₂ with ⟨U₂, hU₂, rfl⟩
    exact mem_canonicalFrame_neigh_iff.mpr ⟨U₁ ∩ U₂, w.isCanonical.elim
      (fun hB ↦ hB ▸ segB_inter_mem_of_K hK w.theory U₁ (hB ▸ hU₁) U₂ (hB ▸ hU₂))
      (fun ⟨_, ψ, _, hD⟩ ↦ hD ▸ segD_inter_mem_of_K hK w.theory ψ U₁ (hD ▸ hU₁) U₂ (hD ▸ hU₂)),
      by ext v; simp⟩

/-- Truth lemma:
$\mathfrak{M}_{\mathrm{Ax}}, w \Vdash \varphi \iff \varphi \in w.\mathrm{theory}$. -/
theorem canonicalModel_forces_iff (Ax : Set ExtAxiom) (φ : Formula P) (w : CanonicalWorld Ax P) :
    Forces (canonicalModel Ax P) w φ ↔ φ ∈ w.theory.1 := by
  induction φ generalizing w with
  | var _ => simp
  | bot => simp
  | and _ _ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [forces_or, ih₁ w, ih₂ w]
    exact ⟨fun h ↦ h.elim
      (w.theory.mem_of_imp_mem ((imExtProves_def Ax _).mpr (HilbertProv.axOrIntroL φ₁ φ₂)))
      (w.theory.mem_of_imp_mem ((imExtProves_def Ax _).mpr (HilbertProv.axOrIntroR φ₁ φ₂))),
      w.theory.2.prime φ₁ φ₂⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [forces_imp]
    refine ⟨fun h ↦ ?_, fun himp v hwv hvφ₁ ↦ (ih₂ v).mpr (v.theory.2.closed φ₂
      ((imExtEntails_def Ax v.theory.1 φ₂).mpr
        (entails_mp (entails_hyp (CanonicalWorld.le_iff.mp hwv himp))
          (entails_hyp ((ih₁ v).mp hvφ₁)))))⟩
    by_contra hnot
    have hnotEnt : ¬ IMExtEntails Ax (insert φ₁ w.theory.1) φ₂ := fun hent ↦ by
      rw [imExtEntails_def, entails_deduction_iff] at hent
      exact hnot (w.theory.2.closed (φ₁.imp φ₂) ((imExtEntails_def Ax _ _).mpr hent))
    obtain ⟨Ψ, hsub, hΨ₂⟩ := exists_primeTheory_extension hnotEnt
    exact hΨ₂ ((ih₂ (canonicalWorldB Ax Ψ)).mp
      (h (CanonicalWorld.le_iff.mpr ((Set.subset_insert φ₁ w.theory.1).trans hsub))
        ((ih₁ (canonicalWorldB Ax Ψ)).mpr (hsub (Set.mem_insert φ₁ w.theory.1)))))
  | box φ ih =>
    rw [forces_box]
    refine ⟨fun h ↦ ?_, fun hbox v hwv ↦ ?_⟩
    · obtain ⟨S, hS, hSφ⟩ := h (v := canonicalWorldB Ax w.theory)
        (CanonicalWorld.le_iff.mpr Set.Subset.rfl)
      rw [canonicalModel_frame, mem_canonicalFrame_neigh_iff] at hS; rcases hS with ⟨U, hU, rfl⟩
      rw [canonicalWorldB_neighs, mem_segB_iff] at hU; rcases hU with ⟨χ, hχ, rfl⟩
      exact w.theory.mem_of_imp_mem (imExtProves_monBox_of_tildeSet_subset
        fun Ψ hΨ ↦ mem_tildeSet_iff.mpr
          ((ih (canonicalWorldB Ax Ψ)).mp (hSφ (canonicalWorldB Ax Ψ) hΨ))) hχ
    · obtain ⟨U, hU, hφ⟩ := v.isSegment.box_mem φ (CanonicalWorld.le_iff.mp hwv hbox)
      exact ⟨{u | u.theory ∈ U},
        by rw [canonicalModel_frame]; exact mem_canonicalFrame_neigh_iff.mpr ⟨U, hU, rfl⟩,
        fun u hu ↦ (ih u).mpr (hφ u.theory hu)⟩
  | diam φ ih =>
    rw [forces_diam]
    refine ⟨fun h ↦ ?_, fun hdiam v hwv S hS ↦ ?_⟩
    · by_contra hnot
      have hWit : ∃ v : CanonicalWorld Ax P, w ≤ v ∧
          {u : CanonicalWorld Ax P | u.theory ∈ (tildeSet Ax φ)ᶜ} ∈
            (canonicalModel Ax P).frame.neigh v := by
        by_cases hTopBox : Formula.top.box ∈ w.theory.1
        · refine ⟨canonicalWorldD Ax w.theory hTopBox hnot,
            CanonicalWorld.le_iff.mpr Set.Subset.rfl, ?_⟩
          rw [canonicalModel_frame]
          exact mem_canonicalFrame_neigh_iff.mpr
            ⟨(tildeSet Ax φ)ᶜ, compl_tildeSet_mem_segD Ax w.theory φ, rfl⟩
        · obtain ⟨Φ', hsub, hΦ'Box, hΦ'Diam⟩ := exists_primeTheory_boxTop_not_diam w.theory hnot
          refine ⟨canonicalWorldD Ax Φ' hΦ'Box hΦ'Diam, CanonicalWorld.le_iff.mpr hsub, ?_⟩
          rw [canonicalModel_frame]
          exact mem_canonicalFrame_neigh_iff.mpr
            ⟨(tildeSet Ax φ)ᶜ, compl_tildeSet_mem_segD Ax Φ' φ, rfl⟩
      obtain ⟨v, hwv, hS⟩ := hWit; obtain ⟨u, hu, huφ⟩ := h hwv _ hS
      exact hu (mem_tildeSet_iff.mpr ((ih u).mp huφ))
    · rw [canonicalModel_frame, mem_canonicalFrame_neigh_iff] at hS; rcases hS with ⟨U, hU, rfl⟩
      obtain ⟨Ψ, hΨ, hΨφ⟩ := v.isSegment.diam_mem φ (CanonicalWorld.le_iff.mp hwv hdiam) U hU
      exact ⟨canonicalWorldB Ax Ψ, hΨ, (ih (canonicalWorldB Ax Ψ)).mpr hΨφ⟩

private theorem imExtProves_of_canonicalModel_valid {Ax : Set ExtAxiom} {φ : Formula P}
    (h : FrameValidates (canonicalFrame Ax P) φ) : IMExtProves Ax φ := by
  by_contra hnot
  have hnotEnt : ¬ IMExtEntails Ax ∅ φ := fun hent ↦
    hnot ((imExtProves_def Ax φ).mpr (entails_empty_iff.mp ((imExtEntails_def Ax ∅ φ).mp hent)))
  obtain ⟨Φ, _, hΦφ⟩ := exists_primeTheory_extension hnotEnt
  rw [frameValidates_iff] at h
  exact hΦφ ((canonicalModel_forces_iff Ax φ (canonicalWorldB Ax Φ)).mp
    (h (canonicalVal Ax P) (canonicalWorldB Ax Φ)))

/-- Theorem 2.14: soundness and completeness of $\mathsf{IM} \oplus \mathrm{Ax}$ with respect to
`SemValidAx`. -/
theorem semValid_imExt_iff_imExtProves (Ax : Set ExtAxiom) (φ : Formula P) :
    SemValidAx (imExtAxioms Ax : Set (Formula P)) φ ↔ IMExtProves Ax φ :=
  ⟨fun hvalid ↦ imExtProves_of_canonicalModel_valid
    ((semValidAx_iff (imExtAxioms Ax) φ).mp hvalid (CanonicalWorld Ax P)
      (canonicalFrame Ax P)
      (canonicalFrame_satisfiesExtFrameConds Ax P).frameValidatesSet_imExtAxioms),
   imExtProves_sound⟩

/-- Frame-class soundness and completeness of $\mathsf{IM} \oplus \mathrm{Ax}$ with respect to
`SatisfiesExtFrameConds Ax`. -/
theorem frameClassValid_imExt_iff_imExtProves (Ax : Set ExtAxiom) (φ : Formula P) :
    (∀ (W : Type u) [Preorder W] (F : ConstructiveNbhFrame W),
      SatisfiesExtFrameConds Ax F → FrameValidates F φ) ↔ IMExtProves Ax φ :=
  ⟨fun hvalid ↦ imExtProves_of_canonicalModel_valid (hvalid (CanonicalWorld Ax P)
    (canonicalFrame Ax P) (canonicalFrame_satisfiesExtFrameConds Ax P)),
   fun h _ _ _ hF ↦ imExtProves_sound_of_frameConds hF h⟩

/-- Non-vacuity of $\mathrm{PF}_{\mathrm{Ax}}$ for every `Ax` and `P`. -/
theorem nonempty_primeTheory (Ax : Set ExtAxiom) (P : Type u) : Nonempty (PrimeTheory Ax P) := by
  have hnot : ¬ IMExtEntails Ax (∅ : Set (Formula P)) .bot := fun h ↦
    not_imExtProves_bot Ax
      ((imExtProves_def Ax _).mpr (entails_empty_iff.mp ((imExtEntails_def Ax ∅ .bot).mp h)))
  obtain ⟨Φ, _⟩ := exists_primeTheory_extension hnot; exact ⟨Φ⟩

/-- Non-vacuity of $W_{\mathrm{Ax}}$ for every `Ax` and `P`. -/
theorem nonempty_canonicalWorld (Ax : Set ExtAxiom) (P : Type u) : Nonempty (CanonicalWorld Ax P) :=
  let ⟨Φ⟩ := nonempty_primeTheory Ax P; ⟨canonicalWorldB Ax Φ⟩

end CanonicalModel

end Papers.arxiv_2606_31870

end
