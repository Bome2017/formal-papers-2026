module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Bezhanishvili, Jim de Groot, Lawrence
   S. Moss, "Modal Measurable Logics via a Modal Loomis-Sikorski Representation Theorem",
   arXiv:2606.31862, https://arxiv.org/abs/2606.31862, DOI: https://doi.org/10.4204/EPTCS.447.9.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31862.MarkedSpaces

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Restricted Jónsson–Tarski Duality, Modal Loomis–Sikorski Representation, and Completeness

This module formalizes Sections 7 and 8 of *Modal Measurable Logics via a Modal Loomis-Sikorski
Representation Theorem*:

- Restricted Jónsson–Tarski duality characterizing when a modal algebra $(B, \Diamond)$ is a
  $\sigma$-modal algebra or a measurable $\sigma$-modal algebra in terms of its Stone dual space
  $\mathbb{X} = (X, \tau, R)$ (Theorem 7.3 / `\ref{thm:JT-restriction}`).
- The Modal Loomis–Sikorski Representation Theorem showing that every measurable $\sigma$-modal
  algebra $(B, \Diamond)$ is isomorphic to the quotient $\mathrm{Baire}(\mathbb{X})/\mathcal{M}$
  of the modal Baire $\sigma$-field of its Stone dual modulo modal Baire null-sets, yielding a
  canonical marked modal measurable space $\mathfrak{F}_B$ with $\mathfrak{F}_B^\dagger \cong B$
  (Theorem 8.5 / `\ref{thm:modal-LS}`).
- Soundness and completeness of $\mathsf{MLS} \oplus \mathrm{Ax}$ with respect to
  $\mathtt{MMM}(\mathrm{Ax})$ (Theorem 8.6 / `\ref{LS-compl}`).
- Concrete non-vacuity and consistency witnesses on `bernoulliMMMSpace`.

## Main declarations

- `jonssonTarski_sigmaModalAlgebra_iff`, `jonssonTarski_measurableSigmaModalAlgebra_iff`:
  restricted Jónsson–Tarski duality on objects (Theorem 7.3).
- `baireNullSet_isMeagre`: every Baire null-set in a Stone space is meager (Remark 7.4).
- `modal_loomis_sikorski`: Modal Loomis–Sikorski Representation Theorem (Theorem 8.5).
- `MarkedModalMeasurableSpace.ofStoneSpectrum`,
  `MarkedModalMeasurableSpace.ofStoneSpectrum_complexAlgebra_iso`: canonical `mmm`-space of a
  measurable $\sigma$-modal algebra and isomorphism of its complex algebra $\mathfrak{F}^\dagger$.
- `mls_complete_mmm`, `mls_sound_and_complete_mmm`: completeness and soundness-and-completeness of
  $\mathsf{MLS} \oplus \mathrm{Ax}$ with respect to $\mathtt{MMM}(\mathrm{Ax})$ (Theorem 8.6).
- `bernoulliMMMSpace_valid_empty`, `bernoulliMMMSpace_valid_lem`, `mls_not_provable_bot`:
  non-vacuity and consistency witnesses on the Bernoulli `mmm`-space.

## Source correspondence

- `aiml.tex` (Sections 7 and 8):
  - Definition 7.1 (`aiml.tex:838-846`): `IsBasicNullSet`, `IsBaireNullSet` (from
    `PaperLib.Order.SigmaBoolean.Basic`).
  - Definition 7.2 (`aiml.tex:849-864`): `IsSigmaModalSpace`, `IsMeasurableSigmaModalSpace`
    (from `PaperLib.Logic.SigmaModalAlgebra.Basic`).
  - Theorem 7.3 (`thm:JT-restriction`, `aiml.tex:872-970`):
    `jonssonTarski_sigmaModalAlgebra_iff`, `jonssonTarski_measurableSigmaModalAlgebra_iff`.
  - Remark 7.4 (`aiml.tex:972-976`): `baireNullSet_isMeagre`.
  - Definitions 8.1–8.2, Lemmas 8.3–8.4 (`lemma-immediate`, `aiml.tex:993-1102`):
    `ModalSigmaField.generate`, `modalBaireField`, `modalBaireNullIdeal`,
    `existsUnique_clopen_symmDiff_mem_modalBaireNullIdeal` (from
    `PaperLib.Logic.SigmaModalAlgebra.Basic`).
  - Theorem 8.5 (`thm:modal-LS`, `aiml.tex:1107-1141`): `modal_loomis_sikorski`,
    `MarkedModalMeasurableSpace.ofStoneSpectrum`,
    `MarkedModalMeasurableSpace.ofStoneSpectrum_complexAlgebra_iso`.
  - Theorem 8.6 (`LS-compl`, `aiml.tex:1146-1166`): `mls_complete_mmm`,
    `mls_sound_and_complete_mmm`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped symmDiff
open Set Topology TopologicalSpace PaperLib

namespace Papers.arxiv_2606_31862

/-! ### Restricted Jónsson–Tarski duality (Section 7, Theorem 7.3) -/

/-- **Theorem 7.3(1) (`thm:JT-restriction`)**: A modal algebra $(B, \Diamond)$ admits a compatible
$\sigma$-modal algebra structure if and only if its dual modal space
$\mathbb{X} = (X, \tau, R)$ is a $\sigma$-modal space (over a $\sigma$-Stone space $(X, \tau)$). -/
theorem jonssonTarski_sigmaModalAlgebra_iff (α : Type*) [M : ModalAlgebra α] :
    (∃ s : SigmaModalAlgebra α, s.toModalAlgebra = M) ↔
      ∃ h : IsSigmaStoneSpace (StoneSpectrum α),
        @IsSigmaModalSpace _ _ h (StoneSpectrum.ultrafilterRel (α := α)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s, rfl⟩
    exact ⟨StoneSpectrum.instIsSigmaStoneSpace, StoneSpectrum.instIsSigmaModalSpace⟩
  · rintro ⟨h1, h2⟩
    exact ⟨@SigmaModalAlgebra.ofStoneSpectrum α M h1 h2, rfl⟩

/-- **Theorem 7.3(2) (`thm:JT-restriction`)**: A modal algebra $(B, \Diamond)$ admits a compatible
measurable $\sigma$-modal algebra structure if and only if its dual modal space
$\mathbb{X} = (X, \tau, R)$ is a measurable $\sigma$-modal space. -/
theorem jonssonTarski_measurableSigmaModalAlgebra_iff (α : Type*) [M : ModalAlgebra α] :
    (∃ m : MeasurableSigmaModalAlgebra α, m.toModalAlgebra = M) ↔
      ∃ h : IsSigmaStoneSpace (StoneSpectrum α),
        @IsMeasurableSigmaModalSpace _ _ h (StoneSpectrum.ultrafilterRel (α := α)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, rfl⟩
    exact ⟨StoneSpectrum.instIsSigmaStoneSpace,
      StoneSpectrum.instIsMeasurableSigmaModalSpace⟩
  · rintro ⟨h1, h2⟩
    exact ⟨@MeasurableSigmaModalAlgebra.ofStoneSpectrum α M h1 h2, rfl⟩

/-- **Remark 7.4**: Every Baire null-set in a topological space (in particular, any Stone space)
is meager. -/
theorem baireNullSet_isMeagre {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsBaireNullSet S) : IsMeagre S :=
  hS.isMeagre

/-! ### Modal Loomis–Sikorski representation (Section 8, Theorem 8.5) -/

/-- **Theorem 8.5 (`thm:modal-LS`, Modal Loomis–Sikorski Representation Theorem)**: Every
measurable $\sigma$-modal algebra $(B, \Diamond)$ is isomorphic (preserving $\Box$, $\Diamond$,
countable joins, and countable meets) to a modal $\sigma$-field on a Kripke frame modulo a modal
$\sigma$-ideal. -/
theorem modal_loomis_sikorski.{u} (α : Type u) [MeasurableSigmaModalAlgebra α] :
    ∃ (X : Type u) (R : X → X → Prop) (F : ModalSigmaField R) (I : ModalSigmaIdeal F)
      (e : α ≃o I.toIdeal.BooleanQuotient),
      (∀ a : α, e (ModalAlgebra.box a) = ModalAlgebra.box (e a)) ∧
      (∀ a : α, e (ModalAlgebra.diamond a) = ModalAlgebra.diamond (e a)) ∧
      (∀ b : ℕ → α, e (SigmaBooleanAlgebra.csup b) =
        SigmaBooleanAlgebra.csup (fun n ↦ e (b n))) ∧
      (∀ b : ℕ → α, e (SigmaBooleanAlgebra.cinf b) =
        SigmaBooleanAlgebra.cinf (fun n ↦ e (b n))) :=
  MeasurableSigmaModalAlgebra.exists_modalBaireQuotient_equiv α

namespace MarkedModalMeasurableSpace

/-- The canonical marked modal measurable space
$\mathfrak{F}_\alpha = (X, R, \mathrm{Baire}(\mathbb{X}), \mathcal{M})$ associated with a
measurable $\sigma$-modal algebra $\alpha$ via its Stone dual space $\mathbb{X} = (X, \tau, R)$,
the modal Baire $\sigma$-field $\mathrm{Baire}(\mathbb{X})$, and the modal $\sigma$-ideal
$\mathcal{M}$ of modal Baire null-sets. -/
noncomputable def ofStoneSpectrum (α : Type) [MeasurableSigmaModalAlgebra α] :
    MarkedModalMeasurableSpace :=
  let R := StoneSpectrum.ultrafilterRel (α := α)
  { space :=
      { Carrier := StoneSpectrum α
        rel := R
        field := modalBaireField R }
    nullIdeal := modalBaireNullIdeal R
    cinf_diamond_mem := fun a hanti ha ↦ by
      change IsBaireNullSet ((SigmaBooleanAlgebra.cinf (fun n ↦ ModalAlgebra.diamond (a n))).1)
      rw [ModalSigmaField.coe_cinf]
      simp_rw [ModalSigmaField.coe_diamond]
      change IsBaireNullSet ((SigmaBooleanAlgebra.cinf a).1) at ha
      rw [ModalSigmaField.coe_cinf] at ha
      let c : ℕ → TopologicalSpace.Clopens (StoneSpectrum α) := fun n ↦
        (existsUnique_clopen_symmDiff_mem_modalBaireNullIdeal R (a n)).choose
      have hc_diff : ∀ n : ℕ, IsBaireNullSet ((a n).1 ∆ (c n : Set (StoneSpectrum α))) := fun n ↦
        (existsUnique_clopen_symmDiff_mem_modalBaireNullIdeal R (a n)).choose_spec.1
      have hc_anti : Antitone c := by
        intro m n hmn
        have ha_sub : (a n).1 ⊆ (a m).1 := hanti hmn
        have hsdiff_sub :
            (c n : Set (StoneSpectrum α)) \ (c m : Set (StoneSpectrum α)) ⊆
              ((a n).1 ∆ (c n : Set (StoneSpectrum α))) ∪
                ((a m).1 ∆ (c m : Set (StoneSpectrum α))) := by
          intro x ⟨hxcn, hxcm⟩
          by_cases hxan : x ∈ (a n).1
          · exact Or.inr (Or.inl ⟨ha_sub hxan, hxcm⟩)
          · exact Or.inl (Or.inr ⟨hxcn, hxan⟩)
        have hsdiff_null :
            IsBaireNullSet ((c n : Set (StoneSpectrum α)) \ (c m : Set (StoneSpectrum α))) :=
          (isBaireNullSet_union (hc_diff n) (hc_diff m)).mono hsdiff_sub
        have hsdiff_open :
            IsOpen ((c n : Set (StoneSpectrum α)) \ (c m : Set (StoneSpectrum α))) :=
          (c n).isClopen.isOpen.sdiff (c m).isClopen.isClosed
        intro x hxcn
        by_contra hxcm
        exact not_isBaireNullSet_of_isOpen_nonempty hsdiff_open ⟨x, hxcn, hxcm⟩ hsdiff_null
      have hc_inter_sub :
          (⋂ n : ℕ, (c n : Set (StoneSpectrum α))) ⊆
            (⋂ n : ℕ, (a n).1) ∪ (⋃ n : ℕ, (a n).1 ∆ (c n : Set (StoneSpectrum α))) := by
        intro x hxc
        by_cases hxa : x ∈ ⋂ n : ℕ, (a n).1
        · exact Or.inl hxa
        · obtain ⟨n, hxan⟩ := not_forall.mp (Set.mem_iInter.not.mp hxa)
          exact Or.inr (Set.mem_iUnion.mpr ⟨n, Or.inr ⟨Set.mem_iInter.mp hxc n, hxan⟩⟩)
      have hc_inter_null : IsBaireNullSet (⋂ n : ℕ, (c n : Set (StoneSpectrum α))) :=
        (isBaireNullSet_union ha (isBaireNullSet_iUnion hc_diff)).mono hc_inter_sub
      have hdiam_c_null :
          IsBaireNullSet (⋂ n : ℕ, KripkeFrame.diamondRel R (c n : Set (StoneSpectrum α))) := by
        rw [IsModalSpace.iInter_diamondRel_eq_diamondRel_iInter_of_antitone c hc_anti]
        exact IsMeasurableSigmaModalSpace.isBaireNullSet_diamondRel hc_inter_null
      have hdiam_a_sub :
          (⋂ n : ℕ, KripkeFrame.diamondRel R (a n).1) ⊆
            (⋂ n : ℕ, KripkeFrame.diamondRel R (c n : Set (StoneSpectrum α))) ∪
              (⋃ n : ℕ,
                KripkeFrame.diamondRel R ((a n).1 ∆ (c n : Set (StoneSpectrum α)))) := by
        intro x hxa
        by_cases hxc : x ∈ ⋂ n : ℕ, KripkeFrame.diamondRel R (c n : Set (StoneSpectrum α))
        · exact Or.inl hxc
        · obtain ⟨n, hxcn⟩ := not_forall.mp (Set.mem_iInter.not.mp hxc)
          obtain ⟨y, hyan, hxy⟩ := Set.mem_iInter.mp hxa n
          have hycn : y ∉ (c n : Set (StoneSpectrum α)) := fun hyc ↦ hxcn ⟨y, hyc, hxy⟩
          exact Or.inr (Set.mem_iUnion.mpr ⟨n, ⟨y, Or.inl ⟨hyan, hycn⟩, hxy⟩⟩)
      refine (isBaireNullSet_union hdiam_c_null (isBaireNullSet_iUnion fun n ↦ ?_)).mono
        hdiam_a_sub
      exact IsMeasurableSigmaModalSpace.isBaireNullSet_diamondRel (hc_diff n) }

/-- The complex algebra $\mathfrak{F}_\alpha^\dagger = \mathrm{Baire}(\mathbb{X})/\mathcal{M}$
of the canonical Stone `mmm`-space $\mathfrak{F}_\alpha$ is isomorphic to $\alpha$ via an order
isomorphism commuting with $\Box$, $\Diamond$, countable joins, and countable meets. -/
theorem ofStoneSpectrum_complexAlgebra_iso (α : Type) [MeasurableSigmaModalAlgebra α] :
    ∃ e : α ≃o (ofStoneSpectrum α).ComplexAlgebra,
      (∀ a : α, e (ModalAlgebra.box a) = ModalAlgebra.box (e a)) ∧
      (∀ a : α, e (ModalAlgebra.diamond a) = ModalAlgebra.diamond (e a)) ∧
      (∀ b : ℕ → α, e (SigmaBooleanAlgebra.csup b) =
        SigmaBooleanAlgebra.csup (fun n ↦ e (b n))) ∧
      (∀ b : ℕ → α, e (SigmaBooleanAlgebra.cinf b) =
        SigmaBooleanAlgebra.cinf (fun n ↦ e (b n))) := by
  let R := StoneSpectrum.ultrafilterRel (α := α)
  let instClp : ModalAlgebra (TopologicalSpace.Clopens (StoneSpectrum α)) :=
    Clopens.modalAlgebraOfRel R
  let e₁ : α ≃o TopologicalSpace.Clopens (StoneSpectrum α) := StoneSpectrum.clopensOrderIso α
  let e₂ := modalBaireQuotientModalEquiv R
  let e : α ≃o (ofStoneSpectrum α).ComplexAlgebra := e₁.trans e₂.symm.toRelIso
  have he₁_box : ∀ a : α, e₁ (ModalAlgebra.box a) =
      @ModalAlgebra.box (TopologicalSpace.Clopens (StoneSpectrum α)) instClp (e₁ a) := fun a ↦
    TopologicalSpace.Clopens.ext (StoneSpectrum.boxRel_ultrafilterRel_basicSet a).symm
  have he₂_symm_box : ∀ K : TopologicalSpace.Clopens (StoneSpectrum α),
      e₂.symm (@ModalAlgebra.box (TopologicalSpace.Clopens (StoneSpectrum α)) instClp K) =
        ModalAlgebra.box (e₂.symm K) := fun K ↦
    e₂.symm.map_box' K
  have he_box : ∀ a : α, e (ModalAlgebra.box a) = ModalAlgebra.box (e a) := fun a ↦ by
    change e₂.symm (e₁ (ModalAlgebra.box a)) = ModalAlgebra.box (e₂.symm (e₁ a))
    rw [he₁_box, he₂_symm_box]
  refine ⟨e, he_box, fun a ↦ ?_, OrderIso.map_csup e, OrderIso.map_cinf e⟩
  rw [ModalAlgebra.diamond_def, ModalAlgebra.diamond_def, map_compl, he_box, map_compl]

end MarkedModalMeasurableSpace

/-! ### Completeness of $\mathsf{MLS} \oplus \mathrm{Ax}$ (Section 8, Theorem 8.6) -/

private lemma eval_map_orderIso {α β : Type*} [SigmaModalAlgebra α] [SigmaModalAlgebra β]
    (e : α ≃o β)
    (he_diam : ∀ a : α, e (ModalAlgebra.diamond a) = ModalAlgebra.diamond (e a))
    (v : ℕ → α) (φ : Formula) :
    e (φ.eval v) = φ.eval fun p ↦ e (v p) := by
  induction φ with
  | var p => rfl
  | neg ψ ih =>
    rw [Formula.eval_neg, Formula.eval_neg, map_compl, ih]
  | bigOr ψ ih =>
    rw [Formula.eval_bigOr, Formula.eval_bigOr, OrderIso.map_csup]
    exact SigmaBooleanAlgebra.csup_congr ih
  | diamond ψ ih =>
    rw [Formula.eval_diamond, Formula.eval_diamond, he_diam, ih]

private lemma algValid_iff_of_orderIso {α β : Type*} [SigmaModalAlgebra α] [SigmaModalAlgebra β]
    (e : α ≃o β)
    (he_diam : ∀ a : α, e (ModalAlgebra.diamond a) = ModalAlgebra.diamond (e a))
    (φ : Formula) :
    AlgValid α φ ↔ AlgValid β φ := by
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · let v : ℕ → α := fun p ↦ e.symm (w p)
    have hw : (fun p ↦ e (v p)) = w := funext fun p ↦ e.apply_symm_apply (w p)
    rw [← hw, ← eval_map_orderIso e he_diam v φ, h v, map_top]
  · apply e.injective
    rw [eval_map_orderIso e he_diam v φ, h _, map_top]

/-- **Theorem 8.6 (`LS-compl`, completeness direction)**: If $\varphi$ is valid on every marked
modal measurable space validating $\mathrm{Ax}$, then
$\mathsf{MLS} \oplus \mathrm{Ax} \vdash \varphi$. -/
theorem mls_complete_mmm {Ax : Set Formula} {φ : Formula}
    (h : MMMValid Ax φ) : MLSProvable Ax φ := by
  refine mls_complete fun α instMMA hAx ↦ ?_
  let F := MarkedModalMeasurableSpace.ofStoneSpectrum α
  obtain ⟨e, _, he_diam, _, _⟩ := MarkedModalMeasurableSpace.ofStoneSpectrum_complexAlgebra_iso α
  have hF_Ax : MMMSetValidOn F Ax := fun ψ hψ ↦
    (mmmValidOn_iff_algValid_complexAlgebra F ψ).mpr
      ((algValid_iff_of_orderIso e he_diam ψ).mp (hAx ψ hψ))
  have hF_φ : AlgValid F.ComplexAlgebra φ :=
    (mmmValidOn_iff_algValid_complexAlgebra F φ).mp (h F hF_Ax)
  exact (algValid_iff_of_orderIso e he_diam φ).mpr hF_φ

/-- **Theorem 8.6 (`LS-compl`, soundness and completeness)**: For every set of axioms
$\mathrm{Ax} \subseteq \mathcal{L}_\sigma$ and every formula $\varphi \in \mathcal{L}_\sigma$,
$$\mathsf{MLS} \oplus \mathrm{Ax} \vdash \varphi \iff \mathtt{MMM}(\mathrm{Ax}) \Vdash \varphi.$$ -/
theorem mls_sound_and_complete_mmm (Ax : Set Formula) (φ : Formula) :
    MLSProvable Ax φ ↔ MMMValid Ax φ :=
  ⟨mls_sound_mmm, mls_complete_mmm⟩

/-! ### Non-vacuity and consistency on the Bernoulli `mmm`-space -/

/-- `bernoulliMMMSpace` validates the empty axiom set. -/
theorem bernoulliMMMSpace_valid_empty : MMMSetValidOn bernoulliMMMSpace ∅ :=
  fun _ h ↦ h.elim

/-- Every instance of the law of excluded middle $p \vee \neg p$ is valid on `bernoulliMMMSpace`. -/
theorem bernoulliMMMSpace_valid_lem (p : ℕ) :
    MMMValidOn bernoulliMMMSpace (Formula.or (.var p) (.neg (.var p))) := by
  rw [mmmValidOn_iff_algValid_complexAlgebra]
  intro v
  simp [sup_compl_eq_top]

/-- Consistency of $\mathsf{MLS}$ witnessed by `bernoulliMMMSpace`:
$\mathsf{MLS} \not\vdash \bot$. -/
theorem mls_not_provable_bot : ¬ MLSProvable ∅ Formula.bot := by
  intro hbot
  have hvalid := mls_sound_mmm hbot bernoulliMMMSpace bernoulliMMMSpace_valid_empty
  rw [mmmValidOn_iff_algValid_complexAlgebra] at hvalid
  have h := hvalid (fun _ ↦ ⊥)
  simp only [Formula.eval_bot] at h
  obtain ⟨⟨a, b, hab⟩⟩ := nontrivial_complexAlgebra_bernoulliMMMSpace
  exact hab ((subsingleton_of_bot_eq_top h).elim a b)

end Papers.arxiv_2606_31862
