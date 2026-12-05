module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoàv Montacute, "Halo Semantics for Modal
   Logic", arXiv:2606.31885, https://arxiv.org/abs/2606.31885, DOI:
   https://doi.org/10.4204/EPTCS.447.35. Original paper copyright (c) 2026 Yoàv Montacute,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Homeomorph.Lemmas
public import Papers.arxiv_2606_31885.ClosureDerivative
public import Papers.arxiv_2606_31885.NonstandardOperator
public import Papers.arxiv_2606_31885.TreeMorphisms

/-!
# Topological Completeness for $\mathsf{K4}$ and $\mathsf{GL}$

Formalizes Theorem `\ref{thm:soundd}`(ii) (Section 5.2) and Subsection 6.3
(`\label{thm:nsK4}`, `\label{thm:nscompleteness}`, `\label{thm:GLchar}`, `\label{cor:GLcomplete}`)
of Yoàv Montacute, *Halo Semantics for Modal Logic* (`arXiv:2606.31885`), under standard Lean
axioms, together with genuine non-discrete non-vacuity witnesses.

## Main declarations

- `modalProvable_K4_iff_forall_tdSpace_valid_d`, `modalProvable_K4_iff_forall_t1Space_valid_d`:
  Esakia's soundness and completeness of $\mathsf{K4}$ for $\Diamond_d$ over $T_D$ spaces and over
  $T_1$ spaces (Theorem `\ref{thm:soundd}`(ii)).
- `omegaAcc_omegaAcc_subset`, `haloTruthSet_ns_dia_dia_subset`,
  `haloTruthSet_ns_box_subset_box_box`, `validOnSpace_ns_axiomFour`: transitivity of the
  $\omega$-accumulation operator $\omega(\omega(A)) \subseteq \omega(A)$ and unconditional validity
  of Axiom `4` for $\Diamond_{\mathrm{ns}}$ on all topological spaces (Lemma `\ref{thm:nsK4}`).
- `validOnSpace_ns_of_modalProvable_K4`, `exists_infinite_space_countermodel_K4_ns`,
  `modalProvable_K4_iff_forall_infinite_space_valid_ns`,
  `modalProvable_K4_iff_forall_space_valid_ns`: soundness of $\mathsf{K4}$ for
  $\Diamond_{\mathrm{ns}}$ over all topological spaces and completeness over infinite topological
  spaces (Theorem `\ref{thm:nscompleteness}`).
- `subset_omegaAcc_sdiff_omegaAcc_sdiff`, `validOnSpace_ns_axiomL_of_isOmegaScattered`,
  `isOmegaScattered_iff_forall_validOnSpace_ns_axiomL`: exact correspondence between Löb's axiom
  $\Box(\Box\varphi \to \varphi) \to \Box\varphi$ under $\Diamond_{\mathrm{ns}}$ and
  $\omega$-scatteredness (Lemma `\ref{thm:GLchar}`, both directions).
- `validOnSpace_ns_of_modalProvable_GL`, `exists_infinite_isOmegaScattered_countermodel_GL_ns`,
  `modalProvable_GL_iff_forall_infinite_isOmegaScattered_valid_ns`,
  `modalProvable_GL_iff_forall_isOmegaScattered_valid_ns`: soundness of $\mathsf{GL}$ for
  $\Diamond_{\mathrm{ns}}$ over all $\omega$-scattered spaces and completeness over infinite
  $\omega$-scattered spaces (Theorem `\ref{cor:GLcomplete}`).
- `exists_nondiscrete_infinite_omegaScattered_metric_witness`: joint non-vacuity witness exhibiting
  an infinite, metrizable ($T_2$, $T_1$, $T_D$), scattered (hence $\omega$-scattered) topological
  space on which $\omega$-accumulation and $\Diamond_{\mathrm{ns}}$ are nontrivial.

## Source correspondence

- `main.tex` (Section 5.2, Theorem `\ref{thm:soundd}`(ii)):
  `modalProvable_K4_iff_forall_tdSpace_valid_d`, `modalProvable_K4_iff_forall_t1Space_valid_d`.
- `main.tex` (Section 6.3, Lemma `\ref{thm:nsK4}`,
  Theorem `\ref{thm:nscompleteness}`, Lemma `\ref{thm:GLchar}`, Theorem `\ref{cor:GLcomplete}`,
  lines 901–1034): `omegaAcc_omegaAcc_subset`, `haloTruthSet_ns_dia_dia_subset`,
  `validOnSpace_ns_of_modalProvable_K4`, `exists_infinite_space_countermodel_K4_ns`,
  `modalProvable_K4_iff_forall_infinite_space_valid_ns`,
  `subset_omegaAcc_sdiff_omegaAcc_sdiff`, `validOnSpace_ns_axiomL_of_isOmegaScattered`,
  `isOmegaScattered_iff_forall_validOnSpace_ns_axiomL`, `validOnSpace_ns_of_modalProvable_GL`,
  `exists_infinite_isOmegaScattered_countermodel_GL_ns`,
  `modalProvable_GL_iff_forall_infinite_isOmegaScattered_valid_ns`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2606_31885

universe u w

section HomeomorphTransfer

private lemma homeomorph_preimage_derivedSet {X : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] (e : Z ≃ₜ X) (A : Set X) :
    derivedSet (e ⁻¹' A) = e ⁻¹' derivedSet A := by
  ext z
  simp only [Set.mem_preimage, mem_derivedSet, accPt_iff_nhds]
  constructor
  · intro hz U hU
    obtain ⟨V, hVU, hVopen, hezV⟩ := mem_nhds_iff.mp hU
    have hmem : e ⁻¹' V ∈ 𝓝 z := (hVopen.preimage e.continuous).mem_nhds hezV
    obtain ⟨w, ⟨hwV, hwA⟩, hwz⟩ := hz (e ⁻¹' V) hmem
    exact ⟨e w, ⟨hVU hwV, hwA⟩, e.injective.ne hwz⟩
  · intro hez W hW
    obtain ⟨V, hVW, hVopen, hzV⟩ := mem_nhds_iff.mp hW
    have hOpenImg : IsOpen (e.symm ⁻¹' V) := hVopen.preimage e.symm.continuous
    have hezImg : e z ∈ e.symm ⁻¹' V := by simp [hzV]
    obtain ⟨y, ⟨hyV, hyA⟩, hye⟩ := hez (e.symm ⁻¹' V) (hOpenImg.mem_nhds hezImg)
    refine ⟨e.symm y, ⟨hVW hyV, ?_⟩, fun hEq ↦ hye (by simpa using congrArg e hEq)⟩
    simp [hyA]

private lemma derivedTruthSet_preimage_homeomorph {K : Type u} {X : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] (e : Z ≃ₜ X) (M : TopModel K X)
    (φ : ModalFormula K) :
    derivedTruthSet ⟨fun k ↦ e ⁻¹' M.val k⟩ φ = e ⁻¹' derivedTruthSet M φ := by
  induction φ with
  | var _ | top | bot => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]
  | box _ ih =>
    simp only [derivedTruthSet_box, ih, ← Set.preimage_compl, homeomorph_preimage_derivedSet]
  | dia _ ih =>
    simp only [derivedTruthSet_dia, ih, homeomorph_preimage_derivedSet]

private lemma homeomorph_preimage_omegaAcc {X : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] (e : Z ≃ₜ X) (A : Set X) :
    omegaAcc (e ⁻¹' A) = e ⁻¹' omegaAcc A := by
  ext z
  simp only [Set.mem_preimage, mem_omegaAcc_iff]
  constructor
  · intro hz U hU hezU
    have hInf := hz (e ⁻¹' U) (hU.preimage e.continuous) hezU
    refine (hInf.image e.injective.injOn).mono ?_
    rintro _ ⟨w, ⟨hwU, hwA⟩, rfl⟩
    exact ⟨hwU, hwA⟩
  · intro hez V hV hzV
    have hOpen : IsOpen (e.symm ⁻¹' V) := hV.preimage e.symm.continuous
    have hezOpen : e z ∈ e.symm ⁻¹' V := by simp [hzV]
    have hInf := hez (e.symm ⁻¹' V) hOpen hezOpen
    refine (hInf.image e.symm.injective.injOn).mono ?_
    rintro _ ⟨y, ⟨hyV, hyA⟩, rfl⟩
    exact ⟨hyV, by simp [hyA]⟩

private lemma omegaTruthSet_preimage_homeomorph {K : Type u} {X : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] (e : Z ≃ₜ X) (M : TopModel K X)
    (φ : ModalFormula K) :
    omegaTruthSet ⟨fun k ↦ e ⁻¹' M.val k⟩ φ = e ⁻¹' omegaTruthSet M φ := by
  induction φ with
  | var _ | top | bot => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]
  | box _ ih =>
    simp only [omegaTruthSet_box, ih, ← Set.preimage_compl, homeomorph_preimage_omegaAcc]
  | dia _ ih =>
    simp only [omegaTruthSet_dia, ih, homeomorph_preimage_omegaAcc]

private lemma not_haloValidOnSpace_d_of_homeomorph {K : Type u} {X : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] (e : Z ≃ₜ X) {φ : ModalFormula K}
    (hnot : ¬ HaloValidOnSpace X (fun ns ↦ exclD ns) φ) :
    ¬ HaloValidOnSpace Z (fun ns ↦ exclD ns) φ := by
  intro hvalid
  apply hnot
  intro ns M x
  have hz := hvalid (canonicalExtension Z) ⟨fun k ↦ e ⁻¹' M.val k⟩ (e.symm x)
  rw [haloSatisfies_iff, haloTruthSet_exclD_eq_derivedTruthSet,
    derivedTruthSet_preimage_homeomorph] at hz
  rw [haloSatisfies_iff, haloTruthSet_exclD_eq_derivedTruthSet]
  simpa using hz

private lemma not_haloValidOnSpace_ns_of_homeomorph {K : Type u} {X : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] (e : Z ≃ₜ X) {φ : ModalFormula K}
    (hnot : ¬ HaloValidOnSpace X (fun ns ↦ exclNs ns) φ) :
    ¬ HaloValidOnSpace Z (fun ns ↦ exclNs ns) φ := by
  intro hvalid
  apply hnot
  intro ns M x
  have hz := hvalid (canonicalExtension Z) ⟨fun k ↦ e ⁻¹' M.val k⟩ (e.symm x)
  rw [haloSatisfies_iff, haloTruthSet_exclNs_eq_omegaTruthSet,
    omegaTruthSet_preimage_homeomorph] at hz
  rw [haloSatisfies_iff, haloTruthSet_exclNs_eq_omegaTruthSet]
  simpa using hz

private lemma t1Space_of_homeomorph {X : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] [T1Space X] (e : Z ≃ₜ X) : T1Space Z := by
  refine ⟨fun z ↦ ?_⟩
  have hEq : ({z} : Set Z) = e ⁻¹' {e z} := by
    ext w
    simp [e.injective.eq_iff]
  rw [hEq]
  exact isClosed_singleton.preimage e.continuous

private lemma isOmegaScattered_of_homeomorph {X : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] (e : Z ≃ₜ X) (hX : IsOmegaScattered X) :
    IsOmegaScattered Z := by
  rw [isOmegaScattered_def] at hX ⊢
  intro P hP
  rw [isOmegaPerfect_iff] at hP
  have hClosed : IsClosed (e.symm ⁻¹' P) := hP.1.preimage e.symm.continuous
  have hSub : e.symm ⁻¹' P ⊆ omegaAcc (e.symm ⁻¹' P) := by
    rw [homeomorph_preimage_omegaAcc]
    exact Set.preimage_mono hP.2
  have hEmpty : e.symm ⁻¹' P = ∅ := hX (e.symm ⁻¹' P) (isOmegaPerfect_iff.mpr ⟨hClosed, hSub⟩)
  ext z
  refine ⟨fun hzP ↦ ?_, False.elim⟩
  have hmem : e z ∈ e.symm ⁻¹' P := by simp [hzP]
  rw [hEmpty] at hmem
  exact hmem

private lemma haloValidOnSpace_ns_of_modalProvable_core {K : Type u} {X : Type w}
    [TopologicalSpace X] {S : ModalSystem}
    (hFour : ∀ (ns : NonstandardExtension X) (M : TopModel K X) (ψ : ModalFormula K),
      haloTruthSet ns (exclNs ns) M ψ.box ⊆ haloTruthSet ns (exclNs ns) M ψ.box.box)
    (hL : S = .GL → ∀ (ns : NonstandardExtension X) (M : TopModel K X) (ψ : ModalFormula K),
      haloTruthSet ns (exclNs ns) M (ψ.box.imp ψ).box ⊆ haloTruthSet ns (exclNs ns) M ψ.box)
    (hNoT : S ≠ .S4) (hNoW4 : S ≠ .wK4)
    {φ : ModalFormula K} (hφ : ModalProvable S φ) :
    HaloValidOnSpace X (fun ns ↦ exclNs ns) φ := by
  intro ns M
  induction hφ with
  | taut htaut => exact haloValid_of_isPropTautology ns (exclNs ns) M htaut
  | boxDual ψ =>
    intro x
    change x ∈ ((haloTruthSet ns (exclNs ns) M (ψ.box))ᶜ ∪
      haloTruthSet ns (exclNs ns) M (boxDual ψ)) ∩
      ((haloTruthSet ns (exclNs ns) M (boxDual ψ))ᶜ ∪ haloTruthSet ns (exclNs ns) M (ψ.box))
    rw [haloTruthSet_box_eq_neg_dia_neg]
    exact ⟨em' _, em' _⟩
  | diaDual ψ =>
    intro x
    change x ∈ ((haloTruthSet ns (exclNs ns) M (ψ.dia))ᶜ ∪
      haloTruthSet ns (exclNs ns) M ψ.neg.box.neg) ∩
      ((haloTruthSet ns (exclNs ns) M ψ.neg.box.neg)ᶜ ∪ haloTruthSet ns (exclNs ns) M (ψ.dia))
    rw [haloTruthSet_dia_eq_neg_box_neg]
    exact ⟨em' _, em' _⟩
  | axiomK α β => exact validOnSpace_ns_axiomK α β ns M
  | axiomT hS => exact absurd hS hNoT
  | axiomFour _ ψ =>
    intro x
    exact (em (x ∈ haloTruthSet ns (exclNs ns) M ψ.box)).elim
      (fun hx ↦ Or.inr (hFour ns M ψ hx)) Or.inl
  | axiomW4 hS => exact absurd hS hNoW4
  | axiomL hS ψ =>
    intro x
    exact (em (x ∈ haloTruthSet ns (exclNs ns) M (ψ.box.imp ψ).box)).elim
      (fun hx ↦ Or.inr (hL hS ns M ψ hx)) Or.inl
  | mp _ _ ih₁ ih₂ =>
    exact fun x ↦ (ih₁ x).resolve_left (not_not.mpr (ih₂ x))
  | nec _ ih =>
    intro _ y _ _
    rw [Set.eq_univ_of_forall ih, ns.star_univ]
    exact Set.mem_univ y

end HomeomorphTransfer

section CantorDerivativeCompletenessK4

variable {K : Type u}

/-- Esakia's theorem over $T_1$ spaces (Theorem `\ref{thm:soundd}`(ii)): $\mathsf{K4}$ is sound and
complete for $\Diamond_d$ over all $T_1$ topological spaces. -/
theorem modalProvable_K4_iff_forall_t1Space_valid_d {φ : ModalFormula K} :
    ModalProvable .K4 φ ↔
      ∀ (Y : Type w) [TopologicalSpace Y] [T1Space Y],
        HaloValidOnSpace Y (fun ns ↦ exclD ns) φ := by
  refine ⟨fun hφ Y _ _ ↦ validOnSpace_d_of_modalProvable_K4 hφ, fun hall ↦ ?_⟩
  by_contra hnot
  obtain ⟨X, hMet, _, hnotX⟩ := exists_infinite_metric_countermodel_K4_d hnot
  let _ : MetricSpace X := hMet
  let Z : Type w := ULift.{w, 0} X
  have hT1Z : T1Space Z := t1Space_of_homeomorph (Homeomorph.ulift (X := X))
  have hnotZ := not_haloValidOnSpace_d_of_homeomorph (Homeomorph.ulift (X := X)) hnotX
  exact hnotZ (@hall Z inferInstance hT1Z)

/-- Esakia's theorem over $T_D$ spaces (Theorem `\ref{thm:soundd}`(ii)): $\mathsf{K4}$ is sound and
complete for $\Diamond_d$ over all $T_D$ topological spaces. -/
theorem modalProvable_K4_iff_forall_tdSpace_valid_d {φ : ModalFormula K} :
    ModalProvable .K4 φ ↔
      ∀ (Y : Type w) [TopologicalSpace Y] [TDSpace Y],
        HaloValidOnSpace Y (fun ns ↦ exclD ns) φ := by
  refine ⟨fun hφ Y _ _ ↦ validOnSpace_d_of_modalProvable_K4 hφ, fun hall ↦ ?_⟩
  exact modalProvable_K4_iff_forall_t1Space_valid_d.{u, w}.mpr
    fun Y _ _ ↦ hall Y

end CantorDerivativeCompletenessK4

section NonstandardCompletenessK4

variable {K : Type u} {X : Type w} [TopologicalSpace X]

/-- Transitivity of the $\omega$-accumulation operator on arbitrary topological spaces:
$\omega(\omega(A)) \subseteq \omega(A)$. -/
theorem omegaAcc_omegaAcc_subset (A : Set X) :
    omegaAcc (omegaAcc A) ⊆ omegaAcc A := by
  intro x hx
  rw [mem_omegaAcc_iff] at hx ⊢
  intro U hU hxU
  obtain ⟨y, hyU, hyOmega⟩ := (hx U hU hxU).nonempty
  exact (mem_omegaAcc_iff.mp hyOmega) U hU hyU

/-- Lemma `\ref{thm:nsK4}`: for every topological model $\mathcal{M}$ and formula $\varphi$,
$\llbracket \Diamond_{\mathrm{ns}} \Diamond_{\mathrm{ns}} \varphi \rrbracket \subseteq
\llbracket \Diamond_{\mathrm{ns}} \varphi \rrbracket$, with no separation condition required. -/
theorem haloTruthSet_ns_dia_dia_subset (ns : NonstandardExtension X) (M : TopModel K X)
    (φ : ModalFormula K) :
    haloTruthSet ns (exclNs ns) M φ.dia.dia ⊆ haloTruthSet ns (exclNs ns) M φ.dia := by
  rw [haloTruthSet_exclNs_eq_omegaTruthSet, haloTruthSet_exclNs_eq_omegaTruthSet,
    omegaTruthSet_dia, omegaTruthSet_dia]
  exact omegaAcc_omegaAcc_subset (omegaTruthSet M φ)

/-- Dual box inclusion $\llbracket \Box_{\mathrm{ns}} \varphi \rrbracket \subseteq
\llbracket \Box_{\mathrm{ns}} \Box_{\mathrm{ns}} \varphi \rrbracket$ on all topological spaces. -/
theorem haloTruthSet_ns_box_subset_box_box (ns : NonstandardExtension X) (M : TopModel K X)
    (φ : ModalFormula K) :
    haloTruthSet ns (exclNs ns) M φ.box ⊆ haloTruthSet ns (exclNs ns) M φ.box.box := by
  rw [haloTruthSet_exclNs_eq_omegaTruthSet, haloTruthSet_exclNs_eq_omegaTruthSet,
    omegaTruthSet_box (φ := φ.box), omegaTruthSet_box (φ := φ), compl_compl]
  exact Set.compl_subset_compl.mpr (omegaAcc_omegaAcc_subset (omegaTruthSet M φ)ᶜ)

/-- Unconditional validity of Axiom `4` ($\Box\varphi \to \Box\Box\varphi$) for
$\Diamond_{\mathrm{ns}}$ over all topological spaces. -/
theorem validOnSpace_ns_axiomFour (φ : ModalFormula K) :
    HaloValidOnSpace X (fun ns ↦ exclNs ns) (φ.box.imp φ.box.box) := by
  intro ns M x
  exact (em (x ∈ haloTruthSet ns (exclNs ns) M φ.box)).elim
    (fun hx ↦ Or.inr (haloTruthSet_ns_box_subset_box_box ns M φ hx)) Or.inl

/-- Soundness of $\mathsf{K4}$ for $\Diamond_{\mathrm{ns}}$ over all topological spaces
(Theorem `\ref{thm:nscompleteness}`, soundness half). -/
theorem validOnSpace_ns_of_modalProvable_K4 {φ : ModalFormula K}
    (hφ : ModalProvable .K4 φ) :
    HaloValidOnSpace X (fun ns ↦ exclNs ns) φ :=
  haloValidOnSpace_ns_of_modalProvable_core
    (fun ns M ψ ↦ haloTruthSet_ns_box_subset_box_box ns M ψ)
    (fun h ↦ by cases h) (by decide) (by decide) hφ

/-- Every formula unprovable in $\mathsf{K4}$ is falsified under $\Diamond_{\mathrm{ns}}$ on an
infinite topological space (constructed via BEG $d$-morphisms on a metric space and the $T_1$
collapse $\Diamond_{\mathrm{ns}} = \Diamond_d$). -/
theorem exists_infinite_space_countermodel_K4_ns {φ : ModalFormula K}
    (hnot : ¬ ModalProvable .K4 φ) :
    ∃ (Y : Type w) (_ : TopologicalSpace Y) (_ : Infinite Y),
      ¬ HaloValidOnSpace Y (fun ns ↦ exclNs ns) φ := by
  obtain ⟨X₀, hMet, hInf, hnotD⟩ := exists_infinite_metric_countermodel_K4_d hnot
  let _ : MetricSpace X₀ := hMet
  let _ : Infinite X₀ := hInf
  have hnotNs₀ : ¬ HaloValidOnSpace X₀ (fun ns ↦ exclNs ns) φ := by
    intro hvalid
    apply hnotD
    intro ns M x
    have hsat := hvalid ns M x
    rwa [haloSatisfies_iff, haloTruthSet_ns_eq_d_of_t1Space] at hsat
  let Z : Type w := ULift.{w, 0} X₀
  have hInfZ : Infinite Z := Infinite.of_injective ULift.up ULift.up_injective
  exact ⟨Z, inferInstance, hInfZ,
    not_haloValidOnSpace_ns_of_homeomorph (Homeomorph.ulift (X := X₀)) hnotNs₀⟩

/-- Theorem `\ref{thm:nscompleteness}`: $\mathsf{K4}$ is sound and complete for
$\Diamond_{\mathrm{ns}}$ over all infinite topological spaces. -/
theorem modalProvable_K4_iff_forall_infinite_space_valid_ns {φ : ModalFormula K} :
    ModalProvable .K4 φ ↔
      ∀ (Y : Type w) [TopologicalSpace Y] [Infinite Y],
        HaloValidOnSpace Y (fun ns ↦ exclNs ns) φ := by
  refine ⟨fun hφ Y _ _ ↦ validOnSpace_ns_of_modalProvable_K4 hφ, fun hall ↦ ?_⟩
  by_contra hnot
  obtain ⟨Y, tY, hInf, hnotY⟩ := exists_infinite_space_countermodel_K4_ns.{u, w} hnot
  exact hnotY (@hall Y tY hInf)

/-- Soundness and completeness of $\mathsf{K4}$ for $\Diamond_{\mathrm{ns}}$ over the class of all
topological spaces. -/
theorem modalProvable_K4_iff_forall_space_valid_ns {φ : ModalFormula K} :
    ModalProvable .K4 φ ↔
      ∀ (Y : Type w) [TopologicalSpace Y],
        HaloValidOnSpace Y (fun ns ↦ exclNs ns) φ := by
  refine ⟨fun hφ Y _ ↦ validOnSpace_ns_of_modalProvable_K4 hφ, fun hall ↦ ?_⟩
  exact modalProvable_K4_iff_forall_infinite_space_valid_ns.{u, w}.mpr
    fun Y _ _ ↦ hall Y

end NonstandardCompletenessK4

section NonstandardCompletenessGL

variable {K : Type u} {X : Type w} [TopologicalSpace X]

/-- Core set-theoretic self-density lemma for Löb's axiom (`\label{thm:GLchar}`, lines 966–990):
for every $A \subseteq X$, the defect set $D := \omega(A) \setminus \omega(A \setminus \omega(A))$
satisfies $D \subseteq \omega(D)$. -/
theorem subset_omegaAcc_sdiff_omegaAcc_sdiff (A : Set X) :
    omegaAcc A \ omegaAcc (A \ omegaAcc A) ⊆
      omegaAcc (omegaAcc A \ omegaAcc (A \ omegaAcc A)) := by
  set D : Set X := omegaAcc A \ omegaAcc (A \ omegaAcc A)
  intro x ⟨hxA, hxNot⟩
  rw [mem_omegaAcc_iff] at hxA hxNot ⊢
  intro V hVopen hxV
  push Not at hxNot
  obtain ⟨Ux, hUxOpen, hxUx, hUxFin⟩ := hxNot
  let W : Set X := V ∩ Ux
  have hWopen : IsOpen W := hVopen.inter hUxOpen
  have hxW : x ∈ W := ⟨hxV, hxUx⟩
  have hWAInf : (W ∩ A).Infinite := hxA W hWopen hxW
  have hWFin : (W ∩ (A \ omegaAcc A)).Finite :=
    hUxFin.subset fun y ⟨hyW, hyDiff⟩ ↦ ⟨hyW.2, hyDiff⟩
  have hCoreInf : ((W ∩ A) \ (W ∩ (A \ omegaAcc A))).Infinite := hWAInf.sdiff hWFin
  refine hCoreInf.mono ?_
  intro y ⟨⟨hyW, hyA⟩, hyNotDiff⟩
  have hyOmegaA : y ∈ omegaAcc A := by
    by_contra hyNotOmega
    exact hyNotDiff ⟨hyW, hyA, hyNotOmega⟩
  refine ⟨hyW.1, hyOmegaA, fun hyOmegaDiff ↦ ?_⟩
  exact hWFin.not_infinite ((mem_omegaAcc_iff.mp hyOmegaDiff) W hWopen hyW)

/-- Exact falsity locus of Löb's axiom $\Box(\Box\varphi \to \varphi) \to \Box\varphi$ under
`omegaTruthSet`: a point $x \in X$ falsifies L iff $x \in \omega(A) \setminus
\omega(A \setminus \omega(A))$ for $A = \llbracket \varphi \rrbracket^c$. -/
private lemma omegaTruthSet_axiomL_compl_eq (M : TopModel K X) (φ : ModalFormula K) :
    (omegaTruthSet M ((φ.box.imp φ).box.imp φ.box))ᶜ =
      omegaAcc (omegaTruthSet M φ)ᶜ \
        omegaAcc ((omegaTruthSet M φ)ᶜ \ omegaAcc (omegaTruthSet M φ)ᶜ) := by
  set A : Set X := (omegaTruthSet M φ)ᶜ
  have hImpCompl : (omegaTruthSet M (φ.box.imp φ))ᶜ = A \ omegaAcc A := by
    ext x
    simp only [omegaTruthSet_imp, omegaTruthSet_box, Set.mem_compl_iff, Set.mem_union,
      Set.mem_sdiff, A]
    tauto
  rw [omegaTruthSet_imp, omegaTruthSet_box (φ := φ.box.imp φ), omegaTruthSet_box (φ := φ),
    hImpCompl]
  ext x
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, A]
  tauto

/-- Lemma `\ref{thm:GLchar}` ($\Leftarrow$): Löb's axiom
$\Box(\Box\varphi \to \varphi) \to \Box\varphi$ is valid for $\Diamond_{\mathrm{ns}}$ over every
$\omega$-scattered topological space. -/
theorem validOnSpace_ns_axiomL_of_isOmegaScattered (hX : IsOmegaScattered X)
    (φ : ModalFormula K) :
    HaloValidOnSpace X (fun ns ↦ exclNs ns) ((φ.box.imp φ).box.imp φ.box) := by
  intro ns M x
  rw [haloSatisfies_iff, haloTruthSet_exclNs_eq_omegaTruthSet]
  by_contra hxNot
  have hxD : x ∈ omegaAcc (omegaTruthSet M φ)ᶜ \
      omegaAcc ((omegaTruthSet M φ)ᶜ \ omegaAcc (omegaTruthSet M φ)ᶜ) := by
    rw [← omegaTruthSet_axiomL_compl_eq M φ]
    exact hxNot
  set D : Set X := omegaAcc (omegaTruthSet M φ)ᶜ \
    omegaAcc ((omegaTruthSet M φ)ᶜ \ omegaAcc (omegaTruthSet M φ)ᶜ)
  have hDsub : D ⊆ omegaAcc D := subset_omegaAcc_sdiff_omegaAcc_sdiff (omegaTruthSet M φ)ᶜ
  have hPerf : IsOmegaPerfect (omegaAcc D) :=
    isOmegaPerfect_iff.mpr ⟨isClosed_omegaAcc D, omegaAcc_mono hDsub⟩
  rw [isOmegaScattered_def] at hX
  have hEmpty : omegaAcc D = ∅ := hX (omegaAcc D) hPerf
  exact Set.notMem_empty x (hEmpty ▸ hDsub hxD)

/-- Lemma `\ref{thm:GLchar}` (both directions, lines 964–1008): when `[Nonempty K]`, a topological
space $X$ is $\omega$-scattered if and only if Löb's axiom
$\Box(\Box\varphi \to \varphi) \to \Box\varphi$ is valid on $X$ under $\Diamond_{\mathrm{ns}}$ for
all formulas $\varphi$. -/
theorem isOmegaScattered_iff_forall_validOnSpace_ns_axiomL [Nonempty K] :
    IsOmegaScattered X ↔
      ∀ φ : ModalFormula K,
        HaloValidOnSpace X (fun ns ↦ exclNs ns) ((φ.box.imp φ).box.imp φ.box) := by
  refine ⟨fun hX φ ↦ validOnSpace_ns_axiomL_of_isOmegaScattered hX φ, fun hall ↦ ?_⟩
  rw [isOmegaScattered_def]
  intro P hP
  rw [isOmegaPerfect_iff] at hP
  obtain ⟨p⟩ : Nonempty K := inferInstance
  let M : TopModel K X := ⟨fun _ ↦ Pᶜ⟩
  have hValid := hall (.var p) (canonicalExtension X) M
  have hComplEmpty : (omegaTruthSet M (((ModalFormula.var p).box.imp
      (ModalFormula.var p)).box.imp (ModalFormula.var p).box))ᶜ = ∅ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, Classical.not_not]
    have hx := hValid x
    rwa [haloSatisfies_iff, haloTruthSet_exclNs_eq_omegaTruthSet] at hx
  rw [omegaTruthSet_axiomL_compl_eq M (ModalFormula.var p)] at hComplEmpty
  have hA : (omegaTruthSet M (ModalFormula.var p))ᶜ = P := by simp [M]
  rw [hA, sdiff_eq_empty.mpr hP.2, omegaAcc_empty, Set.sdiff_empty] at hComplEmpty
  exact Set.eq_empty_of_subset hP.2 hComplEmpty

/-- Soundness of $\mathsf{GL}$ for $\Diamond_{\mathrm{ns}}$ over all $\omega$-scattered
topological spaces (Theorem `\ref{cor:GLcomplete}`, soundness half). -/
theorem validOnSpace_ns_of_modalProvable_GL (hX : IsOmegaScattered X) {φ : ModalFormula K}
    (hφ : ModalProvable .GL φ) :
    HaloValidOnSpace X (fun ns ↦ exclNs ns) φ :=
  haloValidOnSpace_ns_of_modalProvable_core
    (fun ns M ψ ↦ haloTruthSet_ns_box_subset_box_box ns M ψ)
    (fun _ ns M ψ x hx ↦ by
      have hL := validOnSpace_ns_axiomL_of_isOmegaScattered hX ψ ns M x
      exact hL.resolve_left (not_not.mpr hx))
    (by decide) (by decide) hφ

/-- Every formula unprovable in $\mathsf{GL}$ is falsified under $\Diamond_{\mathrm{ns}}$ on an
infinite $\omega$-scattered topological space (constructed via BEG $d$-morphisms on a scattered
metric space, the $T_1$ collapse $\Diamond_{\mathrm{ns}} = \Diamond_d$, and the implication
scattered $\Rightarrow$ $\omega$-scattered). -/
theorem exists_infinite_isOmegaScattered_countermodel_GL_ns {φ : ModalFormula K}
    (hnot : ¬ ModalProvable .GL φ) :
    ∃ (Y : Type w) (_ : TopologicalSpace Y) (_ : Infinite Y),
      IsOmegaScattered Y ∧ ¬ HaloValidOnSpace Y (fun ns ↦ exclNs ns) φ := by
  obtain ⟨X₀, hMet, hInf, hScat, hnotD⟩ :=
    exists_infinite_scattered_metric_countermodel_GL_d hnot
  let _ : MetricSpace X₀ := hMet
  let _ : Infinite X₀ := hInf
  have hOmega₀ : IsOmegaScattered X₀ := isOmegaScattered_of_isScatteredSpace hScat
  have hnotNs₀ : ¬ HaloValidOnSpace X₀ (fun ns ↦ exclNs ns) φ := by
    intro hvalid
    apply hnotD
    intro ns M x
    have hsat := hvalid ns M x
    rwa [haloSatisfies_iff, haloTruthSet_ns_eq_d_of_t1Space] at hsat
  let Z : Type w := ULift.{w, 0} X₀
  have hInfZ : Infinite Z := Infinite.of_injective ULift.up ULift.up_injective
  have hOmegaZ : IsOmegaScattered Z :=
    isOmegaScattered_of_homeomorph (Homeomorph.ulift (X := X₀)) hOmega₀
  exact ⟨Z, inferInstance, hInfZ, hOmegaZ,
    not_haloValidOnSpace_ns_of_homeomorph (Homeomorph.ulift (X := X₀)) hnotNs₀⟩

/-- Theorem `\ref{cor:GLcomplete}`: $\mathsf{GL}$ is sound and complete for
$\Diamond_{\mathrm{ns}}$ over all infinite $\omega$-scattered topological spaces. -/
theorem modalProvable_GL_iff_forall_infinite_isOmegaScattered_valid_ns {φ : ModalFormula K} :
    ModalProvable .GL φ ↔
      ∀ (Y : Type w) [TopologicalSpace Y] [Infinite Y],
        IsOmegaScattered Y → HaloValidOnSpace Y (fun ns ↦ exclNs ns) φ := by
  refine ⟨fun hφ Y _ _ hY ↦ validOnSpace_ns_of_modalProvable_GL hY hφ, fun hall ↦ ?_⟩
  by_contra hnot
  obtain ⟨Y, tY, hInf, hOmega, hnotY⟩ :=
    exists_infinite_isOmegaScattered_countermodel_GL_ns.{u, w} hnot
  exact hnotY (@hall Y tY hInf hOmega)

/-- Soundness and completeness of $\mathsf{GL}$ for $\Diamond_{\mathrm{ns}}$ over all
$\omega$-scattered topological spaces. -/
theorem modalProvable_GL_iff_forall_isOmegaScattered_valid_ns {φ : ModalFormula K} :
    ModalProvable .GL φ ↔
      ∀ (Y : Type w) [TopologicalSpace Y],
        IsOmegaScattered Y → HaloValidOnSpace Y (fun ns ↦ exclNs ns) φ := by
  refine ⟨fun hφ Y _ hY ↦ validOnSpace_ns_of_modalProvable_GL hY hφ, fun hall ↦ ?_⟩
  exact modalProvable_GL_iff_forall_infinite_isOmegaScattered_valid_ns.{u, w}.mpr
    fun Y _ _ hY ↦ hall Y hY

end NonstandardCompletenessGL

section JointNonVacuityWitnesses

/-- Joint non-vacuity witness: the BEG tree space over the strict two-element chain `(Fin 2, <)` is
simultaneously an infinite metric space (hence $T_2$, $T_1$, and $T_D$), scattered, and
$\omega$-scattered, while supporting a genuinely nontrivial $\omega$-accumulation operator (so it
is non-discrete and $\Diamond_{\mathrm{ns}} p$ is satisfiable). -/
theorem exists_nondiscrete_infinite_omegaScattered_metric_witness :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Infinite X),
      TDSpace X ∧ TopologicalSpace.IsScatteredSpace X ∧ IsOmegaScattered X ∧
        ∃ (A : Set X) (x : X), x ∈ omegaAcc A := by
  let R : SetRel (Fin 2) (Fin 2) := {p : Fin 2 × Fin 2 | p.1 < p.2}
  have hIrrefl : R.IsIrrefl := ⟨fun x (hx : x < x) ↦ lt_irrefl x hx⟩
  have hTrans : R.IsTrans := ⟨fun a b c (h₁ : a < b) (h₂ : b < c) ↦ lt_trans h₁ h₂⟩
  let _ : R.IsIrrefl := hIrrefl
  let _ : R.IsTrans := hTrans
  let X := BEGSpace (Fin 2) R
  have hScat : TopologicalSpace.IsScatteredSpace X := isScatteredSpace_begSpace R
  have hOmega : IsOmegaScattered X := isOmegaScattered_of_isScatteredSpace hScat
  refine ⟨X, inferInstance, inferInstance, inferInstance, hScat, hOmega,
    begProj ⁻¹' ({1} : Set (Fin 2)), (begRootNode 0, 0), ?_⟩
  rw [omegaAcc_eq_derivedSet_of_t1Space, (isDMorphism_iff.mp (isDMorphism_begProj R)) ({1} : Set _)]
  refine ⟨1, rfl, ?_⟩
  simp only [begProj_apply, begNodeProj_begRootNode]
  change (0 : Fin 2) < 1
  decide

end JointNonVacuityWitnesses

end Papers.arxiv_2606_31885
