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

import Papers.arxiv_2606_31885.KripkeCompleteness
public import Papers.arxiv_2606_31885.HaloSemantics

/-!
# The Closure Operator and the Cantor Derivative Operator in Halo Semantics

Formalizes Section 5 of Yoàv Montacute, *Halo Semantics for Modal Logic* (`arXiv:2606.31885`),
under standard Lean axioms:
- Equivalence of $\Diamond_c$ (`exclC`) with `closure` and $\Box_c$ with `interior`, classical
  `closureTruthSet`, and McKinsey–Tarski completeness of $\mathsf{S4}$ over all and finite spaces.
- Equivalence of $\Diamond_d$ (`exclD`) with `derivedSet` and the nonstandard halo proof of Axiom
  $\mathsf{w4}$ via Transfer and Polysaturation.
- $T_D$ spaces (`TDSpace`), Aull–Thron equivalence $T_D \iff \forall A,\, d(d(A)) \subseteq d(A)$,
  closedness of derived sets, and $\mathsf{K4}$ soundness on $T_D$ spaces.
- Finite-frame Kripke completeness of $\mathsf{wK4}$ via cluster filtration and Esakia's
  completeness of $\mathsf{wK4}$ for $\Diamond_d$ over all and finite topological spaces.

## Source correspondence

- `main.tex` (Section 5, `\label{prop:clequiv}`,
  `\label{prop:dequiv}`, `\label{thm:soundd}`, `\label{thm:wK4}`, lines 501–587).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2606_31885

universe u w

section NormalSoundnessAndClosure

variable {K : Type u} {X : Type w} [TopologicalSpace X]

private lemma haloSatisfies_biimp_of_eq (ns : NonstandardExtension X) (E : X → Set ns.StarX)
    (M : TopModel K X) {φ ψ : ModalFormula K}
    (h : haloTruthSet ns E M φ = haloTruthSet ns E M ψ) (x : X) :
    HaloSatisfies ns E M x (biimp φ ψ) := by
  change x ∈ ((haloTruthSet ns E M φ)ᶜ ∪ haloTruthSet ns E M ψ) ∩
    ((haloTruthSet ns E M ψ)ᶜ ∪ haloTruthSet ns E M φ)
  rw [h]; exact ⟨em' _, em' _⟩

private lemma haloValidOnSpace_of_modalProvable {S : ModalSystem}
    {E : ∀ ns : NonstandardExtension X, X → Set ns.StarX}
    (hT : S = .S4 → ∀ (ns : NonstandardExtension X) (M : TopModel K X) (ψ : ModalFormula K),
      haloTruthSet ns (E ns) M ψ.box ⊆ haloTruthSet ns (E ns) M ψ)
    (h4 : S = .S4 ∨ S = .K4 → ∀ (ns : NonstandardExtension X) (M : TopModel K X)
      (ψ : ModalFormula K), haloTruthSet ns (E ns) M ψ.box ⊆ haloTruthSet ns (E ns) M ψ.box.box)
    (hw4 : S = .wK4 → ∀ (ns : NonstandardExtension X) (M : TopModel K X) (ψ : ModalFormula K),
      haloTruthSet ns (E ns) M ψ.dia.dia ⊆
        haloTruthSet ns (E ns) M ψ.dia ∪ haloTruthSet ns (E ns) M ψ)
    (hL : S ≠ .GL) {φ : ModalFormula K} (hφ : ModalProvable S φ) :
    HaloValidOnSpace X E φ := by
  intro ns M; induction hφ with
  | taut htaut => exact haloValid_of_isPropTautology ns (E ns) M htaut
  | boxDual ψ =>
    exact haloSatisfies_biimp_of_eq ns (E ns) M (haloTruthSet_box_eq_neg_dia_neg ns (E ns) M ψ)
  | diaDual ψ =>
    exact haloSatisfies_biimp_of_eq ns (E ns) M (haloTruthSet_dia_eq_neg_box_neg ns (E ns) M ψ)
  | axiomK α β =>
    intro x; refine (em (x ∈ haloTruthSet ns (E ns) M (α.imp β).box)).elim (fun h1 ↦ Or.inr <|
      (em (x ∈ haloTruthSet ns (E ns) M α.box)).elim (fun h2 ↦ Or.inr fun y hy hyE ↦ ?_) Or.inl)
      Or.inl
    have hImp : y ∈ ns.star ((haloTruthSet ns (E ns) M α)ᶜ ∪ haloTruthSet ns (E ns) M β) :=
      h1 y hy hyE
    rw [ns.star_union, ns.star_compl] at hImp
    exact hImp.resolve_left fun hNotα ↦ hNotα (h2 y hy hyE)
  | axiomT hS ψ =>
    exact fun x ↦ (em (x ∈ haloTruthSet ns (E ns) M ψ.box)).elim
      (fun hx ↦ Or.inr (hT hS ns M ψ hx)) Or.inl
  | axiomFour hS ψ =>
    exact fun x ↦ (em (x ∈ haloTruthSet ns (E ns) M ψ.box)).elim
      (fun hx ↦ Or.inr (h4 hS ns M ψ hx)) Or.inl
  | axiomW4 hS ψ =>
    exact fun x ↦ (em (x ∈ haloTruthSet ns (E ns) M ψ.dia.dia)).elim
      (fun hx ↦ Or.inr (hw4 hS ns M ψ hx)) Or.inl
  | axiomL hS => exact absurd hS hL
  | mp _ _ ih₁ ih₂ => exact fun x ↦ (ih₁ x).resolve_left (not_not.mpr (ih₂ x))
  | nec _ ih => intro _ y _ _; rw [Set.eq_univ_of_forall ih, ns.star_univ]; exact Set.mem_univ y

/-- The closure halo diamond $\Diamond_c(A)$ (`exclC`) equals `closure A`. -/
theorem haloDiamond_exclC_eq_closure (ns : NonstandardExtension X) (A : Set X) :
    haloDiamond ns (exclC ns) A = closure A := by
  ext x; rw [ns.mem_closure_iff_halo_inter_star_nonempty]
  change (ns.halo x ∩ (ns.star A \ ∅)).Nonempty ↔ (ns.halo x ∩ ns.star A).Nonempty
  rw [Set.sdiff_empty]

/-- For every model $\mathcal{M}$ and formula $\varphi$,
$\llbracket \Diamond_c \varphi \rrbracket = \mathrm{cl}(\llbracket \varphi \rrbracket)$. -/
theorem haloTruthSet_c_dia_eq_closure (ns : NonstandardExtension X) (M : TopModel K X)
    (φ : ModalFormula K) :
    haloTruthSet ns (exclC ns) M φ.dia = closure (haloTruthSet ns (exclC ns) M φ) :=
  haloDiamond_exclC_eq_closure ns (haloTruthSet ns (exclC ns) M φ)

/-- For every model $\mathcal{M}$ and formula $\varphi$,
$\llbracket \Box_c \varphi \rrbracket = \mathrm{Int}(\llbracket \varphi \rrbracket)$. -/
theorem haloTruthSet_c_box_eq_interior (ns : NonstandardExtension X)
    (M : TopModel K X) (φ : ModalFormula K) :
    haloTruthSet ns (exclC ns) M φ.box = interior (haloTruthSet ns (exclC ns) M φ) := by
  rw [haloTruthSet_box_eq_neg_dia_neg]
  change (haloTruthSet ns (exclC ns) M φ.neg.dia)ᶜ = interior (haloTruthSet ns (exclC ns) M φ)
  rw [haloTruthSet_c_dia_eq_closure]
  change (closure (haloTruthSet ns (exclC ns) M φ)ᶜ)ᶜ = interior (haloTruthSet ns (exclC ns) M φ)
  rw [closure_compl, compl_compl]

/-- Classical topological closure truth-set semantics interpreting $\Diamond$ as `closure` and
$\Box$ as `interior`. -/
def closureTruthSet (M : TopModel K X) : ModalFormula K → Set X
  | .var k => M.val k
  | .top => Set.univ
  | .bot => ∅
  | .and φ ψ => closureTruthSet M φ ∩ closureTruthSet M ψ
  | .or φ ψ => closureTruthSet M φ ∪ closureTruthSet M ψ
  | .neg φ => (closureTruthSet M φ)ᶜ
  | .box φ => interior (closureTruthSet M φ)
  | .dia φ => closure (closureTruthSet M φ)

/-- Propositional variable clause for `closureTruthSet`. -/
@[simp] theorem closureTruthSet_var (M : TopModel K X) (k : K) :
    closureTruthSet M (.var k) = M.val k := by rfl
/-- Verum clause for `closureTruthSet`. -/
@[simp] theorem closureTruthSet_top (M : TopModel K X) :
    closureTruthSet M .top = Set.univ := by rfl
/-- Falsum clause for `closureTruthSet`. -/
@[simp] theorem closureTruthSet_bot (M : TopModel K X) : closureTruthSet M .bot = ∅ := by rfl
/-- Conjunction clause for `closureTruthSet`. -/
@[simp] theorem closureTruthSet_and (M : TopModel K X) (φ ψ : ModalFormula K) :
    closureTruthSet M (φ.and ψ) = closureTruthSet M φ ∩ closureTruthSet M ψ := by rfl
/-- Disjunction clause for `closureTruthSet`. -/
@[simp] theorem closureTruthSet_or (M : TopModel K X) (φ ψ : ModalFormula K) :
    closureTruthSet M (φ.or ψ) = closureTruthSet M φ ∪ closureTruthSet M ψ := by rfl
/-- Negation clause for `closureTruthSet`. -/
@[simp] theorem closureTruthSet_neg (M : TopModel K X) (φ : ModalFormula K) :
    closureTruthSet M φ.neg = (closureTruthSet M φ)ᶜ := by rfl
/-- Box (interior) clause for `closureTruthSet`. -/
@[simp] theorem closureTruthSet_box (M : TopModel K X) (φ : ModalFormula K) :
    closureTruthSet M φ.box = interior (closureTruthSet M φ) := by rfl
/-- Diamond (closure) clause for `closureTruthSet`. -/
@[simp] theorem closureTruthSet_dia (M : TopModel K X) (φ : ModalFormula K) :
    closureTruthSet M φ.dia = closure (closureTruthSet M φ) := by rfl

/-- Full inductive agreement between `exclC` halo semantics and `closureTruthSet`. -/
theorem haloTruthSet_exclC_eq_closureTruthSet (ns : NonstandardExtension X)
    (M : TopModel K X) (φ : ModalFormula K) :
    haloTruthSet ns (exclC ns) M φ = closureTruthSet M φ := by
  induction φ with
  | var _ | top | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]
  | box ψ ih => rw [haloTruthSet_c_box_eq_interior, ih, closureTruthSet_box]
  | dia ψ ih => rw [haloTruthSet_c_dia_eq_closure, ih, closureTruthSet_dia]

/-- Soundness of $\mathsf{S4}$ for $\Diamond_c$ over all topological spaces. -/
theorem validOnSpace_c_of_modalProvable_S4 {φ : ModalFormula K}
    (hφ : ModalProvable .S4 φ) : HaloValidOnSpace X (fun ns ↦ exclC ns) φ :=
  haloValidOnSpace_of_modalProvable
    (fun _ _ _ _ ↦ by rw [haloTruthSet_c_box_eq_interior]; exact interior_subset)
    (fun _ _ _ ψ ↦ by
      rw [haloTruthSet_c_box_eq_interior (φ := ψ.box), haloTruthSet_c_box_eq_interior (φ := ψ),
        isOpen_interior.interior_eq])
    (fun h ↦ by cases h) (by decide) hφ

private lemma closure_withUpperSet_eq {W : Type w} [Preorder W] (A : Set (WithUpperSet W)) :
    closure A = {x : WithUpperSet W | ∃ y ∈ A,
      WithUpperSet.ofUpperSet x ≤ WithUpperSet.ofUpperSet y} := by
  ext x; rw [mem_closure_iff]
  refine ⟨fun hcl ↦ ?_, fun ⟨y, hyA, hxy⟩ U hU hxU ↦
    ⟨y, hU (WithUpperSet.ofUpperSet_le_iff.mp hxy) hxU, hyA⟩⟩
  obtain ⟨y, hyx, hyA⟩ := hcl {z | WithUpperSet.ofUpperSet x ≤ WithUpperSet.ofUpperSet z}
    (fun a b hab ha ↦ le_trans ha (WithUpperSet.ofUpperSet_le_iff.mpr hab)) le_rfl
  exact ⟨y, hyA, hyx⟩

/-- Every formula unprovable in $\mathsf{S4}$ is falsified under $\Diamond_c$ on a finite
topological space in arbitrary universe `w`. -/
theorem exists_finite_space_countermodel_S4_c {φ : ModalFormula K}
    (hnot : ¬ ModalProvable .S4 φ) :
    ∃ (Y : Type w) (_ : TopologicalSpace Y) (_ : Finite Y),
      ¬ HaloValidOnSpace Y (fun ns ↦ exclC ns) φ := by
  obtain ⟨W, hfinW, _, R, hrefl, htrans, hnotvalid⟩ := exists_finite_kripke_countermodel_S4 hnot
  let _ : Fintype W := hfinW
  let W' : Type w := ULift.{w, 0} W
  let _ : Preorder W' :=
    { le := fun x y ↦ (x.down, y.down) ∈ R
      le_refl := fun x ↦ hrefl.refl x.down
      le_trans := fun _ _ _ hxy hyz ↦ htrans.trans _ _ _ hxy hyz }
  let _ : Finite W' := Finite.of_injective ULift.down ULift.down_injective
  let _ : Finite (WithUpperSet W') :=
    Finite.of_injective WithUpperSet.ofUpperSet WithUpperSet.ofUpperSet.injective
  refine ⟨WithUpperSet W', inferInstance, inferInstance, fun hvalid ↦ hnotvalid fun val w ↦ ?_⟩
  let π : WithUpperSet W' → W := fun x ↦ (WithUpperSet.ofUpperSet x).down
  let M : TopModel K (WithUpperSet W') := ⟨fun k ↦ π ⁻¹' val k⟩
  have hbridge : ∀ ψ : ModalFormula K,
      closureTruthSet M ψ = π ⁻¹' {u : W | ψ.Satisfies R val u} := by
    intro ψ; induction ψ with
    | var _ => simp [M]
    | top | bot => ext _; simp
    | and _ _ ih₁ ih₂ => rw [closureTruthSet_and, ih₁, ih₂]; rfl
    | or _ _ ih₁ ih₂ => rw [closureTruthSet_or, ih₁, ih₂]; rfl
    | neg _ ih => rw [closureTruthSet_neg, ih]; rfl
    | dia α ih =>
      rw [closureTruthSet_dia, ih, closure_withUpperSet_eq]; ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, ModalFormula.satisfies_dia]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨π y, hxy, hy⟩,
        fun ⟨u, hxu, hu⟩ ↦ ⟨WithUpperSet.toUpperSet (ULift.up u), hu, hxu⟩⟩
    | box α ih =>
      have hEq : interior (closureTruthSet M α) = (closure (closureTruthSet M α)ᶜ)ᶜ := by
        rw [closure_compl, compl_compl]
      rw [closureTruthSet_box, hEq, ih, ← Set.preimage_compl, closure_withUpperSet_eq]; ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        ModalFormula.satisfies_box]
      exact ⟨fun h u hxu ↦ by_contra fun hnu ↦
        h ⟨WithUpperSet.toUpperSet (ULift.up u), hnu, hxu⟩,
        fun h ⟨y, hny, hxy⟩ ↦ hny (h (π y) hxy)⟩
  have hsat : WithUpperSet.toUpperSet (ULift.up w) ∈ closureTruthSet M φ := by
    rw [← haloTruthSet_exclC_eq_closureTruthSet (canonicalExtension (WithUpperSet W')) M φ]
    exact hvalid _ M (WithUpperSet.toUpperSet (ULift.up w))
  rwa [hbridge φ] at hsat

/-- McKinsey–Tarski theorem: $\mathsf{S4}$ is sound and complete for $\Diamond_c$ over all
topological spaces. -/
theorem modalProvable_S4_iff_forall_space_valid_c {φ : ModalFormula K} :
    ModalProvable .S4 φ ↔
      ∀ (Y : Type w) [TopologicalSpace Y], HaloValidOnSpace Y (fun ns ↦ exclC ns) φ :=
  ⟨fun hφ _ _ ↦ validOnSpace_c_of_modalProvable_S4 hφ, fun hall ↦ by_contra fun hnot ↦
    let ⟨Y, tY, _, hn⟩ := exists_finite_space_countermodel_S4_c.{u, w} hnot; hn (@hall Y tY)⟩

/-- Finite-space McKinsey–Tarski theorem: $\mathsf{S4}$ is sound and complete for $\Diamond_c$
over all finite topological spaces. -/
theorem modalProvable_S4_iff_forall_finite_space_valid_c {φ : ModalFormula K} :
    ModalProvable .S4 φ ↔
      ∀ (Y : Type w) [TopologicalSpace Y] [Finite Y],
        HaloValidOnSpace Y (fun ns ↦ exclC ns) φ :=
  ⟨fun hφ _ _ _ ↦ validOnSpace_c_of_modalProvable_S4 hφ, fun hall ↦ by_contra fun hnot ↦
    let ⟨Y, tY, hf, hn⟩ := exists_finite_space_countermodel_S4_c.{u, w} hnot; hn (@hall Y tY hf)⟩

/-- The Cantor derivative halo diamond $\Diamond_d(A)$ (`exclD`) equals `derivedSet A`. -/
theorem haloDiamond_exclD_eq_derivedSet (ns : NonstandardExtension X) (A : Set X) :
    haloDiamond ns (exclD ns) A = derivedSet A := by
  ext x; exact (ns.mem_derivedSet_iff_halo_inter_star_sdiff_nonempty A x).symm

/-- For every model $\mathcal{M}$ and formula $\varphi$,
$\llbracket \Diamond_d \varphi \rrbracket = d(\llbracket \varphi \rrbracket)$. -/
theorem haloTruthSet_d_dia_eq_derivedSet (ns : NonstandardExtension X) (M : TopModel K X)
    (φ : ModalFormula K) :
    haloTruthSet ns (exclD ns) M φ.dia = derivedSet (haloTruthSet ns (exclD ns) M φ) :=
  haloDiamond_exclD_eq_derivedSet ns (haloTruthSet ns (exclD ns) M φ)

/-- Dual box characterization under `exclD`:
$\llbracket \Box_d \varphi \rrbracket = (d(\llbracket \varphi \rrbracket^c))^c$. -/
theorem haloTruthSet_d_box_eq_compl_derivedSet_compl (ns : NonstandardExtension X)
    (M : TopModel K X) (φ : ModalFormula K) :
    haloTruthSet ns (exclD ns) M φ.box = (derivedSet (haloTruthSet ns (exclD ns) M φ)ᶜ)ᶜ := by
  rw [haloTruthSet_box_eq_neg_dia_neg]; change (haloTruthSet ns (exclD ns) M φ.neg.dia)ᶜ = _
  rw [haloTruthSet_d_dia_eq_derivedSet]; rfl

/-- Nonstandard halo proof of $\llbracket \Diamond_d \Diamond_d \varphi \rrbracket \subseteq
\llbracket \Diamond_d \varphi \rrbracket \cup \llbracket \varphi \rrbracket$ on all topological
spaces via first-order Transfer and Polysaturation. -/
theorem haloTruthSet_d_dia_dia_subset (ns : NonstandardExtension X)
    (M : TopModel K X) (φ : ModalFormula K) :
    haloTruthSet ns (exclD ns) M φ.dia.dia ⊆
      haloTruthSet ns (exclD ns) M φ.dia ∪ haloTruthSet ns (exclD ns) M φ := by
  let A : Set X := haloTruthSet ns (exclD ns) M φ; intro x hx
  rw [haloTruthSet_d_dia_eq_derivedSet, haloTruthSet_d_dia_eq_derivedSet] at hx
  obtain ⟨y, hyHalo, hyStardA, _⟩ :=
    (ns.mem_derivedSet_iff_halo_inter_star_sdiff_nonempty (derivedSet A) x).mp hx
  have hwit (U : Set X) (hU : IsOpen U) (hxU : x ∈ U) :
      (ns.star U ∩ (ns.star A \ {y})).Nonempty := by
    refine ns.star_witness (derivedSet A) U A (fun p hp hpU ↦ ?_) y hyStardA
      ((ns.mem_halo_iff.mp hyHalo) U hU hxU)
    obtain ⟨z, ⟨hzU, hzA⟩, hzp⟩ := (accPt_iff_nhds.mp (mem_derivedSet.mp hp)) U (hU.mem_nhds hpU)
    exact ⟨z, hzU, hzA, hzp⟩
  by_cases hxStarA : ns.std x ∈ ns.star A
  · exact Or.inr ((ns.std_mem_star_iff x A).mp hxStarA)
  · left
    rw [haloTruthSet_d_dia_eq_derivedSet, ns.mem_derivedSet_iff_halo_inter_star_sdiff_nonempty]
    let ι := {U : Set X // IsOpen U ∧ x ∈ U}
    let B : ι → Set ns.StarX := fun U ↦ ns.star (U.1 ∩ A) \ {ns.std x}
    have hfip (F : Finset ι) : (⋂ U ∈ F, B U).Nonempty := by
      obtain ⟨z, hzW, hzA, _⟩ := hwit (⋂ U ∈ F, U.1)
        (isOpen_biInter_finset fun U _ ↦ U.2.1) (Set.mem_iInter₂.mpr fun U _ ↦ U.2.2)
      refine ⟨z, Set.mem_iInter₂.mpr fun U hUF ↦ ?_⟩
      change z ∈ ns.star (U.1 ∩ A) \ {ns.std x}; rw [ns.star_inter]
      exact ⟨⟨ns.star_mono (Set.biInter_subset_of_mem hUF) hzW, hzA⟩,
        fun hEq ↦ hxStarA (hEq ▸ hzA)⟩
    obtain ⟨w, hw⟩ := ns.saturation (fun U : ι ↦ ({U.1}, ∅))
      (fun U V h ↦ Subtype.ext (Set.singleton_injective (Prod.mk.inj h).1)) B
      (fun U ↦ ns.isInternal_sdiff_std_singleton (ns.isInternal_star (U.1 ∩ A)) x) hfip
    refine ⟨w, ns.mem_halo_iff.mpr fun U hU hxU ↦ ?_, ?_⟩
    · have hwU : w ∈ ns.star (U ∩ A) \ {ns.std x} := Set.mem_iInter.mp hw ⟨U, hU, hxU⟩
      rw [ns.star_inter] at hwU; exact hwU.1.1
    · have hwX : w ∈ ns.star (Set.univ ∩ A) \ {ns.std x} :=
        Set.mem_iInter.mp hw ⟨Set.univ, isOpen_univ, Set.mem_univ x⟩
      rwa [Set.univ_inter] at hwX

/-- Soundness of $\mathsf{wK4}$ for $\Diamond_d$ over all topological spaces. -/
theorem validOnSpace_d_of_modalProvable_wK4 {φ : ModalFormula K}
    (hφ : ModalProvable .wK4 φ) : HaloValidOnSpace X (fun ns ↦ exclD ns) φ :=
  haloValidOnSpace_of_modalProvable (fun h ↦ by cases h)
    (fun h ↦ by rcases h with h | h <;> cases h)
    (fun _ ns M ψ ↦ haloTruthSet_d_dia_dia_subset ns M ψ) (by decide) hφ

end NormalSoundnessAndClosure

section TDSpaces

/-- A topological space is $T_D$ (Aull–Thron) if every singleton subset is locally closed. -/
class TDSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every singleton `{x}` is the intersection of an open set and a closed set. -/
  isLocallyClosed_singleton : ∀ x : X, IsLocallyClosed ({x} : Set X)

variable {K : Type u} {X : Type w} [TopologicalSpace X]

/-- Every $T_1$ topological space is a $T_D$ space. -/
instance instTDSpaceOfT1Space [T1Space X] : TDSpace X where
  isLocallyClosed_singleton _ := isClosed_singleton.isLocallyClosed

/-- In any $T_D$ space, $d(d(A)) \subseteq d(A)$ for every subset $A \subseteq X$. -/
theorem TDSpace.derivedSet_derivedSet_subset [TDSpace X] (A : Set X) :
    derivedSet (derivedSet A) ⊆ derivedSet A := by
  intro x hx; rw [mem_derivedSet, accPt_iff_nhds] at hx ⊢
  obtain ⟨W, Z, hW, hZ, hxWZ⟩ := TDSpace.isLocallyClosed_singleton x
  have hxMem : x ∈ W ∩ Z := hxWZ ▸ Set.mem_singleton x
  intro U hU; obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
  obtain ⟨y, ⟨⟨hyV, hyW⟩, hyDer⟩, hyx⟩ := hx (V ∩ W) ((hV.inter hW).mem_nhds ⟨hxV, hxMem.1⟩)
  have hyNotZ : y ∈ Zᶜ := fun hyZ ↦ hyx (Set.mem_singleton_iff.mp (hxWZ.symm ▸ ⟨hyW, hyZ⟩))
  obtain ⟨z, ⟨⟨⟨hzV, _⟩, hzNotZ⟩, hzA⟩, _⟩ := (accPt_iff_nhds.mp (mem_derivedSet.mp hyDer))
    ((V ∩ W) ∩ Zᶜ) (((hV.inter hW).inter hZ.isOpen_compl).mem_nhds ⟨⟨hyV, hyW⟩, hyNotZ⟩)
  exact ⟨z, ⟨hVU hzV, hzA⟩, fun hzx ↦ hzNotZ (hzx ▸ hxMem.2)⟩

/-- In any $T_D$ space, `derivedSet A` is closed for every subset $A \subseteq X$. -/
theorem TDSpace.isClosed_derivedSet [TDSpace X] (A : Set X) : IsClosed (derivedSet A) :=
  (isClosed_iff_derivedSet_subset (derivedSet A)).mpr (TDSpace.derivedSet_derivedSet_subset A)

/-- Aull–Thron characterization: $X$ is $T_D$ iff $\forall A \subseteq X,\, d(d(A)) \subseteq
d(A)$. -/
theorem tdSpace_iff_derivedSet_derivedSet_subset :
    TDSpace X ↔ ∀ A : Set X, derivedSet (derivedSet A) ⊆ derivedSet A := by
  refine ⟨fun _ A ↦ TDSpace.derivedSet_derivedSet_subset A, fun hdd ↦ ⟨fun x ↦ ?_⟩⟩
  have hClosed : IsClosed (derivedSet ({x} : Set X)) :=
    (isClosed_iff_derivedSet_subset _).mpr (hdd {x})
  have hxNotDer : x ∉ derivedSet ({x} : Set X) := fun hx ↦
    let ⟨_, ⟨_, h1⟩, h2⟩ := (accPt_iff_nhds.mp (mem_derivedSet.mp hx)) Set.univ Filter.univ_mem
    h2 (Set.mem_singleton_iff.mp h1)
  refine ⟨(derivedSet ({x} : Set X))ᶜ, closure ({x} : Set X), hClosed.isOpen_compl,
    isClosed_closure, ?_⟩
  rw [closure_eq_self_union_derivedSet]; ext y
  simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union]
  exact ⟨fun hy ↦ ⟨hy ▸ hxNotDer, Or.inl hy⟩, fun ⟨hyNot, hyOr⟩ ↦ hyOr.resolve_right hyNot⟩

/-- Soundness of $\mathsf{K4}$ for $\Diamond_d$ over all $T_D$ topological spaces. -/
theorem validOnSpace_d_of_modalProvable_K4 [TDSpace X] {φ : ModalFormula K}
    (hφ : ModalProvable .K4 φ) : HaloValidOnSpace X (fun ns ↦ exclD ns) φ :=
  haloValidOnSpace_of_modalProvable (fun h ↦ by cases h)
    (fun _ ns M ψ ↦ by
      rw [haloTruthSet_d_box_eq_compl_derivedSet_compl (φ := ψ.box),
        haloTruthSet_d_box_eq_compl_derivedSet_compl (φ := ψ), compl_compl]
      exact Set.compl_subset_compl.mpr
        (TDSpace.derivedSet_derivedSet_subset (haloTruthSet ns (exclD ns) M ψ)ᶜ))
    (fun h ↦ by cases h) (by decide) hφ

end TDSpaces

section EsakiaCompletenessWK4

variable {K : Type u}

private def subfClosureList (φ : ModalFormula K) : List (ModalFormula K) :=
  φ.subformulaList.flatMap fun χ ↦ [χ, χ.neg, χ.neg.box]
private lemma self_mem_subfClosureList (φ : ModalFormula K) : φ ∈ subfClosureList φ :=
  List.mem_flatMap.mpr ⟨φ, φ.self_mem_subformulaList, by simp⟩

private lemma isSubformulaClosed_subfClosureList (φ : ModalFormula K) :
    ModalFormula.IsSubformulaClosed {ψ : ModalFormula K | ψ ∈ subfClosureList φ} := by
  have hc := ModalFormula.isSubformulaClosed_setOf_mem_subformulaList φ
  have lift {δ : ModalFormula K} (hδ : δ ∈ ({ψ | ψ ∈ φ.subformulaList} : Set (ModalFormula K))) :
      δ ∈ subfClosureList φ := List.mem_flatMap.mpr ⟨δ, hδ, by simp⟩
  refine ⟨fun α β h ↦ ?_, fun α β h ↦ ?_, fun α h ↦ ?_, fun α h ↦ ?_, fun α h ↦ ?_⟩
  · rcases List.mem_flatMap.mp h with ⟨χ, hχ, hmem⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    exacts [⟨lift (hc.and_left hχ), lift (hc.and_right hχ)⟩, by simp at hmem]
  · rcases List.mem_flatMap.mp h with ⟨χ, hχ, hmem⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    exacts [⟨lift (hc.or_left hχ), lift (hc.or_right hχ)⟩, by simp at hmem]
  · rcases List.mem_flatMap.mp h with ⟨χ, hχ, hmem⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · exact lift (hc.of_neg (hEq ▸ hχ))
    · rcases List.mem_cons.mp hmem with hEq | hmem
      exacts [ModalFormula.neg.inj hEq ▸ lift hχ, by simp at hmem]
  · rcases List.mem_flatMap.mp h with ⟨χ, hχ, hmem⟩
    rcases List.mem_cons.mp hmem with hEq | hmem
    · exact lift (hc.of_box (hEq ▸ hχ))
    · rcases List.mem_cons.mp hmem with hEq | hmem
      · nomatch hEq
      · rcases List.mem_cons.mp hmem with hEq | hmem
        exacts [ModalFormula.box.inj hEq ▸ List.mem_flatMap.mpr ⟨χ, hχ, by simp⟩, by simp at hmem]
  · rcases List.mem_flatMap.mp h with ⟨χ, hχ, hmem⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    exacts [lift (hc.of_dia hχ), by simp at hmem]

private lemma neg_box_mem_subfClosureList_of_dia {φ ψ : ModalFormula K}
    (h : ψ.dia ∈ subfClosureList φ) : ψ.neg.box ∈ subfClosureList φ := by
  rcases List.mem_flatMap.mp h with ⟨χ, hχ, hmem⟩
  rcases List.mem_cons.mp hmem with rfl | hmem
  exacts [List.mem_flatMap.mpr ⟨ψ,
    (ModalFormula.isSubformulaClosed_setOf_mem_subformulaList φ).of_dia hχ, by simp⟩,
    by simp at hmem]

private def wk4Sim {M : Type u} (R : SetRel M M) (x y : M) : Prop :=
  x = y ∨ ((x, y) ∈ R ∧ (y, x) ∈ R)
private lemma wk4Sim_symm {M : Type u} {R : SetRel M M} {x y : M} (h : wk4Sim R x y) :
    wk4Sim R y x := h.elim (fun e ↦ Or.inl e.symm) fun ⟨hxy, hyx⟩ ↦ Or.inr ⟨hyx, hxy⟩
private lemma wk4Sim_trans {M : Type u} {R : SetRel M M} (hweak : isWeaklyTrans R)
    {x y z : M} (h₁ : wk4Sim R x y) (h₂ : wk4Sim R y z) : wk4Sim R x z := by
  rcases h₁ with rfl | ⟨hxy, hyx⟩
  · exact h₂
  · rcases h₂ with rfl | ⟨hyz, hzy⟩
    · exact Or.inr ⟨hxy, hyx⟩
    · exact (em (x = z)).elim Or.inl fun hxz ↦
        Or.inr ⟨(hweak hxy hyz).resolve_right hxz, (hweak hzy hyx).resolve_right (Ne.symm hxz)⟩
private lemma wk4Sim_strict {M : Type u} {R : SetRel M M} (hweak : isWeaklyTrans R)
    {x y x' y' : M} (hxy : (x, y) ∈ R) (hnotsim : ¬ wk4Sim R x y)
    (hxx' : wk4Sim R x x') (hyy' : wk4Sim R y y') : (x', y') ∈ R ∧ (y', x') ∉ R := by
  have hnot_x'y' : ¬ wk4Sim R x' y' := fun h ↦
    hnotsim (wk4Sim_trans hweak hxx' (wk4Sim_trans hweak h (wk4Sim_symm hyy')))
  have hx'y : (x', y) ∈ R := hxx'.elim (fun e ↦ e ▸ hxy) fun ⟨_, hx'x⟩ ↦
    (hweak hx'x hxy).resolve_right fun hEq ↦ hnotsim (Or.inr ⟨hxy, hEq ▸ hx'x⟩)
  have hx'y' : (x', y') ∈ R := hyy'.elim (fun e ↦ e ▸ hx'y) fun ⟨hyy'R, _⟩ ↦
    (hweak hx'y hyy'R).resolve_right fun hEq ↦ hnot_x'y' (Or.inl hEq)
  exact ⟨hx'y', fun hy'x' ↦ hnot_x'y' (Or.inr ⟨hx'y', hy'x'⟩)⟩

section WK4ClusterFiltration

variable {M : Type u}

private noncomputable def wk4Thy (R : SetRel M M) (val : K → Set M)
    (subf : Finset (ModalFormula K)) (x : M) : subf.powerset := by
  classical exact ⟨subf.filter (fun θ ↦ decide (θ.Satisfies R val x)),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
private lemma mem_wk4Thy_iff {R : SetRel M M} {val : K → Set M} {subf : Finset (ModalFormula K)}
    (x : M) {θ : ModalFormula K} (hθ : θ ∈ subf) :
    θ ∈ (wk4Thy R val subf x).1 ↔ θ.Satisfies R val x := by classical simp [wk4Thy, hθ]

private noncomputable def wk4Profile (R : SetRel M M) (val : K → Set M)
    (subf : Finset (ModalFormula K)) (c : M) (t : subf.powerset) : Fin 3 := by
  classical exact if ¬ ∃ z : M, wk4Sim R c z ∧ wk4Thy R val subf z = t then 0
    else if ∀ z₁ z₂ : M, wk4Sim R c z₁ → wk4Thy R val subf z₁ = t →
      wk4Sim R c z₂ → wk4Thy R val subf z₂ = t → z₁ = z₂ ∧ (z₁, z₁) ∉ R then 1 else 2
private lemma wk4Profile_eq_of_sim {R : SetRel M M} (hweak : isWeaklyTrans R) {val : K → Set M}
    {subf : Finset (ModalFormula K)} {c₁ c₂ : M} (h : wk4Sim R c₁ c₂) :
    wk4Profile R val subf c₁ = wk4Profile R val subf c₂ := by
  have hEq : wk4Sim R c₁ = wk4Sim R c₂ := funext fun z ↦
    propext ⟨wk4Sim_trans hweak (wk4Sim_symm h), wk4Sim_trans hweak h⟩
  funext t; dsimp only [wk4Profile]; rw [hEq]
private lemma exists_of_wk4Profile_ne_zero {R : SetRel M M} {val : K → Set M}
    {subf : Finset (ModalFormula K)} {c : M} {t : subf.powerset}
    (h : wk4Profile R val subf c t ≠ 0) : ∃ z : M, wk4Sim R c z ∧ wk4Thy R val subf z = t := by
  classical by_contra hno; exact h (by simp [wk4Profile, hno])
private lemma wk4Profile_self_ne_zero (R : SetRel M M) (val : K → Set M)
    (subf : Finset (ModalFormula K)) (x : M) :
    wk4Profile R val subf x (wk4Thy R val subf x) ≠ 0 := by
  classical
  have hex : ∃ z : M, wk4Sim R x z ∧ wk4Thy R val subf z = wk4Thy R val subf x :=
    ⟨x, Or.inl rfl, rfl⟩
  simp only [wk4Profile, hex, not_true_eq_false, ↓reduceIte]; split_ifs <;> decide
private lemma exists_rel_of_wk4Profile_eq_two {R : SetRel M M} (hweak : isWeaklyTrans R)
    {val : K → Set M} {subf : Finset (ModalFormula K)} {c : M} {t : subf.powerset}
    (h2 : wk4Profile R val subf c t = 2) :
    ∃ z₁ z₂ : M, wk4Sim R c z₁ ∧ wk4Sim R c z₂ ∧
      wk4Thy R val subf z₁ = t ∧ wk4Thy R val subf z₂ = t ∧ (z₁, z₂) ∈ R := by
  classical
  have hex := exists_of_wk4Profile_ne_zero (c := c) (t := t) (by rw [h2]; decide)
  have hnot1 : ¬ ∀ z₁ z₂ : M, wk4Sim R c z₁ → wk4Thy R val subf z₁ = t →
      wk4Sim R c z₂ → wk4Thy R val subf z₂ = t → z₁ = z₂ ∧ (z₁, z₁) ∉ R := fun hall ↦ by
    have h1 : wk4Profile R val subf c t = 1 := by dsimp only [wk4Profile]; split_ifs; simp_all
    exact absurd (h1.symm.trans h2) (by decide)
  push Not at hnot1; obtain ⟨z₁, z₂, hz₁c, hz₁t, hz₂c, hz₂t, hrel⟩ := hnot1
  exact ⟨z₁, z₂, hz₁c, hz₂c, hz₁t, hz₂t, (em (z₁ = z₂)).elim (fun hEq ↦ hEq ▸ hrel hEq)
    fun hNe ↦ ((wk4Sim_trans hweak (wk4Sim_symm hz₁c) hz₂c).resolve_left hNe).1⟩
private lemma wk4Profile_eq_two_of_rel {R : SetRel M M} {val : K → Set M}
    {subf : Finset (ModalFormula K)} {c z₁ z₂ : M} {t : subf.powerset}
    (hz₁c : wk4Sim R c z₁) (hz₂c : wk4Sim R c z₂) (hz₁t : wk4Thy R val subf z₁ = t)
    (hz₂t : wk4Thy R val subf z₂ = t) (hrel : (z₁, z₂) ∈ R) :
    wk4Profile R val subf c t = 2 := by
  classical
  have hex : ∃ z : M, wk4Sim R c z ∧ wk4Thy R val subf z = t := ⟨z₁, hz₁c, hz₁t⟩
  have hnot1 : ¬ ∀ u₁ u₂ : M, wk4Sim R c u₁ → wk4Thy R val subf u₁ = t →
      wk4Sim R c u₂ → wk4Thy R val subf u₂ = t → u₁ = u₂ ∧ (u₁, u₁) ∉ R := fun hall ↦ by
    obtain ⟨hEq, hnotR⟩ := hall z₁ z₂ hz₁c hz₁t hz₂c hz₂t; exact hnotR (hEq ▸ hrel)
  simp [wk4Profile, hex, hnot1]

private structure WK4World (R : SetRel M M) (val : K → Set M)
    (subf : Finset (ModalFormula K)) where
  sig : subf.powerset → Fin 3
  thy : subf.powerset
  idx : Fin 2
  exists_cluster : ∃ c : M, wk4Profile R val subf c = sig
  valid : (sig thy = 1 ∧ idx = 0) ∨ sig thy = 2
private lemma wk4World_sig_ne_zero {R : SetRel M M} {val : K → Set M}
    {subf : Finset (ModalFormula K)} (w : WK4World R val subf) : w.sig w.thy ≠ 0 :=
  w.valid.elim (fun ⟨h1, _⟩ ↦ by simp [h1]) fun h2 ↦ by simp [h2]
private lemma wk4World_ext {R : SetRel M M} {val : K → Set M} {subf : Finset (ModalFormula K)}
    {w₁ w₂ : WK4World R val subf} (hs : w₁.sig = w₂.sig) (ht : w₁.thy = w₂.thy)
    (hi : w₁.idx = w₂.idx) : w₁ = w₂ := by cases w₁; cases w₂; cases hs; cases ht; cases hi; rfl
private noncomputable def mkWK4World (R : SetRel M M) (val : K → Set M)
    (subf : Finset (ModalFormula K)) (x : M) : WK4World R val subf where
  sig := wk4Profile R val subf x
  thy := wk4Thy R val subf x
  idx := 0
  exists_cluster := ⟨x, rfl⟩
  valid := by
    have hne := wk4Profile_self_ne_zero R val subf x
    generalize wk4Profile R val subf x (wk4Thy R val subf x) = k at hne ⊢
    fin_cases k; exacts [absurd rfl hne, Or.inl ⟨rfl, rfl⟩, Or.inr rfl]
private def wk4Rel (R : SetRel M M) (val : K → Set M) (subf : Finset (ModalFormula K)) :
    SetRel (WK4World R val subf) (WK4World R val subf) :=
  {q | (q.1.sig ≠ q.2.sig ∧
      ∀ u₁ : subf.powerset, q.1.sig u₁ ≠ 0 → ∀ u₂ : subf.powerset, q.2.sig u₂ ≠ 0 →
        ∀ ψ : ModalFormula K, ψ.box ∈ subf → ψ.box ∈ u₁.1 → ψ ∈ u₂.1 ∧ ψ.box ∈ u₂.1) ∨
    (q.1.sig = q.2.sig ∧
      ((q.1.thy, q.1.idx) ≠ (q.2.thy, q.2.idx) ∨ q.1.sig q.1.thy = 2 ∨
        ∀ u₁ : subf.powerset, q.1.sig u₁ ≠ 0 → ∀ u₂ : subf.powerset, q.1.sig u₂ ≠ 0 →
          ∀ ψ : ModalFormula K, ψ.box ∈ subf → ψ.box ∈ u₁.1 → ψ ∈ u₂.1))}

end WK4ClusterFiltration

/-- Finite-frame Kripke completeness for $\mathsf{wK4}$: every formula unprovable in
$\mathsf{wK4}$ is falsified on a finite, nonempty, weakly transitive Kripke frame. -/
theorem exists_finite_kripke_countermodel_wK4 {φ : ModalFormula K}
    (hnot : ¬ ModalProvable .wK4 φ) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (R : SetRel W W),
      isWeaklyTrans R ∧ ¬ φ.ValidOnFrame R := by
  classical
  obtain ⟨M, _, R, hweak, hnotvalid⟩ := exists_kripke_countermodel_wK4 hnot
  obtain ⟨val, x₀, hx₀not⟩ : ∃ (val : K → Set M) (x₀ : M), ¬ φ.Satisfies R val x₀ := by
    by_contra! hall; exact hnotvalid (ModalFormula.validOnFrame_iff.mpr hall)
  let subf : Finset (ModalFormula K) := (subfClosureList φ).toFinset
  have hclosed : ModalFormula.IsSubformulaClosed {θ : ModalFormula K | θ ∈ subf} := by
    simpa only [subf, List.mem_toFinset] using isSubformulaClosed_subfClosureList φ
  let W0 := WK4World R val subf; let R0 := wk4Rel R val subf
  have hex_world (w : W0) : ∃ x : M, wk4Profile R val subf x = w.sig ∧
      wk4Thy R val subf x = w.thy := by
    obtain ⟨c, hc⟩ := w.exists_cluster
    obtain ⟨x, hcx, hxt⟩ := exists_of_wk4Profile_ne_zero (hc ▸ wk4World_sig_ne_zero w)
    exact ⟨x, (wk4Profile_eq_of_sim hweak hcx).symm.trans hc, hxt⟩
  have hweak0 : isWeaklyTrans R0 := fun w₁ w₂ w₃ h12 h23 ↦
    (em (w₁.sig = w₃.sig)).elim
      (fun hs13 ↦ (em (w₁ = w₃)).elim Or.inr fun hw13 ↦ Or.inl <| Or.inr
        ⟨hs13, Or.inl fun hp ↦ hw13 (wk4World_ext hs13 (Prod.mk.inj hp).1 (Prod.mk.inj hp).2)⟩)
      fun hs13 ↦ Or.inl <| Or.inl ⟨hs13, h12.elim
        (fun ⟨_, hrel12⟩ ↦ h23.elim
          (fun ⟨_, hrel23⟩ u₁ hu₁ u₃ hu₃ ψ hψs hψu₁ ↦
            hrel23 w₂.thy (wk4World_sig_ne_zero w₂) u₃ hu₃ ψ hψs
              (hrel12 u₁ hu₁ w₂.thy (wk4World_sig_ne_zero w₂) ψ hψs hψu₁).2)
          fun ⟨hs23, _⟩ ↦ by rwa [hs23] at hrel12)
        fun ⟨hs12, _⟩ ↦ h23.elim (fun ⟨_, hrel23⟩ ↦ by rwa [← hs12] at hrel23)
          fun ⟨hs23, _⟩ ↦ absurd (hs12.trans hs23) hs13⟩
  have hbox_fwd {w₁ w₂ : W0} (hrel : (w₁, w₂) ∈ R0) {ψ : ModalFormula K} (hψsub : ψ.box ∈ subf)
      (hψbox : ψ.box ∈ w₁.thy.1) : ψ ∈ w₂.thy.1 := by
    rcases hrel with ⟨_, hstrict⟩ | ⟨hs_eq, hintra_or⟩
    · exact (hstrict w₁.thy (wk4World_sig_ne_zero w₁) w₂.thy (wk4World_sig_ne_zero w₂)
        ψ hψsub hψbox).1
    · obtain ⟨c, hc⟩ := w₁.exists_cluster
      have hdiff (ht : w₁.thy ≠ w₂.thy) : ψ ∈ w₂.thy.1 := by
        obtain ⟨x₁, hx₁c, hx₁t⟩ := exists_of_wk4Profile_ne_zero (hc ▸ wk4World_sig_ne_zero w₁)
        obtain ⟨x₂, hx₂c, hx₂t⟩ :=
          exists_of_wk4Profile_ne_zero (hc ▸ hs_eq ▸ wk4World_sig_ne_zero w₂)
        have hx12R : (x₁, x₂) ∈ R := ((wk4Sim_trans hweak (wk4Sim_symm hx₁c) hx₂c).resolve_left
          fun hEq ↦ ht (hx₁t.symm.trans (hEq ▸ hx₂t))).1
        exact hx₂t ▸ (mem_wk4Thy_iff x₂ (hclosed.of_box hψsub)).mpr
          (ModalFormula.satisfies_box.mp ((mem_wk4Thy_iff x₁ hψsub).mp (hx₁t.symm ▸ hψbox)) x₂
            hx12R)
      have hfrom2 (h2 : w₁.sig w₁.thy = 2) (ht : w₁.thy = w₂.thy) : ψ ∈ w₂.thy.1 := by
        obtain ⟨x₁, x₂, _, _, hx₁t, hx₂t, hx12R⟩ :=
          exists_rel_of_wk4Profile_eq_two hweak (hc ▸ h2)
        exact ht ▸ hx₂t ▸ (mem_wk4Thy_iff x₂ (hclosed.of_box hψsub)).mpr
          (ModalFormula.satisfies_box.mp ((mem_wk4Thy_iff x₁ hψsub).mp (hx₁t.symm ▸ hψbox)) x₂
            hx12R)
      rcases hintra_or with hpair_ne | hsig2 | hintra
      · refine (em (w₁.thy = w₂.thy)).elim (fun ht ↦ hfrom2 ?_ ht) hdiff
        exact w₁.valid.elim (fun ⟨_, hi1⟩ ↦ w₂.valid.elim
          (fun ⟨_, hi2⟩ ↦ absurd (Prod.ext ht (hi1.trans hi2.symm)) hpair_ne)
          fun h2' ↦ by rwa [← hs_eq, ← ht] at h2') id
      · exact (em (w₁.thy = w₂.thy)).elim (hfrom2 hsig2) hdiff
      · exact hintra w₁.thy (wk4World_sig_ne_zero w₁) w₂.thy
          (hs_eq ▸ wk4World_sig_ne_zero w₂) ψ hψsub hψbox
  have hstep_R0 {w₁ : W0} {x y : M} (hxs : wk4Profile R val subf x = w₁.sig)
      (hxt : wk4Thy R val subf x = w₁.thy) (hxy : (x, y) ∈ R) :
      (w₁, mkWK4World R val subf y) ∈ R0 := by
    by_cases hsim : wk4Sim R x y
    · exact Or.inr ⟨hxs.symm.trans (wk4Profile_eq_of_sim hweak hsim),
        (em (w₁.thy = wk4Thy R val subf y)).elim
          (fun ht ↦ Or.inr <| Or.inl <| hxs ▸ wk4Profile_eq_two_of_rel (Or.inl rfl) hsim hxt
            ht.symm hxy)
          fun ht ↦ Or.inl fun hp ↦ ht (Prod.mk.inj hp).1⟩
    · have hrel_strict (u₁ : subf.powerset) (hu₁ : wk4Profile R val subf x u₁ ≠ 0)
          (u₂ : subf.powerset) (hu₂ : wk4Profile R val subf y u₂ ≠ 0)
          (θ : ModalFormula K) (hθsub : θ.box ∈ subf) (hθu₁ : θ.box ∈ u₁.1) :
          θ ∈ u₂.1 ∧ θ.box ∈ u₂.1 := by
        obtain ⟨x', hx'c, hx't⟩ := exists_of_wk4Profile_ne_zero hu₁
        obtain ⟨y', hy'c, hy't⟩ := exists_of_wk4Profile_ne_zero hu₂
        obtain ⟨hx'y', hy'x'_not⟩ := wk4Sim_strict hweak hxy hsim hx'c hy'c
        have hsat_x' := (mem_wk4Thy_iff x' hθsub).mp (hx't.symm ▸ hθu₁)
        exact ⟨hy't ▸ (mem_wk4Thy_iff y' (hclosed.of_box hθsub)).mpr
            (ModalFormula.satisfies_box.mp hsat_x' y' hx'y'),
          hy't ▸ (mem_wk4Thy_iff y' hθsub).mpr (ModalFormula.satisfies_box.mpr fun z hy'z ↦
            ModalFormula.satisfies_box.mp hsat_x' z
              ((hweak hx'y' hy'z).resolve_right fun hEq ↦ hy'x'_not (hEq ▸ hy'z)))⟩
      exact (em (w₁.sig = (mkWK4World R val subf y).sig)).elim
        (fun hs_eq ↦ Or.inr ⟨hs_eq, Or.inr <| Or.inr fun u₁ hu₁ u₂ hu₂ θ hθs hθu₁ ↦
          (hrel_strict u₁ (hxs ▸ hu₁) u₂ (by
            change (mkWK4World R val subf y).sig u₂ ≠ 0; rwa [← hs_eq]) θ hθs hθu₁).1⟩)
        fun hs_eq ↦ Or.inl ⟨hs_eq, fun u₁ hu₁ u₂ hu₂ θ hθs hθu₁ ↦
          hrel_strict u₁ (hxs ▸ hu₁) u₂ hu₂ θ hθs hθu₁⟩
  let V0 : K → Set W0 := fun k ↦ {w | .var k ∈ w.thy.1}
  have htruth : ∀ {ψ : ModalFormula K}, ψ ∈ subf → ∀ w : W0,
      ψ.Satisfies R0 V0 w ↔ ψ ∈ w.thy.1 := by
    intro ψ hψ; induction ψ with
    | var _ => exact fun _ ↦ Iff.rfl
    | top | bot => intro w; obtain ⟨x, _, hxt⟩ := hex_world w; simp [← hxt, mem_wk4Thy_iff x hψ]
    | and α β ihα ihβ =>
      intro w; obtain ⟨x, _, hxt⟩ := hex_world w
      rw [ModalFormula.satisfies_and, ihα (hclosed.and_left hψ) w, ihβ (hclosed.and_right hψ) w,
        ← hxt, mem_wk4Thy_iff x (hclosed.and_left hψ), mem_wk4Thy_iff x (hclosed.and_right hψ),
        mem_wk4Thy_iff x hψ, ModalFormula.satisfies_and]
    | or α β ihα ihβ =>
      intro w; obtain ⟨x, _, hxt⟩ := hex_world w
      rw [ModalFormula.satisfies_or, ihα (hclosed.or_left hψ) w, ihβ (hclosed.or_right hψ) w,
        ← hxt, mem_wk4Thy_iff x (hclosed.or_left hψ), mem_wk4Thy_iff x (hclosed.or_right hψ),
        mem_wk4Thy_iff x hψ, ModalFormula.satisfies_or]
    | neg α ihα =>
      intro w; obtain ⟨x, _, hxt⟩ := hex_world w
      rw [ModalFormula.satisfies_neg, ihα (hclosed.of_neg hψ) w, ← hxt,
        mem_wk4Thy_iff x (hclosed.of_neg hψ), mem_wk4Thy_iff x hψ, ModalFormula.satisfies_neg]
    | box α ihα =>
      intro w; have hα := hclosed.of_box hψ; rw [ModalFormula.satisfies_box]
      refine ⟨fun hsat ↦ by_contra fun hnotbox ↦ ?_,
        fun hbox u hwu ↦ (ihα hα u).mpr (hbox_fwd hwu hψ hbox)⟩
      obtain ⟨x, hxs, hxt⟩ := hex_world w
      have hnx : ¬ α.box.Satisfies R val x :=
        fun hs ↦ hnotbox (hxt ▸ (mem_wk4Thy_iff x hψ).mpr hs)
      rw [ModalFormula.satisfies_box] at hnx; push Not at hnx; obtain ⟨y, hxy, hny⟩ := hnx
      exact hny ((mem_wk4Thy_iff y hα).mp
        ((ihα hα (mkWK4World R val subf y)).mp (hsat _ (hstep_R0 hxs hxt hxy))))
    | dia α ihα =>
      intro w; obtain ⟨x, hxs, hxt⟩ := hex_world w; have hα := hclosed.of_dia hψ
      have hnb : α.neg.box ∈ subf :=
        List.mem_toFinset.mpr (neg_box_mem_subfClosureList_of_dia (List.mem_toFinset.mp hψ))
      rw [ModalFormula.satisfies_dia]
      refine ⟨fun ⟨u, hwu, hαu⟩ ↦ by_contra fun hnotdia ↦ ?_, fun hdia ↦ ?_⟩
      · have hnb_w : α.neg.box ∈ w.thy.1 := by
          rw [← hxt, mem_wk4Thy_iff x hnb, ModalFormula.satisfies_box]
          exact fun z hxz ↦ ModalFormula.satisfies_neg.mpr fun hαz ↦ hnotdia
            (hxt ▸ (mem_wk4Thy_iff x hψ).mpr (ModalFormula.satisfies_dia.mpr ⟨z, hxz, hαz⟩))
        obtain ⟨z, _, hzt⟩ := hex_world u
        exact ModalFormula.satisfies_neg.mp
          ((mem_wk4Thy_iff z (hclosed.of_box hnb)).mp (hzt.symm ▸ hbox_fwd hwu hnb hnb_w))
          ((mem_wk4Thy_iff z hα).mp (hzt.symm ▸ (ihα hα u).mp hαu))
      · obtain ⟨y, hxy, hαy⟩ :=
          ModalFormula.satisfies_dia.mp ((mem_wk4Thy_iff x hψ).mp (hxt.symm ▸ hdia))
        exact ⟨mkWK4World R val subf y, hstep_R0 hxs hxt hxy,
          (ihα hα (mkWK4World R val subf y)).mpr ((mem_wk4Thy_iff y hα).mpr hαy)⟩
  let _ : Fintype W0 := Fintype.ofInjective (fun w : W0 ↦ (w.sig, w.thy, w.idx)) fun a b h ↦
    wk4World_ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
      (Prod.mk.inj (Prod.mk.inj h).2).2
  let e : W0 ≃ Fin (Fintype.card W0) := Fintype.equivFin W0
  let R_fin : SetRel (Fin (Fintype.card W0)) (Fin (Fintype.card W0)) :=
    {p | (e.symm p.1, e.symm p.2) ∈ R0}
  have hfbm : R_fin.IsFrameBoundedMorphism R0 e.symm :=
    SetRel.isFrameBoundedMorphism_iff.mpr ⟨fun _ _ h ↦ h,
      fun _ u hiu ↦ ⟨e u, by simpa [R_fin] using hiu, e.symm_apply_apply u⟩⟩
  let w₀ := mkWK4World R val subf x₀
  refine ⟨Fin (Fintype.card W0), inferInstance, ⟨e w₀⟩, R_fin,
    fun _ _ _ hij hjk ↦ (hweak0 hij hjk).imp_right fun hEq ↦ e.symm.injective hEq,
    fun hvalid ↦ ?_⟩
  have hvalid0 : φ.ValidOnFrame R0 := hfbm.validOnFrame_of_surjective e.symm.surjective hvalid
  have hφ_subf : φ ∈ subf := List.mem_toFinset.mpr (self_mem_subfClosureList φ)
  exact hx₀not ((mem_wk4Thy_iff x₀ hφ_subf).mp
    ((htruth hφ_subf w₀).mp (ModalFormula.validOnFrame_iff.mp hvalid0 V0 w₀)))

/-- Every formula unprovable in $\mathsf{wK4}$ is falsified under $\Diamond_d$ on a finite
topological space in arbitrary universe `w`. -/
theorem exists_finite_space_countermodel_wK4_d {φ : ModalFormula K}
    (hnot : ¬ ModalProvable .wK4 φ) :
    ∃ (Y : Type w) (_ : TopologicalSpace Y) (_ : Finite Y),
      ¬ HaloValidOnSpace Y (fun ns ↦ exclD ns) φ := by
  classical
  obtain ⟨W, hfinW, _, R, hweak, hnotvalid⟩ := exists_finite_kripke_countermodel_wK4 hnot
  let _ : Fintype W := hfinW
  let Z := {p : W × Fin 2 // p.2 = 0 ∨ (p.1, p.1) ∈ R}
  let _ : Fintype Z := Subtype.fintype _
  let _ : Preorder Z :=
    { le := fun p q ↦ p = q ∨ (p.1.1, q.1.1) ∈ R, le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun p q r hpq hqr ↦ hpq.elim (fun e ↦ e ▸ hqr) fun hpqR ↦
        hqr.elim (fun e ↦ e ▸ Or.inr hpqR) fun hqrR ↦ (hweak hpqR hqrR).elim Or.inr fun hEq1 ↦
          (em (p = r)).elim Or.inl fun hpr ↦ Or.inr <| p.2.elim
            (fun hp0 ↦ r.2.elim (fun hr0 ↦ absurd
              (Subtype.ext (Prod.ext hEq1 (hp0.trans hr0.symm))) hpr) fun _ ↦ by rwa [hEq1])
            fun _ ↦ by rwa [← hEq1] }
  let Z' : Type w := ULift.{w, 0} Z
  let _ : Preorder Z' :=
    { le := fun p q ↦ p.down ≤ q.down, le_refl := fun _ ↦ le_rfl
      le_trans := fun _ _ _ hpq hqr ↦ le_trans hpq hqr }
  let _ : Finite Z' := Finite.of_injective ULift.down ULift.down_injective
  let _ : Finite (WithUpperSet Z') :=
    Finite.of_injective WithUpperSet.ofUpperSet WithUpperSet.ofUpperSet.injective
  let π : WithUpperSet Z' → W := fun x ↦ (WithUpperSet.ofUpperSet x).down.1.1
  have hderived : ∀ A : Set W,
      derivedSet (π ⁻¹' A) = π ⁻¹' {w : W | ∃ v ∈ A, (w, v) ∈ R} := by
    intro A; ext x; let p : Z := (WithUpperSet.ofUpperSet x).down
    rw [mem_derivedSet, accPt_iff_nhds, IsUpperSet.nhds_eq_principal_Ici]
    simp only [Filter.mem_principal, Set.mem_preimage, Set.mem_ofPred_eq]
    refine ⟨fun hacc ↦ ?_, fun ⟨v, hvA, hwv⟩ U hU ↦ ?_⟩
    · obtain ⟨y, ⟨hxy, hyA⟩, hyx⟩ := hacc (Set.Ici x) Set.Subset.rfl
      have hpq : p ≤ (WithUpperSet.ofUpperSet y).down := WithUpperSet.ofUpperSet_le_iff.mpr hxy
      exact ⟨π y, hyA, hpq.resolve_left fun hEq ↦
        hyx (WithUpperSet.ofUpperSet.injective (ULift.down_injective hEq.symm))⟩
    · have ⟨q, hqp_ne, hrel, hqA⟩ : ∃ q : Z, q ≠ p ∧ (p.1.1, q.1.1) ∈ R ∧ q.1.1 ∈ A := by
        by_cases hvw : v = p.1.1
        · subst hvw; refine ⟨⟨(p.1.1, if p.1.2 = 0 then 1 else 0), Or.inr hwv⟩, fun hEq ↦ ?_,
            hwv, hvA⟩
          have hi : (if p.1.2 = 0 then (1 : Fin 2) else 0) = p.1.2 :=
            (Prod.mk.inj (Subtype.mk.inj hEq)).2
          exact (em (p.1.2 = 0)).elim (fun hp0 ↦ by simp [hp0] at hi)
            fun hp0 ↦ hp0 (by simpa [hp0] using hi.symm)
        · exact ⟨⟨(v, 0), Or.inl rfl⟩, fun hEq ↦ hvw (Prod.mk.inj (Subtype.mk.inj hEq)).1,
            hwv, hvA⟩
      have hle : x ≤ WithUpperSet.toUpperSet (ULift.up q : Z') := by
        rw [← WithUpperSet.ofUpperSet_le_iff, WithUpperSet.ofUpperSet_toUpperSet]
        exact Or.inr hrel
      refine ⟨WithUpperSet.toUpperSet (ULift.up q : Z'), ⟨hU hle, ?_⟩, fun hEq ↦ hqp_ne (by
        simpa [p] using congrArg (ULift.down ∘ WithUpperSet.ofUpperSet) hEq)⟩
      change (WithUpperSet.ofUpperSet (WithUpperSet.toUpperSet (ULift.up q : Z'))).down.1.1 ∈ A
      simpa only [WithUpperSet.ofUpperSet_toUpperSet] using hqA
  refine ⟨WithUpperSet Z', inferInstance, inferInstance, fun hvalid ↦ hnotvalid <|
    ModalFormula.validOnFrame_iff.mpr fun val w₀ ↦ ?_⟩
  let ns := canonicalExtension (WithUpperSet Z')
  let M : TopModel K (WithUpperSet Z') := ⟨fun k ↦ π ⁻¹' val k⟩
  have hbridge (ψ : ModalFormula K) :
      haloTruthSet ns (exclD ns) M ψ = π ⁻¹' {w : W | ψ.Satisfies R val w} := by
    induction ψ with
    | var _ => rfl
    | top | bot => ext _; simp
    | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]; rfl
    | neg _ ih => simp [ih]; rfl
    | dia α ih =>
      rw [haloTruthSet_d_dia_eq_derivedSet, ih, hderived]; ext _
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, ModalFormula.satisfies_dia]
      exact ⟨fun ⟨v, hv, hwv⟩ ↦ ⟨v, hwv, hv⟩, fun ⟨v, hwv, hv⟩ ↦ ⟨v, hv, hwv⟩⟩
    | box α ih =>
      rw [haloTruthSet_d_box_eq_compl_derivedSet_compl, ih, ← Set.preimage_compl, hderived,
        ← Set.preimage_compl]; ext _
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
        ModalFormula.satisfies_box]
      exact ⟨fun h v hwv ↦ by_contra fun hnv ↦ h ⟨v, hnv, hwv⟩,
        fun h ⟨v, hnv, hwv⟩ ↦ hnv (h v hwv)⟩
  have hsat : WithUpperSet.toUpperSet (ULift.up ⟨(w₀, 0), Or.inl rfl⟩) ∈
      haloTruthSet ns (exclD ns) M φ :=
    hvalid ns M _
  rwa [hbridge φ] at hsat

/-- Esakia's completeness theorem: $\mathsf{wK4}$ is sound and complete for $\Diamond_d$ over all
topological spaces. -/
theorem modalProvable_wK4_iff_forall_space_valid_d {φ : ModalFormula K} :
    ModalProvable .wK4 φ ↔
      ∀ (Y : Type w) [TopologicalSpace Y], HaloValidOnSpace Y (fun ns ↦ exclD ns) φ :=
  ⟨fun hφ _ _ ↦ validOnSpace_d_of_modalProvable_wK4 hφ, fun hall ↦ by_contra fun hnot ↦
    let ⟨Y, tY, _, hn⟩ := exists_finite_space_countermodel_wK4_d.{u, w} hnot; hn (@hall Y tY)⟩

/-- Finite-space Esakia theorem: $\mathsf{wK4}$ is sound and complete for $\Diamond_d$ over all
finite topological spaces. -/
theorem modalProvable_wK4_iff_forall_finite_space_valid_d {φ : ModalFormula K} :
    ModalProvable .wK4 φ ↔
      ∀ (Y : Type w) [TopologicalSpace Y] [Finite Y],
        HaloValidOnSpace Y (fun ns ↦ exclD ns) φ :=
  ⟨fun hφ _ _ _ ↦ validOnSpace_d_of_modalProvable_wK4 hφ, fun hall ↦ by_contra fun hnot ↦
    let ⟨Y, tY, hf, hn⟩ := exists_finite_space_countermodel_wK4_d.{u, w} hnot; hn (@hall Y tY hf)⟩

end EsakiaCompletenessWK4

end Papers.arxiv_2606_31885
