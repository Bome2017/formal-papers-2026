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

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Semibiorthogonal
public import Mathlib.SetTheory.Ordinal.FixedPointApproximants
public import Mathlib.Topology.Perfect
public import Papers.arxiv_2606_31885.HaloSemantics

/-!
# The Purely Nonstandard Operator, $\omega$-Accumulation, and $\omega$-Cantor–Bendixson

Formalizes Section 6 through Subsection 6.2 (and the scatteredness comparison in Section 6.3) of
Yoàv Montacute, *Halo Semantics for Modal Logic* (`arXiv:2606.31885`), under standard Lean axioms:
- Basic modal validities of $\Diamond_{\mathrm{ns}}$, comparison with $\Diamond_c$ and
  $\Diamond_d$, and refutation of Axiom $\mathsf{T}$ on $\mathbb{R}$.
- Equivalence of ${}^*S \setminus \mathrm{range}(\mathrm{std}) \neq \emptyset$ with $|S| \ge
  \aleph_0$, and characterization of $\Diamond_{\mathrm{ns}}$ via the $\omega$-accumulation
  operator $\omega(A)$.
- Validity of Axiom $\mathsf{K}$, coincidence of $\Diamond_{\mathrm{ns}}$ and $\Diamond_d$ on
  $T_1$ spaces, degeneracy on finite spaces, failure of the finite model property, Kripke
  non-representability of $\omega$, and bimodal characterization of $T_1$ spaces.
- $\omega$-perfect sets, $\omega$-scattered spaces, closedness of $\omega(A)$ on all spaces, and
  the $\omega$-Cantor–Bendixson decomposition theorem via transfinite iterates of $\omega$.

## Main declarations

- `haloValidInModel_ns_neg_dia_bot`, `haloValidInModel_ns_dia_or`,
  `haloValidInModel_ns_dia_imp_of_imp`, `multiHaloValidInModel_diaNs_imp_diaC`,
  `multiHaloValidInModel_diaNs_imp_diaD`, `not_haloValidOnSpace_real_axiomT_ns`.
- `omegaAcc`, `star_sdiff_range_std_nonempty_iff_infinite`, `haloDiamond_exclNs_eq_omegaAcc`,
  `haloSatisfies_ns_dia_iff_mem_omegaAcc`, `omegaTruthSet`,
  `haloTruthSet_exclNs_eq_omegaTruthSet`.
- `validOnSpace_ns_axiomK`, `omegaAcc_eq_derivedSet_of_t1Space`, `haloDiamond_ns_eq_d_of_t1Space`,
  `haloTruthSet_ns_eq_d_of_t1Space`, `validOnSpace_ns_axiomFour_of_t1Space`,
  `haloTruthSet_ns_dia_eq_empty_of_finite`, `exists_valid_finite_spaces_not_valid_real_ns`,
  `not_exists_kripkeRel_omegaAcc`, `forall_closure_eq_self_union_omegaAcc_iff_t1Space`,
  `forall_multiHaloValidOnSpace_diaC_biimp_or_diaNs_iff_t1Space`.
- `IsOmegaPerfect`, `IsOmegaScattered`, `isOmegaPerfect_iff_perfect_of_t1Space`,
  `isOmegaScattered_of_isScatteredSpace`, `isOmegaScattered_iff_isScatteredSpace_of_t1Space`,
  `exists_isOmegaScattered_not_isScatteredSpace`, `isClosed_omegaAcc`, `iteratedOmegaAcc`,
  `omegaPerfectKernel`, `exists_ordinal_iteratedOmegaAcc_eq_omegaPerfectKernel`,
  `isOmegaPerfect_omegaPerfectKernel`, `isOmegaScattered_compl_omegaPerfectKernel`,
  `isOmegaScattered_iff_omegaPerfectKernel_eq_empty`.

## Source correspondence

- `main.tex` (Section 6, `\label{prop:nsbasic}`,
  `\label{prop:nsrefl}`, `\label{keyprop}`, `\label{thm:omegaacc}`): basic validities, Axiom
  $\mathsf{T}$ countermodel on $\mathbb{R}$, and $\omega$-accumulation characterization.
- `main.tex` (Section 6.2, `\label{lem:nsK}`,
  `\label{thm:coincide}`, `\label{cor:T1axioms}`, `\label{thm:degenerate}`, `\label{cor:nofmp}`,
  `\label{prop:nonKripke}`, `\label{prop:T1char}`, `\label{def:omegaperf}`,
  `\label{lem:omegaclosed}`, `\label{thm:omegaCB}`, and Section 6.3 line 1033): modal/topological
  properties of $\Diamond_{\mathrm{ns}}$, $\omega$-scatteredness, and $\omega$-Cantor–Bendixson.
-/

public section

open Cardinal Filter Set Topology

namespace Papers.arxiv_2606_31885

universe u w

section BasicValiditiesAndReflexivity

private lemma exclNs_eq {X : Type w} (ns : NonstandardExtension X) (x : X) :
    exclNs ns x = Set.range ns.std := rfl
private lemma exclD_eq {X : Type w} (ns : NonstandardExtension X) (x : X) :
    exclD ns x = {ns.std x} := rfl
private lemma exclC_eq {X : Type w} (ns : NonstandardExtension X) (x : X) :
    exclC ns x = ∅ := rfl

variable {K : Type u} {X : Type w} [TopologicalSpace X]

private lemma mem_haloDiamond_iff {ns : NonstandardExtension X} {E : X → Set ns.StarX}
    {A : Set X} {x : X} : x ∈ haloDiamond ns E A ↔ (ns.halo x ∩ (ns.star A \ E x)).Nonempty :=
  Iff.rfl
private lemma haloTruthSet_and_eq (ns : NonstandardExtension X) (E : X → Set ns.StarX)
    (M : TopModel K X) (α β : ModalFormula K) :
    haloTruthSet ns E M (α.and β) = haloTruthSet ns E M α ∩ haloTruthSet ns E M β := rfl
private lemma haloTruthSet_or_eq (ns : NonstandardExtension X) (E : X → Set ns.StarX)
    (M : TopModel K X) (α β : ModalFormula K) :
    haloTruthSet ns E M (α.or β) = haloTruthSet ns E M α ∪ haloTruthSet ns E M β := rfl
private lemma haloTruthSet_neg_eq (ns : NonstandardExtension X) (E : X → Set ns.StarX)
    (M : TopModel K X) (α : ModalFormula K) :
    haloTruthSet ns E M α.neg = (haloTruthSet ns E M α)ᶜ := rfl
private lemma haloTruthSet_dia_eq (ns : NonstandardExtension X) (E : X → Set ns.StarX)
    (M : TopModel K X) (α : ModalFormula K) :
    haloTruthSet ns E M α.dia = haloDiamond ns E (haloTruthSet ns E M α) := rfl
private lemma haloTruthSet_var_eq (ns : NonstandardExtension X) (E : X → Set ns.StarX)
    (M : TopModel K X) (k : K) : haloTruthSet ns E M (.var k) = M.val k := rfl

private lemma mem_haloTruthSet_imp {ns : NonstandardExtension X} {E : X → Set ns.StarX}
    {M : TopModel K X} {x : X} {α β : ModalFormula K} :
    x ∈ haloTruthSet ns E M (α.imp β) ↔
      (x ∈ haloTruthSet ns E M α → x ∈ haloTruthSet ns E M β) := by
  rw [ModalFormula.imp_def, haloTruthSet_or_eq, haloTruthSet_neg_eq, Set.mem_union,
    Set.mem_compl_iff]; tauto

private lemma multiHaloSatisfies_imp_iff {ns : NonstandardExtension X} {M : TopModel K X}
    {x : X} {α β : MultiHaloFormula K} :
    MultiHaloSatisfies ns M x (α.imp β) ↔
      (x ∈ multiHaloTruthSet ns M α → x ∈ multiHaloTruthSet ns M β) := by
  change x ∈ (multiHaloTruthSet ns M α)ᶜ ∪ multiHaloTruthSet ns M β ↔ _
  rw [Set.mem_union, Set.mem_compl_iff]; tauto

private lemma multiHaloSatisfies_biimp_iff {ns : NonstandardExtension X} {M : TopModel K X}
    {x : X} {α β : MultiHaloFormula K} :
    MultiHaloSatisfies ns M x (α.biimp β) ↔
      (x ∈ multiHaloTruthSet ns M α ↔ x ∈ multiHaloTruthSet ns M β) := by
  change MultiHaloSatisfies ns M x (α.imp β) ∧ MultiHaloSatisfies ns M x (β.imp α) ↔ _
  rw [multiHaloSatisfies_imp_iff, multiHaloSatisfies_imp_iff, ← iff_def]

/-- Set-level additivity $\Diamond_{\mathrm{ns}}(A \cup B) = \Diamond_{\mathrm{ns}}(A) \cup
\Diamond_{\mathrm{ns}}(B)$. -/
theorem haloDiamond_exclNs_union (ns : NonstandardExtension X) (A B : Set X) :
    haloDiamond ns (exclNs ns) (A ∪ B) =
      haloDiamond ns (exclNs ns) A ∪ haloDiamond ns (exclNs ns) B := by
  ext x
  simp only [Set.mem_union, mem_haloDiamond_iff, ns.star_union, Set.union_sdiff_distrib,
    Set.inter_union_distrib_left, Set.union_nonempty]

/-- Set-level monotonicity of $\Diamond_{\mathrm{ns}}$. -/
theorem haloDiamond_exclNs_mono {ns : NonstandardExtension X} {A B : Set X} (h : A ⊆ B) :
    haloDiamond ns (exclNs ns) A ⊆ haloDiamond ns (exclNs ns) B :=
  fun _ ⟨y, hyHalo, hyStar, hyExcl⟩ ↦ ⟨y, hyHalo, ns.star_mono h hyStar, hyExcl⟩

/-- Preservation of falsity $\models \neg \Diamond_{\mathrm{ns}} \bot$ in every topological
model. -/
theorem haloValidInModel_ns_neg_dia_bot (ns : NonstandardExtension X) (M : TopModel K X) :
    HaloValidInModel ns (exclNs ns) M (.neg (.dia .bot)) := by
  rintro x ⟨_, _, hyStar, _⟩; simp at hyStar

/-- Additivity over disjunction $\models \Diamond_{\mathrm{ns}}(\varphi \lor \psi) \leftrightarrow
(\Diamond_{\mathrm{ns}} \varphi \lor \Diamond_{\mathrm{ns}} \psi)$ in every topological model. -/
theorem haloValidInModel_ns_dia_or (ns : NonstandardExtension X) (M : TopModel K X)
    (φ ψ : ModalFormula K) :
    HaloValidInModel ns (exclNs ns) M (biimp (φ.or ψ).dia (φ.dia.or ψ.dia)) := by
  intro x
  have hEq := haloDiamond_exclNs_union ns (haloTruthSet ns (exclNs ns) M φ)
    (haloTruthSet ns (exclNs ns) M ψ)
  simp only [haloSatisfies_iff, biimp_def, haloTruthSet_and_eq, Set.mem_inter_iff,
    mem_haloTruthSet_imp, haloTruthSet_dia_eq, haloTruthSet_or_eq, Set.mem_union]
  rw [hEq, Set.mem_union]; tauto

/-- Monotonicity rule: if $\mathcal{M} \models \varphi \to \psi$, then
$\mathcal{M} \models \Diamond_{\mathrm{ns}} \varphi \to \Diamond_{\mathrm{ns}} \psi$. -/
theorem haloValidInModel_ns_dia_imp_of_imp {ns : NonstandardExtension X} {M : TopModel K X}
    {φ ψ : ModalFormula K} (h : HaloValidInModel ns (exclNs ns) M (φ.imp ψ)) :
    HaloValidInModel ns (exclNs ns) M (φ.dia.imp ψ.dia) := fun _ ↦ by
  rw [haloSatisfies_iff, mem_haloTruthSet_imp, haloTruthSet_dia_eq, haloTruthSet_dia_eq]
  exact fun hx ↦ haloDiamond_exclNs_mono (fun y hy ↦ (mem_haloTruthSet_imp.mp (h y)) hy) hx

/-- Multimodal validity $\models \Diamond_{\mathrm{ns}} \varphi \to \Diamond_c \varphi$. -/
theorem multiHaloValidInModel_diaNs_imp_diaC (ns : NonstandardExtension X) (M : TopModel K X)
    (φ : MultiHaloFormula K) :
    MultiHaloValidInModel ns M ((MultiHaloFormula.diaNs φ).imp (.diaC φ)) := fun _ ↦
  multiHaloSatisfies_imp_iff.mpr fun hx ↦
    haloDiamond_d_subset_c ns _ (haloDiamond_ns_subset_d ns _ hx)

/-- Multimodal validity $\models \Diamond_{\mathrm{ns}} \varphi \to \Diamond_d \varphi$. -/
theorem multiHaloValidInModel_diaNs_imp_diaD (ns : NonstandardExtension X) (M : TopModel K X)
    (φ : MultiHaloFormula K) :
    MultiHaloValidInModel ns M ((MultiHaloFormula.diaNs φ).imp (.diaD φ)) := fun _ ↦
  multiHaloSatisfies_imp_iff.mpr fun hx ↦ haloDiamond_ns_subset_d ns _ hx

/-- Dual diamond form of Axiom $\mathsf{T}$ ($p \to \Diamond_{\mathrm{ns}} p$) fails on
$\mathbb{R}$, witnessed at $0$ under $\nu(p) = \{0\}$. -/
theorem not_haloValidOnSpace_real_dia_axiomT_ns :
    ¬ HaloValidOnSpace ℝ (fun ns ↦ exclNs ns) ((ModalFormula.var ()).imp (.dia (.var ()))) := by
  intro hvalid; let ns := canonicalExtension ℝ
  obtain ⟨y, _, hyStar, hyNotStd⟩ := (mem_haloTruthSet_imp.mp (hvalid ns ⟨fun _ ↦ {0}⟩ 0)) rfl
  rw [haloTruthSet_var_eq, ns.star_singleton, Set.mem_singleton_iff] at hyStar
  exact hyNotStd ⟨0, hyStar.symm⟩

/-- Box form of Axiom $\mathsf{T}$ ($\Box_{\mathrm{ns}} p \to p$) fails on $\mathbb{R}$, witnessed
at $0$ under $\nu(p) = \mathbb{R} \setminus \{0\}$. -/
theorem not_haloValidOnSpace_real_axiomT_ns :
    ¬ HaloValidOnSpace ℝ (fun ns ↦ exclNs ns) ((ModalFormula.var ()).box.imp (.var ())) := by
  intro hvalid; let ns := canonicalExtension ℝ; let M : TopModel Unit ℝ := ⟨fun _ ↦ {0}ᶜ⟩
  refine (mem_haloTruthSet_imp.mp (hvalid ns M 0)) (fun y _ hyNotStd ↦ ?_) rfl
  simp only [haloTruthSet_var_eq, M, ns.star_compl, ns.star_singleton, Set.mem_compl_iff,
    Set.mem_singleton_iff]
  rintro rfl; exact hyNotStd ⟨0, rfl⟩

end BasicValiditiesAndReflexivity

section OmegaAccumulation

/-- The $\omega$-accumulation operator $\omega(A)$ of points every open neighborhood of which
intersects $A$ in an infinite set. -/
def omegaAcc {X : Type w} [TopologicalSpace X] (A : Set X) : Set X :=
  {x : X | ∀ U : Set X, IsOpen U → x ∈ U → (U ∩ A).Infinite}

/-- Definitional expansion of `omegaAcc`. -/
lemma omegaAcc_def {X : Type w} [TopologicalSpace X] (A : Set X) :
    omegaAcc A = {x : X | ∀ U : Set X, IsOpen U → x ∈ U → (U ∩ A).Infinite} := by
  ext x; exact Iff.rfl

/-- Pointwise membership characterization of `omegaAcc A`. -/
@[simp, grind =] theorem mem_omegaAcc_iff {X : Type w} [TopologicalSpace X] {A : Set X} {x : X} :
    x ∈ omegaAcc A ↔ ∀ U : Set X, IsOpen U → x ∈ U → (U ∩ A).Infinite := Iff.rfl

/-- Monotonicity of `omegaAcc` with respect to set inclusion. -/
theorem omegaAcc_mono {X : Type w} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B) :
    omegaAcc A ⊆ omegaAcc B :=
  fun _ hx U hU hxU ↦ (hx U hU hxU).mono (Set.inter_subset_inter_right U h)

/-- The $\omega$-accumulation set of a finite set is empty. -/
theorem omegaAcc_of_finite {X : Type w} [TopologicalSpace X] {A : Set X} (hA : A.Finite) :
    omegaAcc A = ∅ := by
  ext x; simp only [mem_omegaAcc_iff, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨Set.univ, isOpen_univ, Set.mem_univ x, by rw [Set.univ_inter]; exact hA.not_infinite⟩

/-- The $\omega$-accumulation set of the empty set is empty. -/
@[simp] theorem omegaAcc_empty {X : Type w} [TopologicalSpace X] : omegaAcc (∅ : Set X) = ∅ :=
  omegaAcc_of_finite Set.finite_empty

/-- Finite additivity of `omegaAcc`: $\omega(A \cup B) = \omega(A) \cup \omega(B)$. -/
theorem omegaAcc_union {X : Type w} [TopologicalSpace X] (A B : Set X) :
    omegaAcc (A ∪ B) = omegaAcc A ∪ omegaAcc B := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (Set.union_subset (omegaAcc_mono Set.subset_union_left)
      (omegaAcc_mono Set.subset_union_right))
  by_contra hnot
  rcases not_or.mp (Set.mem_union _ _ _ |>.not.mp hnot) with ⟨hnotA, hnotB⟩
  simp only [mem_omegaAcc_iff, not_forall, Set.not_infinite] at hnotA hnotB
  obtain ⟨U₁, hU₁, hxU₁, hfin₁⟩ := hnotA; obtain ⟨U₂, hU₂, hxU₂, hfin₂⟩ := hnotB
  have hsub : (U₁ ∩ U₂) ∩ (A ∪ B) ⊆ (U₁ ∩ A) ∪ (U₂ ∩ B) := fun y ⟨⟨hy₁, hy₂⟩, hAB⟩ ↦
    hAB.elim (fun hyA ↦ Or.inl ⟨hy₁, hyA⟩) (fun hyB ↦ Or.inr ⟨hy₂, hyB⟩)
  exact ((hfin₁.union hfin₂).subset hsub).not_infinite (hx (U₁ ∩ U₂) (hU₁.inter hU₂) ⟨hxU₁, hxU₂⟩)

/-- Every $\omega$-accumulation point of $A$ is a Cantor limit point (`derivedSet A`). -/
theorem omegaAcc_subset_derivedSet {X : Type w} [TopologicalSpace X] (A : Set X) :
    omegaAcc A ⊆ derivedSet A := fun x hx ↦ by
  rw [mem_derivedSet, accPt_iff_nhds]; intro U hU
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
  obtain ⟨y, hyVA, hyx⟩ := ((hx V hVopen hxV).sdiff (Set.finite_singleton x)).nonempty
  exact ⟨y, ⟨hVU hyVA.1, hyVA.2⟩, Set.mem_singleton_iff.not.mp hyx⟩

/-- Every $\omega$-accumulation point of $A$ belongs to `closure A`. -/
theorem omegaAcc_subset_closure {X : Type w} [TopologicalSpace X] (A : Set X) :
    omegaAcc A ⊆ closure A :=
  (omegaAcc_subset_derivedSet A).trans (derivedSet_subset_closure A)

/-- For any subset $S \subseteq X$ and polysaturated nonstandard extension `ns`,
${}^*S \setminus \mathrm{range}(\mathrm{std})$ is nonempty if and only if $S$ is infinite. -/
theorem star_sdiff_range_std_nonempty_iff_infinite {X : Type w} (ns : NonstandardExtension X)
    (S : Set X) : (ns.star S \ Set.range ns.std).Nonempty ↔ S.Infinite := by
  classical
  constructor
  · rintro ⟨y, hyStar, hyNotStd⟩; by_contra hnotInf
    have hfin : S.Finite := Set.not_infinite.mp hnotInf
    rw [← hfin.coe_toFinset, ns.star_finset] at hyStar; obtain ⟨x, _, rfl⟩ := hyStar
    exact hyNotStd ⟨x, rfl⟩
  · intro hInf
    let ι := {F : Finset X // (F : Set X) ⊆ S}
    have hfip : ∀ Φ : Finset ι,
        (⋂ F ∈ Φ, (ns.star S \ (ns.std '' (F.1 : Set X)))).Nonempty := fun Φ ↦ by
      let G : Finset X := Φ.biUnion Subtype.val
      obtain ⟨w, hwS, hwNotG⟩ := (hInf.sdiff G.finite_toSet).nonempty
      refine ⟨ns.std w, Set.mem_iInter₂.mpr fun F hFΦ ↦ ⟨(ns.std_mem_star_iff w S).mpr hwS, ?_⟩⟩
      rintro ⟨z, hzF, hzw⟩
      exact hwNotG
        (ns.std_injective hzw ▸ Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨F, hFΦ, hzF⟩))
    obtain ⟨y, hy⟩ := ns.saturation_star_sdiff (fun F : ι ↦ (S, F.1))
      (fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).2) (fun _ : ι ↦ S) Subtype.val hfip
    rw [ns.star_sdiff_range_std_eq]
    have hyEmpty := Set.mem_iInter.mp hy ⟨∅, by simp⟩
    simp only [Finset.coe_empty, Set.image_empty, Set.sdiff_empty] at hyEmpty
    refine ⟨y, hyEmpty, fun ⟨s, hsS, hsEq⟩ ↦ ?_⟩
    subst hsEq
    have hys := Set.mem_iInter.mp hy ⟨{s}, by simp [hsS]⟩
    exact hys.2 ⟨s, Finset.mem_coe.mpr (Finset.mem_singleton_self s), rfl⟩

variable {K : Type u} {X : Type w} [TopologicalSpace X]

/-- Set-level characterization $\Diamond_{\mathrm{ns}}(A) = \omega(A)$ for all $A \subseteq X$. -/
theorem haloDiamond_exclNs_eq_omegaAcc (ns : NonstandardExtension X) (A : Set X) :
    haloDiamond ns (exclNs ns) A = omegaAcc A := by
  classical
  ext x
  simp only [mem_haloDiamond_iff, exclNs_eq, mem_omegaAcc_iff]
  constructor
  · rintro ⟨y, hyHalo, hyStarA, hyNotStd⟩ U hU hxU
    refine (star_sdiff_range_std_nonempty_iff_infinite ns (U ∩ A)).mp ⟨y, ?_, hyNotStd⟩
    rw [ns.star_inter]; exact ⟨(ns.mem_halo_iff.mp hyHalo) U hU hxU, hyStarA⟩
  · intro hx
    let ι := {U : Set X // IsOpen U ∧ x ∈ U} × Finset X
    have hfip : ∀ F : Finset ι,
        (⋂ p ∈ F, (ns.star (p.1.1 ∩ A) \ (ns.std '' (p.2 : Set X)))).Nonempty := fun F ↦ by
      let W : Set X := ⋂ p ∈ F, p.1.1
      let G : Finset X := F.biUnion Prod.snd
      have hWopen : IsOpen W := isOpen_biInter_finset fun p _ ↦ p.1.2.1
      have hxW : x ∈ W := Set.mem_iInter₂.mpr fun p _ ↦ p.1.2.2
      obtain ⟨w, ⟨hwW, hwA⟩, hwNotG⟩ := ((hx W hWopen hxW).sdiff G.finite_toSet).nonempty
      refine ⟨ns.std w, Set.mem_iInter₂.mpr fun p hpF ↦
        ⟨(ns.std_mem_star_iff w (p.1.1 ∩ A)).mpr ⟨Set.mem_iInter₂.mp hwW p hpF, hwA⟩, ?_⟩⟩
      rintro ⟨z, hzp, hzw⟩
      exact hwNotG
        (ns.std_injective hzw ▸ Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p, hpF, hzp⟩))
    obtain ⟨y, hy⟩ := ns.saturation_star_sdiff (fun p : ι ↦ (p.1.1, p.2))
      (fun _ _ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2)
      (fun p : ι ↦ p.1.1 ∩ A) Prod.snd hfip
    refine ⟨y, ns.mem_halo_iff.mpr fun U hU hxU ↦ ?_, ?_, ?_⟩
    · have hyU := Set.mem_iInter.mp hy (⟨U, hU, hxU⟩, ∅)
      simp only [Finset.coe_empty, Set.image_empty, Set.sdiff_empty, ns.star_inter] at hyU
      exact hyU.1
    · simpa using Set.mem_iInter.mp hy (⟨Set.univ, isOpen_univ, Set.mem_univ x⟩, ∅)
    · rintro ⟨a, rfl⟩
      have hya := Set.mem_iInter.mp hy (⟨Set.univ, isOpen_univ, Set.mem_univ x⟩, {a})
      exact hya.2 ⟨a, Finset.mem_coe.mpr (Finset.mem_singleton_self a), rfl⟩

/-- Pointwise $\omega$-accumulation characterization of purely nonstandard modal satisfaction. -/
theorem haloSatisfies_ns_dia_iff_mem_omegaAcc (ns : NonstandardExtension X) (M : TopModel K X)
    (x : X) (φ : ModalFormula K) :
    HaloSatisfies ns (exclNs ns) M x φ.dia ↔ x ∈ omegaAcc (haloTruthSet ns (exclNs ns) M φ) := by
  rw [haloSatisfies_iff, haloTruthSet_dia_eq, haloDiamond_exclNs_eq_omegaAcc]

/-- Classical topological semantic extension $\llbracket \varphi \rrbracket_\omega^{\mathcal{M}}$
interpreting $\Diamond$ via `omegaAcc` and $\Box$ via its De Morgan dual. -/
def omegaTruthSet (M : TopModel K X) : ModalFormula K → Set X
  | .var k => M.val k | .top => Set.univ | .bot => ∅
  | .and φ ψ => omegaTruthSet M φ ∩ omegaTruthSet M ψ
  | .or φ ψ => omegaTruthSet M φ ∪ omegaTruthSet M ψ
  | .neg φ => (omegaTruthSet M φ)ᶜ
  | .box φ => (omegaAcc (omegaTruthSet M φ)ᶜ)ᶜ
  | .dia φ => omegaAcc (omegaTruthSet M φ)

/-- Propositional variable clause for `omegaTruthSet`. -/
@[simp] theorem omegaTruthSet_var (M : TopModel K X) (k : K) :
    omegaTruthSet M (.var k) = M.val k := by ext; exact Iff.rfl

/-- Verum clause for `omegaTruthSet`. -/
@[simp] theorem omegaTruthSet_top (M : TopModel K X) :
    omegaTruthSet M (.top : ModalFormula K) = Set.univ := by ext; exact Iff.rfl

/-- Falsum clause for `omegaTruthSet`. -/
@[simp] theorem omegaTruthSet_bot (M : TopModel K X) :
    omegaTruthSet M (.bot : ModalFormula K) = ∅ := by ext; exact Iff.rfl

/-- Conjunction clause for `omegaTruthSet`. -/
@[simp] theorem omegaTruthSet_and (M : TopModel K X) (φ ψ : ModalFormula K) :
    omegaTruthSet M (φ.and ψ) = omegaTruthSet M φ ∩ omegaTruthSet M ψ := by ext; exact Iff.rfl

/-- Disjunction clause for `omegaTruthSet`. -/
@[simp] theorem omegaTruthSet_or (M : TopModel K X) (φ ψ : ModalFormula K) :
    omegaTruthSet M (φ.or ψ) = omegaTruthSet M φ ∪ omegaTruthSet M ψ := by ext; exact Iff.rfl

/-- Negation clause for `omegaTruthSet`. -/
@[simp] theorem omegaTruthSet_neg (M : TopModel K X) (φ : ModalFormula K) :
    omegaTruthSet M φ.neg = (omegaTruthSet M φ)ᶜ := by ext; exact Iff.rfl

/-- Box clause for `omegaTruthSet`. -/
@[simp] theorem omegaTruthSet_box (M : TopModel K X) (φ : ModalFormula K) :
    omegaTruthSet M φ.box = (omegaAcc (omegaTruthSet M φ)ᶜ)ᶜ := by ext; exact Iff.rfl

/-- Diamond clause for `omegaTruthSet`. -/
@[simp] theorem omegaTruthSet_dia (M : TopModel K X) (φ : ModalFormula K) :
    omegaTruthSet M φ.dia = omegaAcc (omegaTruthSet M φ) := by ext; exact Iff.rfl

/-- Material implication clause for `omegaTruthSet`. -/
@[simp] theorem omegaTruthSet_imp (M : TopModel K X) (φ ψ : ModalFormula K) :
    omegaTruthSet M (φ.imp ψ) = (omegaTruthSet M φ)ᶜ ∪ omegaTruthSet M ψ := by
  rw [ModalFormula.imp_def, omegaTruthSet_or, omegaTruthSet_neg]

/-- Full inductive equivalence between purely nonstandard halo truth sets and classical
$\omega$-accumulation truth sets for every polysaturated nonstandard extension `ns`. -/
theorem haloTruthSet_exclNs_eq_omegaTruthSet (ns : NonstandardExtension X) (M : TopModel K X)
    (φ : ModalFormula K) : haloTruthSet ns (exclNs ns) M φ = omegaTruthSet M φ := by
  induction φ with
  | var _ | top | bot => rfl
  | and _ _ ihα ihβ | or _ _ ihα ihβ => simp [ihα, ihβ]
  | neg _ ihα => simp [ihα]
  | box _ ihα => rw [haloTruthSet_box_eq_neg_dia_neg]; simp [haloDiamond_exclNs_eq_omegaAcc, ihα]
  | dia _ ihα => simp [haloDiamond_exclNs_eq_omegaAcc, ihα]

end OmegaAccumulation

section NonstandardProperties

variable {K : Type u} {X : Type w} [TopologicalSpace X]

/-- Axiom $\mathsf{K}$ ($\Box(\varphi \to \psi) \to (\Box \varphi \to \Box \psi)$) is valid for
$\Diamond_{\mathrm{ns}}$ on all topological spaces. -/
theorem validOnSpace_ns_axiomK (φ ψ : ModalFormula K) :
    HaloValidOnSpace X (fun ns ↦ exclNs ns) ((φ.imp ψ).box.imp (φ.box.imp ψ.box)) := by
  intro ns M x
  have htaut : HaloValidInModel ns (exclNs ns) M (ψ.neg.imp (φ.neg.or (φ.imp ψ).neg)) := fun y ↦
    haloValid_of_isPropTautology ns (exclNs ns) M (fun v hv ↦ by
      simp only [boolVal_imp hv, hv.2.2.2.1, hv.2.2.2.2]; cases v φ <;> cases v ψ <;> rfl) y
  have hmono := mem_haloTruthSet_imp.mp
    (haloSatisfies_iff.mp (haloValidInModel_ns_dia_imp_of_imp htaut x))
  have hor := haloSatisfies_iff.mp (haloValidInModel_ns_dia_or ns M φ.neg (φ.imp ψ).neg x)
  rw [haloSatisfies_iff, mem_haloTruthSet_imp, mem_haloTruthSet_imp]
  intro h1 h2
  rw [haloTruthSet_box_eq_neg_dia_neg] at h1 h2 ⊢
  simp only [biimp_def, haloTruthSet_and_eq, haloTruthSet_or_eq, haloTruthSet_neg_eq,
    haloTruthSet_dia_eq, Set.mem_inter_iff, mem_haloTruthSet_imp, Set.mem_union,
    Set.mem_compl_iff] at hmono hor h1 h2 ⊢
  tauto

/-- On any $T_1$ topological space, $\omega(A) = d(A)$ for every $A \subseteq X$. -/
theorem omegaAcc_eq_derivedSet_of_t1Space [T1Space X] (A : Set X) :
    omegaAcc A = derivedSet A := by
  classical
  refine Set.Subset.antisymm (omegaAcc_subset_derivedSet A) fun x hx U hU hxU ↦ ?_
  by_contra hnotInf
  have hfin : ((U ∩ A) \ {x}).Finite := (Set.not_infinite.mp hnotInf).sdiff
  let F : Finset X := hfin.toFinset
  let W : Set X := U ∩ (F : Set X)ᶜ
  have hWopen : IsOpen W := hU.inter F.finite_toSet.isClosed.isOpen_compl
  have hxW : x ∈ W := ⟨hxU, by rw [hfin.coe_toFinset]; exact fun h ↦ h.2 rfl⟩
  rw [mem_derivedSet, accPt_iff_nhds] at hx
  obtain ⟨y, ⟨hyW, hyA⟩, hyx⟩ := hx W (hWopen.mem_nhds hxW)
  exact hyW.2 (hfin.coe_toFinset ▸ ⟨⟨hyW.1, hyA⟩, hyx⟩)

/-- Direct halo proof that $\Diamond_{\mathrm{ns}}(A) = \Diamond_d(A)$ on $T_1$ spaces using
$\mu(x) \cap \mathrm{range}(\mathrm{std}) = \{\mathrm{std}(x)\}$. -/
theorem haloDiamond_ns_eq_d_of_t1Space [T1Space X] (ns : NonstandardExtension X) (A : Set X) :
    haloDiamond ns (exclNs ns) A = haloDiamond ns (exclD ns) A := by
  ext x
  have hT1 := (ns.t1Space_iff_forall_halo_inter_range_std_eq.mp inferInstance) x
  have hEq : ns.halo x ∩ (ns.star A \ exclNs ns x) = ns.halo x ∩ (ns.star A \ exclD ns x) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_sdiff, exclNs_eq, exclD_eq, Set.mem_singleton_iff]
    refine and_congr_right fun hyHalo ↦ and_congr_right fun _ ↦ not_congr
      ⟨fun hyStd ↦ ?_, fun h ↦ h ▸ ⟨x, rfl⟩⟩
    have hyMem : y ∈ ns.halo x ∩ Set.range ns.std := ⟨hyHalo, hyStd⟩
    rwa [hT1, Set.mem_singleton_iff] at hyMem
  simp only [mem_haloDiamond_iff, hEq]

/-- Multimodal coincidence $\llbracket \Diamond_{\mathrm{ns}} \varphi \rrbracket =
\llbracket \Diamond_d \varphi \rrbracket$ on $T_1$ spaces. -/
theorem multiHaloTruthSet_diaNs_eq_diaD_of_t1Space [T1Space X] (ns : NonstandardExtension X)
    (M : TopModel K X) (φ : MultiHaloFormula K) :
    multiHaloTruthSet ns M (.diaNs φ) = multiHaloTruthSet ns M (.diaD φ) :=
  haloDiamond_ns_eq_d_of_t1Space ns (multiHaloTruthSet ns M φ)

/-- Unimodal coincidence $\llbracket \varphi \rrbracket_{\mathrm{ns}} =
\llbracket \varphi \rrbracket_d$ on $T_1$ spaces for every model and formula. -/
theorem haloTruthSet_ns_eq_d_of_t1Space [T1Space X] (ns : NonstandardExtension X)
    (M : TopModel K X) (φ : ModalFormula K) :
    haloTruthSet ns (exclNs ns) M φ = haloTruthSet ns (exclD ns) M φ := by
  induction φ with
  | var _ | top | bot => rfl
  | and _ _ ihα ihβ | or _ _ ihα ihβ => simp [ihα, ihβ]
  | neg _ ihα => simp [ihα]
  | box _ ihα =>
    rw [haloTruthSet_box_eq_neg_dia_neg, haloTruthSet_box_eq_neg_dia_neg]
    simp [ihα, haloDiamond_ns_eq_d_of_t1Space]
  | dia _ ihα => simp [ihα, haloDiamond_ns_eq_d_of_t1Space]

/-- On $T_1$ spaces, $\Diamond_{\mathrm{ns}}$ satisfies Axiom $\mathsf{4}$
($\Box \varphi \to \Box \Box \varphi$) via collapse to $\Diamond_d$. -/
theorem validOnSpace_ns_axiomFour_of_t1Space [T1Space X] (φ : ModalFormula K) :
    HaloValidOnSpace X (fun ns ↦ exclNs ns) (φ.box.imp φ.box.box) := by
  intro ns M x
  have hBoxD : ∀ ψ : ModalFormula K,
      haloTruthSet ns (exclD ns) M ψ.box = (derivedSet (haloTruthSet ns (exclD ns) M ψ)ᶜ)ᶜ := by
    intro ψ; rw [haloTruthSet_box_eq_neg_dia_neg]; ext y
    simp [ns.mem_derivedSet_iff_halo_inter_star_sdiff_nonempty, mem_haloDiamond_iff, exclD_eq]
  rw [haloSatisfies_iff, mem_haloTruthSet_imp, haloTruthSet_ns_eq_d_of_t1Space,
    haloTruthSet_ns_eq_d_of_t1Space, hBoxD, hBoxD, hBoxD, compl_compl]
  exact fun hx ↦ Set.compl_subset_compl.mpr
    ((isClosed_iff_derivedSet_subset _).mp (isClosed_derivedSet _)) hx

/-- On any finite topological space, $\Diamond_{\mathrm{ns}}(A) = \emptyset$. -/
theorem haloDiamond_exclNs_eq_empty_of_finite [Finite X] (ns : NonstandardExtension X)
    (A : Set X) : haloDiamond ns (exclNs ns) A = ∅ := by
  ext x; simp only [mem_haloDiamond_iff, exclNs_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨y, _, hyStar, hyNotStd⟩
  exact (Set.toFinite A).not_infinite
    ((star_sdiff_range_std_nonempty_iff_infinite ns A).mp ⟨y, hyStar, hyNotStd⟩)

/-- On any finite topological space, $\llbracket \Diamond_{\mathrm{ns}} \varphi \rrbracket =
\emptyset$ for every model and formula. -/
theorem haloTruthSet_ns_dia_eq_empty_of_finite [Finite X] (ns : NonstandardExtension X)
    (M : TopModel K X) (φ : ModalFormula K) : haloTruthSet ns (exclNs ns) M φ.dia = ∅ :=
  haloDiamond_exclNs_eq_empty_of_finite ns (haloTruthSet ns (exclNs ns) M φ)

/-- Failure of the finite model property for $\Diamond_{\mathrm{ns}}$: $\neg \Diamond \top$ is
valid on all finite topological spaces but refuted on $\mathbb{R}$. -/
theorem exists_valid_finite_spaces_not_valid_real_ns :
    ∃ φ : ModalFormula K,
      (∀ (Y : Type w) [TopologicalSpace Y] [Finite Y],
        HaloValidOnSpace Y (fun ns ↦ exclNs ns) φ) ∧
      ¬ HaloValidOnSpace ℝ (fun ns ↦ exclNs ns) φ := by
  refine ⟨(ModalFormula.top : ModalFormula K).dia.neg, fun Y _ _ ns M y ↦ ?_, fun hvalid ↦ ?_⟩
  · simp [haloDiamond_exclNs_eq_empty_of_finite]
  · let ns := canonicalExtension ℝ
    let M : TopModel K ℝ := ⟨fun _ ↦ ∅⟩
    apply (haloSatisfies_iff.mp (hvalid ns M 0) :
      (0 : ℝ) ∉ haloTruthSet ns (exclNs ns) M (.dia .top))
    rw [haloTruthSet_exclNs_eq_omegaTruthSet, omegaTruthSet_dia, omegaTruthSet_top,
      mem_omegaAcc_iff]
    intro U hU h0U
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
    let f : ℕ → ℝ := fun n ↦ ε / ((n : ℝ) + 2)
    have hfinj : Function.Injective f := fun m n hmn ↦ by
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have heq := mul_left_cancel₀ hε.ne' ((div_eq_div_iff hm.ne' hn.ne').mp hmn)
      exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
    refine (Set.infinite_range_of_injective hfinj).mono ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨hball ?_, Set.mem_univ _⟩
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact div_lt_self hε hn2

/-- Kripke non-representability of $\omega$: if $\omega$ is nontrivial on $X$, no `SetRel`
accessibility relation represents `omegaAcc` as Kripke possibility. -/
theorem not_exists_kripkeRel_omegaAcc (h : ∃ (x : X) (A : Set X), x ∈ omegaAcc A) :
    ¬ ∃ R : SetRel X X, ∀ (B : Set X) (y : X),
      y ∈ omegaAcc B ↔ (R.succ y ∩ B).Nonempty := by
  rintro ⟨R, hR⟩
  obtain ⟨x, A, hxA⟩ := h
  obtain ⟨y₀, hy₀R, _⟩ := (hR A x).mp hxA
  have hxSingle : x ∈ omegaAcc ({y₀} : Set X) := (hR {y₀} x).mpr ⟨y₀, hy₀R, rfl⟩
  rw [omegaAcc_of_finite (Set.finite_singleton y₀)] at hxSingle
  exact Set.notMem_empty x hxSingle

/-- Binary-predicate form of Kripke non-representability of `omegaAcc`. -/
theorem not_exists_rel_omegaAcc (h : ∃ (x : X) (A : Set X), x ∈ omegaAcc A) :
    ¬ ∃ R : X → X → Prop, ∀ (B : Set X) (y : X), y ∈ omegaAcc B ↔ ∃ z ∈ B, R y z := by
  rintro ⟨R, hR⟩
  refine not_exists_kripkeRel_omegaAcc h ⟨{p : X × X | R p.1 p.2}, fun B y ↦ ?_⟩
  rw [hR B y]; exact ⟨fun ⟨z, hzB, hyz⟩ ↦ ⟨z, hyz, hzB⟩, fun ⟨z, hyz, hzB⟩ ↦ ⟨z, hzB, hyz⟩⟩

/-- Every non-isolated point $x$ in a $T_1$ space belongs to $\omega(X \setminus \{x\})$. -/
theorem mem_omegaAcc_compl_singleton_of_not_isOpen_singleton [T1Space X] {x : X}
    (hx : ¬ IsOpen ({x} : Set X)) : x ∈ omegaAcc ({x}ᶜ : Set X) := by
  rw [omegaAcc_eq_derivedSet_of_t1Space, mem_derivedSet, accPt_iff_nhds]
  intro U hU; by_contra hno; push Not at hno
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
  have hVeq : V = {x} := Set.Subset.antisymm
    (fun y hyV ↦ Set.mem_singleton_iff.mpr (by_contra fun hyx ↦ hyx (hno y ⟨hVU hyV, hyx⟩)))
    (Set.singleton_subset_iff.mpr hxV)
  exact hx (hVeq ▸ hVopen)

/-- On every non-discrete $T_1$ topological space, `omegaAcc` is not Kripke-representable. -/
theorem not_exists_kripkeRel_omegaAcc_of_t1Space_not_discrete [T1Space X]
    (hnd : ¬ DiscreteTopology X) :
    ¬ ∃ R : SetRel X X, ∀ (B : Set X) (y : X), y ∈ omegaAcc B ↔ (R.succ y ∩ B).Nonempty := by
  have hex : ∃ x : X, ¬ IsOpen ({x} : Set X) := by
    by_contra hall; push Not at hall
    exact hnd (discreteTopology_iff_nhds.mpr fun x ↦ le_antisymm
      (fun s hs ↦ Filter.mem_of_superset ((hall x).mem_nhds rfl)
        (Set.singleton_subset_iff.mpr (mem_pure.mp hs))) (pure_le_nhds x))
  obtain ⟨x, hx⟩ := hex
  exact not_exists_kripkeRel_omegaAcc ⟨x, {x}ᶜ,
    mem_omegaAcc_compl_singleton_of_not_isOpen_singleton hx⟩

/-- Set-level characterization of $T_1$ spaces via $\mathrm{cl}(A) = A \cup \omega(A)$. -/
theorem forall_closure_eq_self_union_omegaAcc_iff_t1Space :
    (∀ A : Set X, closure A = A ∪ omegaAcc A) ↔ T1Space X := by
  refine ⟨fun h ↦ ⟨fun a ↦ closure_eq_iff_isClosed.mp ?_⟩, fun _ A ↦ ?_⟩
  · rw [h {a}, omegaAcc_of_finite (Set.finite_singleton a), Set.union_empty]
  · rw [closure_eq_self_union_derivedSet, omegaAcc_eq_derivedSet_of_t1Space]

private lemma haloDiamond_exclC_eq_closure (ns : NonstandardExtension X) (A : Set X) :
    haloDiamond ns (exclC ns) A = closure A := by
  ext x; simp only [mem_haloDiamond_iff, exclC_eq, Set.sdiff_empty,
    ns.mem_closure_iff_halo_inter_star_nonempty]

/-- On every $T_1$ space, $\Diamond_c \varphi \leftrightarrow \varphi \lor
\Diamond_{\mathrm{ns}} \varphi$ is valid. -/
theorem multiHaloValidOnSpace_diaC_biimp_or_diaNs_of_t1Space [T1Space X]
    (φ : MultiHaloFormula K) :
    MultiHaloValidOnSpace X ((MultiHaloFormula.diaC φ).biimp (φ.or (.diaNs φ))) := fun ns M _ ↦ by
  rw [multiHaloSatisfies_biimp_iff]
  have hEq : multiHaloTruthSet ns M (.diaC φ) = multiHaloTruthSet ns M (φ.or (.diaNs φ)) := by
    simp [haloDiamond_exclC_eq_closure, haloDiamond_exclNs_eq_omegaAcc,
      closure_eq_self_union_derivedSet, omegaAcc_eq_derivedSet_of_t1Space]
  rw [hEq]

/-- Bimodal characterization of $T_1$ spaces: $\Diamond_c \varphi \leftrightarrow
\varphi \lor \Diamond_{\mathrm{ns}} \varphi$ holds for all formulas iff $(X, \tau)$ is $T_1$. -/
theorem forall_multiHaloValidOnSpace_diaC_biimp_or_diaNs_iff_t1Space [Nonempty K] :
    (∀ φ : MultiHaloFormula K,
      MultiHaloValidOnSpace X ((MultiHaloFormula.diaC φ).biimp (φ.or (.diaNs φ)))) ↔
      T1Space X := by
  refine ⟨fun hvalid ↦ ?_, fun _ φ ↦ multiHaloValidOnSpace_diaC_biimp_or_diaNs_of_t1Space φ⟩
  obtain ⟨k₀⟩ := ‹Nonempty K›
  let ns := canonicalExtension X
  refine ⟨fun a ↦ closure_subset_iff_isClosed.mp fun b hb ↦ ?_⟩
  let M : TopModel K X := ⟨fun _ ↦ {a}⟩
  have hbDiaC : b ∈ multiHaloTruthSet ns M (.diaC (.var k₀)) := by
    simpa [M, haloDiamond_exclC_eq_closure] using hb
  have hbOr := (multiHaloSatisfies_biimp_iff.mp (hvalid (.var k₀) ns M b)).mp hbDiaC
  simpa [M, haloDiamond_exclNs_eq_omegaAcc,
    omegaAcc_of_finite (Set.finite_singleton a)] using hbOr

/-- On all topological spaces, $\Diamond_c \varphi \leftrightarrow \varphi \lor
\Diamond_d \varphi$ is valid. -/
theorem multiHaloValidOnSpace_diaC_biimp_or_diaD (φ : MultiHaloFormula K) :
    MultiHaloValidOnSpace X ((MultiHaloFormula.diaC φ).biimp (φ.or (.diaD φ))) := fun ns M _ ↦ by
  rw [multiHaloSatisfies_biimp_iff]
  have hDiamondD : haloDiamond ns (exclD ns) (multiHaloTruthSet ns M φ) =
      derivedSet (multiHaloTruthSet ns M φ) := by
    ext y; exact (ns.mem_derivedSet_iff_halo_inter_star_sdiff_nonempty _ y).symm
  have hEq : multiHaloTruthSet ns M (.diaC φ) = multiHaloTruthSet ns M (φ.or (.diaD φ)) := by
    simp [haloDiamond_exclC_eq_closure, hDiamondD, closure_eq_self_union_derivedSet]
  rw [hEq]

end NonstandardProperties

section OmegaPerfectAndCantorBendixson

variable {X : Type w} [TopologicalSpace X]

/-- Without any separation hypothesis, $\omega(A)$ is closed for every subset $A \subseteq X$. -/
theorem isClosed_omegaAcc (A : Set X) : IsClosed (omegaAcc A) :=
  closure_subset_iff_isClosed.mp fun _ hx U hU hxU ↦
    let ⟨_, hyU, hyOmega⟩ := mem_closure_iff.mp hx U hU hxU
    hyOmega U hU hyU

/-- A subset $P \subseteq X$ is $\omega$-perfect if it is closed and $P \subseteq \omega(P)$. -/
def IsOmegaPerfect (P : Set X) : Prop :=
  IsClosed P ∧ P ⊆ omegaAcc P

/-- Definitional expansion of `IsOmegaPerfect`. -/
lemma isOmegaPerfect_def (P : Set X) :
    IsOmegaPerfect P = (IsClosed P ∧ P ⊆ omegaAcc P) := propext Iff.rfl

/-- Unfolding characterization of `IsOmegaPerfect`. -/
@[simp, grind =]
theorem isOmegaPerfect_iff {P : Set X} :
    IsOmegaPerfect P ↔ IsClosed P ∧ P ⊆ omegaAcc P := Iff.rfl

/-- Because $\omega(P)$ is always closed, $P$ is $\omega$-perfect iff $\omega(P) = P$. -/
theorem isOmegaPerfect_iff_omegaAcc_eq {P : Set X} :
    IsOmegaPerfect P ↔ omegaAcc P = P :=
  ⟨fun ⟨hcl, hsub⟩ ↦ Set.Subset.antisymm ((omegaAcc_subset_closure P).trans hcl.closure_eq.subset)
    hsub, fun hEq ↦ ⟨hEq ▸ isClosed_omegaAcc P, hEq.symm.subset⟩⟩

variable (X) in
/-- A topological space $(X, \tau)$ is $\omega$-scattered if it contains no nonempty
$\omega$-perfect subset. -/
def IsOmegaScattered : Prop := ∀ P : Set X, IsOmegaPerfect P → P = ∅

variable (X) in
/-- Definitional expansion of `IsOmegaScattered`. -/
lemma isOmegaScattered_def :
    IsOmegaScattered X = ∀ P : Set X, IsOmegaPerfect P → P = ∅ := propext Iff.rfl

/-- Characterization of `IsOmegaScattered X` via nonexistence of nonempty $\omega$-perfect
subsets. -/
theorem isOmegaScattered_iff_not_exists_nonempty :
    IsOmegaScattered X ↔ ¬ ∃ P : Set X, IsOmegaPerfect P ∧ P.Nonempty := by
  rw [isOmegaScattered_def]
  exact ⟨fun h ⟨P, hP, hne⟩ ↦ Set.not_nonempty_empty (h P hP ▸ hne),
    fun h P hP ↦ by_contra fun hne ↦ h ⟨P, hP, Set.nonempty_iff_ne_empty.mpr hne⟩⟩

/-- Every finite topological space is $\omega$-scattered. -/
theorem isOmegaScattered_of_finite [Finite X] : IsOmegaScattered X :=
  fun P hP ↦ Set.eq_empty_of_subset hP.2 (omegaAcc_of_finite (Set.toFinite P))

/-- On $T_1$ spaces, $\omega$-perfect subsets coincide with `Perfect` subsets. -/
theorem isOmegaPerfect_iff_perfect_of_t1Space [T1Space X] {P : Set X} :
    IsOmegaPerfect P ↔ Perfect P := by
  rw [isOmegaPerfect_iff, omegaAcc_eq_derivedSet_of_t1Space, ← preperfect_iff_subset_derivedSet]
  exact ⟨fun ⟨hcl, hacc⟩ ↦ ⟨hcl, hacc⟩, fun h ↦ ⟨h.closed, h.acc⟩⟩

/-- Every scattered topological space (`TopologicalSpace.IsScatteredSpace`) is $\omega$-scattered,
with no separation assumptions required. -/
theorem isOmegaScattered_of_isScatteredSpace (h : TopologicalSpace.IsScatteredSpace X) :
    IsOmegaScattered X := by
  rw [isOmegaScattered_iff_not_exists_nonempty]
  rintro ⟨P, hP, hne⟩
  obtain ⟨x, hxP, U, hUopen, hUP⟩ := (TopologicalSpace.isScatteredSpace_iff.mp h) P hne
  have hxU : x ∈ U := (hUP ▸ Set.mem_singleton x : x ∈ U ∩ P).1
  have hInf : (U ∩ P).Infinite := hP.2 hxP U hUopen hxU
  rw [hUP] at hInf
  exact (Set.finite_singleton x).not_infinite hInf

/-- On $T_1$ spaces, $\omega$-scatteredness coincides with `TopologicalSpace.IsScatteredSpace`. -/
theorem isOmegaScattered_iff_isScatteredSpace_of_t1Space [T1Space X] :
    IsOmegaScattered X ↔ TopologicalSpace.IsScatteredSpace X := by
  refine ⟨fun hω ↦ TopologicalSpace.isScatteredSpace_iff.mpr fun s hs ↦ ?_,
    isOmegaScattered_of_isScatteredSpace⟩
  by_contra hno
  push Not at hno
  have hpre : Preperfect s := preperfect_iff_nhds.mpr fun x hxs V hV ↦ by
    obtain ⟨U, hUV, hUopen, hxU⟩ := mem_nhds_iff.mp hV
    have hex : ∃ y ∈ U ∩ s, y ≠ x := by
      by_contra hall
      push Not at hall
      exact hno x hxs U hUopen (Set.Subset.antisymm
        (fun y hy ↦ Set.mem_singleton_iff.mpr (hall y hy))
        (Set.singleton_subset_iff.mpr ⟨hxU, hxs⟩))
    obtain ⟨y, ⟨hyU, hys⟩, hyx⟩ := hex
    exact ⟨y, ⟨hUV hyU, hys⟩, hyx⟩
  have hperf : IsOmegaPerfect (closure s) :=
    isOmegaPerfect_iff_perfect_of_t1Space.mpr hpre.perfect_closure
  exact Set.not_nonempty_empty (hω (closure s) hperf ▸ hs.mono subset_closure)

/-- Converse failure without $T_1$: `Fin 2` with the indiscrete topology `⊤` is $\omega$-scattered
yet not scattered. -/
theorem exists_isOmegaScattered_not_isScatteredSpace :
    ∃ (Y : Type) (_ : TopologicalSpace Y),
      IsOmegaScattered Y ∧ ¬ TopologicalSpace.IsScatteredSpace Y := by
  refine ⟨Fin 2, ⊤, @isOmegaScattered_of_finite (Fin 2) ⊤ inferInstance, ?_⟩
  refine @TopologicalSpace.not_isScatteredSpace_of_perfect_nonempty (Fin 2) ⊤ inferInstance
    fun x hxOpen ↦ ?_
  rcases (TopologicalSpace.isOpen_top_iff {x}).mp hxOpen with hEmpty | hUniv
  · exact Set.singleton_ne_empty x hEmpty
  · have h0 : (0 : Fin 2) = x := Set.mem_singleton_iff.mp (hUniv ▸ Set.mem_univ 0)
    have h1 : (1 : Fin 2) = x := Set.mem_singleton_iff.mp (hUniv ▸ Set.mem_univ 1)
    exact Fin.zero_ne_one (h0.trans h1.symm)

/-- Transfinite iterates $\omega^\alpha$ of `omegaAcc` starting at $\omega^0 = Y$, with
$\omega^{\alpha+1} = \omega(\omega^\alpha)$ and $\omega^\lambda = \bigcap_{\alpha < \lambda}
\omega^\alpha$ at limit ordinals. -/
noncomputable def iteratedOmegaAcc (Y : Type u) [TopologicalSpace Y] : Ordinal.{u} → Set Y :=
  OrdinalApprox.gfpApprox ⟨omegaAcc, fun _ _ ↦ omegaAcc_mono⟩ Set.univ

/-- Zero stage $\omega^0 = Y$ of `iteratedOmegaAcc`. -/
@[simp] theorem iteratedOmegaAcc_zero (Y : Type u) [TopologicalSpace Y] :
    iteratedOmegaAcc Y 0 = Set.univ :=
  OrdinalApprox.gfpApprox_zero ⟨omegaAcc, fun _ _ ↦ omegaAcc_mono⟩

/-- Successor stage $\omega^{\alpha+1} = \omega(\omega^\alpha)$ of `iteratedOmegaAcc`. -/
@[simp] theorem iteratedOmegaAcc_succ (Y : Type u) [TopologicalSpace Y] (α : Ordinal.{u}) :
    iteratedOmegaAcc Y (α + 1) = omegaAcc (iteratedOmegaAcc Y α) :=
  OrdinalApprox.gfpApprox_add_one ⟨omegaAcc, fun _ _ ↦ omegaAcc_mono⟩ (Set.subset_univ _) α

/-- Limit stage $\omega^\lambda = \bigcap_{\alpha < \lambda} \omega^\alpha$ of
`iteratedOmegaAcc`. -/
theorem iteratedOmegaAcc_limit (Y : Type u) [TopologicalSpace Y] {o : Ordinal.{u}}
    (ho : Order.IsSuccLimit o) :
    iteratedOmegaAcc Y o = ⋂ α : Set.Iio o, iteratedOmegaAcc Y α.1 :=
  OrdinalApprox.gfpApprox_of_isSuccLimit ⟨omegaAcc, fun _ _ ↦ omegaAcc_mono⟩ ho

/-- Every transfinite iterate $\omega^\alpha$ is closed. -/
theorem isClosed_iteratedOmegaAcc (Y : Type u) [TopologicalSpace Y] (α : Ordinal.{u}) :
    IsClosed (iteratedOmegaAcc Y α) := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [iteratedOmegaAcc_zero]; exact isClosed_univ
  | add_one _ _ => rw [iteratedOmegaAcc_succ]; exact isClosed_omegaAcc _
  | limit _ ho ih => rw [iteratedOmegaAcc_limit Y ho]; exact isClosed_iInter fun β ↦ ih β.1 β.2

/-- The transfinite sequence $\alpha \mapsto \omega^\alpha$ is antitone. -/
theorem antitone_iteratedOmegaAcc (Y : Type u) [TopologicalSpace Y] :
    Antitone (iteratedOmegaAcc Y) :=
  OrdinalApprox.gfpApprox_anti_right ⟨omegaAcc, fun _ _ ↦ omegaAcc_mono⟩

/-- Every $\omega$-perfect $Q \subseteq Y$ is contained in every iterate $\omega^\alpha$. -/
theorem subset_iteratedOmegaAcc_of_isOmegaPerfect {Y : Type u} [TopologicalSpace Y]
    {Q : Set Y} (hQ : IsOmegaPerfect Q) (α : Ordinal.{u}) : Q ⊆ iteratedOmegaAcc Y α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [iteratedOmegaAcc_zero]; exact Set.subset_univ Q
  | add_one _ ih => rw [iteratedOmegaAcc_succ]; exact hQ.2.trans (omegaAcc_mono ih)
  | limit _ ho ih => rw [iteratedOmegaAcc_limit Y ho]; exact Set.subset_iInter fun β ↦ ih β.1 β.2

/-- The transfinite $\omega$-accumulation sequence stabilizes at some ordinal $\gamma$. -/
theorem exists_ordinal_iteratedOmegaAcc_eq (Y : Type u) [TopologicalSpace Y] :
    ∃ γ : Ordinal.{u}, omegaAcc (iteratedOmegaAcc Y γ) = iteratedOmegaAcc Y γ :=
  ⟨(Order.succ #(Set Y)).ord, OrdinalApprox.gfpApprox_ord_mem_fixedPoint
    ⟨omegaAcc, fun _ _ ↦ omegaAcc_mono⟩ (Set.subset_univ _)⟩

variable (X) in
/-- The $\omega$-perfect kernel $P_\omega$, defined as the union of all $\omega$-perfect subsets
of $X$. -/
def omegaPerfectKernel : Set X := ⋃₀ {P : Set X | IsOmegaPerfect P}

variable (X) in
/-- Definitional expansion of `omegaPerfectKernel`. -/
lemma omegaPerfectKernel_def :
    omegaPerfectKernel X = ⋃₀ {P : Set X | IsOmegaPerfect P} := by ext; exact Iff.rfl

/-- Maximality of `omegaPerfectKernel`: every $\omega$-perfect set is contained in $P_\omega$. -/
theorem subset_omegaPerfectKernel {Q : Set X} (hQ : IsOmegaPerfect Q) :
    Q ⊆ omegaPerfectKernel X := Set.subset_sUnion_of_mem hQ

/-- At a stabilizing ordinal $\gamma$, $\omega^\gamma = P_\omega$ and
$\omega(\omega^\gamma) = \omega^\gamma$. -/
theorem exists_ordinal_iteratedOmegaAcc_eq_omegaPerfectKernel (Y : Type u) [TopologicalSpace Y] :
    ∃ γ : Ordinal.{u}, iteratedOmegaAcc Y γ = omegaPerfectKernel Y ∧
      omegaAcc (iteratedOmegaAcc Y γ) = iteratedOmegaAcc Y γ := by
  obtain ⟨γ, hγ⟩ := exists_ordinal_iteratedOmegaAcc_eq Y
  refine ⟨γ, Set.Subset.antisymm
    (subset_omegaPerfectKernel (isOmegaPerfect_iff_omegaAcc_eq.mpr hγ))
    (Set.sUnion_subset fun _ hQ ↦ subset_iteratedOmegaAcc_of_isOmegaPerfect hQ γ), hγ⟩

/-- The $\omega$-perfect kernel $P_\omega$ is closed. -/
theorem isClosed_omegaPerfectKernel : IsClosed (omegaPerfectKernel X) :=
  let ⟨γ, hγEq, _⟩ := exists_ordinal_iteratedOmegaAcc_eq_omegaPerfectKernel X
  hγEq ▸ isClosed_iteratedOmegaAcc X γ

/-- Fixed-point equation $\omega(P_\omega) = P_\omega$ for the $\omega$-perfect kernel. -/
theorem omegaAcc_omegaPerfectKernel : omegaAcc (omegaPerfectKernel X) = omegaPerfectKernel X :=
  let ⟨_, hγEq, hγFix⟩ := exists_ordinal_iteratedOmegaAcc_eq_omegaPerfectKernel X
  hγEq ▸ hγFix

/-- The $\omega$-perfect kernel $P_\omega$ is itself $\omega$-perfect, hence the largest
$\omega$-perfect subset of $X$. -/
theorem isOmegaPerfect_omegaPerfectKernel : IsOmegaPerfect (omegaPerfectKernel X) :=
  isOmegaPerfect_iff_omegaAcc_eq.mpr omegaAcc_omegaPerfectKernel

/-- The complement $X \setminus P_\omega$ of the $\omega$-perfect kernel is open. -/
theorem isOpen_compl_omegaPerfectKernel : IsOpen (omegaPerfectKernel X)ᶜ :=
  isClosed_omegaPerfectKernel.isOpen_compl

/-- The open complement $X \setminus P_\omega$, equipped with the subspace topology, is
$\omega$-scattered. -/
theorem isOmegaScattered_compl_omegaPerfectKernel :
    IsOmegaScattered ↥((omegaPerfectKernel X)ᶜ) := by
  intro P hP
  let P' : Set X := Subtype.val '' P
  have hP'sub : P' ⊆ omegaAcc P' := by
    rintro _ ⟨p, hpP, rfl⟩ U hU hpU
    refine ((hP.2 hpP _ (isOpen_induced hU) hpU).image Subtype.val_injective.injOn).mono ?_
    rintro _ ⟨q, ⟨hqU, hqP⟩, rfl⟩; exact ⟨hqU, ⟨q, hqP, rfl⟩⟩
  have hInKernel : P' ⊆ omegaPerfectKernel X :=
    hP'sub.trans (subset_omegaPerfectKernel ⟨isClosed_omegaAcc P', omegaAcc_mono hP'sub⟩)
  ext p
  exact ⟨fun hpP ↦ False.elim (p.2 (hInKernel ⟨p, hpP, rfl⟩)), False.elim⟩

/-- A topological space $(X, \tau)$ is $\omega$-scattered iff $P_\omega = \emptyset$. -/
theorem isOmegaScattered_iff_omegaPerfectKernel_eq_empty :
    IsOmegaScattered X ↔ omegaPerfectKernel X = ∅ :=
  ⟨fun h ↦ h (omegaPerfectKernel X) isOmegaPerfect_omegaPerfectKernel,
    fun hEmpty _ hP ↦ Set.eq_empty_of_subset (subset_omegaPerfectKernel hP) hEmpty⟩

end OmegaPerfectAndCantorBendixson

end Papers.arxiv_2606_31885
