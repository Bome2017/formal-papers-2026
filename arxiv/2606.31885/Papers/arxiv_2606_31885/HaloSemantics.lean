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
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.Specialization
public import Papers.arxiv_2606_31885.HilbertSystems
public import Papers.arxiv_2606_31885.Nonstandard

/-!
# Parametric Halo Modal Semantics and the Purely Standard Operator

Formalizes Sections 3 and 4 of Yoàv Montacute, *Halo Semantics for Modal Logic*
(`arXiv:2606.31885`):
- Topological models `TopModel` and parametric halo semantics `haloTruthSet` / `HaloSatisfies`
  parametrized by an exclusion function $E : X \to \mathcal{P}({}^*X)$ on a polysaturated
  nonstandard extension, together with multimodal syntax `MultiHaloFormula` simultaneously
  interpreting all four canonical halo operators.
- The four canonical exclusion functions and modalities: purely standard ($\Diamond_{\mathrm{st}}$),
  closure ($\Diamond_c$), Cantor derivative ($\Diamond_d$), and purely nonstandard
  ($\Diamond_{\mathrm{ns}}$), together with their order relations, the union decomposition
  $\llbracket \Diamond_c \varphi \rrbracket = \llbracket \Diamond_{\mathrm{st}} \varphi \rrbracket
  \cup \llbracket \Diamond_{\mathrm{ns}} \varphi \rrbracket$, and the real line and Sierpiński
  space (`Prop` with `sierpinskiSpace`) examples.
- The purely standard operator $\Diamond_{\mathrm{st}}$ as Kripke possibility over the
  specialization preorder, its collapse to truth on $T_1$ spaces, and soundness and completeness
  of $\mathsf{S4}$ over Alexandroff topological spaces.

## Main declarations

- `TopModel`: a topological space $(X, \tau)$ equipped with a valuation
  $\nu : K \to \mathcal{P}(X)$.
- `haloDiamond`, `haloTruthSet`, `HaloSatisfies`, `HaloValidInModel`, `HaloValidOnSpace`:
  semantic extension $\llbracket \varphi \rrbracket_E^{\mathcal{M}}$ and satisfaction under $E$.
- `exclSt`, `exclC`, `exclD`, `exclNs`: the four canonical exclusion functions.
- `MultiHaloFormula`, `multiHaloTruthSet`, `MultiHaloSatisfies`, `MultiHaloValidInModel`,
  `MultiHaloValidOnSpace`: multimodal formula language and halo semantics combining
  $\Diamond_{\mathrm{st}}$, $\Diamond_c$, $\Diamond_d$, and $\Diamond_{\mathrm{ns}}$.
- `haloDiamond_ns_subset_d`, `haloDiamond_d_subset_c`, `haloDiamond_st_subset_c`,
  `multiHaloTruthSet_diaNs_subset_diaD`, `multiHaloTruthSet_diaD_subset_diaC`,
  `multiHaloTruthSet_diaSt_subset_diaC`, `exists_not_truthSet_dia_st_subset_dia_d`,
  `exists_real_not_truthSet_dia_d_subset_dia_st`, `haloDiamond_c_eq_union`,
  `multiHaloTruthSet_diaC_eq_union`: order and decomposition properties.
- `realExample_zero_properties`, `realExample_two_properties`,
  `sierpinski_true_properties`, `sierpinski_false_properties`: worked examples on $\mathbb{R}$
  and the Sierpiński space `Prop`.
- `haloSatisfies_st_dia_iff_specializes`, `haloSatisfies_st_iff_kripke`,
  `haloSatisfies_st_dia_iff_of_t1Space`, `haloTruthSet_st_dia_eq_of_t1Space`,
  `halo_eq_star_nhdsKer_singleton`, `halo_inter_range_std_eq_nhdsKer_singleton`,
  `validOnSpace_st_of_modalProvable_S4`, `exists_alexandroffSpace_countermodel_S4`,
  `modalProvable_S4_iff_forall_alexandroffSpace_valid_st`: characterizations and $\mathsf{S4}$
  completeness for $\Diamond_{\mathrm{st}}$.

## Source correspondence

- `main.tex` (Section 3.1, `\label{def:model}`,
  `\label{def:excl}`): `TopModel`, `haloDiamond`, `haloTruthSet`, `HaloSatisfies`,
  `HaloValidInModel`, `HaloValidOnSpace`, `exclSt`, `exclC`, `exclD`, `exclNs`,
  `MultiHaloFormula`, `multiHaloTruthSet`, `MultiHaloSatisfies`, `MultiHaloValidInModel`,
  `MultiHaloValidOnSpace`.
- `main.tex` (Section 3.1, `\label{prop:order}`,
  `\label{prop:decomp}`): `haloDiamond_ns_subset_d`, `haloDiamond_d_subset_c`,
  `haloDiamond_st_subset_c`, `multiHaloTruthSet_diaNs_subset_diaD`,
  `multiHaloTruthSet_diaD_subset_diaC`, `multiHaloTruthSet_diaSt_subset_diaC`,
  `exists_not_truthSet_dia_st_subset_dia_d`, `exists_real_not_truthSet_dia_d_subset_dia_st`,
  `haloDiamond_c_eq_union`, `multiHaloTruthSet_diaC_eq_union`.
- `main.tex` (Section 3.2, `\label{ex:R}`,
  `\label{ex:sierpinski}`): `realExample_zero_properties`, `realExample_two_properties`,
  `sierpinski_true_properties`, `sierpinski_false_properties`.
- `main.tex` (Section 4, `\label{prop:stgeneral}`,
  `\label{cor:stdeg}`, `\label{cor:stalexandroff}`): `haloSatisfies_st_dia_iff_specializes`,
  `haloSatisfies_st_iff_kripke`, `haloSatisfies_st_dia_iff_of_t1Space`,
  `haloTruthSet_st_dia_eq_of_t1Space`, `halo_eq_star_nhdsKer_singleton`,
  `halo_inter_range_std_eq_nhdsKer_singleton`, `validOnSpace_st_of_modalProvable_S4`,
  `exists_alexandroffSpace_countermodel_S4`,
  `modalProvable_S4_iff_forall_alexandroffSpace_valid_st`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2606_31885

universe u w

section ParametricHaloSemantics

/-- A topological model $\mathcal{M} = ((X, \tau), \nu)$ over propositional variables `K`. -/
structure TopModel (K : Type u) (X : Type w) [TopologicalSpace X] where
  /-- Propositional valuation $\nu : K \to \mathcal{P}(X)$. -/
  val : K → Set X

variable {K : Type u} {X : Type w} [TopologicalSpace X]

/-- The semantic diamond operator $\Diamond_E(A) = \{x \in X \mid \mu(x) \cap ({}^*A \setminus
E(x)) \ne \emptyset\}$ associated with exclusion function $E : X \to \mathcal{P}({}^*X)$. -/
def haloDiamond (ns : NonstandardExtension X) (E : X → Set ns.StarX) (A : Set X) : Set X :=
  {x : X | (ns.halo x ∩ (ns.star A \ E x)).Nonempty}

/-- Semantic extension $\llbracket \varphi \rrbracket_E^{\mathcal{M}} \subseteq X$ under a
polysaturated nonstandard extension `ns` and exclusion function $E : X \to \mathcal{P}({}^*X)$. -/
@[simp]
def haloTruthSet (ns : NonstandardExtension X) (E : X → Set ns.StarX)
    (M : TopModel K X) : ModalFormula K → Set X
  | .var k => M.val k
  | .top => Set.univ
  | .bot => ∅
  | .and φ ψ => haloTruthSet ns E M φ ∩ haloTruthSet ns E M ψ
  | .or φ ψ => haloTruthSet ns E M φ ∪ haloTruthSet ns E M ψ
  | .neg φ => (haloTruthSet ns E M φ)ᶜ
  | .box φ => {x : X | ∀ y ∈ ns.halo x, y ∉ E x → y ∈ ns.star (haloTruthSet ns E M φ)}
  | .dia φ => haloDiamond ns E (haloTruthSet ns E M φ)

/-- Pointwise halo satisfaction $x \models_E^{\mathcal{M}} \varphi$. -/
def HaloSatisfies (ns : NonstandardExtension X) (E : X → Set ns.StarX)
    (M : TopModel K X) (x : X) (φ : ModalFormula K) : Prop :=
  x ∈ haloTruthSet ns E M φ

/-- Definitional expansion of `HaloSatisfies`. -/
lemma haloSatisfies_def (ns : NonstandardExtension X) (E : X → Set ns.StarX)
    (M : TopModel K X) (x : X) (φ : ModalFormula K) :
    HaloSatisfies ns E M x φ = (x ∈ haloTruthSet ns E M φ) := rfl

/-- Unfolding characterization of `HaloSatisfies`. -/
@[simp, grind =]
theorem haloSatisfies_iff {ns : NonstandardExtension X} {E : X → Set ns.StarX}
    {M : TopModel K X} {x : X} {φ : ModalFormula K} :
    HaloSatisfies ns E M x φ ↔ x ∈ haloTruthSet ns E M φ := Iff.rfl

/-- De Morgan duality for box and diamond in halo semantics:
$\llbracket \Box \varphi \rrbracket_E = \llbracket \neg \Diamond \neg \varphi \rrbracket_E$. -/
theorem haloTruthSet_box_eq_neg_dia_neg (ns : NonstandardExtension X) (E : X → Set ns.StarX)
    (M : TopModel K X) (φ : ModalFormula K) :
    haloTruthSet ns E M φ.box = haloTruthSet ns E M φ.neg.dia.neg := by
  ext x
  simp only [haloTruthSet, haloDiamond, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.nonempty_def,
    Set.mem_inter_iff, Set.mem_sdiff, ns.star_compl]
  push Not
  exact forall₂_congr fun y _ ↦ not_imp_comm

/-- Dual characterization of diamond via box in halo semantics:
$\llbracket \Diamond \varphi \rrbracket_E = \llbracket \neg \Box \neg \varphi \rrbracket_E$. -/
theorem haloTruthSet_dia_eq_neg_box_neg (ns : NonstandardExtension X) (E : X → Set ns.StarX)
    (M : TopModel K X) (φ : ModalFormula K) :
    haloTruthSet ns E M φ.dia = haloTruthSet ns E M φ.neg.box.neg := by
  ext x
  simp only [haloTruthSet, haloDiamond, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.nonempty_def,
    Set.mem_inter_iff, Set.mem_sdiff, ns.star_compl]
  push Not
  exact exists_congr fun y ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩,
    fun ⟨h1, h3, h2⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Classical propositional tautologies hold in every topological model under any exclusion
function. -/
theorem haloValid_of_isPropTautology (ns : NonstandardExtension X) (E : X → Set ns.StarX)
    (M : TopModel K X) {φ : ModalFormula K} (htaut : IsPropTautology φ) (x : X) :
    HaloSatisfies ns E M x φ := by
  classical
  let v : ModalFormula K → Bool := fun ψ ↦ decide (x ∈ haloTruthSet ns E M ψ)
  have hv : IsBoolValuation v :=
    ⟨by simp [v], by simp [v], fun a b ↦ by simp [v, Bool.decide_and],
      fun a b ↦ by simp [v, Bool.decide_or], fun a ↦ by simp [v]⟩
  exact of_decide_eq_true (htaut v hv)

/-- Model validity $\mathcal{M} \models_E \varphi$ in a topological model. -/
def HaloValidInModel (ns : NonstandardExtension X) (E : X → Set ns.StarX)
    (M : TopModel K X) (φ : ModalFormula K) : Prop :=
  ∀ x : X, HaloSatisfies ns E M x φ

variable (X) in
/-- Topological space validity $(X, \tau) \models_E \varphi$ across all valuations and
polysaturated nonstandard extensions. -/
def HaloValidOnSpace
    (E : ∀ ns : NonstandardExtension X, X → Set ns.StarX) (φ : ModalFormula K) : Prop :=
  ∀ (ns : NonstandardExtension X) (M : TopModel K X), HaloValidInModel ns (E ns) M φ

/-- Purely standard exclusion function
$E_{\mathrm{st}}(x) = {}^*X \setminus \mathrm{range}(\mathrm{std})$. -/
def exclSt (ns : NonstandardExtension X) (_ : X) : Set ns.StarX :=
  (Set.range ns.std)ᶜ

/-- Closure exclusion function $E_c(x) = \emptyset$. -/
def exclC (ns : NonstandardExtension X) (_ : X) : Set ns.StarX :=
  ∅

/-- Cantor derivative exclusion function $E_d(x) = \{\mathrm{std}(x)\}$. -/
def exclD (ns : NonstandardExtension X) (x : X) : Set ns.StarX :=
  {ns.std x}

/-- Purely nonstandard exclusion function $E_{\mathrm{ns}}(x) = \mathrm{range}(\mathrm{std})$. -/
def exclNs (ns : NonstandardExtension X) (_ : X) : Set ns.StarX :=
  Set.range ns.std

/-- Multimodal formula syntax simultaneously admitting the four canonical halo diamonds
$\Diamond_{\mathrm{st}}$, $\Diamond_c$, $\Diamond_d$, and $\Diamond_{\mathrm{ns}}$. -/
inductive MultiHaloFormula (K : Type u) : Type u
  | var : K → MultiHaloFormula K
  | top : MultiHaloFormula K
  | bot : MultiHaloFormula K
  | and : MultiHaloFormula K → MultiHaloFormula K → MultiHaloFormula K
  | or : MultiHaloFormula K → MultiHaloFormula K → MultiHaloFormula K
  | neg : MultiHaloFormula K → MultiHaloFormula K
  | diaSt : MultiHaloFormula K → MultiHaloFormula K
  | diaC : MultiHaloFormula K → MultiHaloFormula K
  | diaD : MultiHaloFormula K → MultiHaloFormula K
  | diaNs : MultiHaloFormula K → MultiHaloFormula K
  deriving DecidableEq, Repr

/-- Material implication $\varphi \to \psi := \neg\varphi \lor \psi$ on `MultiHaloFormula K`. -/
def MultiHaloFormula.imp (φ ψ : MultiHaloFormula K) : MultiHaloFormula K :=
  (φ.neg).or ψ

/-- Material biconditional $\varphi \leftrightarrow \psi$ on `MultiHaloFormula K`. -/
def MultiHaloFormula.biimp (φ ψ : MultiHaloFormula K) : MultiHaloFormula K :=
  (φ.imp ψ).and (ψ.imp φ)

/-- Semantic extension $\llbracket \varphi \rrbracket^{\mathcal{M}} \subseteq X$ of a multimodal
halo formula `MultiHaloFormula K`. -/
@[simp]
def multiHaloTruthSet (ns : NonstandardExtension X) (M : TopModel K X) :
    MultiHaloFormula K → Set X
  | .var k => M.val k
  | .top => Set.univ
  | .bot => ∅
  | .and φ ψ => multiHaloTruthSet ns M φ ∩ multiHaloTruthSet ns M ψ
  | .or φ ψ => multiHaloTruthSet ns M φ ∪ multiHaloTruthSet ns M ψ
  | .neg φ => (multiHaloTruthSet ns M φ)ᶜ
  | .diaSt φ => haloDiamond ns (exclSt ns) (multiHaloTruthSet ns M φ)
  | .diaC φ => haloDiamond ns (exclC ns) (multiHaloTruthSet ns M φ)
  | .diaD φ => haloDiamond ns (exclD ns) (multiHaloTruthSet ns M φ)
  | .diaNs φ => haloDiamond ns (exclNs ns) (multiHaloTruthSet ns M φ)

/-- Pointwise multimodal halo satisfaction $x \models^{\mathcal{M}} \varphi$. -/
def MultiHaloSatisfies (ns : NonstandardExtension X) (M : TopModel K X) (x : X)
    (φ : MultiHaloFormula K) : Prop :=
  x ∈ multiHaloTruthSet ns M φ

/-- Model validity $\mathcal{M} \models \varphi$ for multimodal halo formulas. -/
def MultiHaloValidInModel (ns : NonstandardExtension X) (M : TopModel K X)
    (φ : MultiHaloFormula K) : Prop :=
  ∀ x : X, MultiHaloSatisfies ns M x φ

variable (X) in
/-- Topological space validity $(X, \tau) \models \varphi$ for multimodal halo formulas. -/
def MultiHaloValidOnSpace (φ : MultiHaloFormula K) : Prop :=
  ∀ (ns : NonstandardExtension X) (M : TopModel K X), MultiHaloValidInModel ns M φ

/-- Every nonstandard witness for $\Diamond_{\mathrm{ns}} A$ is a Cantor derivative witness for
$\Diamond_d A$. -/
theorem haloDiamond_ns_subset_d (ns : NonstandardExtension X) (A : Set X) :
    haloDiamond ns (exclNs ns) A ⊆ haloDiamond ns (exclD ns) A := by
  rintro x ⟨y, hyHalo, hyStar, hyNotStd⟩
  refine ⟨y, hyHalo, hyStar, ?_⟩
  simp only [exclD, Set.mem_singleton_iff]
  rintro rfl
  exact hyNotStd ⟨x, rfl⟩

/-- Every Cantor derivative witness for $\Diamond_d A$ is a closure witness for $\Diamond_c A$. -/
theorem haloDiamond_d_subset_c (ns : NonstandardExtension X) (A : Set X) :
    haloDiamond ns (exclD ns) A ⊆ haloDiamond ns (exclC ns) A := by
  rintro x ⟨y, hyHalo, hyStar, _⟩
  exact ⟨y, hyHalo, hyStar, Set.notMem_empty y⟩

/-- Every purely standard witness for $\Diamond_{\mathrm{st}} A$ is a closure witness for
$\Diamond_c A$. -/
theorem haloDiamond_st_subset_c (ns : NonstandardExtension X) (A : Set X) :
    haloDiamond ns (exclSt ns) A ⊆ haloDiamond ns (exclC ns) A := by
  rintro x ⟨y, hyHalo, hyStar, _⟩
  exact ⟨y, hyHalo, hyStar, Set.notMem_empty y⟩

/-- Formula-level inclusion $\llbracket \Diamond_{\mathrm{ns}} \varphi \rrbracket \subseteq
\llbracket \Diamond_d \varphi \rrbracket$ for every topological model and formula. -/
theorem multiHaloTruthSet_diaNs_subset_diaD (ns : NonstandardExtension X) (M : TopModel K X)
    (φ : MultiHaloFormula K) :
    multiHaloTruthSet ns M (.diaNs φ) ⊆ multiHaloTruthSet ns M (.diaD φ) :=
  haloDiamond_ns_subset_d ns (multiHaloTruthSet ns M φ)

/-- Formula-level inclusion $\llbracket \Diamond_d \varphi \rrbracket \subseteq
\llbracket \Diamond_c \varphi \rrbracket$ for every topological model and formula. -/
theorem multiHaloTruthSet_diaD_subset_diaC (ns : NonstandardExtension X) (M : TopModel K X)
    (φ : MultiHaloFormula K) :
    multiHaloTruthSet ns M (.diaD φ) ⊆ multiHaloTruthSet ns M (.diaC φ) :=
  haloDiamond_d_subset_c ns (multiHaloTruthSet ns M φ)

/-- Formula-level inclusion $\llbracket \Diamond_{\mathrm{st}} \varphi \rrbracket \subseteq
\llbracket \Diamond_c \varphi \rrbracket$ for every topological model and formula. -/
theorem multiHaloTruthSet_diaSt_subset_diaC (ns : NonstandardExtension X) (M : TopModel K X)
    (φ : MultiHaloFormula K) :
    multiHaloTruthSet ns M (.diaSt φ) ⊆ multiHaloTruthSet ns M (.diaC φ) :=
  haloDiamond_st_subset_c ns (multiHaloTruthSet ns M φ)

/-- On any nonempty topological space, $\llbracket \Diamond_{\mathrm{st}} p \rrbracket
\not\subseteq \llbracket \Diamond_d p \rrbracket$ for singleton valuations. -/
theorem exists_not_truthSet_dia_st_subset_dia_d [Nonempty X] (ns : NonstandardExtension X) :
    ∃ (M : TopModel Unit X),
      ¬ (haloTruthSet ns (exclSt ns) M (.dia (.var ())) ⊆
        haloTruthSet ns (exclD ns) M (.dia (.var ()))) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let M : TopModel Unit X := ⟨fun _ ↦ {x}⟩
  refine ⟨M, fun hsub ↦ ?_⟩
  have hst : x ∈ haloTruthSet ns (exclSt ns) M (.dia (.var ())) := by
    refine ⟨ns.std x, ns.std_mem_halo x, ?_, ?_⟩
    · simp [M]
    · simp [exclSt]
  obtain ⟨y, _, hyStar, hyNe⟩ := hsub hst
  simp only [haloTruthSet, M, ns.star_singleton, exclD, Set.mem_singleton_iff] at hyStar hyNe
  exact hyNe hyStar

/-- On $\mathbb{R}$ with the Euclidean topology, $\llbracket \Diamond_d p \rrbracket
\not\subseteq \llbracket \Diamond_{\mathrm{st}} p \rrbracket$ for $\nu(p) = \{1/n : n \ge 1\}$. -/
theorem exists_real_not_truthSet_dia_d_subset_dia_st (ns : NonstandardExtension ℝ) :
    ∃ (M : TopModel Unit ℝ),
      ¬ (haloTruthSet ns (exclD ns) M (.dia (.var ())) ⊆
        haloTruthSet ns (exclSt ns) M (.dia (.var ()))) := by
  let A : Set ℝ := Set.range fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)
  let M : TopModel Unit ℝ := ⟨fun _ ↦ A⟩
  refine ⟨M, fun hsub ↦ ?_⟩
  have h0acc : (0 : ℝ) ∈ derivedSet A := by
    rw [mem_derivedSet, accPt_iff_nhds]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hn1]
      have h1 : 1 < ε * (n : ℝ) := by
        rw [mul_comm]
        exact (div_lt_iff₀ hε).mp hn
      nlinarith
    have hmem : 1 / ((n : ℝ) + 1) ∈ U := by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact hlt
    exact ⟨1 / ((n : ℝ) + 1), ⟨hmem, ⟨n, rfl⟩⟩, by positivity⟩
  have hd : (0 : ℝ) ∈ haloTruthSet ns (exclD ns) M (.dia (.var ())) := by
    obtain ⟨y, hyHalo, hyDiff⟩ :=
      (ns.mem_derivedSet_iff_halo_inter_star_sdiff_nonempty A 0).mp h0acc
    exact ⟨y, hyHalo, hyDiff.1, hyDiff.2⟩
  obtain ⟨y, hyHalo, hyStar, hyStd⟩ := hsub hd
  simp only [exclSt, Set.mem_compl_iff, not_not, Set.mem_range] at hyStd
  obtain ⟨z, rfl⟩ := hyStd
  have hT1 := (ns.t1Space_iff_forall_halo_inter_range_std_eq.mp inferInstance) 0
  have hzMem : ns.std z ∈ ns.halo 0 ∩ Set.range ns.std := ⟨hyHalo, ⟨z, rfl⟩⟩
  rw [hT1, Set.mem_singleton_iff] at hzMem
  have hz0 : z = 0 := ns.std_injective hzMem
  subst hz0
  have h0A : (0 : ℝ) ∈ A := (ns.std_mem_star_iff 0 A).mp hyStar
  obtain ⟨n, hn⟩ := h0A
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- Decomposition of closure diamond into purely standard and purely nonstandard diamonds:
$\Diamond_c(A) = \Diamond_{\mathrm{st}}(A) \cup \Diamond_{\mathrm{ns}}(A)$. -/
theorem haloDiamond_c_eq_union (ns : NonstandardExtension X) (A : Set X) :
    haloDiamond ns (exclC ns) A =
      haloDiamond ns (exclSt ns) A ∪ haloDiamond ns (exclNs ns) A := by
  ext x
  simp only [haloDiamond, Set.mem_ofPred_eq, Set.mem_union, Set.nonempty_def,
    Set.mem_inter_iff, Set.mem_sdiff, exclC, exclSt, exclNs, Set.mem_compl_iff,
    Set.notMem_empty, not_false_eq_true, and_true]
  constructor
  · rintro ⟨y, hyHalo, hyStar⟩
    by_cases hstd : y ∈ Set.range ns.std
    · exact Or.inl ⟨y, hyHalo, hyStar, fun hnot ↦ hnot hstd⟩
    · exact Or.inr ⟨y, hyHalo, hyStar, hstd⟩
  · rintro (⟨y, hyHalo, hyStar, _⟩ | ⟨y, hyHalo, hyStar, _⟩) <;> exact ⟨y, hyHalo, hyStar⟩

/-- Formula-level union decomposition $\llbracket \Diamond_c \varphi \rrbracket =
\llbracket \Diamond_{\mathrm{st}} \varphi \rrbracket \cup
\llbracket \Diamond_{\mathrm{ns}} \varphi \rrbracket$ for every topological model and formula. -/
theorem multiHaloTruthSet_diaC_eq_union (ns : NonstandardExtension X) (M : TopModel K X)
    (φ : MultiHaloFormula K) :
    multiHaloTruthSet ns M (.diaC φ) =
      multiHaloTruthSet ns M (.diaSt φ) ∪ multiHaloTruthSet ns M (.diaNs φ) :=
  haloDiamond_c_eq_union ns (multiHaloTruthSet ns M φ)

end ParametricHaloSemantics

section Examples

/-- On $\mathbb{R}$ with $\nu(p) = (0, 1) \cup \{2\}$, at $x = 0$ there exists a nonstandard
witness $\varepsilon \in \mu(0) \cap ({}^*\nu(p) \setminus \mathrm{range}(\mathrm{std}))$, so $0$
satisfies $\Diamond_c p, \Diamond_d p, \Diamond_{\mathrm{ns}} p$ and falsifies
$\Diamond_{\mathrm{st}} p$. -/
theorem realExample_zero_properties (ns : NonstandardExtension ℝ) :
    let M : TopModel Unit ℝ := ⟨fun _ ↦ Set.Ioo 0 1 ∪ {2}⟩
    (ns.halo 0 ∩ (ns.star (M.val ()) \ Set.range ns.std)).Nonempty ∧
      (0 : ℝ) ∈ haloTruthSet ns (exclC ns) M (.dia (.var ())) ∧
      (0 : ℝ) ∈ haloTruthSet ns (exclD ns) M (.dia (.var ())) ∧
      (0 : ℝ) ∈ haloTruthSet ns (exclNs ns) M (.dia (.var ())) ∧
      (0 : ℝ) ∉ haloTruthSet ns (exclSt ns) M (.dia (.var ())) := by
  intro M
  have h0acc : (0 : ℝ) ∈ derivedSet (M.val ()) := by
    rw [mem_derivedSet, accPt_iff_nhds]
    intro U hU
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    let δ := min (r / 2) (1 / 2)
    have hδpos : 0 < δ := lt_min (half_pos hr) (by norm_num)
    refine ⟨δ, ⟨hball ?_, Or.inl ⟨hδpos, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩⟩,
      hδpos.ne'⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδpos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  obtain ⟨ε, hεHalo, hεStar, hεNe⟩ :=
    (ns.mem_derivedSet_iff_halo_inter_star_sdiff_nonempty (M.val ()) 0).mp h0acc
  have hεNotStd : ε ∉ Set.range ns.std := by
    rintro ⟨z, rfl⟩
    have hT1 := (ns.t1Space_iff_forall_halo_inter_range_std_eq.mp inferInstance) 0
    have hzMem : ns.std z ∈ ns.halo 0 ∩ Set.range ns.std := ⟨hεHalo, ⟨z, rfl⟩⟩
    rw [hT1, Set.mem_singleton_iff] at hzMem
    exact hεNe (congrArg ns.std (ns.std_injective hzMem))
  refine ⟨⟨ε, hεHalo, hεStar, hεNotStd⟩,
    ⟨ε, hεHalo, hεStar, Set.notMem_empty ε⟩,
    ⟨ε, hεHalo, hεStar, hεNe⟩,
    ⟨ε, hεHalo, hεStar, hεNotStd⟩, ?_⟩
  rintro ⟨y, hyHalo, hyStar, hyStd⟩
  simp only [exclSt, Set.mem_compl_iff, not_not, Set.mem_range] at hyStd
  obtain ⟨z, rfl⟩ := hyStd
  have hT1 := (ns.t1Space_iff_forall_halo_inter_range_std_eq.mp inferInstance) 0
  have hzMem : ns.std z ∈ ns.halo 0 ∩ Set.range ns.std := ⟨hyHalo, ⟨z, rfl⟩⟩
  rw [hT1, Set.mem_singleton_iff] at hzMem
  have hz0 : z = 0 := ns.std_injective hzMem
  subst hz0
  have h0in : (0 : ℝ) ∈ M.val () := (ns.std_mem_star_iff 0 (M.val ())).mp hyStar
  rcases h0in with ⟨h0gt, _⟩ | h0eq
  · exact lt_irrefl (0 : ℝ) h0gt
  · norm_num at h0eq

/-- On $\mathbb{R}$ at $x = 2$, the point $2$ is isolated in $\nu(p) = (0, 1) \cup \{2\}$, so $2$
satisfies $\Diamond_{\mathrm{st}} p$ and $\Diamond_c p$, while falsifying $\Diamond_d p$ and
$\Diamond_{\mathrm{ns}} p$. -/
theorem realExample_two_properties (ns : NonstandardExtension ℝ) :
    let M : TopModel Unit ℝ := ⟨fun _ ↦ Set.Ioo 0 1 ∪ {2}⟩
    (2 : ℝ) ∈ haloTruthSet ns (exclSt ns) M (.dia (.var ())) ∧
      (2 : ℝ) ∈ haloTruthSet ns (exclC ns) M (.dia (.var ())) ∧
      (2 : ℝ) ∉ haloTruthSet ns (exclD ns) M (.dia (.var ())) ∧
      (2 : ℝ) ∉ haloTruthSet ns (exclNs ns) M (.dia (.var ())) := by
  intro M
  have h2mem : (2 : ℝ) ∈ M.val () := Or.inr rfl
  have hNotD : (2 : ℝ) ∉ haloTruthSet ns (exclD ns) M (.dia (.var ())) := by
    rintro ⟨y, hyHalo, hyStar, hyNe⟩
    have hyU : y ∈ ns.star (Set.Ioo (3 / 2 : ℝ) (5 / 2)) :=
      (ns.mem_halo_iff.mp hyHalo) (Set.Ioo (3 / 2) (5 / 2)) isOpen_Ioo (by norm_num)
    have hInter : Set.Ioo (3 / 2 : ℝ) (5 / 2) ∩ M.val () = {2} := by
      ext z
      simp only [M, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hz1, _⟩, ⟨_, hz2⟩ | rfl⟩
        · linarith
        · rfl
      · rintro rfl
        exact ⟨⟨by norm_num, by norm_num⟩, Or.inr rfl⟩
    have hy2 : y ∈ ({ns.std 2} : Set ns.StarX) := by
      rw [← ns.star_singleton 2, ← hInter, ns.star_inter]
      exact ⟨hyU, hyStar⟩
    exact hyNe hy2
  refine ⟨⟨ns.std 2, ns.std_mem_halo 2, (ns.std_mem_star_iff 2 _).mpr h2mem, by simp [exclSt]⟩,
    ⟨ns.std 2, ns.std_mem_halo 2, (ns.std_mem_star_iff 2 _).mpr h2mem, Set.notMem_empty _⟩,
    hNotD, ?_⟩
  exact fun hNs ↦ hNotD (haloDiamond_ns_subset_d ns (M.val ()) hNs)

/-- On the Sierpiński space `Prop` (`sierpinskiSpace`, with open point `True` and closed point
`False`), the space is not $T_1$, $\mu(\mathrm{True}) = \{\mathrm{std}(\mathrm{True})\}$, and for
$\nu(p) = \{\mathrm{True}\}$, `True` satisfies $\Diamond_{\mathrm{st}} p$ and $\Diamond_c p$ while
falsifying $\Diamond_d p$ and $\Diamond_{\mathrm{ns}} p$. -/
theorem sierpinski_true_properties (ns : NonstandardExtension Prop) :
    let M : TopModel Unit Prop := ⟨fun _ ↦ {True}⟩
    ¬ T1Space Prop ∧
      ns.halo True = {ns.std True} ∧
      True ∈ haloTruthSet ns (exclSt ns) M (.dia (.var ())) ∧
      True ∈ haloTruthSet ns (exclC ns) M (.dia (.var ())) ∧
      True ∉ haloTruthSet ns (exclD ns) M (.dia (.var ())) ∧
      True ∉ haloTruthSet ns (exclNs ns) M (.dia (.var ())) := by
  intro M
  have hNotT1 : ¬ T1Space Prop := by
    intro hT1
    have hClosed : IsClosed ({True} : Set Prop) := isClosed_singleton
    have hOpen : IsOpen ({True}ᶜ : Set Prop) := hClosed.isOpen_compl
    have hMem : ({True}ᶜ : Set Prop) ∈ 𝓝 False := hOpen.mem_nhds (by simp)
    rw [nhds_false, Filter.mem_top] at hMem
    have hTrue : True ∈ ({True}ᶜ : Set Prop) := by rw [hMem]; trivial
    simp at hTrue
  have hHaloTrue : ns.halo True = {ns.std True} := by
    refine Set.Subset.antisymm (fun y hy ↦ ?_)
      (Set.singleton_subset_iff.mpr (ns.std_mem_halo True))
    have hyT : y ∈ ns.star ({True} : Set Prop) :=
      (ns.mem_halo_iff.mp hy) {True} isOpen_singleton_true rfl
    simpa [ns.star_singleton] using hyT
  have hNotD : True ∉ haloTruthSet ns (exclD ns) M (.dia (.var ())) := by
    rintro ⟨y, _, hyStar, hyNe⟩
    simp only [haloTruthSet, M, ns.star_singleton] at hyStar
    exact hyNe hyStar
  refine ⟨hNotT1, hHaloTrue,
    ⟨ns.std True, ns.std_mem_halo True, by simp [M], fun h ↦ h ⟨True, rfl⟩⟩,
    ⟨ns.std True, ns.std_mem_halo True, by simp [M], Set.notMem_empty _⟩,
    hNotD, fun hNs ↦ hNotD (haloDiamond_ns_subset_d ns (M.val ()) hNs)⟩

/-- On the Sierpiński space `Prop` (`sierpinskiSpace`), $\mu(\mathrm{False}) = {}^*\mathrm{Prop}$,
and for $\nu(p) = \{\mathrm{True}\}$, `False` satisfies $\Diamond_{\mathrm{st}} p$, $\Diamond_c p$,
and $\Diamond_d p$ while falsifying $\Diamond_{\mathrm{ns}} p$, separating $\Diamond_d$ from
$\Diamond_{\mathrm{ns}}$. -/
theorem sierpinski_false_properties (ns : NonstandardExtension Prop) :
    let M : TopModel Unit Prop := ⟨fun _ ↦ {True}⟩
    ns.halo False = Set.univ ∧
      False ∈ haloTruthSet ns (exclSt ns) M (.dia (.var ())) ∧
      False ∈ haloTruthSet ns (exclC ns) M (.dia (.var ())) ∧
      False ∈ haloTruthSet ns (exclD ns) M (.dia (.var ())) ∧
      False ∉ haloTruthSet ns (exclNs ns) M (.dia (.var ())) := by
  intro M
  have hHaloFalse : ns.halo False = Set.univ := by
    rw [ns.halo_eq_iInter_nhds, nhds_false]
    ext y
    simp only [Filter.mem_top, Set.mem_iInter, Set.mem_univ, iff_true]
    rintro _ rfl
    simp [ns.star_univ]
  have hHaloMem : ns.std True ∈ ns.halo False := by
    rw [hHaloFalse]; exact Set.mem_univ _
  have hNe : ns.std True ∉ exclD ns False := by
    simp only [exclD, Set.mem_singleton_iff, ns.std_inj]
    exact top_ne_bot
  refine ⟨hHaloFalse,
    ⟨ns.std True, hHaloMem, by simp [M], fun h ↦ h ⟨True, rfl⟩⟩,
    ⟨ns.std True, hHaloMem, by simp [M], Set.notMem_empty _⟩,
    ⟨ns.std True, hHaloMem, by simp [M], hNe⟩, ?_⟩
  rintro ⟨_, _, hyStar, hyNotStd⟩
  simp only [haloTruthSet, M, ns.star_singleton, Set.mem_singleton_iff] at hyStar
  subst hyStar
  exact hyNotStd ⟨True, rfl⟩

end Examples

section PurelyStandardOperator

variable {K : Type u} {X : Type w} [TopologicalSpace X]

/-- Standard elements in the halo of $x$ are precisely the points $y$ with
$x \in \mathrm{cl}(\{y\})$ (equivalently $x \le_\tau y$ in the specialization preorder). -/
theorem std_mem_halo_iff_mem_closure_singleton (ns : NonstandardExtension X) (x y : X) :
    ns.std y ∈ ns.halo x ↔ x ∈ closure ({y} : Set X) := by
  rw [ns.mem_halo_iff, ← specializes_iff_mem_closure, specializes_iff_forall_open]
  refine ⟨fun h U hU hyU ↦ (ns.std_mem_star_iff y U).mp (h U hU hyU),
    fun h U hU hxU ↦ (ns.std_mem_star_iff y U).mpr (h U hU hxU)⟩

/-- On any topological space $(X, \tau)$, $x \models_{\mathrm{st}} \Diamond \varphi \iff
\exists y \in X,\, x \in \mathrm{cl}(\{y\}) \land y \models_{\mathrm{st}} \varphi$. -/
theorem haloSatisfies_st_dia_iff_specializes (ns : NonstandardExtension X)
    (M : TopModel K X) (x : X) (φ : ModalFormula K) :
    HaloSatisfies ns (exclSt ns) M x φ.dia ↔
      ∃ y : X, x ∈ closure ({y} : Set X) ∧ HaloSatisfies ns (exclSt ns) M y φ := by
  simp only [haloSatisfies_iff, haloTruthSet, haloDiamond, Set.mem_ofPred_eq, Set.nonempty_def,
    Set.mem_inter_iff, Set.mem_sdiff, exclSt, Set.mem_compl_iff, not_not, Set.mem_range]
  constructor
  · rintro ⟨_, hyHalo, hyStar, y, rfl⟩
    exact ⟨y, (std_mem_halo_iff_mem_closure_singleton ns x y).mp hyHalo,
      (ns.std_mem_star_iff y _).mp hyStar⟩
  · rintro ⟨y, hxy, hySat⟩
    exact ⟨ns.std y, (std_mem_halo_iff_mem_closure_singleton ns x y).mpr hxy,
      (ns.std_mem_star_iff y _).mpr hySat, ⟨y, rfl⟩⟩

variable (X) in
/-- Specialization accessibility relation $R_\tau = \{(x, y) \mid x \in \mathrm{cl}(\{y\})\}$. -/
def specializationSetRel : SetRel X X :=
  {p : X × X | p.1 ∈ closure ({p.2} : Set X)}

variable (X) in
/-- Reflexivity of the specialization accessibility relation $R_\tau$. -/
instance specializationSetRel_isRefl :
    (specializationSetRel X).IsRefl where
  refl _ := subset_closure rfl

variable (X) in
/-- Transitivity of the specialization accessibility relation $R_\tau$. -/
instance specializationSetRel_isTrans :
    (specializationSetRel X).IsTrans where
  trans x y z hxy hyz := by
    simp only [specializationSetRel, Set.mem_ofPred_eq, ← specializes_iff_mem_closure] at hxy hyz ⊢
    exact hyz.trans hxy

/-- Full inductive equivalence between $\Diamond_{\mathrm{st}}$ and Kripke semantics over the
specialization preorder $R_\tau$ on arbitrary topological spaces. -/
theorem haloSatisfies_st_iff_kripke (ns : NonstandardExtension X)
    (M : TopModel K X) (x : X) (φ : ModalFormula K) :
    HaloSatisfies ns (exclSt ns) M x φ ↔ φ.Satisfies (specializationSetRel X) M.val x := by
  induction φ generalizing x with
  | var k => rfl
  | top => simp [HaloSatisfies]
  | bot => simp [HaloSatisfies]
  | and α β ihα ihβ =>
    simp only [HaloSatisfies, haloTruthSet, Set.mem_inter_iff, ModalFormula.satisfies_and]
    exact and_congr (ihα x) (ihβ x)
  | or α β ihα ihβ =>
    simp only [HaloSatisfies, haloTruthSet, Set.mem_union, ModalFormula.satisfies_or]
    exact or_congr (ihα x) (ihβ x)
  | neg α ih =>
    simp only [HaloSatisfies, haloTruthSet, Set.mem_compl_iff, ModalFormula.satisfies_neg]
    exact not_congr (ih x)
  | box α ih =>
    rw [haloSatisfies_iff, haloTruthSet_box_eq_neg_dia_neg, ← haloSatisfies_iff,
      ← ModalFormula.satisfies_neg_dia_neg, ModalFormula.satisfies_neg,
      haloSatisfies_iff, haloTruthSet, Set.mem_compl_iff, ← haloSatisfies_iff,
      haloSatisfies_st_dia_iff_specializes]
    simp only [ModalFormula.satisfies_dia, ModalFormula.satisfies_neg, specializationSetRel,
      Set.mem_ofPred_eq, haloSatisfies_iff, haloTruthSet, Set.mem_compl_iff]
    push Not
    exact forall₂_congr fun y _ ↦ ih y
  | dia α ih =>
    rw [haloSatisfies_st_dia_iff_specializes, ModalFormula.satisfies_dia]
    exact exists_congr fun y ↦ and_congr Iff.rfl (ih y)

/-- On every $T_1$ space, pointwise satisfaction of $\Diamond_{\mathrm{st}} \varphi$ is equivalent
to $\varphi$. -/
theorem haloSatisfies_st_dia_iff_of_t1Space [T1Space X] (ns : NonstandardExtension X)
    (M : TopModel K X) (x : X) (φ : ModalFormula K) :
    HaloSatisfies ns (exclSt ns) M x φ.dia ↔ HaloSatisfies ns (exclSt ns) M x φ := by
  rw [haloSatisfies_st_dia_iff_specializes]
  constructor
  · rintro ⟨y, hxy, hy⟩
    rw [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hxy
    rw [← hxy] at hy
    exact hy
  · intro hx
    exact ⟨x, subset_closure rfl, hx⟩

/-- On every $T_1$ space, $\llbracket \Diamond_{\mathrm{st}} \varphi \rrbracket =
\llbracket \varphi \rrbracket$. -/
theorem haloTruthSet_st_dia_eq_of_t1Space [T1Space X] (ns : NonstandardExtension X)
    (M : TopModel K X) (φ : ModalFormula K) :
    haloTruthSet ns (exclSt ns) M φ.dia = haloTruthSet ns (exclSt ns) M φ := by
  ext x
  exact haloSatisfies_st_dia_iff_of_t1Space ns M x φ

/-- In an Alexandroff-discrete space, the halo of $x$ equals the star extension of its smallest
open neighborhood `nhdsKer {x}`. -/
theorem halo_eq_star_nhdsKer_singleton [AlexandrovDiscrete X] (ns : NonstandardExtension X)
    (x : X) :
    ns.halo x = ns.star (nhdsKer {x}) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    exact (ns.mem_halo_iff.mp hy) (nhdsKer {x}) isOpen_nhdsKer
      (subset_nhdsKer (rfl : x ∈ ({x} : Set X)))
  · intro y hy
    rw [ns.mem_halo_iff]
    intro U hU hxU
    exact ns.star_mono (nhdsKer_singleton_subset_iff_mem_nhds.mpr (hU.mem_nhds hxU)) hy

/-- In an Alexandroff-discrete space, the standard part of $\mu(x)$ coincides with the smallest
open neighborhood `nhdsKer {x}`. -/
theorem halo_inter_range_std_eq_nhdsKer_singleton [AlexandrovDiscrete X]
    (ns : NonstandardExtension X) (x : X) :
    ns.halo x ∩ Set.range ns.std = ns.std '' nhdsKer {x} := by
  rw [halo_eq_star_nhdsKer_singleton, ns.star_inter_range_std]

/-- $\mathsf{S4}$ is sound for $\Diamond_{\mathrm{st}}$ over all topological spaces (and in
particular over all Alexandroff spaces). -/
theorem validOnSpace_st_of_modalProvable_S4 {φ : ModalFormula K}
    (hφ : ModalProvable .S4 φ) :
    HaloValidOnSpace X (fun ns ↦ exclSt ns) φ := by
  intro ns M x
  rw [haloSatisfies_st_iff_kripke]
  exact validOnFrame_of_modalProvable_S4 (specializationSetRel X) hφ M.val x

/-- Every preorder $(W, \le)$ equipped with the upper-set topology `WithUpperSet W` is
Alexandroff-discrete, and its specialization relation `specializationSetRel (WithUpperSet W)`
coincides with $x \le y$. -/
theorem specializationSetRel_withUpperSet_iff {W : Type w} [Preorder W] (x y : WithUpperSet W) :
    (x, y) ∈ specializationSetRel (WithUpperSet W) ↔
      WithUpperSet.ofUpperSet x ≤ WithUpperSet.ofUpperSet y := by
  simp only [specializationSetRel, Set.mem_ofPred_eq, ← specializes_iff_mem_closure,
    specializes_iff_forall_open]
  constructor
  · intro h
    exact h {z : WithUpperSet W | WithUpperSet.ofUpperSet x ≤ WithUpperSet.ofUpperSet z}
      (fun a b hab ha ↦ le_trans ha hab) le_rfl
  · intro hxy U hU hyU
    exact hU hxy hyU

/-- Every formula unprovable in $\mathsf{S4}$ is falsified under $\Diamond_{\mathrm{st}}$ on a
finite Alexandroff topological space in arbitrary universe `w`. -/
theorem exists_alexandroffSpace_countermodel_S4 {φ : ModalFormula K}
    (hnot : ¬ ModalProvable .S4 φ) :
    ∃ (Y : Type w) (_ : Finite Y) (_ : TopologicalSpace Y) (_ : AlexandrovDiscrete Y),
      ¬ HaloValidOnSpace Y (fun ns ↦ exclSt ns) φ := by
  obtain ⟨W, hfinW, _, R, hrefl, htrans, hnotvalid⟩ :=
    exists_finite_kripke_countermodel_S4 hnot
  let _ : Fintype W := hfinW
  let W' : Type w := ULift.{w, 0} W
  let _ : Preorder W' :=
    { le := fun x y ↦ (x.down, y.down) ∈ R
      le_refl := fun x ↦ hrefl.refl x.down
      le_trans := fun _ _ _ hxy hyz ↦ htrans.trans _ _ _ hxy hyz }
  let _ : Finite W' := Finite.of_injective ULift.down ULift.down_injective
  let _ : Finite (WithUpperSet W') :=
    Finite.of_injective WithUpperSet.ofUpperSet WithUpperSet.ofUpperSet.injective
  refine ⟨WithUpperSet W', inferInstance, inferInstance, inferInstance, fun hvalid ↦ ?_⟩
  apply hnotvalid
  intro val w
  let ns := canonicalExtension (WithUpperSet W')
  let M : TopModel K (WithUpperSet W') :=
    ⟨fun k ↦ (ULift.down ∘ WithUpperSet.ofUpperSet) ⁻¹' val k⟩
  have hsat := (haloSatisfies_st_iff_kripke ns M (WithUpperSet.toUpperSet (ULift.up w)) φ).mp
    (hvalid ns M (WithUpperSet.toUpperSet (ULift.up w)))
  have hbridge : ∀ (ψ : ModalFormula K) (x : W),
      ψ.Satisfies (specializationSetRel (WithUpperSet W')) M.val
        (WithUpperSet.toUpperSet (ULift.up x)) ↔ ψ.Satisfies R val x := by
    intro ψ
    induction ψ with
    | var _ | top | bot => intro _; rfl
    | and α β ihα ihβ =>
      intro x
      simp only [ModalFormula.satisfies_and, ihα x, ihβ x]
    | or α β ihα ihβ =>
      intro x
      simp only [ModalFormula.satisfies_or, ihα x, ihβ x]
    | neg α ihα =>
      intro x
      simp only [ModalFormula.satisfies_neg, ihα x]
    | box α ihα =>
      intro x
      simp only [ModalFormula.satisfies_box]
      refine ⟨fun h y hxy ↦ (ihα y).mp (h (WithUpperSet.toUpperSet (ULift.up y))
        ((specializationSetRel_withUpperSet_iff _ _).mpr hxy)),
        fun h z hxz ↦ (ihα (WithUpperSet.ofUpperSet z).down).mpr
          (h (WithUpperSet.ofUpperSet z).down
            ((specializationSetRel_withUpperSet_iff _ _).mp hxz))⟩
    | dia α ihα =>
      intro x
      simp only [ModalFormula.satisfies_dia]
      refine ⟨fun ⟨z, hxz, hz⟩ ↦ ⟨(WithUpperSet.ofUpperSet z).down,
        (specializationSetRel_withUpperSet_iff _ _).mp hxz, (ihα _).mp hz⟩,
        fun ⟨y, hxy, hy⟩ ↦ ⟨WithUpperSet.toUpperSet (ULift.up y),
          (specializationSetRel_withUpperSet_iff _ _).mpr hxy, (ihα y).mpr hy⟩⟩
  exact (hbridge φ w).mp hsat

/-- Soundness and completeness of $\mathsf{S4}$ for $\Diamond_{\mathrm{st}}$ over Alexandroff
topological spaces. -/
theorem modalProvable_S4_iff_forall_alexandroffSpace_valid_st {φ : ModalFormula K} :
    ModalProvable .S4 φ ↔
      ∀ (Y : Type w) [TopologicalSpace Y] [AlexandrovDiscrete Y],
        HaloValidOnSpace Y (fun ns ↦ exclSt ns) φ := by
  refine ⟨fun hφ Y _ _ ↦ validOnSpace_st_of_modalProvable_S4 hφ, fun hall ↦ ?_⟩
  by_contra hnot
  obtain ⟨Y, _, tY, hAlex, hnotValid⟩ := exists_alexandroffSpace_countermodel_S4.{u, w} hnot
  exact hnotValid (@hall Y tY hAlex)

end PurelyStandardOperator

end Papers.arxiv_2606_31885
