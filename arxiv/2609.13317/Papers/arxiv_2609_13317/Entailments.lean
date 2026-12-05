module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnus Boman, "A Catalogue of Properties of
   Binary Relations: Entailments, Incompatibilities, and Independence Results", arXiv:2609.13317
   (v1), https://arxiv.org/abs/2609.13317. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13317.Defs

/-!
# Solo, Two-Premise, and Compound Relational Entailments

This module formalizes Section 5 of `arXiv:2609.13317v1`:
- **Solo entailments**: all single-premise
  implications among $\mathbf{P1}$--$\mathbf{P15}$ and the six-property positive closure of
  strong connexity ($\mathbf{P11}$).
- **Two-premise and compound entailments**
  (--): strong connexity decomposition
  ($\mathbf{P11} \Longleftrightarrow \mathbf{P1} + \mathbf{P12}$), irreflexivity clusters,
  symmetry and Euclideanness ($\mathbf{P4} + \mathbf{P7} \Longleftrightarrow
  \mathbf{P4} + \mathbf{P13}$), the $\mathrm{S5}$ equivalence-relation characterization
  ($\mathbf{P1} + \mathbf{P13} \Longleftrightarrow \mathbf{P1} + \mathbf{P4} + \mathbf{P7}$),
  strict weak orders, universal relation forcing ($\mathbf{P4} + \mathbf{P11}$), reflexivity on
  `relField R`, and all seven closure-reconciliation compound entailments.

## Main declarations

- `isDense_of_isRefl`, `isSerial_and_isDense_of_isRefl`, `isConvergent_of_isSymm`,
  `isIrrefl_of_isAsymm`, `isAntisymm_of_isAsymm`, `isIrrefl_and_isAntisymm_of_isAsymm`,
  `isIrrefl_of_isAntiTrans`, `isRefl_of_isStronglyConnex`, `isConnex_of_isStronglyConnex`,
  `isRefl_and_isConnex_of_isStronglyConnex`, `isWeaklyConnex_of_isConnex`,
  `isDense_of_isEuclidean`, `isConvergent_of_isEuclidean`, `isWeaklyConnex_of_isEuclidean`,
  `isDense_and_isConvergent_and_isWeaklyConnex_of_isEuclidean`, `isStronglyConnex_closure`.
- `isStronglyConnex_iff_isRefl_and_isConnex`, `isStronglyConnex_of_isRefl_of_isNegTrans`,
  `isAsymm_of_isIrrefl_of_isAntisymm`, `isAsymm_of_isIrrefl_of_isTrans`,
  `isSymm_and_isTrans_iff_isSymm_and_isEuclidean`,
  `isRefl_and_isEuclidean_iff_isRefl_and_isSymm_and_isTrans`,
  `isRefl_and_isEuclidean_iff_equivalence`, `tfae_s5`,
  `isSymm_and_isStronglyConnex_iff_eq_univ`, `refl_on_relField_of_isSymm_of_isTrans`.
- `isRefl_of_isSerial_of_isSymm_of_isTrans`,
  `isSymm_of_isSerial_of_isAntiTrans_of_isNegTrans`,
  `isSymm_of_isAntiTrans_of_isNegTrans_of_isConvergent`,
  `isConvergent_of_isSerial_of_isTrans_of_isNegTrans`,
  `isConvergent_of_isSerial_of_isTrans_of_isWeaklyConnex`,
  `isConvergent_of_isSerial_of_isAntiTrans_of_isWeaklyConnex`,
  `isConnex_of_isSerial_of_isSymm_of_isNegTrans_of_isWeaklyConnex`.

## Source correspondence

- `binary_relations_catalogue_Final.tex`:
  `isDense_of_isRefl`, `isSerial_and_isDense_of_isRefl`, `isConvergent_of_isSymm`,
  `isIrrefl_of_isAsymm`, `isAntisymm_of_isAsymm`, `isIrrefl_and_isAntisymm_of_isAsymm`,
  `isIrrefl_of_isAntiTrans`, `isRefl_of_isStronglyConnex`, `isConnex_of_isStronglyConnex`,
  `isRefl_and_isConnex_of_isStronglyConnex`, `isWeaklyConnex_of_isConnex`,
  `isDense_of_isEuclidean`, `isConvergent_of_isEuclidean`, `isWeaklyConnex_of_isEuclidean`,
  `isDense_and_isConvergent_and_isWeaklyConnex_of_isEuclidean`,
  `isConvergent_of_isStronglyConnex`, `isStronglyConnex_closure`.
- `binary_relations_catalogue_Final.tex`:
  `isStronglyConnex_of_isRefl_of_isConnex`, `isStronglyConnex_iff_isRefl_and_isConnex`,
  `isStronglyConnex_of_isRefl_of_isNegTrans`, `isAsymm_of_isIrrefl_of_isAntisymm`,
  `isAsymm_of_isIrrefl_of_isTrans`, `isAntisymm_of_isIrrefl_of_isTrans`,
  `isAsymm_and_isAntisymm_of_isIrrefl_of_isTrans`, `isTrans_of_isSymm_of_isEuclidean`,
  `isTrans_iff_isEuclidean_of_isSymm`, `isSymm_and_isTrans_iff_isSymm_and_isEuclidean`,
  `isSymm_of_isRefl_of_isEuclidean`, `isTrans_of_isRefl_of_isEuclidean`,
  `isSymm_and_isTrans_of_isRefl_of_isEuclidean`,
  `isRefl_and_isEuclidean_iff_isRefl_and_isSymm_and_isTrans`,
  `isRefl_and_isSymm_and_isTrans_iff_equivalence`, `isRefl_and_isEuclidean_iff_equivalence`,
  `tfae_s5`.
- `binary_relations_catalogue_Final.tex`:
  `isTrans_of_isSymm_of_isAntisymm`, `isEuclidean_of_isSymm_of_isAntisymm`,
  `isNegTrans_of_isTrans_of_isConnex`, `isNegTrans_of_isSymm_of_isConnex`,
  `isSerial_of_isSymm_of_isConnex`, `isTrans_of_isAntisymm_of_isNegTrans`,
  `isTrans_of_isAsymm_of_isNegTrans`, `isTrans_of_isAntisymm_of_isEuclidean`,
  `isTrans_of_isNegTrans_of_isEuclidean`, `isTrans_of_isConnex_of_isEuclidean`,
  `isNegTrans_of_isConnex_of_isEuclidean`, `isTrans_and_isNegTrans_of_isConnex_of_isEuclidean`,
  `isConvergent_of_isRefl_of_isWeaklyConnex`,
  `isEuclidean_of_isRefl_of_isSymm_of_isWeaklyConnex`,
  `eq_univ_of_isSymm_of_isStronglyConnex`, `isSymm_and_isStronglyConnex_iff_eq_univ`,
  `refl_on_relField_of_isSymm_of_isTrans`, `isRefl_of_isSerial_of_isSymm_of_isTrans`,
  `isSymm_of_isSerial_of_isAntiTrans_of_isNegTrans`,
  `isSymm_of_isAntiTrans_of_isNegTrans_of_isConvergent`,
  `isConvergent_of_isSerial_of_isTrans_of_isNegTrans`,
  `isConvergent_of_isSerial_of_isTrans_of_isWeaklyConnex`,
  `isConvergent_of_isSerial_of_isAntiTrans_of_isWeaklyConnex`,
  `isConnex_of_isSerial_of_isSymm_of_isNegTrans_of_isWeaklyConnex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_13317

open SetRel

universe u

section RelationalEntailments

variable {D : Type u}

/-! ### Section 5.1: Solo entailments -/

/-- Solo entailment $\mathbf{P1} \Rightarrow \mathbf{P10}$: every reflexive binary relation is
dense. -/
theorem isDense_of_isRefl {R : SetRel D D} (h : R.IsRefl) : IsDense R :=
  fun x _ hxy ↦ ⟨x, h.refl x, hxy⟩

/-- Solo entailment $\mathbf{P1} \Rightarrow \mathbf{P3} + \mathbf{P10}$: every reflexive binary
relation is both serial and dense. -/
theorem isSerial_and_isDense_of_isRefl {R : SetRel D D} (h : R.IsRefl) :
    R.IsSerial ∧ IsDense R :=
  ⟨@SetRel.isSerial_of_isRefl D R h, isDense_of_isRefl h⟩

/-- Solo entailment $\mathbf{P4} \Rightarrow \mathbf{P14}$: every symmetric binary relation is
convergent. -/
theorem isConvergent_of_isSymm {R : SetRel D D} (h : R.IsSymm) : IsConvergent R :=
  fun x _ _ hxy hxz ↦ ⟨x, h.symm _ _ hxy, h.symm _ _ hxz⟩

/-- Solo entailment $\mathbf{P6} \Rightarrow \mathbf{P2}$: every asymmetric binary relation is
irreflexive. -/
theorem isIrrefl_of_isAsymm {R : SetRel D D} (h : IsAsymm R) : R.IsIrrefl :=
  ⟨fun _ hxx ↦ h hxx hxx⟩

/-- Solo entailment $\mathbf{P6} \Rightarrow \mathbf{P5}$: every asymmetric binary relation is
antisymmetric. -/
theorem isAntisymm_of_isAsymm {R : SetRel D D} (h : IsAsymm R) :
    PaperLib.SetRel.IsAntisymm R :=
  ⟨fun _ _ hxy hyx ↦ False.elim (h hxy hyx)⟩

/-- Solo entailment $\mathbf{P6} \Rightarrow \mathbf{P2} + \mathbf{P5}$: every asymmetric binary
relation is both irreflexive and antisymmetric. -/
theorem isIrrefl_and_isAntisymm_of_isAsymm {R : SetRel D D} (h : IsAsymm R) :
    R.IsIrrefl ∧ PaperLib.SetRel.IsAntisymm R :=
  ⟨isIrrefl_of_isAsymm h, isAntisymm_of_isAsymm h⟩

/-- Solo entailment $\mathbf{P8} \Rightarrow \mathbf{P2}$: every anti-transitive binary relation is
irreflexive. -/
theorem isIrrefl_of_isAntiTrans {R : SetRel D D} (h : IsAntiTrans R) : R.IsIrrefl :=
  ⟨fun _ hxx ↦ h hxx hxx hxx⟩

/-- Solo entailment $\mathbf{P11} \Rightarrow \mathbf{P1}$: every strongly connex binary relation is
reflexive. -/
theorem isRefl_of_isStronglyConnex {R : SetRel D D} (h : IsStronglyConnex R) : R.IsRefl :=
  ⟨fun x ↦ (h x x).elim id id⟩

/-- Solo entailment $\mathbf{P11} \Rightarrow \mathbf{P12}$: every strongly connex binary relation
is connex. -/
theorem isConnex_of_isStronglyConnex {R : SetRel D D} (h : IsStronglyConnex R) : IsConnex R :=
  fun x y ↦ (h x y).elim Or.inl (fun hyx ↦ Or.inr (Or.inl hyx))

/-- Solo entailment $\mathbf{P11} \Rightarrow \mathbf{P1} + \mathbf{P12}$: every strongly connex
binary relation is both reflexive and connex. -/
theorem isRefl_and_isConnex_of_isStronglyConnex {R : SetRel D D} (h : IsStronglyConnex R) :
    R.IsRefl ∧ IsConnex R :=
  ⟨isRefl_of_isStronglyConnex h, isConnex_of_isStronglyConnex h⟩

/-- Solo entailment $\mathbf{P12} \Rightarrow \mathbf{P15}$: every connex binary relation is weakly
connex. -/
theorem isWeaklyConnex_of_isConnex {R : SetRel D D} (h : IsConnex R) : IsWeaklyConnex R :=
  fun _ y z _ _ ↦ h y z

/-- Solo entailment $\mathbf{P13} \Rightarrow \mathbf{P10}$: every Euclidean binary relation is
dense. -/
theorem isDense_of_isEuclidean {R : SetRel D D} (h : R.IsEuclidean) : IsDense R :=
  fun _ y hxy ↦ ⟨y, hxy, h hxy hxy⟩

/-- Solo entailment $\mathbf{P13} \Rightarrow \mathbf{P14}$: every Euclidean binary relation is
convergent. -/
theorem isConvergent_of_isEuclidean {R : SetRel D D} (h : R.IsEuclidean) : IsConvergent R :=
  fun _ y _ hxy hxz ↦ ⟨y, h hxy hxy, h hxz hxy⟩

/-- Solo entailment $\mathbf{P13} \Rightarrow \mathbf{P15}$: every Euclidean binary relation is
weakly connex. -/
theorem isWeaklyConnex_of_isEuclidean {R : SetRel D D} (h : R.IsEuclidean) : IsWeaklyConnex R :=
  fun _ _ _ hxy hxz ↦ Or.inl (h hxy hxz)

/-- Solo entailment $\mathbf{P13} \Rightarrow \mathbf{P10} + \mathbf{P14} + \mathbf{P15}$: every
Euclidean binary relation is dense, convergent, and weakly connex. -/
theorem isDense_and_isConvergent_and_isWeaklyConnex_of_isEuclidean
    {R : SetRel D D} (h : R.IsEuclidean) :
    IsDense R ∧ IsConvergent R ∧ IsWeaklyConnex R :=
  ⟨isDense_of_isEuclidean h, isConvergent_of_isEuclidean h, isWeaklyConnex_of_isEuclidean h⟩

/-- Strong connexity ($\mathbf{P11}$) entails convergence ($\mathbf{P14}$). -/
theorem isConvergent_of_isStronglyConnex {R : SetRel D D} (h : IsStronglyConnex R) :
    IsConvergent R := by
  have h1 := isRefl_of_isStronglyConnex h
  intro _ y z _ _
  rcases h y z with hyz | hzy
  · exact ⟨z, hyz, h1.refl z⟩
  · exact ⟨y, h1.refl y, hzy⟩

/-- Full positive solo-closure of strong connexity ($\mathbf{P11}$): strong connexity entails
reflexivity ($\mathbf{P1}$), seriality ($\mathbf{P3}$), density ($\mathbf{P10}$), connexity
($\mathbf{P12}$), convergence ($\mathbf{P14}$), and weak connexity ($\mathbf{P15}$). -/
theorem isStronglyConnex_closure {R : SetRel D D} (h : IsStronglyConnex R) :
    R.IsRefl ∧ R.IsSerial ∧ IsDense R ∧ IsConnex R ∧ IsConvergent R ∧ IsWeaklyConnex R := by
  have h1 := isRefl_of_isStronglyConnex h
  have h12 := isConnex_of_isStronglyConnex h
  exact ⟨h1, @SetRel.isSerial_of_isRefl D R h1, isDense_of_isRefl h1, h12,
    isConvergent_of_isStronglyConnex h, isWeaklyConnex_of_isConnex h12⟩

/-! ### Section 5.2: Two-premise and compound entailments -/

/-- Compound entailment $\mathbf{P1} + \mathbf{P12} \Rightarrow \mathbf{P11}$: a reflexive and
connex binary relation is strongly connex. -/
theorem isStronglyConnex_of_isRefl_of_isConnex {R : SetRel D D}
    (h1 : R.IsRefl) (h12 : IsConnex R) : IsStronglyConnex R := by
  intro x y
  rcases h12 x y with hxy | hyx | rfl
  · exact Or.inl hxy
  · exact Or.inr hyx
  · exact Or.inl (h1.refl x)

/-- Decomposition of strong connexity:
$\mathbf{P11} \Longleftrightarrow \mathbf{P1} + \mathbf{P12}$. -/
theorem isStronglyConnex_iff_isRefl_and_isConnex {R : SetRel D D} :
    IsStronglyConnex R ↔ R.IsRefl ∧ IsConnex R :=
  ⟨isRefl_and_isConnex_of_isStronglyConnex,
    fun ⟨h1, h12⟩ ↦ isStronglyConnex_of_isRefl_of_isConnex h1 h12⟩

/-- Compound entailment $\mathbf{P1} + \mathbf{P9} \Rightarrow \mathbf{P11}$: every reflexive and
negatively transitive binary relation is strongly connex. -/
theorem isStronglyConnex_of_isRefl_of_isNegTrans {R : SetRel D D}
    (h1 : R.IsRefl) (h9 : IsNegTrans R) : IsStronglyConnex R := by
  intro x y
  by_cases hxy : (x, y) ∈ R
  · exact Or.inl hxy
  · by_cases hyx : (y, x) ∈ R
    · exact Or.inr hyx
    · exact False.elim (h9 hxy hyx (h1.refl x))

/-- Compound entailment $\mathbf{P2} + \mathbf{P5} \Rightarrow \mathbf{P6}$: every irreflexive and
antisymmetric binary relation is asymmetric. -/
theorem isAsymm_of_isIrrefl_of_isAntisymm {R : SetRel D D}
    (h2 : R.IsIrrefl) (h5 : PaperLib.SetRel.IsAntisymm R) : IsAsymm R := by
  intro x y hxy hyx
  have hxy_eq := @PaperLib.SetRel.antisymm _ R h5 _ _ hxy hyx
  subst hxy_eq
  exact h2.irrefl x hxy

/-- Compound entailment $\mathbf{P2} + \mathbf{P7} \Rightarrow \mathbf{P6}$: every irreflexive and
transitive binary relation (strict partial order) is asymmetric. -/
theorem isAsymm_of_isIrrefl_of_isTrans {R : SetRel D D}
    (h2 : R.IsIrrefl) (h7 : R.IsTrans) : IsAsymm R :=
  fun x _ hxy hyx ↦ h2.irrefl x (h7.trans _ _ _ hxy hyx)

/-- Every strict partial order ($\mathbf{P2} + \mathbf{P7}$) is antisymmetric ($\mathbf{P5}$). -/
theorem isAntisymm_of_isIrrefl_of_isTrans {R : SetRel D D}
    (h2 : R.IsIrrefl) (h7 : R.IsTrans) : PaperLib.SetRel.IsAntisymm R :=
  isAntisymm_of_isAsymm (isAsymm_of_isIrrefl_of_isTrans h2 h7)

/-- Every strict partial order ($\mathbf{P2} + \mathbf{P7}$) is both asymmetric ($\mathbf{P6}$) and
antisymmetric ($\mathbf{P5}$). -/
theorem isAsymm_and_isAntisymm_of_isIrrefl_of_isTrans {R : SetRel D D}
    (h2 : R.IsIrrefl) (h7 : R.IsTrans) : IsAsymm R ∧ PaperLib.SetRel.IsAntisymm R :=
  ⟨isAsymm_of_isIrrefl_of_isTrans h2 h7, isAntisymm_of_isIrrefl_of_isTrans h2 h7⟩

/-- Compound entailment $\mathbf{P4} + \mathbf{P13} \Rightarrow \mathbf{P7}$: every symmetric and
Euclidean binary relation is transitive. -/
theorem isTrans_of_isSymm_of_isEuclidean {R : SetRel D D}
    (h4 : R.IsSymm) (h13 : R.IsEuclidean) : R.IsTrans :=
  ⟨fun _ _ _ hxy hyz ↦ h13 (h4.symm _ _ hxy) hyz⟩

/-- For a symmetric binary relation, transitivity and Euclideanness are equivalent. -/
theorem isTrans_iff_isEuclidean_of_isSymm {R : SetRel D D} (h4 : R.IsSymm) :
    R.IsTrans ↔ R.IsEuclidean :=
  ⟨fun h7 ↦ @SetRel.isEuclidean_of_isSymm_of_isTrans D R h4 h7,
    isTrans_of_isSymm_of_isEuclidean h4⟩

/-- Symmetry plus transitivity is equivalent to symmetry plus Euclideanness:
$\mathbf{P4} + \mathbf{P7} \Longleftrightarrow \mathbf{P4} + \mathbf{P13}$. -/
theorem isSymm_and_isTrans_iff_isSymm_and_isEuclidean {R : SetRel D D} :
    R.IsSymm ∧ R.IsTrans ↔ R.IsSymm ∧ R.IsEuclidean :=
  and_congr_right isTrans_iff_isEuclidean_of_isSymm

/-- Compound entailment $\mathbf{P1} + \mathbf{P13} \Rightarrow \mathbf{P4}$: every reflexive and
Euclidean binary relation is symmetric. -/
theorem isSymm_of_isRefl_of_isEuclidean {R : SetRel D D}
    (h1 : R.IsRefl) (h13 : R.IsEuclidean) : R.IsSymm :=
  ⟨fun x _ hxy ↦ h13 hxy (h1.refl x)⟩

/-- Compound entailment $\mathbf{P1} + \mathbf{P13} \Rightarrow \mathbf{P7}$: every reflexive and
Euclidean binary relation is transitive. -/
theorem isTrans_of_isRefl_of_isEuclidean {R : SetRel D D}
    (h1 : R.IsRefl) (h13 : R.IsEuclidean) : R.IsTrans :=
  isTrans_of_isSymm_of_isEuclidean (isSymm_of_isRefl_of_isEuclidean h1 h13) h13

/-- Compound entailment $\mathbf{P1} + \mathbf{P13} \Rightarrow \mathbf{P4} + \mathbf{P7}$: every
reflexive and Euclidean binary relation is both symmetric and transitive. -/
theorem isSymm_and_isTrans_of_isRefl_of_isEuclidean {R : SetRel D D}
    (h1 : R.IsRefl) (h13 : R.IsEuclidean) : R.IsSymm ∧ R.IsTrans :=
  ⟨isSymm_of_isRefl_of_isEuclidean h1 h13, isTrans_of_isRefl_of_isEuclidean h1 h13⟩

/-- Equivalence of the $\mathrm{S5}$ frame conditions:
$\mathbf{P1} + \mathbf{P13} \Longleftrightarrow \mathbf{P1} + \mathbf{P4} + \mathbf{P7}$. -/
theorem isRefl_and_isEuclidean_iff_isRefl_and_isSymm_and_isTrans {R : SetRel D D} :
    R.IsRefl ∧ R.IsEuclidean ↔ R.IsRefl ∧ R.IsSymm ∧ R.IsTrans :=
  ⟨fun ⟨h1, h13⟩ ↦ ⟨h1, isSymm_and_isTrans_of_isRefl_of_isEuclidean h1 h13⟩,
    fun ⟨h1, h4, h7⟩ ↦ ⟨h1, @SetRel.isEuclidean_of_isSymm_of_isTrans D R h4 h7⟩⟩

/-- A binary relation satisfies $\mathbf{P1} + \mathbf{P4} + \mathbf{P7}$ if and only if it is an
equivalence relation (`Equivalence (· ~[R] ·)`). -/
theorem isRefl_and_isSymm_and_isTrans_iff_equivalence {R : SetRel D D} :
    R.IsRefl ∧ R.IsSymm ∧ R.IsTrans ↔ Equivalence (· ~[R] ·) :=
  ⟨fun ⟨h1, h4, h7⟩ ↦ ⟨h1.refl, fun hxy ↦ h4.symm _ _ hxy, fun hxy hyz ↦ h7.trans _ _ _ hxy hyz⟩,
    fun h ↦ ⟨⟨h.refl⟩, ⟨fun _ _ hxy ↦ h.symm hxy⟩, ⟨fun _ _ _ hxy hyz ↦ h.trans hxy hyz⟩⟩⟩

/-- A binary relation satisfies $\mathbf{P1} + \mathbf{P13}$ if and only if it is an equivalence
relation (`Equivalence (· ~[R] ·)`). -/
theorem isRefl_and_isEuclidean_iff_equivalence {R : SetRel D D} :
    R.IsRefl ∧ R.IsEuclidean ↔ Equivalence (· ~[R] ·) :=
  isRefl_and_isEuclidean_iff_isRefl_and_isSymm_and_isTrans.trans
    isRefl_and_isSymm_and_isTrans_iff_equivalence

/-- Three-way `List.TFAE` equivalence for the $\mathrm{S5}$ equivalence-relation cluster:
$\mathbf{P1} + \mathbf{P13}$, $\mathbf{P1} + \mathbf{P4} + \mathbf{P7}$, and
`Equivalence (· ~[R] ·)`. -/
theorem tfae_s5 (R : SetRel D D) :
    List.TFAE
      [R.IsRefl ∧ R.IsEuclidean,
       R.IsRefl ∧ R.IsSymm ∧ R.IsTrans,
       Equivalence (· ~[R] ·)] := by
  tfae_have 1 ↔ 2 := isRefl_and_isEuclidean_iff_isRefl_and_isSymm_and_isTrans
  tfae_have 2 ↔ 3 := isRefl_and_isSymm_and_isTrans_iff_equivalence
  tfae_finish

/-- Compound entailment $\mathbf{P4} + \mathbf{P5} \Rightarrow \mathbf{P7}$: every symmetric and
antisymmetric binary relation is transitive. -/
theorem isTrans_of_isSymm_of_isAntisymm {R : SetRel D D}
    (h4 : R.IsSymm) (h5 : PaperLib.SetRel.IsAntisymm R) : R.IsTrans := by
  refine ⟨fun x y z hxy hyz ↦ ?_⟩
  have hxy_eq : x = y := @PaperLib.SetRel.antisymm _ R h5 _ _ hxy (h4.symm _ _ hxy)
  subst hxy_eq
  exact hyz

/-- Compound entailment $\mathbf{P4} + \mathbf{P5} \Rightarrow \mathbf{P13}$: every symmetric and
antisymmetric binary relation is Euclidean. -/
theorem isEuclidean_of_isSymm_of_isAntisymm {R : SetRel D D}
    (h4 : R.IsSymm) (h5 : PaperLib.SetRel.IsAntisymm R) : R.IsEuclidean :=
  @SetRel.isEuclidean_of_isSymm_of_isTrans D R h4 (isTrans_of_isSymm_of_isAntisymm h4 h5)

/-- Compound entailment $\mathbf{P7} + \mathbf{P12} \Rightarrow \mathbf{P9}$: every transitive and
connex binary relation is negatively transitive. -/
theorem isNegTrans_of_isTrans_of_isConnex {R : SetRel D D}
    (h7 : R.IsTrans) (h12 : IsConnex R) : IsNegTrans R := by
  intro x y z hxy hyz hxz
  rcases h12 x y with hxy' | hyx | rfl
  · exact hxy hxy'
  · rcases h12 y z with hyz' | hzy | rfl
    · exact hyz hyz'
    · exact hxy (h7.trans _ _ _ hxz hzy)
    · exact hxy hxz
  · exact hyz hxz

/-- Compound entailment $\mathbf{P4} + \mathbf{P12} \Rightarrow \mathbf{P9}$: every symmetric and
connex binary relation is negatively transitive. -/
theorem isNegTrans_of_isSymm_of_isConnex {R : SetRel D D}
    (h4 : R.IsSymm) (h12 : IsConnex R) : IsNegTrans R := by
  intro x y z hxy hyz hxz
  rcases h12 x y with hxy' | hyx | rfl
  · exact hxy hxy'
  · exact hxy (h4.symm _ _ hyx)
  · exact hyz hxz

/-- On a domain $D$ with at least two distinct elements, every symmetric and connex binary relation
is serial ($\mathbf{P4} + \mathbf{P12} \Rightarrow \mathbf{P3}$ for $|D| \ge 2$). -/
theorem isSerial_of_isSymm_of_isConnex [Nontrivial D] {R : SetRel D D}
    (h4 : R.IsSymm) (h12 : IsConnex R) : R.IsSerial := by
  intro x
  obtain ⟨y, hyx_ne⟩ := exists_ne x
  rcases h12 x y with hxy | hyx | hxy_eq
  · exact ⟨y, hxy⟩
  · exact ⟨y, h4.symm _ _ hyx⟩
  · exact False.elim (hyx_ne hxy_eq.symm)

/-- Compound entailment $\mathbf{P5} + \mathbf{P9} \Rightarrow \mathbf{P7}$: every antisymmetric and
negatively transitive binary relation is transitive. -/
theorem isTrans_of_isAntisymm_of_isNegTrans {R : SetRel D D}
    (h5 : PaperLib.SetRel.IsAntisymm R) (h9 : IsNegTrans R) : R.IsTrans := by
  refine ⟨fun x y z hxy hyz ↦ ?_⟩
  by_contra hxz
  have hyx : (y, x) ∈ R := by
    by_contra hnyx
    exact h9 hnyx hxz hyz
  have hxy_eq : x = y := @PaperLib.SetRel.antisymm _ R h5 _ _ hxy hyx
  subst hxy_eq
  exact hxz hyz

/-- Compound entailment $\mathbf{P6} + \mathbf{P9} \Rightarrow \mathbf{P7}$: every asymmetric and
negatively transitive binary relation (strict weak order) is transitive. -/
theorem isTrans_of_isAsymm_of_isNegTrans {R : SetRel D D}
    (h6 : IsAsymm R) (h9 : IsNegTrans R) : R.IsTrans :=
  isTrans_of_isAntisymm_of_isNegTrans (isAntisymm_of_isAsymm h6) h9

/-- Compound entailment $\mathbf{P5} + \mathbf{P13} \Rightarrow \mathbf{P7}$: every antisymmetric
and Euclidean binary relation is transitive. -/
theorem isTrans_of_isAntisymm_of_isEuclidean {R : SetRel D D}
    (h5 : PaperLib.SetRel.IsAntisymm R) (h13 : R.IsEuclidean) : R.IsTrans := by
  refine ⟨fun x y z hxy hyz ↦ ?_⟩
  have hyy : (y, y) ∈ R := h13 hxy hxy
  have hzy : (z, y) ∈ R := h13 hyz hyy
  have hyz_eq : y = z := @PaperLib.SetRel.antisymm _ R h5 _ _ hyz hzy
  subst hyz_eq
  exact hxy

/-- Compound entailment $\mathbf{P9} + \mathbf{P13} \Rightarrow \mathbf{P7}$: every negatively
transitive and Euclidean binary relation is transitive. -/
theorem isTrans_of_isNegTrans_of_isEuclidean {R : SetRel D D}
    (h9 : IsNegTrans R) (h13 : R.IsEuclidean) : R.IsTrans := by
  refine ⟨fun x y z hxy hyz ↦ ?_⟩
  by_contra hxz
  have hyx : (y, x) ∈ R := by
    by_contra hnyx
    exact h9 hnyx hxz hyz
  exact hxz (h13 hyx hyz)

/-- Compound entailment $\mathbf{P12} + \mathbf{P13} \Rightarrow \mathbf{P7}$: every connex and
Euclidean binary relation is transitive. -/
theorem isTrans_of_isConnex_of_isEuclidean {R : SetRel D D}
    (h12 : IsConnex R) (h13 : R.IsEuclidean) : R.IsTrans := by
  refine ⟨fun x y z hxy hyz ↦ ?_⟩
  have hyy : (y, y) ∈ R := h13 hxy hxy
  rcases h12 x z with hxz | hzx | hxz_eq
  · exact hxz
  · have hzy : (z, y) ∈ R := h13 hyz hyy
    have hyx : (y, x) ∈ R := h13 hzy hzx
    exact h13 hyx hyz
  · subst hxz_eq
    exact h13 hyz hyz

/-- Compound entailment $\mathbf{P12} + \mathbf{P13} \Rightarrow \mathbf{P9}$: every connex and
Euclidean binary relation is negatively transitive. -/
theorem isNegTrans_of_isConnex_of_isEuclidean {R : SetRel D D}
    (h12 : IsConnex R) (h13 : R.IsEuclidean) : IsNegTrans R :=
  isNegTrans_of_isTrans_of_isConnex (isTrans_of_isConnex_of_isEuclidean h12 h13) h12

/-- Compound entailment $\mathbf{P12} + \mathbf{P13} \Rightarrow \mathbf{P7} + \mathbf{P9}$: every
connex and Euclidean binary relation is both transitive and negatively transitive. -/
theorem isTrans_and_isNegTrans_of_isConnex_of_isEuclidean {R : SetRel D D}
    (h12 : IsConnex R) (h13 : R.IsEuclidean) : R.IsTrans ∧ IsNegTrans R :=
  ⟨isTrans_of_isConnex_of_isEuclidean h12 h13, isNegTrans_of_isConnex_of_isEuclidean h12 h13⟩

/-- Compound entailment $\mathbf{P1} + \mathbf{P15} \Rightarrow \mathbf{P14}$: every reflexive and
weakly connex binary relation is convergent. -/
theorem isConvergent_of_isRefl_of_isWeaklyConnex {R : SetRel D D}
    (h1 : R.IsRefl) (h15 : IsWeaklyConnex R) : IsConvergent R := by
  intro x y z hxy hxz
  rcases h15 hxy hxz with hyz | hzy | rfl
  · exact ⟨z, hyz, h1.refl z⟩
  · exact ⟨y, h1.refl y, hzy⟩
  · exact ⟨y, h1.refl y, h1.refl y⟩

/-- Compound entailment $\mathbf{P1} + \mathbf{P4} + \mathbf{P15} \Rightarrow \mathbf{P13}$: every
reflexive, symmetric, and weakly connex binary relation is Euclidean. -/
theorem isEuclidean_of_isRefl_of_isSymm_of_isWeaklyConnex {R : SetRel D D}
    (h1 : R.IsRefl) (h4 : R.IsSymm) (h15 : IsWeaklyConnex R) : R.IsEuclidean := by
  intro x y z hxy hxz
  rcases h15 hxy hxz with hyz | hzy | rfl
  · exact hyz
  · exact h4.symm _ _ hzy
  · exact h1.refl y

/-- Symmetry and strong connexity ($\mathbf{P4} + \mathbf{P11}$) force the universal relation
$R = D \times D$. -/
theorem eq_univ_of_isSymm_of_isStronglyConnex {R : SetRel D D}
    (h4 : R.IsSymm) (h11 : IsStronglyConnex R) : R = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro ⟨x, y⟩
  rcases h11 x y with hxy | hyx
  · exact hxy
  · exact h4.symm _ _ hyx

/-- A binary relation is both symmetric and strongly connex if and only if it is the universal
relation `Set.univ`. -/
theorem isSymm_and_isStronglyConnex_iff_eq_univ {R : SetRel D D} :
    R.IsSymm ∧ IsStronglyConnex R ↔ R = Set.univ := by
  refine ⟨fun ⟨h4, h11⟩ ↦ eq_univ_of_isSymm_of_isStronglyConnex h4 h11, ?_⟩
  rintro rfl
  exact ⟨SetRel.isSymm_univ, fun _ _ ↦ Or.inl trivial⟩

/-- Every symmetric and transitive binary relation is reflexive on its field `relField R`. -/
theorem refl_on_relField_of_isSymm_of_isTrans {R : SetRel D D}
    (h4 : R.IsSymm) (h7 : R.IsTrans) ⦃x : D⦄ (hx : x ∈ relField R) : (x, x) ∈ R := by
  rw [mem_relField_iff] at hx
  obtain ⟨y, hxy | hyx⟩ := hx
  · exact h7.trans _ _ _ hxy (h4.symm _ _ hxy)
  · exact h7.trans _ _ _ (h4.symm _ _ hyx) hyx

/-- Compound entailment $\mathbf{P3} + \mathbf{P4} + \mathbf{P7} \Rightarrow \mathbf{P1}$: every
serial, symmetric, and transitive binary relation is reflexive. -/
theorem isRefl_of_isSerial_of_isSymm_of_isTrans {R : SetRel D D}
    (h3 : R.IsSerial) (h4 : R.IsSymm) (h7 : R.IsTrans) : R.IsRefl := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨y, hxy⟩ := h3 x
  exact h7.trans _ _ _ hxy (h4.symm _ _ hxy)

/-- Compound entailment $\mathbf{P3} + \mathbf{P8} + \mathbf{P9} \Rightarrow \mathbf{P4}$: every
serial, anti-transitive, and negatively transitive binary relation is symmetric. -/
theorem isSymm_of_isSerial_of_isAntiTrans_of_isNegTrans {R : SetRel D D}
    (h3 : R.IsSerial) (h8 : IsAntiTrans R) (h9 : IsNegTrans R) : R.IsSymm := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨z, hyz⟩ := h3 y
  have hnxz : (x, z) ∉ R := h8 hxy hyz
  by_contra hnyx
  exact h9 hnyx hnxz hyz

/-- Compound entailment $\mathbf{P8} + \mathbf{P9} + \mathbf{P14} \Rightarrow \mathbf{P4}$: every
anti-transitive, negatively transitive, and convergent binary relation is symmetric. -/
theorem isSymm_of_isAntiTrans_of_isNegTrans_of_isConvergent {R : SetRel D D}
    (h8 : IsAntiTrans R) (h9 : IsNegTrans R) (h14 : IsConvergent R) : R.IsSymm := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨w, hyw, _⟩ := h14 hxy hxy
  have hnxw : (x, w) ∉ R := h8 hxy hyw
  by_contra hnyx
  exact h9 hnyx hnxw hyw

/-- Compound entailment $\mathbf{P3} + \mathbf{P7} + \mathbf{P9} \Rightarrow \mathbf{P14}$: every
serial, transitive, and negatively transitive binary relation is convergent. -/
theorem isConvergent_of_isSerial_of_isTrans_of_isNegTrans {R : SetRel D D}
    (h3 : R.IsSerial) (h7 : R.IsTrans) (h9 : IsNegTrans R) : IsConvergent R := by
  intro x y z hxy hxz
  by_cases hyz : (y, z) ∈ R
  · obtain ⟨w, hzw⟩ := h3 z
    exact ⟨w, h7.trans _ _ _ hyz hzw, hzw⟩
  · obtain ⟨w, hyw⟩ := h3 y
    have hzw : (z, w) ∈ R := by
      by_contra hnzw
      exact h9 hyz hnzw hyw
    exact ⟨w, hyw, hzw⟩

/-- Compound entailment $\mathbf{P3} + \mathbf{P7} + \mathbf{P15} \Rightarrow \mathbf{P14}$: every
serial, transitive, and weakly connex binary relation is convergent. -/
theorem isConvergent_of_isSerial_of_isTrans_of_isWeaklyConnex {R : SetRel D D}
    (h3 : R.IsSerial) (h7 : R.IsTrans) (h15 : IsWeaklyConnex R) : IsConvergent R := by
  intro x y z hxy hxz
  rcases h15 hxy hxz with hyz | hzy | rfl
  · obtain ⟨w, hzw⟩ := h3 z
    exact ⟨w, h7.trans _ _ _ hyz hzw, hzw⟩
  · obtain ⟨w, hyw⟩ := h3 y
    exact ⟨w, hyw, h7.trans _ _ _ hzy hyw⟩
  · obtain ⟨w, hyw⟩ := h3 y
    exact ⟨w, hyw, hyw⟩

/-- Compound entailment $\mathbf{P3} + \mathbf{P8} + \mathbf{P15} \Rightarrow \mathbf{P14}$: every
serial, anti-transitive, and weakly connex binary relation is convergent. -/
theorem isConvergent_of_isSerial_of_isAntiTrans_of_isWeaklyConnex {R : SetRel D D}
    (h3 : R.IsSerial) (h8 : IsAntiTrans R) (h15 : IsWeaklyConnex R) : IsConvergent R := by
  intro x y z hxy hxz
  rcases h15 hxy hxz with hyz | hzy | rfl
  · exact False.elim (h8 hxy hyz hxz)
  · exact False.elim (h8 hxz hzy hxy)
  · obtain ⟨w, hyw⟩ := h3 y
    exact ⟨w, hyw, hyw⟩

/-- Compound entailment $\mathbf{P3} + \mathbf{P4} + \mathbf{P9} + \mathbf{P15} \Rightarrow
\mathbf{P12}$: every serial, symmetric, negatively transitive, and weakly connex binary relation is
connex. -/
theorem isConnex_of_isSerial_of_isSymm_of_isNegTrans_of_isWeaklyConnex {R : SetRel D D}
    (h3 : R.IsSerial) (h4 : R.IsSymm) (h9 : IsNegTrans R) (h15 : IsWeaklyConnex R) :
    IsConnex R := by
  intro x y
  by_cases hxy : (x, y) ∈ R
  · exact Or.inl hxy
  · obtain ⟨z, hxz⟩ := h3 x
    have hyz : (y, z) ∈ R := by
      by_contra hnyz
      exact h9 hxy hnyz hxz
    exact h15 (h4.symm _ _ hxz) (h4.symm _ _ hyz)

end RelationalEntailments

end Papers.arxiv_2609_13317
