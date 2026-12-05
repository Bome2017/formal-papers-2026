module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Perera-Lago, Alvaro Torras-Casas,
   Rocio Gonzalez-Diaz, "L-fuzzy simplicial homology", arXiv:2604.08166 (v1),
   https://arxiv.org/abs/2604.08166v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2604_08166.FuzzySubcomplexes
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex

/-!
# Oriented Simplices, Simplicial Chain Complexes, and Crisp Simplicial Homology

This module formalizes the crisp simplicial homology foundations in Section 6 of
Javier Perera-Lago, Alvaro Torras-Casas, and Rocio Gonzalez-Diaz,
*L-fuzzy simplicial homology* (`arXiv:2604.08166v1`), under standard Lean axioms:

1. **Uniform $\mathbb{Z}$-graded simplices and oriented simplices** (`Simplex`, `OrientedSimplex`,
   `posOrientation`, `sameOrientation`, `IsPositivelyOriented`, `IsNegativelyOriented`):
   $\mathbb{Z}$-graded simplex carriers avoiding natural-number subtraction truncation, factorial
   enumeration of vertex orderings, the even-permutation orientation equivalence relation, positive
   and negative orientation dichotomy, and automatic positive orientation of $0$-simplices.
2. **Crisp chain modules, alternating boundary operators, chain complexes, and crisp homology**
   (`ChainModule`, `chainBasis`, `orientedChain`, `boundaryMap`, `boundaryNext`,
   `chainEquivTauCeti`, `cycleSubmodule`, `boundarySubmodule`, `simplicialChainComplex`,
   `HomologyModule`, `chainInclusion`): free modules on positively oriented simplices, signed
   embeddings of oriented simplices, compatibility with `TauCeti.OrderedSimplicialChain`,
   $\partial_d \circ \partial_{d+1} = 0$ in all integer degrees, $\mathbb{Z}$-graded chain
   complexes, crisp homology quotient modules $H_d = Z_d / B_d$, and functorial chain inclusions.

## Main declarations

- `Papers.arxiv_2604_08166.Simplex`, `Papers.arxiv_2604_08166.OrientedSimplex`,
  `Papers.arxiv_2604_08166.posOrientation`, `Papers.arxiv_2604_08166.sameOrientation`,
  `Papers.arxiv_2604_08166.IsPositivelyOriented`,
  `Papers.arxiv_2604_08166.IsNegativelyOriented`.
- `Papers.arxiv_2604_08166.ChainModule`, `Papers.arxiv_2604_08166.chainBasis`,
  `Papers.arxiv_2604_08166.orientedChain`, `Papers.arxiv_2604_08166.simplexFace`,
  `Papers.arxiv_2604_08166.boundaryMap`, `Papers.arxiv_2604_08166.boundaryNext`,
  `Papers.arxiv_2604_08166.chainEquivTauCeti`, `Papers.arxiv_2604_08166.cycleSubmodule`,
  `Papers.arxiv_2604_08166.boundarySubmodule`, `Papers.arxiv_2604_08166.simplicialChainComplex`,
  `Papers.arxiv_2604_08166.HomologyModule`, `Papers.arxiv_2604_08166.homologyMk`,
  `Papers.arxiv_2604_08166.chainInclusion`.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2604.08166v1`):

- `\label{sec:fuzhom}`, `\label{def:oriented}` (lines 712–731): `Simplex`, `isEmpty_simplex_of_neg`,
  `simplexEquivSimplicesOfDim`, `OrientedSimplex`, `posOrientation`, `orientedSimplexPermEquiv`,
  `card_orientedSimplex`, `sameOrientation`, `orientedSimplexSetoid`, `IsPositivelyOriented`,
  `IsNegativelyOriented`, `isPositivelyOriented_or_isNegativelyOriented`,
  `isPositivelyOriented_zero`, `two_simplex_orientation_examples`.
- `\label{def:chain}` (lines 732–749): `ChainModule`, `chainBasis`, `orientedChain`,
  `orientedChain_posOrientation`, `orientedChain_comp_even_perm`, `orientedChain_comp_odd_perm`,
  `subsingleton_chainModule_of_neg`.
- `\label{def:boundary}`, `\label{def:homology}` (lines 750–786): `simplexFace`, `boundaryMap`,
  `boundaryNext`, `chainEquivTauCeti`, `chainEquivTauCeti_boundaryMap`,
  `chainEquivTauCeti_boundaryNext`, `boundaryMap_comp_chainInclusion`,
  `boundaryNext_comp_chainInclusion`, `boundaryMap_comp_boundaryNext`,
  `boundaryMap_comp_boundaryMap_pred`, `boundaryNext_comp_boundaryNext`, `cycleSubmodule`,
  `boundarySubmodule`, `boundarySubmodule_le_cycleSubmodule`, `simplicialChainComplex`,
  `HomologyModule`, `homologyMk`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_08166

/-! ### Uniform $\mathbb{Z}$-Graded Simplices and Oriented Simplices -/

section SimplicesAndOrientations

variable {V : Type*}

/-- Uniform $\mathbb{Z}$-graded $d$-simplices of a simplicial complex `Δ`, consisting of faces
`σ ∈ Δ.faces` with `(σ.card : ℤ) = d + 1`. -/
abbrev Simplex (Δ : PreAbstractSimplicialComplex V) (d : ℤ) : Type _ :=
  {σ : Finset V // σ ∈ Δ.faces ∧ (σ.card : ℤ) = d + 1}

namespace Simplex

variable {Δ Δ' : PreAbstractSimplicialComplex V} {d d₁ d₂ : ℤ}

theorem ext {s₁ s₂ : Simplex Δ d} (h : s₁.1 = s₂.1) : s₁ = s₂ := Subtype.ext h

/-- Canonical projection from a $d$-simplex `s : Simplex Δ d` to the bundled face type `Δ.faces`. -/
def toFace (s : Simplex Δ d) : Δ.faces := ⟨s.1, s.2.1⟩

@[simp, grind =] lemma coe_toFace (s : Simplex Δ d) : (toFace s : Finset V) = s.1 := rfl

theorem toFace_injective : Function.Injective (toFace (Δ := Δ) (d := d)) := by
  intro s₁ s₂ h; exact ext (congrArg (fun f : Δ.faces ↦ (f : Finset V)) h)

scoped instance instFiniteSimplex [Finite Δ.faces] : Finite (Simplex Δ d) :=
  Finite.of_injective toFace toFace_injective

theorem mem_faces (s : Simplex Δ d) : s.1 ∈ Δ.faces := s.2.1
theorem card_int_eq (s : Simplex Δ d) : (s.1.card : ℤ) = d + 1 := s.2.2
theorem nonempty_finset (s : Simplex Δ d) : s.1.Nonempty := (Δ.isRelLowerSet_faces s.2.1).1

theorem nonneg_of_simplex (s : Simplex Δ d) : 0 ≤ d := by
  have hpos : (1 : ℤ) ≤ (s.1.card : ℤ) := by exact_mod_cast Finset.card_pos.mpr (nonempty_finset s)
  have hcard := s.2.2; omega

theorem card_nat {n : ℕ} (s : Simplex Δ (n : ℤ)) : s.1.card = n + 1 := by
  have hcard := s.2.2; omega

theorem card_eq_toNat_add_one (hd : 0 ≤ d) (s : Simplex Δ d) : s.1.card = d.toNat + 1 := by
  have hcard := s.2.2; omega

/-- Degree-reindexing equivalence for `Simplex Δ` along an equality `d₁ = d₂`. -/
def castEquiv (h : d₁ = d₂) : Simplex Δ d₁ ≃ Simplex Δ d₂ where
  toFun s := ⟨s.1, s.2.1, h ▸ s.2.2⟩
  invFun s := ⟨s.1, s.2.1, h.symm ▸ s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma castEquiv_val (h : d₁ = d₂) (s : Simplex Δ d₁) :
    (castEquiv h s).1 = s.1 := rfl
@[simp, grind =] lemma castEquiv_toFace (h : d₁ = d₂) (s : Simplex Δ d₁) :
    toFace (castEquiv h s) = toFace s := rfl
@[simp] lemma castEquiv_rfl : castEquiv (rfl : d = d) = Equiv.refl (Simplex Δ d) := rfl

/-- Inclusion of $d$-simplices along a subcomplex relation `h : Δ' ≤ Δ`. -/
def mapLe (h : Δ' ≤ Δ) (s : Simplex Δ' d) : Simplex Δ d := ⟨s.1, h s.2.1, s.2.2⟩

@[simp, grind =] lemma mapLe_val (h : Δ' ≤ Δ) (s : Simplex Δ' d) : (mapLe h s).1 = s.1 := rfl
@[simp, grind =] lemma toFace_mapLe (h : Δ' ≤ Δ) (s : Simplex Δ' d) :
    toFace (mapLe h s) = ⟨s.1, h s.2.1⟩ := rfl

theorem mapLe_injective (h : Δ' ≤ Δ) : Function.Injective (mapLe h (d := d)) := by
  intro s₁ s₂ heq; exact ext (congrArg (fun s : Simplex Δ d ↦ s.1) heq)

end Simplex

/-- Every negative-degree simplex type `Simplex Δ d` (`d < 0`) is empty because faces are
non-empty finite sets. -/
theorem isEmpty_simplex_of_neg {Δ : PreAbstractSimplicialComplex V} {d : ℤ} (hd : d < 0) :
    IsEmpty (Simplex Δ d) := ⟨fun s ↦ hd.not_ge (Simplex.nonneg_of_simplex s)⟩

/-- For natural degrees `d : ℕ`, `Simplex Δ (d : ℤ)` is canonically equivalent to
`simplicesOfDim Δ d`. -/
def simplexEquivSimplicesOfDim (Δ : PreAbstractSimplicialComplex V) (d : ℕ) :
    Simplex Δ (d : ℤ) ≃ simplicesOfDim Δ d where
  toFun s := ⟨s.1, s.2.1, Simplex.card_nat s⟩
  invFun s := ⟨s.1, s.2.1, by exact_mod_cast s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma simplexEquivSimplicesOfDim_val (Δ : PreAbstractSimplicialComplex V) (d : ℕ)
    (s : Simplex Δ (d : ℤ)) : (simplexEquivSimplicesOfDim Δ d s : Finset V) = s.1 := rfl

/-- Above `complexDim Δ hne`, `Simplex Δ d` is empty. -/
theorem isEmpty_simplex_of_gt_complexDim {Δ : PreAbstractSimplicialComplex V} [Finite Δ.faces]
    (hne : Δ.faces.Nonempty) {d : ℤ} (hd : (complexDim Δ hne : ℤ) < d) :
    IsEmpty (Simplex Δ d) := by
  refine ⟨fun s ↦ ?_⟩
  have hd_nn : 0 ≤ d := Simplex.nonneg_of_simplex s
  have hgt : complexDim Δ hne < d.toNat := by omega
  have hmem : s.1 ∈ simplicesOfDim Δ d.toNat := ⟨s.2.1, Simplex.card_eq_toNat_add_one hd_nn s⟩
  rw [simplicesOfDim_eq_empty_of_gt_complexDim hne hgt] at hmem; exact hmem

/-- An oriented $d$-simplex associated to `s : Simplex Δ (d : ℤ)` (`d : ℕ`), represented as an
injective vertex enumeration `g : Fin (d + 1) ↪ V` whose `Finset.map` image is `s.1`. -/
abbrev OrientedSimplex {Δ : PreAbstractSimplicialComplex V} {d : ℕ} (s : Simplex Δ (d : ℤ)) :
    Type _ := {g : Fin (d + 1) ↪ V // Finset.univ.map g = s.1}

namespace OrientedSimplex

variable {Δ : PreAbstractSimplicialComplex V} {d : ℕ} {s : Simplex Δ (d : ℤ)}

theorem ext {g₁ g₂ : OrientedSimplex s} (h : ∀ i : Fin (d + 1), g₁.1 i = g₂.1 i) : g₁ = g₂ :=
  Subtype.ext (Function.Embedding.ext h)

theorem injective (g : OrientedSimplex s) : Function.Injective g.1 := g.1.injective
@[scoped simp] theorem map_univ (g : OrientedSimplex s) : Finset.univ.map g.1 = s.1 := g.2
theorem apply_mem (g : OrientedSimplex s) (i : Fin (d + 1)) : g.1 i ∈ s.1 :=
  g.2.subset (Finset.mem_map_of_mem g.1 (Finset.mem_univ i))

/-- Right action of a vertex permutation `π : Equiv.Perm (Fin (d + 1))` on an oriented simplex,
sending `[v_0, ..., v_d]` to `[v_{π(0)}, ..., v_{π(d)}]`. -/
def compPerm (g : OrientedSimplex s) (π : Equiv.Perm (Fin (d + 1))) : OrientedSimplex s where
  val := π.toEmbedding.trans g.1
  property := by
    ext v; simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ apply_mem g (π i), fun hv ↦ ?_⟩
    rw [← g.2, Finset.mem_map] at hv; obtain ⟨j, _, rfl⟩ := hv; exact ⟨π.symm j, by simp⟩

@[simp, grind =] lemma compPerm_apply (g : OrientedSimplex s) (π : Equiv.Perm (Fin (d + 1)))
    (i : Fin (d + 1)) : (compPerm g π).1 i = g.1 (π i) := rfl
@[simp] lemma compPerm_one (g : OrientedSimplex s) : compPerm g 1 = g := ext fun _ ↦ rfl
lemma compPerm_mul (g : OrientedSimplex s) (π₁ π₂ : Equiv.Perm (Fin (d + 1))) :
    compPerm g (π₁ * π₂) = compPerm (compPerm g π₁) π₂ := ext fun _ ↦ rfl

end OrientedSimplex

section LinearOrderedVertices

variable [LinearOrder V] {Δ : PreAbstractSimplicialComplex V}

/-- The canonical positively oriented vertex ordering `[v_0, ..., v_d]` (`v_0 < ... < v_d`) of a
$d$-simplex `s : Simplex Δ (d : ℤ)` induced by the linear order on `V`. -/
def posOrientation {d : ℕ} (s : Simplex Δ (d : ℤ)) : OrientedSimplex s where
  val := (s.1.orderEmbOfFin (Simplex.card_nat s)).toEmbedding
  property := by
    rw [Finset.map_eq_image]; exact Finset.image_orderEmbOfFin_univ s.1 (Simplex.card_nat s)

@[simp, grind =] lemma posOrientation_apply {d : ℕ} (s : Simplex Δ (d : ℤ)) (i : Fin (d + 1)) :
    (posOrientation s).1 i = s.1.orderEmbOfFin (Simplex.card_nat s) i := rfl

theorem strictMono_posOrientation {d : ℕ} (s : Simplex Δ (d : ℤ)) :
    StrictMono (posOrientation s).1 := (s.1.orderEmbOfFin (Simplex.card_nat s)).strictMono

/-- Canonical bijection between `Equiv.Perm (Fin (d + 1))` and `OrientedSimplex s` sending each
permutation `π` to `(posOrientation s).compPerm π`. -/
noncomputable def orientedSimplexPermEquiv {d : ℕ} (s : Simplex Δ (d : ℤ)) :
    Equiv.Perm (Fin (d + 1)) ≃ OrientedSimplex s where
  toFun π := OrientedSimplex.compPerm (posOrientation s) π
  invFun g :=
    (Equiv.ofBijective (fun i : Fin (d + 1) ↦ (⟨g.1 i, OrientedSimplex.apply_mem g i⟩ : s.1)) ⟨by
      intro i j hij; exact g.1.injective (congrArg Subtype.val hij), by
      rintro ⟨v, hv⟩; rw [← g.2, Finset.mem_map] at hv
      obtain ⟨i, _, rfl⟩ := hv; exact ⟨i, rfl⟩⟩).trans
        (s.1.orderIsoOfFin (Simplex.card_nat s)).toEquiv.symm
  left_inv π := by
    refine Equiv.ext fun i ↦ ?_
    apply (s.1.orderIsoOfFin (Simplex.card_nat s)).injective; apply Subtype.ext; simp
  right_inv g := by
    refine OrientedSimplex.ext fun i ↦ ?_
    let e := s.1.orderIsoOfFin (Simplex.card_nat s)
    change (e (e.symm ⟨g.1 i, OrientedSimplex.apply_mem g i⟩) : V) = g.1 i; simp

@[simp] lemma orientedSimplexPermEquiv_apply {d : ℕ} (s : Simplex Δ (d : ℤ))
    (π : Equiv.Perm (Fin (d + 1))) :
    orientedSimplexPermEquiv s π = OrientedSimplex.compPerm (posOrientation s) π := rfl

omit [LinearOrder V] in
theorem card_orientedSimplex_of_equiv {d : ℕ} {s : Simplex Δ (d : ℤ)}
    [Fintype (OrientedSimplex s)] (e : Equiv.Perm (Fin (d + 1)) ≃ OrientedSimplex s) :
    Fintype.card (OrientedSimplex s) = (d + 1).factorial := by
  rw [Fintype.card_congr e.symm, Fintype.card_perm, Fintype.card_fin]

/-- Canonical finite type structure on `OrientedSimplex s` via `orientedSimplexPermEquiv s`. -/
noncomputable scoped instance instFintypeOrientedSimplex {d : ℕ} (s : Simplex Δ (d : ℤ)) :
    Fintype (OrientedSimplex s) :=
  Fintype.ofEquiv (Equiv.Perm (Fin (d + 1))) (orientedSimplexPermEquiv s)

/-- Any $d$-simplex admits exactly `(d + 1)!` oriented simplices. -/
theorem card_orientedSimplex {d : ℕ} (s : Simplex Δ (d : ℤ)) :
    Fintype.card (OrientedSimplex s) = (d + 1).factorial :=
  card_orientedSimplex_of_equiv (orientedSimplexPermEquiv s)

/-- The unique permutation `π : Equiv.Perm (Fin (d + 1))` expressing an oriented simplex `g` as
`OrientedSimplex.compPerm (posOrientation s) π`. -/
noncomputable def orientationPerm {d : ℕ} (s : Simplex Δ (d : ℤ)) (g : OrientedSimplex s) :
    Equiv.Perm (Fin (d + 1)) := (orientedSimplexPermEquiv s).symm g

@[simp, grind =] theorem posOrientation_compPerm_orientationPerm {d : ℕ} (s : Simplex Δ (d : ℤ))
    (g : OrientedSimplex s) :
    OrientedSimplex.compPerm (posOrientation s) (orientationPerm s g) = g := by
  rw [← orientedSimplexPermEquiv_apply]; exact (orientedSimplexPermEquiv s).apply_symm_apply g

@[simp] theorem posOrientation_comp_orientationPerm {d : ℕ} (s : Simplex Δ (d : ℤ))
    (g : OrientedSimplex s) : ⇑(posOrientation s).1 ∘ ⇑(orientationPerm s g) = ⇑g.1 :=
  funext fun i ↦ congrArg (fun h : OrientedSimplex s ↦ h.1 i)
    (posOrientation_compPerm_orientationPerm s g)

@[simp, grind =] theorem orientationPerm_posOrientation {d : ℕ} (s : Simplex Δ (d : ℤ)) :
    orientationPerm s (posOrientation s) = 1 := by
  apply (orientedSimplexPermEquiv s).injective
  rw [orientationPerm, Equiv.apply_symm_apply, orientedSimplexPermEquiv_apply,
    OrientedSimplex.compPerm_one]

@[simp, grind =] theorem orientationPerm_compPerm {d : ℕ} (s : Simplex Δ (d : ℤ))
    (g : OrientedSimplex s) (π : Equiv.Perm (Fin (d + 1))) :
    orientationPerm s (OrientedSimplex.compPerm g π) = orientationPerm s g * π := by
  apply (orientedSimplexPermEquiv s).injective
  rw [orientedSimplexPermEquiv_apply, orientedSimplexPermEquiv_apply,
    posOrientation_compPerm_orientationPerm, OrientedSimplex.compPerm_mul,
    posOrientation_compPerm_orientationPerm]

/-- Two oriented simplices `g₁, g₂` of `s` have the same orientation (`g₁ ∼ g₂`) if `g₂` is
obtained from `g₁` by precomposing with an even permutation (`Equiv.Perm.sign π = 1`). -/
def sameOrientation {d : ℕ} {s : Simplex Δ (d : ℤ)} (g₁ g₂ : OrientedSimplex s) : Prop :=
  ∃ π : Equiv.Perm (Fin (d + 1)), Equiv.Perm.sign π = 1 ∧ ⇑g₂.1 = ⇑g₁.1 ∘ ⇑π

omit [LinearOrder V] in
lemma sameOrientation_def {d : ℕ} {s : Simplex Δ (d : ℤ)} (g₁ g₂ : OrientedSimplex s) :
    sameOrientation g₁ g₂ =
      (∃ π : Equiv.Perm (Fin (d + 1)), Equiv.Perm.sign π = 1 ∧ ⇑g₂.1 = ⇑g₁.1 ∘ ⇑π) := rfl

/-- `sameOrientation g₁ g₂` holds if and only if `orientationPerm s g₁` and `orientationPerm s g₂`
have the same permutation sign. -/
theorem sameOrientation_iff_sign_eq {d : ℕ} {s : Simplex Δ (d : ℤ)}
    (g₁ g₂ : OrientedSimplex s) :
    sameOrientation g₁ g₂ ↔
      Equiv.Perm.sign (orientationPerm s g₁) = Equiv.Perm.sign (orientationPerm s g₂) := by
  constructor
  · rintro ⟨π, hsign, heq⟩
    have hcomp : g₂ = OrientedSimplex.compPerm g₁ π := OrientedSimplex.ext (congrFun heq)
    rw [hcomp, orientationPerm_compPerm, map_mul, hsign, mul_one]
  · intro hsign
    let π : Equiv.Perm (Fin (d + 1)) := (orientationPerm s g₁)⁻¹ * orientationPerm s g₂
    refine ⟨π, by simp [π, hsign], funext fun i ↦ ?_⟩
    have hmul : OrientedSimplex.compPerm g₁ π = g₂ := by
      rw [← posOrientation_compPerm_orientationPerm s g₁, ← OrientedSimplex.compPerm_mul,
        mul_inv_cancel_left, posOrientation_compPerm_orientationPerm]
    exact (congrArg (fun h : OrientedSimplex s ↦ h.1 i) hmul).symm

/-- `sameOrientation` is an equivalence relation on `OrientedSimplex s`. -/
theorem equivalence_sameOrientation {d : ℕ} (s : Simplex Δ (d : ℤ)) :
    Equivalence (sameOrientation (s := s)) where
  refl _ := by rw [sameOrientation_iff_sign_eq]
  symm h := by rw [sameOrientation_iff_sign_eq] at h ⊢; exact h.symm
  trans h₁₂ h₂₃ := by rw [sameOrientation_iff_sign_eq] at h₁₂ h₂₃ ⊢; exact h₁₂.trans h₂₃

/-- The orientation `Setoid` on `OrientedSimplex s` induced by even vertex permutations. -/
def orientedSimplexSetoid {d : ℕ} (s : Simplex Δ (d : ℤ)) : Setoid (OrientedSimplex s) :=
  ⟨sameOrientation, equivalence_sameOrientation s⟩

/-- An oriented simplex `g` of `s` is positively oriented if it lies in the same orientation class
as `posOrientation s`. -/
def IsPositivelyOriented {d : ℕ} (s : Simplex Δ (d : ℤ)) (g : OrientedSimplex s) : Prop :=
  sameOrientation (posOrientation s) g

/-- An oriented simplex `g` of `s` is negatively oriented if it is obtained from `posOrientation s`
by an odd permutation (`Equiv.Perm.sign π = -1`). -/
def IsNegativelyOriented {d : ℕ} (s : Simplex Δ (d : ℤ)) (g : OrientedSimplex s) : Prop :=
  ∃ π : Equiv.Perm (Fin (d + 1)), Equiv.Perm.sign π = -1 ∧ ⇑g.1 = ⇑(posOrientation s).1 ∘ ⇑π

@[simp, grind =] theorem isPositivelyOriented_iff_sign {d : ℕ} (s : Simplex Δ (d : ℤ))
    (g : OrientedSimplex s) :
    IsPositivelyOriented s g ↔ Equiv.Perm.sign (orientationPerm s g) = 1 := by
  rw [IsPositivelyOriented, sameOrientation_iff_sign_eq, orientationPerm_posOrientation, map_one,
    eq_comm]

@[simp, grind =] theorem isNegativelyOriented_iff_sign {d : ℕ} (s : Simplex Δ (d : ℤ))
    (g : OrientedSimplex s) :
    IsNegativelyOriented s g ↔ Equiv.Perm.sign (orientationPerm s g) = -1 := by
  constructor
  · rintro ⟨π, hsign, heq⟩
    have hg : g = OrientedSimplex.compPerm (posOrientation s) π :=
      OrientedSimplex.ext (congrFun heq)
    rw [hg, orientationPerm_compPerm, orientationPerm_posOrientation, one_mul, hsign]
  · exact fun hsign ↦ ⟨orientationPerm s g, hsign, (posOrientation_comp_orientationPerm s g).symm⟩

theorem isPositivelyOriented_posOrientation {d : ℕ} (s : Simplex Δ (d : ℤ)) :
    IsPositivelyOriented s (posOrientation s) := by simp

/-- Dichotomy of simplex orientations: every oriented simplex is either positively oriented or
negatively oriented. -/
theorem isPositivelyOriented_or_isNegativelyOriented {d : ℕ} (s : Simplex Δ (d : ℤ))
    (g : OrientedSimplex s) : IsPositivelyOriented s g ∨ IsNegativelyOriented s g := by
  rw [isPositivelyOriented_iff_sign, isNegativelyOriented_iff_sign]
  exact Int.units_eq_one_or (Equiv.Perm.sign (orientationPerm s g))

/-- Positive and negative orientations are mutually exclusive. -/
theorem not_isPositivelyOriented_and_isNegativelyOriented {d : ℕ} (s : Simplex Δ (d : ℤ))
    (g : OrientedSimplex s) : ¬ (IsPositivelyOriented s g ∧ IsNegativelyOriented s g) := by
  rw [isPositivelyOriented_iff_sign, isNegativelyOriented_iff_sign]
  rintro ⟨h₁, h₂⟩; exact absurd (h₁.symm.trans h₂) (by decide)

theorem isNegativelyOriented_iff_not_isPositivelyOriented {d : ℕ} (s : Simplex Δ (d : ℤ))
    (g : OrientedSimplex s) : IsNegativelyOriented s g ↔ ¬ IsPositivelyOriented s g :=
  ⟨fun hn hp ↦ not_isPositivelyOriented_and_isNegativelyOriented s g ⟨hp, hn⟩,
    fun hnp ↦ (isPositivelyOriented_or_isNegativelyOriented s g).resolve_left hnp⟩

/-- Every $0$-simplex is positively oriented (`d = 0`). -/
theorem isPositivelyOriented_zero (s : Simplex Δ ((0 : ℕ) : ℤ)) (g : OrientedSimplex s) :
    IsPositivelyOriented s g := by
  rw [isPositivelyOriented_iff_sign]
  have _ : Subsingleton (Equiv.Perm (Fin 1)) := inferInstance
  rw [Subsingleton.elim (orientationPerm s g) 1, map_one]

/-- No $0$-simplex is negatively oriented. -/
theorem not_isNegativelyOriented_zero (s : Simplex Δ ((0 : ℕ) : ℤ)) (g : OrientedSimplex s) :
    ¬ IsNegativelyOriented s g :=
  (isNegativelyOriented_iff_not_isPositivelyOriented s g).mp.mt
    (not_not.mpr (isPositivelyOriented_zero s g))

/-- Every $d$-simplex of positive dimension `1 ≤ d` admits a negatively oriented ordering, so
`Quotient (orientedSimplexSetoid s)` has two equivalence classes (`≃ ℤˣ`). -/
theorem exists_isNegativelyOriented_of_pos {d : ℕ} (hd : 1 ≤ d) (s : Simplex Δ (d : ℤ)) :
    (∃ g : OrientedSimplex s, IsNegativelyOriented s g) ∧
      Nonempty (Quotient (orientedSimplexSetoid s) ≃ ℤˣ) := by
  let i₀ : Fin (d + 1) := ⟨0, by omega⟩; let i₁ : Fin (d + 1) := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by intro h; have hv := congrArg Fin.val h; simp [i₀, i₁] at hv
  let g_neg : OrientedSimplex s := OrientedSimplex.compPerm (posOrientation s) (Equiv.swap i₀ i₁)
  have hg_neg : IsNegativelyOriented s g_neg := by
    rw [isNegativelyOriented_iff_sign, orientationPerm_compPerm, orientationPerm_posOrientation,
      one_mul, Equiv.Perm.sign_swap hne]
  refine ⟨⟨g_neg, hg_neg⟩, ⟨Equiv.ofBijective
    (Quotient.lift (fun g ↦ Equiv.Perm.sign (orientationPerm s g))
      fun g₁ g₂ h ↦ (sameOrientation_iff_sign_eq g₁ g₂).mp h) ⟨?_, ?_⟩⟩⟩
  · intro q₁ q₂ hq
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨g₂, rfl⟩ := Quotient.exists_rep q₂
    exact Quotient.sound ((sameOrientation_iff_sign_eq g₁ g₂).mpr hq)
  · intro u; rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨Quotient.mk (orientedSimplexSetoid s) (posOrientation s), by simp⟩
    · exact ⟨Quotient.mk (orientedSimplexSetoid s) g_neg,
        (isNegativelyOriented_iff_sign s g_neg).mp hg_neg⟩

/-- Concrete $2$-simplex orientation relations: swapping the first two vertices reverses
orientation (`[v_0, v_1, v_2] ≁ [v_1, v_0, v_2]`), whereas cyclic permutation preserves orientation
(`[v_0, v_1, v_2] ∼ [v_1, v_2, v_0]`). -/
theorem two_simplex_orientation_examples (s : Simplex Δ ((2 : ℕ) : ℤ)) :
    ¬ sameOrientation (posOrientation s)
        (OrientedSimplex.compPerm (posOrientation s) (Equiv.swap (0 : Fin 3) 1)) ∧
      sameOrientation (posOrientation s)
        (OrientedSimplex.compPerm (posOrientation s)
          (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1)) := by
  refine ⟨?_, ?_⟩
  · rw [sameOrientation_iff_sign_eq, orientationPerm_posOrientation, orientationPerm_compPerm,
      orientationPerm_posOrientation, one_mul, map_one, Equiv.Perm.sign_swap (by decide)]; decide
  · rw [sameOrientation_iff_sign_eq, orientationPerm_posOrientation, orientationPerm_compPerm,
      orientationPerm_posOrientation, one_mul, map_one, map_mul,
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; decide

end LinearOrderedVertices

end SimplicesAndOrientations

/-! ### Crisp Chains, Boundary Operators, Chain Complexes, and Crisp Homology -/

section CrispHomology

variable {V : Type*}

/-- The crisp `D`-module `C_d` of $d$-chains of `Δ`, realized uniformly across all `d : ℤ` as
finitely supported formal linear combinations `Simplex Δ d →₀ D`. -/
abbrev ChainModule (Δ : PreAbstractSimplicialComplex V) (D : Type*) [Semiring D] (d : ℤ) :
    Type _ := Simplex Δ d →₀ D

/-- Canonical basis `E^Δ_d` of `ChainModule Δ D d` indexed by `Simplex Δ d`. -/
noncomputable def chainBasis (Δ : PreAbstractSimplicialComplex V) (D : Type*) [Semiring D]
    (d : ℤ) : Module.Basis (Simplex Δ d) D (ChainModule Δ D d) := Finsupp.basisSingleOne

@[grind =] lemma chainBasis_apply (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [Semiring D] (d : ℤ) (s : Simplex Δ d) : chainBasis Δ D d s = Finsupp.single s 1 := by
  simp [chainBasis]
@[simp, grind =] lemma chainBasis_repr_apply (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [Semiring D] (d : ℤ) (c : ChainModule Δ D d) : (chainBasis Δ D d).repr c = c := rfl

/-- Unique coordinate expansion of every $d$-chain `c : ChainModule Δ D d` along `chainBasis`. -/
theorem chain_eq_sum_support_chainBasis {Δ : PreAbstractSimplicialComplex V} {D : Type*}
    [Semiring D] {d : ℤ} (c : ChainModule Δ D d) :
    c = ∑ s ∈ c.support, c s • chainBasis Δ D d s := by
  conv_lhs => rw [← Finsupp.sum_single c]
  rw [Finsupp.sum]; exact Finset.sum_congr rfl fun s _ ↦ by simp [chainBasis_apply]

/-- In negative degrees `d < 0`, `ChainModule Δ D d` is the trivial subsingleton module `{0}`. -/
theorem subsingleton_chainModule_of_neg (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [Semiring D] {d : ℤ} (hd : d < 0) : Subsingleton (ChainModule Δ D d) := by
  have _ : IsEmpty (Simplex Δ d) := isEmpty_simplex_of_neg hd; infer_instance

/-- When `Simplex Δ d` is empty (`Δ_d = ∅`), `ChainModule Δ D d` is trivial. -/
theorem subsingleton_chainModule_of_isEmpty (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [Semiring D] (d : ℤ) [IsEmpty (Simplex Δ d)] : Subsingleton (ChainModule Δ D d) := inferInstance

/-- Degree-reindexing linear equivalence on `ChainModule Δ D` along `h : d₁ = d₂`. -/
noncomputable def chainDegreeCast (Δ : PreAbstractSimplicialComplex V) (D : Type*) [Semiring D]
    {d₁ d₂ : ℤ} (h : d₁ = d₂) : ChainModule Δ D d₁ ≃ₗ[D] ChainModule Δ D d₂ :=
  Finsupp.domLCongr (Simplex.castEquiv h)

@[simp, grind =] lemma chainDegreeCast_single (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [Semiring D] {d₁ d₂ : ℤ} (h : d₁ = d₂) (s : Simplex Δ d₁) (a : D) :
    chainDegreeCast Δ D h (Finsupp.single s a) = Finsupp.single (Simplex.castEquiv h s) a :=
  Finsupp.domLCongr_single (Simplex.castEquiv h) s a
@[simp] lemma chainDegreeCast_rfl (Δ : PreAbstractSimplicialComplex V) (D : Type*) [Semiring D]
    (d : ℤ) : chainDegreeCast Δ D (rfl : d = d) = LinearEquiv.refl D (ChainModule Δ D d) :=
  LinearEquiv.ext fun _ ↦ Finsupp.ext fun _ ↦ rfl

/-- Subcomplex chain-inclusion linear map `C_d(Δ') →ₗ[D] C_d(Δ)` induced by `h : Δ' ≤ Δ`. -/
noncomputable def chainInclusion {Δ' Δ : PreAbstractSimplicialComplex V} (h : Δ' ≤ Δ)
    (D : Type*) [Semiring D] (d : ℤ) : ChainModule Δ' D d →ₗ[D] ChainModule Δ D d :=
  Finsupp.lmapDomain D D (Simplex.mapLe h (d := d))

@[simp, grind =] lemma chainInclusion_single {Δ' Δ : PreAbstractSimplicialComplex V} (h : Δ' ≤ Δ)
    (D : Type*) [Semiring D] (d : ℤ) (s : Simplex Δ' d) (a : D) :
    chainInclusion h D d (Finsupp.single s a) = Finsupp.single (Simplex.mapLe h s) a :=
  Finsupp.mapDomain_single

theorem chainInclusion_injective {Δ' Δ : PreAbstractSimplicialComplex V} (h : Δ' ≤ Δ)
    (D : Type*) [Semiring D] (d : ℤ) : Function.Injective (chainInclusion h D d) :=
  Finsupp.mapDomain_injective (Simplex.mapLe_injective h)

@[simp, grind =] theorem chainInclusion_apply_mapLe {Δ' Δ : PreAbstractSimplicialComplex V}
    (h : Δ' ≤ Δ) (D : Type*) [Semiring D] (d : ℤ) (c' : ChainModule Δ' D d)
    (s' : Simplex Δ' d) : chainInclusion h D d c' (Simplex.mapLe h s') = c' s' :=
  Finsupp.mapDomain_apply_of_injective (Simplex.mapLe_injective h) c' s'

@[simp] theorem support_chainInclusion {Δ' Δ : PreAbstractSimplicialComplex V} (h : Δ' ≤ Δ)
    (D : Type*) [Semiring D] (d : ℤ) (c' : ChainModule Δ' D d) :
    (chainInclusion h D d c').support =
      c'.support.map ⟨Simplex.mapLe h, Simplex.mapLe_injective h⟩ := by
  ext s; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finsupp.mem_support_iff]
  refine ⟨fun hs ↦ ?_, fun ⟨s', hs', heq⟩ ↦ heq ▸ by rwa [chainInclusion_apply_mapLe]⟩
  have hmem : s ∈ Set.range (Simplex.mapLe h (d := d)) := by
    by_contra hnot; exact hs (Finsupp.mapDomain_of_notMem_range c' s hnot)
  obtain ⟨s', rfl⟩ := hmem; rw [chainInclusion_apply_mapLe] at hs; exact ⟨s', hs, rfl⟩

/-- A $d$-chain `c : ChainModule Δ D d` belongs to `LinearMap.range (chainInclusion h D d)` if and
only if every simplex in `c.support` is a face of `Δ'`. -/
theorem mem_range_chainInclusion_iff {Δ' Δ : PreAbstractSimplicialComplex V} (h : Δ' ≤ Δ)
    (D : Type*) [Semiring D] (d : ℤ) (c : ChainModule Δ D d) :
    c ∈ LinearMap.range (chainInclusion h D d) ↔ ∀ s ∈ c.support, s.1 ∈ Δ'.faces := by
  constructor
  · rintro ⟨c', rfl⟩ s hs
    rw [support_chainInclusion, Finset.mem_map] at hs; obtain ⟨s', _, rfl⟩ := hs; exact s'.2.1
  · intro hs; classical
    refine ⟨∑ s ∈ c.support.attach,
        Finsupp.single (⟨s.1.1, hs s.1 s.2, s.1.2.2⟩ : Simplex Δ' d) (c s.1), ?_⟩
    rw [map_sum]; conv_rhs => rw [← Finsupp.sum_single c, Finsupp.sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [chainInclusion_single]; rfl

theorem chainDegreeCast_comp_chainInclusion {Δ' Δ : PreAbstractSimplicialComplex V} (h : Δ' ≤ Δ)
    (D : Type*) [Semiring D] {d₁ d₂ : ℤ} (hdeg : d₁ = d₂) :
    (chainDegreeCast Δ D hdeg).toLinearMap.comp (chainInclusion h D d₁) =
      (chainInclusion h D d₂).comp (chainDegreeCast Δ' D hdeg).toLinearMap := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_; simp; rfl

/-- Canonical equivalence between `Simplex K.toPreAbstractSimplicialComplex (n : ℤ)` and
`AbstractSimplicialComplex.RealizationCell K n` for any `K : AbstractSimplicialComplex V`. -/
def simplexEquivRealizationCell (K : AbstractSimplicialComplex V) (n : ℕ) :
    Simplex K.toPreAbstractSimplicialComplex (n : ℤ) ≃
      AbstractSimplicialComplex.RealizationCell K n where
  toFun s := ⟨⟨s.1, s.2.1⟩, Simplex.card_nat s⟩
  invFun c := ⟨c.1.1, c.1.2, by exact_mod_cast c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma simplexEquivRealizationCell_val (K : AbstractSimplicialComplex V) (n : ℕ)
    (s : Simplex K.toPreAbstractSimplicialComplex (n : ℤ)) :
    (simplexEquivRealizationCell K n s).1.1 = s.1 := rfl

/-- Canonical linear isomorphism identifying
`ChainModule K.toPreAbstractSimplicialComplex D (n : ℤ)` with
`TauCeti.OrderedSimplicialChain K D n`. -/
noncomputable def chainEquivTauCeti (K : AbstractSimplicialComplex V) (D : Type*) [Semiring D]
    (n : ℕ) : ChainModule K.toPreAbstractSimplicialComplex D (n : ℤ) ≃ₗ[D]
      TauCeti.OrderedSimplicialChain K D n :=
  Finsupp.domLCongr (simplexEquivRealizationCell K n)

@[simp, grind =] lemma chainEquivTauCeti_single (K : AbstractSimplicialComplex V) (D : Type*)
    [Semiring D] (n : ℕ) (s : Simplex K.toPreAbstractSimplicialComplex (n : ℤ)) (a : D) :
    chainEquivTauCeti K D n (Finsupp.single s a) =
      Finsupp.single (simplexEquivRealizationCell K n s) a :=
  Finsupp.domLCongr_single (simplexEquivRealizationCell K n) s a

section OrientedChainsAndBoundary

variable [LinearOrder V]

/-- Signed embedding of an oriented $d$-simplex `g : OrientedSimplex s` into
`ChainModule Δ D (d : ℤ)`, sending positively oriented simplices to `chainBasis Δ D d s` and
negatively oriented simplices to `-chainBasis Δ D d s`. -/
noncomputable def orientedChain (D : Type*) [Ring D] {Δ : PreAbstractSimplicialComplex V}
    {d : ℕ} (s : Simplex Δ (d : ℤ)) (g : OrientedSimplex s) : ChainModule Δ D (d : ℤ) :=
  (Equiv.Perm.sign (orientationPerm s g) : ℤ) • chainBasis Δ D (d : ℤ) s

@[simp, grind =] theorem orientedChain_posOrientation (D : Type*) [Ring D]
    {Δ : PreAbstractSimplicialComplex V} {d : ℕ} (s : Simplex Δ (d : ℤ)) :
    orientedChain D s (posOrientation s) = chainBasis Δ D (d : ℤ) s := by simp [orientedChain]

theorem orientedChain_of_isPositivelyOriented (D : Type*) [Ring D]
    {Δ : PreAbstractSimplicialComplex V} {d : ℕ} {s : Simplex Δ (d : ℤ)} {g : OrientedSimplex s}
    (hg : IsPositivelyOriented s g) : orientedChain D s g = chainBasis Δ D (d : ℤ) s := by
  rw [orientedChain, (isPositivelyOriented_iff_sign s g).mp hg, Units.val_one, one_smul]

theorem orientedChain_of_isNegativelyOriented (D : Type*) [Ring D]
    {Δ : PreAbstractSimplicialComplex V} {d : ℕ} {s : Simplex Δ (d : ℤ)} {g : OrientedSimplex s}
    (hg : IsNegativelyOriented s g) : orientedChain D s g = -chainBasis Δ D (d : ℤ) s := by
  rw [orientedChain, (isNegativelyOriented_iff_sign s g).mp hg, Units.val_neg, Units.val_one,
    neg_smul, one_smul]

/-- Permuting the vertices of an oriented simplex `g` by `π` scales `orientedChain D s g` by
`Equiv.Perm.sign π`. -/
theorem orientedChain_compPerm (D : Type*) [Ring D] {Δ : PreAbstractSimplicialComplex V}
    {d : ℕ} (s : Simplex Δ (d : ℤ)) (g : OrientedSimplex s) (π : Equiv.Perm (Fin (d + 1))) :
    orientedChain D s (OrientedSimplex.compPerm g π) =
      (Equiv.Perm.sign π : ℤ) • orientedChain D s g := by
  rw [orientedChain, orientedChain, orientationPerm_compPerm, map_mul, Units.val_mul, mul_comm,
    mul_smul]

/-- Even permutations preserve the embedded chain of an oriented simplex. -/
theorem orientedChain_comp_even_perm (D : Type*) [Ring D] {Δ : PreAbstractSimplicialComplex V}
    {d : ℕ} (s : Simplex Δ (d : ℤ)) (g : OrientedSimplex s) {π : Equiv.Perm (Fin (d + 1))}
    (hπ : Equiv.Perm.sign π = 1) :
    orientedChain D s (OrientedSimplex.compPerm g π) = orientedChain D s g := by
  rw [orientedChain_compPerm, hπ, Units.val_one, one_smul]

/-- Odd permutations negate the embedded chain of an oriented simplex:
`[v_{π(0)}, ..., v_{π(d)}] = -[v_0, ..., v_d]`. -/
theorem orientedChain_comp_odd_perm (D : Type*) [Ring D] {Δ : PreAbstractSimplicialComplex V}
    {d : ℕ} (s : Simplex Δ (d : ℤ)) (g : OrientedSimplex s) {π : Equiv.Perm (Fin (d + 1))}
    (hπ : Equiv.Perm.sign π = -1) :
    orientedChain D s (OrientedSimplex.compPerm g π) = -orientedChain D s g := by
  rw [orientedChain_compPerm, hπ, Units.val_neg, Units.val_one, neg_smul, one_smul]

/-- Codimension-one $(d - 1)$-face of `s : Simplex Δ d` (`0 < d`) obtained by omitting the `j`-th
vertex (`j : Fin (d.toNat + 1)`) of the increasing enumeration of `s`. -/
def simplexFace {Δ : PreAbstractSimplicialComplex V} {d : ℤ} (hd : 0 < d) (s : Simplex Δ d)
    (j : Fin (d.toNat + 1)) : Simplex Δ (d - 1) := by
  have hcard : s.1.card = d.toNat + 1 := Simplex.card_eq_toNat_add_one hd.le s
  let v := s.1.orderEmbOfFin hcard j
  have hv : v ∈ s.1 := Finset.orderEmbOfFin_mem s.1 hcard j
  have herase_card : (s.1.erase v).card = d.toNat := by
    rw [Finset.card_erase_of_mem hv, hcard, Nat.add_sub_cancel]
  have hne : (s.1.erase v).Nonempty := by rw [← Finset.card_pos, herase_card]; omega
  refine ⟨s.1.erase v, (Δ.isRelLowerSet_faces s.2.1).2 (Finset.erase_subset v s.1) hne, ?_⟩
  rw [herase_card]; omega

@[simp, grind =] theorem simplexFace_val {Δ : PreAbstractSimplicialComplex V} {d : ℤ} (hd : 0 < d)
    (s : Simplex Δ d) (j : Fin (d.toNat + 1)) :
    (simplexFace hd s j).1 =
      s.1.erase (s.1.orderEmbOfFin (Simplex.card_eq_toNat_add_one hd.le s) j) := rfl

theorem simplexFace_subset {Δ : PreAbstractSimplicialComplex V} {d : ℤ} (hd : 0 < d)
    (s : Simplex Δ d) (j : Fin (d.toNat + 1)) :
    (simplexFace hd s j).1 ⊆ s.1 := Finset.erase_subset _ _

theorem simplexFace_injective {Δ : PreAbstractSimplicialComplex V} {d : ℤ} (hd : 0 < d)
    (s : Simplex Δ d) : Function.Injective (simplexFace hd s) := by
  intro i j hij
  have hcard : s.1.card = d.toNat + 1 := Simplex.card_eq_toNat_add_one hd.le s
  have herase : s.1.erase (s.1.orderEmbOfFin hcard i) = s.1.erase (s.1.orderEmbOfFin hcard j) :=
    congrArg Subtype.val hij
  exact (s.1.orderEmbOfFin hcard).injective
    ((Finset.erase_inj s.1 (Finset.orderEmbOfFin_mem s.1 hcard i)).mp herase)

@[simp] theorem simplexFace_mapLe {Δ' Δ : PreAbstractSimplicialComplex V} (h : Δ' ≤ Δ) {d : ℤ}
    (hd : 0 < d) (s : Simplex Δ' d) (j : Fin (d.toNat + 1)) :
    simplexFace hd (Simplex.mapLe h s) j = Simplex.mapLe h (simplexFace hd s j) := Subtype.ext rfl

/-- The $d$-th alternating boundary operator `∂_d : C_d →ₗ[D] C_{d-1}`, equal to `0` for `d ≤ 0`
and acting on positively oriented basis simplices for `0 < d` by
`∑ j : Fin (d.toNat + 1), (-1 : D) ^ (j : ℕ) • Finsupp.single (simplexFace hd s j) 1`. -/
noncomputable def boundaryMap (Δ : PreAbstractSimplicialComplex V) (D : Type*) [CommRing D]
    (d : ℤ) : ChainModule Δ D d →ₗ[D] ChainModule Δ D (d - 1) :=
  if hd : 0 < d then
    Finsupp.linearCombination D (fun s : Simplex Δ d ↦
      ∑ j : Fin (d.toNat + 1), (-1 : D) ^ (j : ℕ) • Finsupp.single (simplexFace hd s j) (1 : D))
  else 0

@[simp, grind =] theorem boundaryMap_of_nonpos (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [CommRing D] {d : ℤ} (hd : d ≤ 0) : boundaryMap Δ D d = 0 := by
  rw [boundaryMap, dite_eq_right (not_lt.mpr hd)]

@[simp, grind =] theorem boundaryMap_single_one (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [CommRing D] {d : ℤ} (hd : 0 < d) (s : Simplex Δ d) :
    boundaryMap Δ D d (Finsupp.single s 1) =
      ∑ j : Fin (d.toNat + 1),
        (-1 : D) ^ (j : ℕ) • Finsupp.single (simplexFace hd s j) (1 : D) := by
  rw [boundaryMap, dite_eq_left hd, Finsupp.linearCombination_single, one_smul]

theorem boundaryMap_single (Δ : PreAbstractSimplicialComplex V) (D : Type*) [CommRing D]
    {d : ℤ} (hd : 0 < d) (s : Simplex Δ d) (a : D) :
    boundaryMap Δ D d (Finsupp.single s a) =
      ∑ j : Fin (d.toNat + 1), (-1 : D) ^ (j : ℕ) • Finsupp.single (simplexFace hd s j) a := by
  have hsmul : Finsupp.single s a = a • Finsupp.single s (1 : D) := by simp
  rw [hsmul, map_smul, boundaryMap_single_one Δ D hd s, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_comm, Finsupp.smul_single', mul_one]

/-- Degree-adjusted incoming boundary operator `∂_{d+1} : C_{d+1} →ₗ[D] C_d`, obtained from
`boundaryMap Δ D (d + 1)` via `chainDegreeCast Δ D (add_sub_cancel_right d 1)`. -/
noncomputable def boundaryNext (Δ : PreAbstractSimplicialComplex V) (D : Type*) [CommRing D]
    (d : ℤ) : ChainModule Δ D (d + 1) →ₗ[D] ChainModule Δ D d :=
  (chainDegreeCast Δ D (add_sub_cancel_right d 1)).toLinearMap.comp (boundaryMap Δ D (d + 1))

lemma boundaryNext_def (Δ : PreAbstractSimplicialComplex V) (D : Type*) [CommRing D] (d : ℤ) :
    boundaryNext Δ D d =
      (chainDegreeCast Δ D (add_sub_cancel_right d 1)).toLinearMap.comp
        (boundaryMap Δ D (d + 1)) := rfl

@[simp] theorem boundaryNext_of_neg (Δ : PreAbstractSimplicialComplex V) (D : Type*) [CommRing D]
    {d : ℤ} (hd : d < 0) : boundaryNext Δ D d = 0 := by
  rw [boundaryNext_def, boundaryMap_of_nonpos Δ D (by omega), LinearMap.comp_zero]

theorem chainDegreeCast_comp_boundaryMap (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [CommRing D] {d₁ d₂ : ℤ} (h : d₁ = d₂) :
    (chainDegreeCast Δ D (congrArg (· - 1) h)).toLinearMap.comp (boundaryMap Δ D d₁) =
      (boundaryMap Δ D d₂).comp (chainDegreeCast Δ D h).toLinearMap := by subst h; ext s a; simp

/-- Subcomplex chain inclusions commute with `boundaryMap`. -/
theorem boundaryMap_comp_chainInclusion {Δ' Δ : PreAbstractSimplicialComplex V} (h : Δ' ≤ Δ)
    (D : Type*) [CommRing D] (d : ℤ) :
    (boundaryMap Δ D d).comp (chainInclusion h D d) =
      (chainInclusion h D (d - 1)).comp (boundaryMap Δ' D d) := by
  by_cases hd : 0 < d
  · refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_; simp [hd, map_sum]
  · simp [not_lt.mp hd]

/-- Subcomplex chain inclusions commute with `boundaryNext`. -/
theorem boundaryNext_comp_chainInclusion {Δ' Δ : PreAbstractSimplicialComplex V} (h : Δ' ≤ Δ)
    (D : Type*) [CommRing D] (d : ℤ) :
    (boundaryNext Δ D d).comp (chainInclusion h D (d + 1)) =
      (chainInclusion h D d).comp (boundaryNext Δ' D d) := by
  rw [boundaryNext_def, boundaryNext_def, LinearMap.comp_assoc, boundaryMap_comp_chainInclusion,
    ← LinearMap.comp_assoc, chainDegreeCast_comp_chainInclusion, LinearMap.comp_assoc]

private lemma simplexEquivRealizationCell_face (K : AbstractSimplicialComplex V) (n : ℕ)
    (s : Simplex K.toPreAbstractSimplicialComplex ((n + 1 : ℕ) : ℤ)) (j : Fin (n + 2)) :
    simplexEquivRealizationCell K n
        (Simplex.castEquiv (by omega : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ))
          (simplexFace (by omega : (0 : ℤ) < ((n + 1 : ℕ) : ℤ)) s j)) =
      (simplexEquivRealizationCell K (n + 1) s).face j := by
  let c := simplexEquivRealizationCell K (n + 1) s
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [AbstractSimplicialComplex.RealizationCell.face_val]
  simp only [simplexEquivRealizationCell_val, Simplex.castEquiv_val, simplexFace_val]; congr 1
  exact (congrFun
    (Finset.orderEmbOfFin_unique c.2 c.vertexEmbedding_mem c.strictMono_vertexEmbedding) j).symm

/-- `chainEquivTauCeti` intertwines `boundaryMap K.toPreAbstractSimplicialComplex D (n + 1 : ℕ)`
with `TauCeti.OrderedSimplicialChain.boundary D n`. -/
theorem chainEquivTauCeti_boundaryMap (K : AbstractSimplicialComplex V) (D : Type*) [CommRing D]
    (n : ℕ) :
    (chainEquivTauCeti K D n).toLinearMap.comp
      ((chainDegreeCast K.toPreAbstractSimplicialComplex D
          (by omega : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ))).toLinearMap.comp
        (boundaryMap K.toPreAbstractSimplicialComplex D ((n + 1 : ℕ) : ℤ))) =
      (TauCeti.OrderedSimplicialChain.boundary D n).comp
        (chainEquivTauCeti K D (n + 1)).toLinearMap := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_
  have hd : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Finsupp.lsingle_apply,
    boundaryMap_single_one _ D hd, map_sum, map_smul, chainDegreeCast_single,
    chainEquivTauCeti_single, TauCeti.OrderedSimplicialChain.boundary_single]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [simplexEquivRealizationCell_face]

/-- `chainEquivTauCeti` intertwines `boundaryNext K.toPreAbstractSimplicialComplex D (n : ℤ)` with
`TauCeti.OrderedSimplicialChain.boundary D n`. -/
theorem chainEquivTauCeti_boundaryNext (K : AbstractSimplicialComplex V) (D : Type*) [CommRing D]
    (n : ℕ) :
    (chainEquivTauCeti K D n).toLinearMap.comp
      (boundaryNext K.toPreAbstractSimplicialComplex D (n : ℤ)) =
      (TauCeti.OrderedSimplicialChain.boundary D n).comp
        ((chainEquivTauCeti K D (n + 1)).toLinearMap.comp
          (chainDegreeCast K.toPreAbstractSimplicialComplex D
            (Nat.cast_succ n).symm).toLinearMap) := by
  have hcast := chainDegreeCast_comp_boundaryMap K.toPreAbstractSimplicialComplex D
    (Nat.cast_succ n).symm
  rw [boundaryNext_def]; refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_
  have h1 := LinearMap.congr_fun (chainEquivTauCeti_boundaryMap K D n)
    ((chainDegreeCast K.toPreAbstractSimplicialComplex D (Nat.cast_succ n).symm)
      (Finsupp.single s 1))
  have h2 := LinearMap.congr_fun hcast (Finsupp.single s 1)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    chainDegreeCast_single, Finsupp.lsingle_apply] at h1 h2 ⊢
  rw [← h2] at h1; convert h1 using 2; ext t; simp

/-- Fundamental chain-complex identity `∂_d ∘ ∂_{d+1} = 0` (`boundaryMap` composed with
`boundaryNext`) for all `d : ℤ` and any `Δ : PreAbstractSimplicialComplex V`. -/
theorem boundaryMap_comp_boundaryNext (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [CommRing D] (d : ℤ) : (boundaryMap Δ D d).comp (boundaryNext Δ D d) = 0 := by
  rcases le_or_gt d 0 with hd | hd
  · rw [boundaryMap_of_nonpos Δ D hd, LinearMap.zero_comp]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = ((n + 1 : ℕ) : ℤ) := ⟨(d - 1).toNat, by omega⟩
    let K : AbstractSimplicialComplex V := ⊤
    have hle : Δ ≤ K.toPreAbstractSimplicialComplex := fun _ hσ ↦ (Δ.isRelLowerSet_faces hσ).1
    apply LinearMap.ext fun c ↦ chainInclusion_injective hle D (((n + 1 : ℕ) : ℤ) - 1) ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply, map_zero]
    have h₁ := LinearMap.congr_fun (boundaryMap_comp_chainInclusion hle D ((n + 1 : ℕ) : ℤ))
      (boundaryNext Δ D ((n + 1 : ℕ) : ℤ) c)
    have h₂ := LinearMap.congr_fun (boundaryNext_comp_chainInclusion hle D ((n + 1 : ℕ) : ℤ)) c
    simp only [LinearMap.coe_comp, Function.comp_apply] at h₁ h₂; rw [← h₁, ← h₂]
    let cK := chainInclusion hle D (((n + 1 : ℕ) : ℤ) + 1) c
    let e_n := chainEquivTauCeti K D n
    let cast_n := chainDegreeCast K.toPreAbstractSimplicialComplex D
      (by omega : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ))
    apply (cast_n.trans e_n).injective; rw [map_zero]
    change e_n (cast_n (boundaryMap K.toPreAbstractSimplicialComplex D ((n + 1 : ℕ) : ℤ)
      (boundaryNext K.toPreAbstractSimplicialComplex D ((n + 1 : ℕ) : ℤ) cK))) = 0
    have h₃ := LinearMap.congr_fun (chainEquivTauCeti_boundaryMap K D n)
      (boundaryNext K.toPreAbstractSimplicialComplex D ((n + 1 : ℕ) : ℤ) cK)
    have h₄ := LinearMap.congr_fun (chainEquivTauCeti_boundaryNext K D (n + 1)) cK
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at h₃ h₄; rw [h₃, h₄]
    have hbb := LinearMap.congr_fun (TauCeti.OrderedSimplicialChain.boundary_boundary (K := K) D n)
      (chainEquivTauCeti K D (n + 2)
        (chainDegreeCast K.toPreAbstractSimplicialComplex D (Nat.cast_succ (n + 1)).symm cK))
    simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply] using hbb

/-- Direct composition `boundaryMap Δ D (d - 1) ∘ boundaryMap Δ D d = 0` for all `d : ℤ`. -/
@[simp] theorem boundaryMap_comp_boundaryMap_pred (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [CommRing D] (d : ℤ) : (boundaryMap Δ D (d - 1)).comp (boundaryMap Δ D d) = 0 := by
  have hsq := boundaryMap_comp_boundaryNext Δ D (d - 1)
  have hcast := chainDegreeCast_comp_boundaryMap Δ D (sub_add_cancel d 1)
  apply LinearMap.ext fun c ↦ ?_
  let c' := chainDegreeCast Δ D (sub_add_cancel d 1).symm c
  have hc := LinearMap.congr_fun hcast c'; have hz := LinearMap.congr_fun hsq c'
  simp only [boundaryNext_def, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.zero_apply] at hc hz ⊢
  have hinv : chainDegreeCast Δ D (sub_add_cancel d 1) c' = c := by
    ext s; simp only [c', chainDegreeCast, Finsupp.domLCongr_apply]; rfl
  rw [hinv] at hc; rwa [← hc]

/-- Composition `boundaryNext Δ D d ∘ boundaryNext Δ D (d + 1) = 0` for all `d : ℤ`. -/
@[simp] theorem boundaryNext_comp_boundaryNext (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [CommRing D] (d : ℤ) : (boundaryNext Δ D d).comp (boundaryNext Δ D (d + 1)) = 0 := by
  rw [boundaryNext_def, LinearMap.comp_assoc, boundaryMap_comp_boundaryNext, LinearMap.comp_zero]

/-- The crisp submodule `Z_d = ker(∂_d)` of $d$-cycles in `ChainModule Δ D d`. -/
noncomputable def cycleSubmodule (Δ : PreAbstractSimplicialComplex V) (D : Type*) [CommRing D]
    (d : ℤ) : Submodule D (ChainModule Δ D d) := LinearMap.ker (boundaryMap Δ D d)

@[simp, grind =] theorem mem_cycleSubmodule_iff {Δ : PreAbstractSimplicialComplex V} {D : Type*}
    [CommRing D] {d : ℤ} {c : ChainModule Δ D d} :
    c ∈ cycleSubmodule Δ D d ↔ boundaryMap Δ D d c = 0 := Iff.rfl

/-- The crisp submodule `B_d = im(∂_{d+1})` of $d$-boundaries in `ChainModule Δ D d`. -/
noncomputable def boundarySubmodule (Δ : PreAbstractSimplicialComplex V) (D : Type*) [CommRing D]
    (d : ℤ) : Submodule D (ChainModule Δ D d) := LinearMap.range (boundaryNext Δ D d)

@[simp, grind =] theorem mem_boundarySubmodule_iff {Δ : PreAbstractSimplicialComplex V} {D : Type*}
    [CommRing D] {d : ℤ} {c : ChainModule Δ D d} :
    c ∈ boundarySubmodule Δ D d ↔ ∃ a : ChainModule Δ D (d + 1), boundaryNext Δ D d a = c := Iff.rfl

/-- Every $d$-boundary is a $d$-cycle (`B_d ≤ Z_d`). -/
theorem boundarySubmodule_le_cycleSubmodule (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [CommRing D] (d : ℤ) : boundarySubmodule Δ D d ≤ cycleSubmodule Δ D d := by
  rintro c ⟨a, rfl⟩; exact LinearMap.congr_fun (boundaryMap_comp_boundaryNext Δ D d) a

theorem chainInclusion_mem_cycleSubmodule_iff {Δ' Δ : PreAbstractSimplicialComplex V}
    (h : Δ' ≤ Δ) (D : Type*) [CommRing D] (d : ℤ) (c' : ChainModule Δ' D d) :
    chainInclusion h D d c' ∈ cycleSubmodule Δ D d ↔ c' ∈ cycleSubmodule Δ' D d := by
  rw [mem_cycleSubmodule_iff, mem_cycleSubmodule_iff]
  have hcomm := LinearMap.congr_fun (boundaryMap_comp_chainInclusion h D d) c'
  simp only [LinearMap.coe_comp, Function.comp_apply] at hcomm; rw [hcomm]
  exact ⟨fun hz ↦ chainInclusion_injective h D (d - 1) (hz.trans (map_zero _).symm),
    fun hz ↦ by rw [hz, map_zero]⟩

/-- The $\mathbb{Z}$-graded chain complex `𝒞(Δ)` of `D`-modules associated to `Δ`. -/
noncomputable def simplicialChainComplex (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [CommRing D] : ChainComplex (ModuleCat D) ℤ :=
  ChainComplex.of (fun d ↦ ModuleCat.of D (ChainModule Δ D d))
    (fun d ↦ ModuleCat.ofHom (boundaryNext Δ D d)) fun d ↦ by
      rw [← ModuleCat.ofHom_comp, boundaryNext_comp_boundaryNext]; rfl

@[scoped simp] theorem simplicialChainComplex_X (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [CommRing D] (d : ℤ) :
    (simplicialChainComplex Δ D).X d = ModuleCat.of D (ChainModule Δ D d) := rfl
theorem simplicialChainComplex_d (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [CommRing D] (d : ℤ) :
    (simplicialChainComplex Δ D).d (d + 1) d = ModuleCat.ofHom (boundaryNext Δ D d) :=
  ChainComplex.of_d (fun d ↦ ModuleCat.of D (ChainModule Δ D d))
    (fun d ↦ ModuleCat.ofHom (boundaryNext Δ D d)) d

/-- Chain map `𝒞(Δ') ⟶ 𝒞(Δ)` induced on `simplicialChainComplex` by `h : Δ' ≤ Δ`. -/
noncomputable def chainInclusionHom {Δ' Δ : PreAbstractSimplicialComplex V} (h : Δ' ≤ Δ)
    (D : Type*) [CommRing D] : simplicialChainComplex Δ' D ⟶ simplicialChainComplex Δ D :=
  ChainComplex.ofHom (fun d ↦ ModuleCat.ofHom (chainInclusion h D d)) fun d ↦ by
    dsimp [simplicialChainComplex]
    rw [ChainComplex.of_d (fun d ↦ ModuleCat.of D (ChainModule Δ D d))
        (fun d ↦ ModuleCat.ofHom (boundaryNext Δ D d)) d,
      ChainComplex.of_d (fun d ↦ ModuleCat.of D (ChainModule Δ' D d))
        (fun d ↦ ModuleCat.ofHom (boundaryNext Δ' D d)) d,
      ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, boundaryNext_comp_chainInclusion]

/-- The crisp $d$-homology `D`-module `H_d = Z_d / B_d` of `Δ`. -/
abbrev HomologyModule (Δ : PreAbstractSimplicialComplex V) (D : Type*) [CommRing D] (d : ℤ) :
    Type _ := cycleSubmodule Δ D d ⧸ (boundarySubmodule Δ D d).comap (cycleSubmodule Δ D d).subtype

/-- Canonical homology class quotient projection `[·] : Z_d →ₗ[D] H_d`. -/
noncomputable def homologyMk (Δ : PreAbstractSimplicialComplex V) (D : Type*) [CommRing D]
    (d : ℤ) : cycleSubmodule Δ D d →ₗ[D] HomologyModule Δ D d :=
  Submodule.mkQ ((boundarySubmodule Δ D d).comap (cycleSubmodule Δ D d).subtype)

@[grind =] lemma homologyMk_apply (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [CommRing D] (d : ℤ) (z : cycleSubmodule Δ D d) :
    homologyMk Δ D d z = Submodule.Quotient.mk z := rfl
theorem homologyMk_surjective (Δ : PreAbstractSimplicialComplex V) (D : Type*) [CommRing D]
    (d : ℤ) : Function.Surjective (homologyMk Δ D d) := Submodule.Quotient.mk_surjective _

@[simp, grind =] theorem homologyMk_eq_iff {Δ : PreAbstractSimplicialComplex V} {D : Type*}
    [CommRing D] {d : ℤ} {z₁ z₂ : cycleSubmodule Δ D d} :
    homologyMk Δ D d z₁ = homologyMk Δ D d z₂ ↔
      (z₁ : ChainModule Δ D d) - (z₂ : ChainModule Δ D d) ∈ boundarySubmodule Δ D d := by
  simp [homologyMk_apply, Submodule.Quotient.eq]

end OrientedChainsAndBoundary

end CrispHomology

end Papers.arxiv_2604_08166
