module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Transposed
   Novikov-Poisson algebras", arXiv:2602.12519, https://arxiv.org/abs/2602.12519. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_12519/README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2602_12519.Defs

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Trace

/-!
# Simple Transposed Novikov-Poisson Algebras and Finite-Dimensional Simple Novikov Algebras

This module formalizes Section 4.1 and the general finite-dimensional theory of Section 4.2 of
Jiarou Jin and Yanyong Hong, *Transposed Novikov-Poisson algebras* (`arXiv:2602.12519v1`),
establishing the simplicity transfer from transposed Novikov-Poisson algebras to their underlying
Novikov algebras, direct-sum decompositions into simple ideals, one-dimensionality in
characteristic zero, and the absence of nontrivial $\frac{1}{2}$-derivations and nontrivial
transposed Novikov-Poisson structures on finite-dimensional simple Novikov algebras over
algebraically closed fields of characteristic not `2`. Concrete basis models (Xu's prime-power
family and Osborn's infinite-dimensional characteristic-zero families) are formalized in
`Papers.arxiv_2602_12519.OsbornAlgebras`.

## Main declarations

- `Papers.arxiv_2602_12519.not_isSimple_of_bilinSquareSubmodule_ne_top`,
  `Papers.arxiv_2602_12519.bilinSquareSubmodule_eq_top_of_isSimpleTransposedNovikovPoisson`,
  `Papers.arxiv_2602_12519.isPerfect_of_isSimpleTransposedNovikovPoisson`: perfection of the
  Novikov product in any simple transposed Novikov-Poisson algebra.
- `Papers.arxiv_2602_12519.isTransposedNovikovPoissonIdeal_of_isTransposedQuasiIdeal`,
  `Papers.arxiv_2602_12519.not_exists_isTransposedQuasiIdeal`,
  `Papers.arxiv_2602_12519.isTransposedQuasiIdeal_of_isIdealBilin`,
  `Papers.arxiv_2602_12519.isSimpleBilin_of_isSimpleTransposedNovikovPoisson`,
  `Papers.arxiv_2602_12519.isSimple_of_isSimpleTransposedNovikovPoisson`: transposed
  quasi-ideal theory and simplicity of `(A, circ)` when `(A, dot, circ)` is simple.
- `Papers.arxiv_2602_12519.restrictBilin`,
  `Papers.arxiv_2602_12519.isTransposedNovikovPoissonIdeal_of_isSimpleBilin_restrict`,
  `Papers.arxiv_2602_12519.directSum_isInternal_simple_ideals_iff`,
  `Papers.arxiv_2602_12519.directSum_isInternal_exists_simple_ideals_iff`,
  `Papers.arxiv_2602_12519.directSum_simple_ideals_iff`,
  `Papers.arxiv_2602_12519.prodFirstDot`,
  `Papers.arxiv_2602_12519.prodFirstDot_counterexample`: direct-sum characterizations of simple
  ideals together with the `ℂ × ℂ` counterexample to the unrefined forward implication.
- `Papers.arxiv_2602_12519.genRightWeightSpace`,
  `Papers.arxiv_2602_12519.finrank_eq_one_of_isSimple_leftNovikovAlgebra`,
  `Papers.arxiv_2602_12519.finrank_eq_one_of_isSimpleTransposedNovikovPoisson`: generalized
  right weight-space decomposition, Zel'manov's characteristic-zero theorem, and
  one-dimensionality of finite-dimensional simple transposed Novikov-Poisson algebras.
- `Papers.arxiv_2602_12519.isTrivialHalfDerivation_of_isSimple_leftNovikovAlgebra`,
  `Papers.arxiv_2602_12519.not_isNontrivialHalfDerivation_of_isSimple_charP`,
  `Papers.arxiv_2602_12519.dot_eq_zero_of_isSimple_leftNovikovAlgebra`,
  `Papers.arxiv_2602_12519.isTrivialTransposedNovikovPoisson_of_isSimple_charP`: triviality of
  $\frac{1}{2}$-derivations and transposed Novikov-Poisson structures on finite-dimensional
  simple Novikov algebras over algebraically closed fields of characteristic not `2`.

## Source correspondence

- `Transposed_Novikov-Poisson_algebras-Final-new.tex`:
  - Section 4.1: Lemma 4.2 (`\label{simple-prefect}`, L1576–1586), Proposition 4.3
    (`\label{simpleT-prefect}`, L1590–1595), Lemma 4.5 (`\label{lem-1}`, L1602–1607),
    Lemma 4.6 (`\label{noquasiideal}`, L1608–1614), Lemma 4.7 (`\label{ideal-ideal}`,
    L1633–1648), Theorem 4.8 (`\label{simplesimple}`, L1650–1655), Corollary 4.9 (L1657–1668),
    Corollary 4.10 (`\label{Cor-dim-1}`, L1670–1673).
  - Section 4.2 (abstract finite-dimensional simple Novikov algebras): Theorem 4.11
    (`\label{finitesimplethm}`, L1689–1722), Corollary 4.12 (L1725–1731).

## Formalization Notes

1. **Corollary 4.9 (`arXiv:2602.12519v1`, lines 1657–1668)**: The reverse implication `(⇐)` holds
   unconditionally, and every simple ideal `I` of `(A, circ)` automatically satisfies
   `A · I ⊆ I` and has no nontrivial transposed Novikov-Poisson sub-ideals. However, Definition
   4.1 requires a simple transposed Novikov-Poisson algebra to be *nontrivial* (`dot ≠ 0` and
   `circ ≠ 0`). Even when `(A, dot, circ)` itself is nontrivial, `dot` can vanish identically on
   one of the simple Novikov summands: on `ℂ × ℂ` with `circ (x₁, x₂) (y₁, y₂) =
   (x₁ y₁, x₂ y₂)` and `dot (x₁, x₂) (y₁, y₂) = (x₁ y₁, 0)`, `(ℂ × ℂ, circ)` is the internal
   direct sum of the simple ideals `ℂ × {0}` and `{0} × ℂ`, yet `(ℂ × ℂ, dot, circ)` admits no
   internal direct-sum decomposition into simple transposed Novikov-Poisson ideals
   (`prodFirstDot_counterexample`). Requiring `dot` to be nonzero on each simple Novikov summand
   yields the exact biconditional (`directSum_simple_ideals_iff`).
2. **Corollary 4.14 (`arXiv:2602.12519v1`, line 1839)**: The LaTeX source writes
   `Eq. (\ref{eq-simple-Nov})` (which labels the finite-dimensional characteristic-`p` family)
   in place of `Eq. (\ref{infintefomula})` when referring to Osborn's infinite-dimensional
   characteristic-zero simple Novikov algebra (formalized in `OsbornAlgebras.lean`).
-/

public section

namespace Papers.arxiv_2602_12519

/-! ### 1. Perfection, transposed quasi-ideals, and simplicity transfer (Lemmas 4.2–4.7,
Proposition 4.3, Theorem 4.8) -/

section SimpleTransfer

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private lemma bilinSquareSubmodule_ne_bot_of_ne_zero {op : A →ₗ[R] A →ₗ[R] A} (hop : op ≠ 0) :
    bilinSquareSubmodule op ≠ ⊥ := by
  intro hbot
  apply hop
  ext x y
  exact (Submodule.mem_bot R).mp (hbot ▸ apply_mem_bilinSquareSubmodule op x y)

private lemma isIdealBilin_bilinSquareSubmodule (op : A →ₗ[R] A →ₗ[R] A) :
    IsIdealBilin op (bilinSquareSubmodule op) :=
  isIdealBilin_iff.mpr
    ⟨fun a x _ ↦ apply_mem_bilinSquareSubmodule op a x,
      fun x _ a ↦ apply_mem_bilinSquareSubmodule op x a⟩

private lemma bilinSquareSubmodule_eq_top_of_isSimpleBilin {op : A →ₗ[R] A →ₗ[R] A}
    (hs : IsSimpleBilin op) : bilinSquareSubmodule op = ⊤ := by
  obtain ⟨hop, hideal⟩ := isSimpleBilin_iff.mp hs
  exact (hideal _ (isIdealBilin_bilinSquareSubmodule op)).resolve_left
    (bilinSquareSubmodule_ne_bot_of_ne_zero hop)

/-- The square submodule `bilinSquareSubmodule circ` is a two-sided ideal of both `dot` and
`circ` in any transposed Novikov-Poisson algebra where `2` is invertible. -/
theorem isTransposedNovikovPoissonIdeal_bilinSquareSubmodule [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) :
    IsTransposedNovikovPoissonIdeal dot circ (bilinSquareSubmodule circ) := by
  have hleft : ∀ z : A, ∀ u ∈ bilinSquareSubmodule circ, dot z u ∈ bilinSquareSubmodule circ := by
    intro z
    have hle : bilinSquareSubmodule circ ≤ (bilinSquareSubmodule circ).comap (dot z) := by
      nth_rw 1 [bilinSquareSubmodule_def]
      rw [Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, h.dot_circ_eq_invOf_two]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (apply_mem_bilinSquareSubmodule circ (dot z x) y)
        (apply_mem_bilinSquareSubmodule circ x (dot z y)))
    exact fun u hu ↦ hle hu
  refine isTransposedNovikovPoissonIdeal_iff.mpr ⟨isIdealBilin_iff.mpr ⟨hleft, ?_⟩,
    isIdealBilin_bilinSquareSubmodule circ⟩
  intro u hu z
  rw [h.commAssoc.comm u z]
  exact hleft z u hu

/-- In a nontrivial transposed Novikov-Poisson algebra over a ring with `2` invertible, if the
Novikov square submodule is proper (`bilinSquareSubmodule circ ≠ ⊤`), then neither `(A, dot)` nor
`(A, dot, circ)` is simple. -/
theorem not_isSimple_of_bilinSquareSubmodule_ne_top [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ)
    (hnt : ¬ IsTrivialTransposedNovikovPoisson dot circ)
    (hne : bilinSquareSubmodule circ ≠ ⊤) :
    ¬ IsSimpleBilin dot ∧ ¬ IsSimpleTransposedNovikovPoisson dot circ := by
  rw [isTrivialTransposedNovikovPoisson_iff, not_or] at hnt
  have hbot : bilinSquareSubmodule circ ≠ ⊥ := bilinSquareSubmodule_ne_bot_of_ne_zero hnt.2
  have hideal := isTransposedNovikovPoissonIdeal_bilinSquareSubmodule h
  have hdotIdeal := (isTransposedNovikovPoissonIdeal_iff.mp hideal).1
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · rcases (isSimpleBilin_iff.mp hs).2 _ hdotIdeal with hb | ht
    · exact hbot hb
    · exact hne ht
  · rcases (isSimpleTransposedNovikovPoisson_iff.mp hs).2.2 _ hideal with hb | ht
    · exact hbot hb
    · exact hne ht

/-- If `(A, dot, circ)` is a simple transposed Novikov-Poisson algebra with `2` invertible, then
`bilinSquareSubmodule circ = ⊤`. -/
theorem bilinSquareSubmodule_eq_top_of_isSimpleTransposedNovikovPoisson [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (hs : IsSimpleTransposedNovikovPoisson dot circ) :
    bilinSquareSubmodule circ = ⊤ := by
  by_contra hne
  obtain ⟨h, hnt, _⟩ := isSimpleTransposedNovikovPoisson_iff.mp hs
  exact (not_isSimple_of_bilinSquareSubmodule_ne_top h hnt hne).2 hs

/-- Canonical specialization of perfection to a left Novikov `R`-algebra: if
`(A, dot, LinearMap.mul R A)` is a simple transposed Novikov-Poisson algebra, then `A` is
perfect (`NonAssocAlgebra.IsPerfect R A`). -/
theorem isPerfect_of_isSimpleTransposedNovikovPoisson [Invertible (2 : R)]
    {N : Type*} [LeftNovikovRing N] [LeftNovikovAlgebra R N] {dot : N →ₗ[R] N →ₗ[R] N}
    (hs : IsSimpleTransposedNovikovPoisson dot (LinearMap.mul R N)) :
    NonAssocAlgebra.IsPerfect R N := by
  rw [NonAssocAlgebra.isPerfect_iff, ← bilinSquareSubmodule_mul]
  exact bilinSquareSubmodule_eq_top_of_isSimpleTransposedNovikovPoisson hs

/-- In a transposed Novikov-Poisson algebra with `2` invertible and `bilinSquareSubmodule circ = ⊤`,
every transposed quasi-ideal is a two-sided transposed Novikov-Poisson ideal. -/
theorem isTransposedNovikovPoissonIdeal_of_isTransposedQuasiIdeal_of_square_eq_top
    [Invertible (2 : R)] {dot circ : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A}
    (h : IsTransposedNovikovPoisson dot circ) (hperf : bilinSquareSubmodule circ = ⊤)
    (hq : IsTransposedQuasiIdeal dot circ I) :
    IsTransposedNovikovPoissonIdeal dot circ I := by
  obtain ⟨_, _, hcircI, hq1, hq2⟩ := isTransposedQuasiIdeal_iff.mp hq
  have hright : ∀ x ∈ I, ∀ u : A, dot x u ∈ I := by
    intro x hx
    have hle : bilinSquareSubmodule circ ≤ I.comap (dot x) := by
      rw [bilinSquareSubmodule_def, Submodule.span_le]
      rintro _ ⟨a, b, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, h.dot_circ_eq_invOf_two]
      rw [h.commAssoc.comm x a, h.commAssoc.comm x b]
      exact I.smul_mem _ (I.add_mem (hq1 a x hx b) (hq2 a b x hx))
    intro u
    exact hle (hperf ▸ Submodule.mem_top)
  refine isTransposedNovikovPoissonIdeal_iff.mpr ⟨isIdealBilin_iff.mpr ⟨?_, hright⟩, hcircI⟩
  intro u x hx
  rw [h.commAssoc.comm u x]
  exact hright x hx u

/-- Every transposed quasi-ideal of a simple transposed Novikov-Poisson algebra (with `2`
invertible) is an ideal of `(A, dot, circ)`. -/
theorem isTransposedNovikovPoissonIdeal_of_isTransposedQuasiIdeal [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A}
    (hs : IsSimpleTransposedNovikovPoisson dot circ)
    (hq : IsTransposedQuasiIdeal dot circ I) :
    IsTransposedNovikovPoissonIdeal dot circ I :=
  isTransposedNovikovPoissonIdeal_of_isTransposedQuasiIdeal_of_square_eq_top
    (isSimpleTransposedNovikovPoisson_iff.mp hs).1
    (bilinSquareSubmodule_eq_top_of_isSimpleTransposedNovikovPoisson hs) hq

/-- A simple transposed Novikov-Poisson algebra (with `2` invertible) contains no transposed
quasi-ideals. -/
theorem not_exists_isTransposedQuasiIdeal [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (hs : IsSimpleTransposedNovikovPoisson dot circ) :
    ¬ ∃ I : Submodule R A, IsTransposedQuasiIdeal dot circ I := by
  rintro ⟨I, hq⟩
  obtain ⟨hbot, htop, _⟩ := isTransposedQuasiIdeal_iff.mp hq
  rcases (isSimpleTransposedNovikovPoisson_iff.mp hs).2.2 I
      (isTransposedNovikovPoissonIdeal_of_isTransposedQuasiIdeal hs hq) with hb | ht
  · exact hbot hb
  · exact htop ht

/-- In a transposed Novikov-Poisson algebra satisfying `bilinSquareSubmodule circ = ⊤`, every
proper nonzero ideal of `(A, circ)` is a transposed quasi-ideal of `(A, dot, circ)`. -/
theorem isTransposedQuasiIdeal_of_isIdealBilin {dot circ : A →ₗ[R] A →ₗ[R] A}
    {I : Submodule R A} (h : IsTransposedNovikovPoisson dot circ)
    (hperf : bilinSquareSubmodule circ = ⊤) (hI : IsIdealBilin circ I)
    (hbot : I ≠ ⊥) (htop : I ≠ ⊤) :
    IsTransposedQuasiIdeal dot circ I := by
  obtain ⟨hI_left, hI_right⟩ := isIdealBilin_iff.mp hI
  have hq1 : ∀ a : A, ∀ x ∈ I, ∀ b : A, circ (dot a x) b ∈ I := by
    intro a x hx b
    rw [h.mul_circ_comm a x b]
    exact hI_left (dot a b) x hx
  refine isTransposedQuasiIdeal_iff.mpr ⟨hbot, htop, hI, hq1, ?_⟩
  intro b a x hx
  have hle : bilinSquareSubmodule circ ≤ I.comap (circ.flip (dot a x)) := by
    rw [bilinSquareSubmodule_def, Submodule.span_le]
    rintro _ ⟨u, v, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.flip_apply]
    rw [h.leftNovikov.mul_right_comm u v (dot a x)]
    have hls := h.leftNovikov.left_symm u (dot a x) v
    rw [sub_eq_iff_eq_add] at hls
    have heq : circ (circ u (dot a x)) v =
        circ u (circ (dot a x) v) + circ (circ (dot a x) u) v - circ (dot a x) (circ u v) := by
      rw [hls]; abel
    rw [heq]
    exact I.sub_mem
      (I.add_mem (hI_left u _ (hq1 a x hx v)) (hI_right _ (hq1 a x hx u) v))
      (hq1 a x hx (circ u v))
  exact hle (hperf ▸ Submodule.mem_top)

/-- If `(A, dot, circ)` is a simple transposed Novikov-Poisson algebra (with `2` invertible),
then the underlying Novikov algebra `(A, circ)` is simple. -/
theorem isSimpleBilin_of_isSimpleTransposedNovikovPoisson [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (hs : IsSimpleTransposedNovikovPoisson dot circ) :
    IsSimpleBilin circ := by
  obtain ⟨h, hnt, _⟩ := isSimpleTransposedNovikovPoisson_iff.mp hs
  rw [isTrivialTransposedNovikovPoisson_iff, not_or] at hnt
  refine isSimpleBilin_iff.mpr ⟨hnt.2, fun I hI ↦ ?_⟩
  by_contra hnot
  rw [not_or] at hnot
  exact not_exists_isTransposedQuasiIdeal hs
    ⟨I, isTransposedQuasiIdeal_of_isIdealBilin h
      (bilinSquareSubmodule_eq_top_of_isSimpleTransposedNovikovPoisson hs) hI hnot.1 hnot.2⟩

/-- Canonical specialization of simplicity transfer to a left Novikov `R`-algebra `(N, *)`: if
`(N, dot, LinearMap.mul R N)` is a simple transposed Novikov-Poisson algebra (with `2`
invertible), then `N` is a simple nonassociative `R`-algebra. -/
theorem isSimple_of_isSimpleTransposedNovikovPoisson [Invertible (2 : R)]
    {N : Type*} [LeftNovikovRing N] [LeftNovikovAlgebra R N] {dot : N →ₗ[R] N →ₗ[R] N}
    (hs : IsSimpleTransposedNovikovPoisson dot (LinearMap.mul R N)) :
    NonAssocAlgebra.IsSimple R N :=
  isSimpleBilin_mul_iff.mp (isSimpleBilin_of_isSimpleTransposedNovikovPoisson hs)

end SimpleTransfer

/-! ### 2. Direct sums of simple ideals and the `ℂ × ℂ` counterexample (Corollary 4.9) -/

section DirectSumSimpleIdeals

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Restriction of an `R`-bilinear operation `op` on `A` to an `op`-closed submodule `I`. -/
def restrictBilin (op : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A)
    (hI : ∀ x ∈ I, ∀ y ∈ I, op x y ∈ I) : I →ₗ[R] I →ₗ[R] I :=
  LinearMap.mk₂ R (fun x y ↦ ⟨op x.1 y.1, hI x.1 x.2 y.1 y.2⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp))

@[simp]
theorem restrictBilin_apply_coe (op : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A)
    (hI : ∀ x ∈ I, ∀ y ∈ I, op x y ∈ I) (x y : I) :
    ((restrictBilin op I hI x y : I) : A) = op x.1 y.1 := by rfl

/-- Any two-sided ideal of `op` is closed under `op`. -/
theorem IsIdealBilin.mul_mem {op : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A}
    (hI : IsIdealBilin op I) : ∀ x ∈ I, ∀ y ∈ I, op x y ∈ I :=
  fun x hx y _ ↦ (isIdealBilin_iff.mp hI).2 x hx y

private lemma restrictBilin_ne_zero_iff {op : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A}
    {hI : ∀ x ∈ I, ∀ y ∈ I, op x y ∈ I} :
    restrictBilin op I hI ≠ 0 ↔ ∃ x ∈ I, ∃ y ∈ I, op x y ≠ 0 := by
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    refine LinearMap.ext fun ⟨x, hx⟩ ↦ LinearMap.ext fun ⟨y, hy⟩ ↦ Subtype.ext ?_
    exact hall x hx y hy
  · rintro ⟨x, hx, y, hy, hxy⟩ hzero
    apply hxy
    have h0 := LinearMap.congr_fun (LinearMap.congr_fun hzero ⟨x, hx⟩) ⟨y, hy⟩
    exact congrArg Subtype.val h0

private lemma isTransposedNovikovPoisson_restrict {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot circ) {I : Submodule R A}
    (hdot : ∀ x ∈ I, ∀ y ∈ I, dot x y ∈ I) (hcirc : ∀ x ∈ I, ∀ y ∈ I, circ x y ∈ I) :
    IsTransposedNovikovPoisson (restrictBilin dot I hdot) (restrictBilin circ I hcirc) := by
  obtain ⟨hca, hln, hmc, h2⟩ := isTransposedNovikovPoisson_iff.mp h
  rw [isCommAssocBilin_iff] at hca
  rw [isLeftNovikovBilin_iff] at hln
  refine isTransposedNovikovPoisson_iff.mpr
    ⟨isCommAssocBilin_iff.mpr ⟨fun x y z ↦ Subtype.ext (hca.1 x.1 y.1 z.1),
        fun x y ↦ Subtype.ext (hca.2 x.1 y.1)⟩,
      isLeftNovikovBilin_iff.mpr ⟨fun x y z ↦ Subtype.ext (hln.1 x.1 y.1 z.1),
        fun x y z ↦ Subtype.ext (hln.2 x.1 y.1 z.1)⟩,
      fun x y z ↦ Subtype.ext (hmc x.1 y.1 z.1),
      fun x y z ↦ Subtype.ext (h2 x.1 y.1 z.1)⟩

/-- In a transposed Novikov-Poisson algebra with `2` invertible, every ideal `I` of `(A, circ)`
that is simple under the restricted Novikov product is automatically an ideal of `(A, dot, circ)`.
-/
theorem isTransposedNovikovPoissonIdeal_of_isSimpleBilin_restrict [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A}
    (h : IsTransposedNovikovPoisson dot circ) (hI : IsIdealBilin circ I)
    (hs : IsSimpleBilin (restrictBilin circ I hI.mul_mem)) :
    IsTransposedNovikovPoissonIdeal dot circ I := by
  obtain ⟨hI_left, hI_right⟩ := isIdealBilin_iff.mp hI
  have hsq : bilinSquareSubmodule (restrictBilin circ I hI.mul_mem) = ⊤ :=
    bilinSquareSubmodule_eq_top_of_isSimpleBilin hs
  have hdot_left : ∀ a : A, ∀ z ∈ I, dot a z ∈ I := by
    intro a z hz
    have hmem : (⟨z, hz⟩ : I) ∈ bilinSquareSubmodule (restrictBilin circ I hI.mul_mem) :=
      hsq ▸ Submodule.mem_top
    have hle : bilinSquareSubmodule (restrictBilin circ I hI.mul_mem) ≤
        I.comap ((dot a).comp I.subtype) := by
      rw [bilinSquareSubmodule_def, Submodule.span_le]
      rintro _ ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply,
        Submodule.coe_subtype, restrictBilin_apply_coe, h.dot_circ_eq_invOf_two]
      exact I.smul_mem _ (I.add_mem (hI_left (dot a x) y hy) (hI_right x hx (dot a y)))
    exact hle hmem
  refine isTransposedNovikovPoissonIdeal_iff.mpr ⟨isIdealBilin_iff.mpr ⟨hdot_left, ?_⟩, hI⟩
  intro z hz a
  rw [h.commAssoc.comm z a]
  exact hdot_left a z hz

/-- For a simple ideal `I` of `(A, circ)` in a transposed Novikov-Poisson algebra with `2`
invertible, the restricted algebra `(I, dot|_I, circ|_I)` is a simple transposed Novikov-Poisson
algebra if and only if `dot` does not vanish identically on `I`. -/
theorem isSimpleTransposedNovikovPoisson_restrict_iff [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A}
    (h : IsTransposedNovikovPoisson dot circ) (hI : IsIdealBilin circ I)
    (hs : IsSimpleBilin (restrictBilin circ I hI.mul_mem)) :
    let hdotI := (isTransposedNovikovPoissonIdeal_iff.mp
      (isTransposedNovikovPoissonIdeal_of_isSimpleBilin_restrict h hI hs)).1
    IsSimpleTransposedNovikovPoisson
        (restrictBilin dot I hdotI.mul_mem) (restrictBilin circ I hI.mul_mem) ↔
      ∃ x ∈ I, ∃ y ∈ I, dot x y ≠ 0 := by
  intro hdotI
  rw [← restrictBilin_ne_zero_iff (hI := hdotI.mul_mem), isSimpleTransposedNovikovPoisson_iff,
    isTrivialTransposedNovikovPoisson_iff, not_or]
  obtain ⟨hcirc_ne, hcirc_sim⟩ := isSimpleBilin_iff.mp hs
  refine ⟨fun ⟨_, ⟨hd, _⟩, _⟩ ↦ hd, fun hd ↦ ⟨isTransposedNovikovPoisson_restrict h _ _,
    ⟨hd, hcirc_ne⟩, fun J hJ ↦ hcirc_sim J (isTransposedNovikovPoissonIdeal_iff.mp hJ).2⟩⟩

/-- Pointwise summand direction: if each submodule `I i` in an indexed family is a simple
transposed Novikov-Poisson ideal of `(A, dot, circ)` (with `2` invertible), then each `I i` is a
simple ideal of `(A, circ)`. -/
theorem forall_isSimpleBilin_of_isSimpleTransposedNovikovPoisson_ideal [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} {ι : Type*} {I : ι → Submodule R A}
    (hI : ∀ i, ∃ htnp : IsTransposedNovikovPoissonIdeal dot circ (I i),
      IsSimpleTransposedNovikovPoisson
        (restrictBilin dot (I i) (isTransposedNovikovPoissonIdeal_iff.mp htnp).1.mul_mem)
        (restrictBilin circ (I i) (isTransposedNovikovPoissonIdeal_iff.mp htnp).2.mul_mem)) :
    ∀ i, ∃ hcirc : IsIdealBilin circ (I i),
      IsSimpleBilin (restrictBilin circ (I i) hcirc.mul_mem) := by
  intro i
  obtain ⟨htnp, hsim⟩ := hI i
  exact ⟨(isTransposedNovikovPoissonIdeal_iff.mp htnp).2,
    isSimpleBilin_of_isSimpleTransposedNovikovPoisson hsim⟩

/-- Unconditional reverse direction for internal direct sums: if `(A, dot, circ)` (with `2`
invertible) is an internal direct sum `DirectSum.IsInternal I` of ideals `I i` that are simple
as transposed Novikov-Poisson algebras, then `(A, circ)` is the internal direct sum of the simple
Novikov ideals `I i`. -/
theorem directSum_simple_ideals_of_tnp [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} {ι : Type*} [DecidableEq ι] {I : ι → Submodule R A}
    (h : DirectSum.IsInternal I ∧
      ∀ i, ∃ htnp : IsTransposedNovikovPoissonIdeal dot circ (I i),
        IsSimpleTransposedNovikovPoisson
          (restrictBilin dot (I i) (isTransposedNovikovPoissonIdeal_iff.mp htnp).1.mul_mem)
          (restrictBilin circ (I i) (isTransposedNovikovPoissonIdeal_iff.mp htnp).2.mul_mem)) :
    DirectSum.IsInternal I ∧
      ∀ i, ∃ hcirc : IsIdealBilin circ (I i),
        IsSimpleBilin (restrictBilin circ (I i) hcirc.mul_mem) :=
  ⟨h.1, forall_isSimpleBilin_of_isSimpleTransposedNovikovPoisson_ideal h.2⟩

/-- Exact biconditional for any fixed indexed family `I : ι → Submodule R A` (with `2`
invertible): `(A, circ)` decomposes as the internal direct sum `DirectSum.IsInternal I` of simple
Novikov ideals on each of which `dot` is nonzero if and only if `(A, dot, circ)` decomposes as
`DirectSum.IsInternal I` into simple transposed Novikov-Poisson ideals. -/
theorem directSum_isInternal_simple_ideals_iff [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ)
    {ι : Type*} [DecidableEq ι] (I : ι → Submodule R A) :
    (DirectSum.IsInternal I ∧
        ∀ i, ∃ hcirc : IsIdealBilin circ (I i),
          IsSimpleBilin (restrictBilin circ (I i) hcirc.mul_mem) ∧
            ∃ x ∈ I i, ∃ y ∈ I i, dot x y ≠ 0) ↔
      (DirectSum.IsInternal I ∧
        ∀ i, ∃ htnp : IsTransposedNovikovPoissonIdeal dot circ (I i),
          IsSimpleTransposedNovikovPoisson
            (restrictBilin dot (I i)
              (isTransposedNovikovPoissonIdeal_iff.mp htnp).1.mul_mem)
            (restrictBilin circ (I i)
              (isTransposedNovikovPoissonIdeal_iff.mp htnp).2.mul_mem)) := by
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ⟨?_, ?_⟩
  · rintro ⟨hcirc, hsim, hne⟩
    have htnp := isTransposedNovikovPoissonIdeal_of_isSimpleBilin_restrict h hcirc hsim
    exact ⟨htnp, (isSimpleTransposedNovikovPoisson_restrict_iff h hcirc hsim).mpr hne⟩
  · rintro ⟨htnp, hsim⟩
    have hcirc := (isTransposedNovikovPoissonIdeal_iff.mp htnp).2
    have hsim_circ := isSimpleBilin_of_isSimpleTransposedNovikovPoisson hsim
    exact ⟨hcirc, hsim_circ,
      (isSimpleTransposedNovikovPoisson_restrict_iff h hcirc hsim_circ).mp hsim⟩

/-- Existential internal direct-sum equivalence (with `2` invertible): `(A, circ)` admits an
internal direct-sum decomposition `DirectSum.IsInternal (Subtype.val : S → Submodule R A)` into
simple Novikov ideals on each of which `dot` is nonzero if and only if `(A, dot, circ)` admits an
internal direct-sum decomposition into simple transposed Novikov-Poisson ideals. -/
theorem directSum_isInternal_exists_simple_ideals_iff [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) :
    (∃ (S : Set (Submodule R A)) (_ : DecidableEq S),
        DirectSum.IsInternal (fun K : S ↦ (K : Submodule R A)) ∧
        ∀ K : S, ∃ hcirc : IsIdealBilin circ (K : Submodule R A),
          IsSimpleBilin (restrictBilin circ (K : Submodule R A) hcirc.mul_mem) ∧
            ∃ x ∈ (K : Submodule R A), ∃ y ∈ (K : Submodule R A), dot x y ≠ 0) ↔
      (∃ (S : Set (Submodule R A)) (_ : DecidableEq S),
        DirectSum.IsInternal (fun K : S ↦ (K : Submodule R A)) ∧
        ∀ K : S, ∃ htnp : IsTransposedNovikovPoissonIdeal dot circ (K : Submodule R A),
          IsSimpleTransposedNovikovPoisson
            (restrictBilin dot (K : Submodule R A)
              (isTransposedNovikovPoissonIdeal_iff.mp htnp).1.mul_mem)
            (restrictBilin circ (K : Submodule R A)
              (isTransposedNovikovPoissonIdeal_iff.mp htnp).2.mul_mem)) :=
  exists_congr fun S ↦ exists_congr fun _ ↦
    directSum_isInternal_simple_ideals_iff h (fun K : S ↦ (K : Submodule R A))

/-- Universe-polymorphic decomposition biconditional (with `2` invertible): `(A, circ)` is an
internal direct sum (`sSupIndep S ∧ sSup S = ⊤`) of simple Novikov ideals on each of which `dot`
is nonzero if and only if `(A, dot, circ)` is an internal direct sum of simple transposed
Novikov-Poisson ideals. -/
theorem directSum_simple_ideals_iff [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) :
    (∃ S : Set (Submodule R A), sSupIndep S ∧ sSup S = ⊤ ∧
        ∀ I ∈ S, ∃ hcirc : IsIdealBilin circ I,
          IsSimpleBilin (restrictBilin circ I hcirc.mul_mem) ∧
            ∃ x ∈ I, ∃ y ∈ I, dot x y ≠ 0) ↔
      (∃ S : Set (Submodule R A), sSupIndep S ∧ sSup S = ⊤ ∧
        ∀ I ∈ S, ∃ htnp : IsTransposedNovikovPoissonIdeal dot circ I,
          IsSimpleTransposedNovikovPoisson
            (restrictBilin dot I (isTransposedNovikovPoissonIdeal_iff.mp htnp).1.mul_mem)
            (restrictBilin circ I (isTransposedNovikovPoissonIdeal_iff.mp htnp).2.mul_mem)) := by
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun I _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hcirc, hsim, hne⟩
    exact ⟨isTransposedNovikovPoissonIdeal_of_isSimpleBilin_restrict h hcirc hsim,
      (isSimpleTransposedNovikovPoisson_restrict_iff h hcirc hsim).mpr hne⟩
  · rintro ⟨htnp, hsim⟩
    have hcirc := (isTransposedNovikovPoissonIdeal_iff.mp htnp).2
    have hsim_circ := isSimpleBilin_of_isSimpleTransposedNovikovPoisson hsim
    exact ⟨hcirc, hsim_circ,
      (isSimpleTransposedNovikovPoisson_restrict_iff h hcirc hsim_circ).mp hsim⟩

/-- First-coordinate commutative associative multiplication `(x₁, x₂) · (y₁, y₂) = (x₁ * y₁, 0)`
on `ℂ × ℂ`. -/
noncomputable def prodFirstDot : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
  LinearMap.mk₂ ℂ (fun x y ↦ (x.1 * y.1, 0))
    (fun _ _ _ ↦ Prod.ext (add_mul _ _ _) (by simp))
    (fun _ _ _ ↦ Prod.ext (smul_mul_assoc _ _ _) (by simp))
    (fun _ _ _ ↦ Prod.ext (mul_add _ _ _) (by simp))
    (fun _ _ _ ↦ Prod.ext (mul_smul_comm _ _ _) (by simp))

@[simp]
theorem prodFirstDot_apply (x y : ℂ × ℂ) : prodFirstDot x y = (x.1 * y.1, 0) := by rfl

private lemma isSimpleBilin_span_single_fst :
    ∃ hcirc : IsIdealBilin (LinearMap.mul ℂ (ℂ × ℂ)) (LinearMap.range (LinearMap.inl ℂ ℂ ℂ)),
      IsSimpleBilin (restrictBilin (LinearMap.mul ℂ (ℂ × ℂ))
        (LinearMap.range (LinearMap.inl ℂ ℂ ℂ)) hcirc.mul_mem) := by
  have hcirc : IsIdealBilin (LinearMap.mul ℂ (ℂ × ℂ)) (LinearMap.range (LinearMap.inl ℂ ℂ ℂ)) := by
    refine isIdealBilin_iff.mpr ⟨?_, ?_⟩
    · rintro ⟨a₁, a₂⟩ _ ⟨z, rfl⟩
      exact ⟨a₁ * z, Prod.ext rfl (mul_zero a₂).symm⟩
    · rintro _ ⟨z, rfl⟩ ⟨a₁, a₂⟩
      exact ⟨z * a₁, Prod.ext rfl (zero_mul a₂).symm⟩
  refine ⟨hcirc, isSimpleBilin_iff.mpr ⟨?_, fun J _ ↦ ?_⟩⟩
  · rw [restrictBilin_ne_zero_iff]
    exact ⟨(1, 0), ⟨1, rfl⟩, (1, 0), ⟨1, rfl⟩, by simp⟩
  · by_cases hJ : J = ⊥
    · exact Or.inl hJ
    · right
      obtain ⟨⟨⟨z, hz0⟩, hzmem⟩, hxJ, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
      have hz0' : hz0 = 0 := by
        rcases hzmem with ⟨w, hw⟩
        exact (Prod.mk.inj hw).2.symm
      subst hz0'
      have hz_ne : z ≠ 0 := fun h0 ↦ hzne (Subtype.ext (Prod.ext h0 rfl))
      rw [eq_top_iff]
      rintro ⟨_, ⟨w, rfl⟩⟩ _
      have h1 : (⟨(1, 0), ⟨1, rfl⟩⟩ : LinearMap.range (LinearMap.inl ℂ ℂ ℂ)) ∈ J := by
        convert J.smul_mem z⁻¹ hxJ using 1
        exact Subtype.ext (Prod.ext (inv_mul_cancel₀ hz_ne).symm (by simp))
      convert J.smul_mem w h1 using 1
      exact Subtype.ext (Prod.ext (by simp) (by simp))

private lemma isSimpleBilin_span_single_snd :
    ∃ hcirc : IsIdealBilin (LinearMap.mul ℂ (ℂ × ℂ)) (LinearMap.range (LinearMap.inr ℂ ℂ ℂ)),
      IsSimpleBilin (restrictBilin (LinearMap.mul ℂ (ℂ × ℂ))
        (LinearMap.range (LinearMap.inr ℂ ℂ ℂ)) hcirc.mul_mem) := by
  have hcirc : IsIdealBilin (LinearMap.mul ℂ (ℂ × ℂ)) (LinearMap.range (LinearMap.inr ℂ ℂ ℂ)) := by
    refine isIdealBilin_iff.mpr ⟨?_, ?_⟩
    · rintro ⟨a₁, a₂⟩ _ ⟨z, rfl⟩
      exact ⟨a₂ * z, Prod.ext (mul_zero a₁).symm rfl⟩
    · rintro _ ⟨z, rfl⟩ ⟨a₁, a₂⟩
      exact ⟨z * a₂, Prod.ext (zero_mul a₁).symm rfl⟩
  refine ⟨hcirc, isSimpleBilin_iff.mpr ⟨?_, fun J _ ↦ ?_⟩⟩
  · rw [restrictBilin_ne_zero_iff]
    exact ⟨(0, 1), ⟨1, rfl⟩, (0, 1), ⟨1, rfl⟩, by simp⟩
  · by_cases hJ : J = ⊥
    · exact Or.inl hJ
    · right
      obtain ⟨⟨⟨hz0, z⟩, hzmem⟩, hxJ, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
      have hz0' : hz0 = 0 := by
        rcases hzmem with ⟨w, hw⟩
        exact (Prod.mk.inj hw).1.symm
      subst hz0'
      have hz_ne : z ≠ 0 := fun h0 ↦ hzne (Subtype.ext (Prod.ext rfl h0))
      rw [eq_top_iff]
      rintro ⟨_, ⟨w, rfl⟩⟩ _
      have h1 : (⟨(0, 1), ⟨1, rfl⟩⟩ : LinearMap.range (LinearMap.inr ℂ ℂ ℂ)) ∈ J := by
        convert J.smul_mem z⁻¹ hxJ using 1
        exact Subtype.ext (Prod.ext (by simp) (inv_mul_cancel₀ hz_ne).symm)
      convert J.smul_mem w h1 using 1
      exact Subtype.ext (Prod.ext (by simp) (by simp))

/-- Counterexample on `ℂ × ℂ` showing that `(ℂ × ℂ, prodFirstDot, LinearMap.mul ℂ (ℂ × ℂ))` is a
nontrivial transposed Novikov-Poisson algebra whose underlying Novikov algebra is the internal
direct sum of two simple ideals, yet `(ℂ × ℂ, prodFirstDot, LinearMap.mul ℂ (ℂ × ℂ))` admits no
internal direct-sum decomposition into simple transposed Novikov-Poisson ideals. -/
theorem prodFirstDot_counterexample :
    let circ := LinearMap.mul ℂ (ℂ × ℂ)
    IsTransposedNovikovPoisson prodFirstDot circ ∧
      ¬ IsTrivialTransposedNovikovPoisson prodFirstDot circ ∧
      (∃ I : Bool → Submodule ℂ (ℂ × ℂ), DirectSum.IsInternal I ∧
        ∀ b, ∃ hcirc : IsIdealBilin circ (I b),
          IsSimpleBilin (restrictBilin circ (I b) hcirc.mul_mem)) ∧
      ¬ (∃ S : Set (Submodule ℂ (ℂ × ℂ)), sSupIndep S ∧ sSup S = ⊤ ∧
        ∀ K ∈ S, ∃ htnp : IsTransposedNovikovPoissonIdeal prodFirstDot circ K,
          IsSimpleTransposedNovikovPoisson
            (restrictBilin prodFirstDot K (isTransposedNovikovPoissonIdeal_iff.mp htnp).1.mul_mem)
            (restrictBilin circ K (isTransposedNovikovPoissonIdeal_iff.mp htnp).2.mul_mem)) := by
  intro circ
  have htnp : IsTransposedNovikovPoisson prodFirstDot circ := by
    let _ : LeftNovikovRing (ℂ × ℂ) := CommRing.instLeftNovikovRing
    let _ : LeftNovikovAlgebra ℂ (ℂ × ℂ) := Algebra.instLeftNovikovAlgebra
    refine isTransposedNovikovPoisson_iff.mpr
      ⟨isCommAssocBilin_iff.mpr ⟨fun x y z ↦ Prod.ext (mul_assoc _ _ _) rfl,
          fun x y ↦ Prod.ext (mul_comm _ _) rfl⟩,
        isLeftNovikovBilin_mul,
        fun x y z ↦ Prod.ext (mul_right_comm x.1 y.1 z.1) (by simp [circ]),
        fun x y z ↦ Prod.ext ?_ (by simp [circ])⟩
    simp only [two_nsmul, prodFirstDot_apply, circ, LinearMap.mul_apply', Prod.fst_add,
      Prod.fst_mul]
    ring
  have hnt : ¬ IsTrivialTransposedNovikovPoisson prodFirstDot circ := by
    rw [isTrivialTransposedNovikovPoisson_iff, not_or]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have h1 := LinearMap.congr_fun (LinearMap.congr_fun h0 (1, 0)) (1, 0)
      simp at h1
    · have h1 := LinearMap.congr_fun (LinearMap.congr_fun h0 (1, 0)) (1, 0)
      simp [circ] at h1
  refine ⟨htnp, hnt, ?_, ?_⟩
  · refine ⟨fun b ↦ cond b (LinearMap.range (LinearMap.inl ℂ ℂ ℂ))
        (LinearMap.range (LinearMap.inr ℂ ℂ ℂ)), ?_, ?_⟩
    · have hne : (true : Bool) ≠ false := by decide
      have huniv : (Set.univ : Set Bool) = {true, false} := by
        ext (b : Bool); cases b <;> simp
      rw [DirectSum.isInternal_submodule_iff_isCompl _ hne huniv]
      refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr ?_),
        codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
      · rintro ⟨x₁, x₂⟩ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        exact Prod.ext (Prod.mk.inj hb).1.symm (Prod.mk.inj ha).2.symm
      · rintro ⟨x₁, x₂⟩ _
        have h1 : ((x₁, 0) : ℂ × ℂ) ∈ LinearMap.range (LinearMap.inl ℂ ℂ ℂ) ⊔
            LinearMap.range (LinearMap.inr ℂ ℂ ℂ) := Submodule.mem_sup_left ⟨x₁, rfl⟩
        have h2 : ((0, x₂) : ℂ × ℂ) ∈ LinearMap.range (LinearMap.inl ℂ ℂ ℂ) ⊔
            LinearMap.range (LinearMap.inr ℂ ℂ ℂ) := Submodule.mem_sup_right ⟨x₂, rfl⟩
        simpa using Submodule.add_mem _ h1 h2
    · intro b
      cases b
      · exact isSimpleBilin_span_single_snd
      · exact isSimpleBilin_span_single_fst
  · rintro ⟨S, _, htop, hS⟩
    have hle : sSup S ≤ LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) := by
      refine sSup_le fun K hK ↦ ?_
      obtain ⟨hK_ideal, hK_sim⟩ := hS K hK
      have hK_circ := (isTransposedNovikovPoissonIdeal_iff.mp hK_ideal).2
      rintro ⟨z₁, z₂⟩ hz
      simp only [LinearMap.mem_ker, LinearMap.snd_apply]
      by_contra hz₂
      have h01 : ((0, 1) : ℂ × ℂ) ∈ K := by
        have hmul : circ (0, 1) (z₁, z₂) ∈ K := (isIdealBilin_iff.mp hK_circ).1 (0, 1) _ hz
        convert K.smul_mem z₂⁻¹ hmul using 1
        simp [circ, inv_mul_cancel₀ hz₂]
      let e01 : K := ⟨(0, 1), h01⟩
      let J : Submodule ℂ K := Submodule.span ℂ {e01}
      have hJ_ideal : IsTransposedNovikovPoissonIdeal
          (restrictBilin prodFirstDot K
            (isTransposedNovikovPoissonIdeal_iff.mp hK_ideal).1.mul_mem)
          (restrictBilin circ K hK_circ.mul_mem) J := by
        refine isTransposedNovikovPoissonIdeal_iff.mpr ⟨isIdealBilin_iff.mpr ⟨?_, ?_⟩,
          isIdealBilin_iff.mpr ⟨?_, ?_⟩⟩
        · intro a x hx
          rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
          have h0 : restrictBilin prodFirstDot K
              (isTransposedNovikovPoissonIdeal_iff.mp hK_ideal).1.mul_mem a (r • e01) = 0 :=
            Subtype.ext (by simp [e01])
          rw [h0]; exact J.zero_mem
        · intro x hx a
          rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
          have h0 : restrictBilin prodFirstDot K
              (isTransposedNovikovPoissonIdeal_iff.mp hK_ideal).1.mul_mem (r • e01) a = 0 :=
            Subtype.ext (by simp [e01])
          rw [h0]; exact J.zero_mem
        · intro a x hx
          rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
          refine Submodule.mem_span_singleton.mpr ⟨a.1.2 * r, Subtype.ext ?_⟩
          exact Prod.ext (by simp [e01, circ]) (by simp [e01, circ, mul_comm])
        · intro x hx a
          rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
          refine Submodule.mem_span_singleton.mpr ⟨r * a.1.2, Subtype.ext ?_⟩
          exact Prod.ext (by simp [e01, circ]) (by simp [e01, circ])
      have hJ_ne_bot : J ≠ ⊥ := by
        intro hbot
        have hmem : e01 ∈ J := Submodule.subset_span (Set.mem_singleton e01)
        rw [hbot, Submodule.mem_bot] at hmem
        exact one_ne_zero (congrArg (fun u : K ↦ u.1.2) hmem)
      have hJ_top : J = ⊤ :=
        ((isSimpleTransposedNovikovPoisson_iff.mp hK_sim).2.2 J hJ_ideal).resolve_left hJ_ne_bot
      obtain ⟨_, hntK, _⟩ := isSimpleTransposedNovikovPoisson_iff.mp hK_sim
      rw [isTrivialTransposedNovikovPoisson_iff, not_or] at hntK
      apply hntK.1
      refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ Subtype.ext ?_
      have hu : u ∈ J := hJ_top ▸ Submodule.mem_top
      rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
      simp [e01]
    rw [htop] at hle
    have hmem : ((0, 1) : ℂ × ℂ) ∈ LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) := hle Submodule.mem_top
    exact one_ne_zero hmem

end DirectSumSimpleIdeals

/-! ### 3. Generalized right weight spaces, Zel'manov's theorem, and characteristic-zero
classification (Corollary 4.10) -/

section WeightSpacesAndZelmanov

private def shiftMulRight (k : Type*) {A : Type*} [CommRing k] [LeftNovikovRing A]
    [LeftNovikovAlgebra k A] (μ : A → k) (z : A) : Module.End k A :=
  LinearMap.mulRight k z - μ z • (1 : Module.End k A)

private lemma shiftMulRight_apply (k : Type*) {A : Type*} [CommRing k] [LeftNovikovRing A]
    [LeftNovikovAlgebra k A] (μ : A → k) (z x : A) :
    shiftMulRight k μ z x = x * z - μ z • x := by rfl

private lemma pow_add_apply_zero_left {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (T : Module.End k V) {m n : ℕ} {x : V} (hx : (T ^ m) x = 0) :
    (T ^ (m + n)) x = 0 := by
  rw [add_comm, pow_add, mul_apply_eq_comp, hx, map_zero]

private lemma pow_add_apply_zero_right {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (T : Module.End k V) {m n : ℕ} {x : V} (hx : (T ^ n) x = 0) :
    (T ^ (m + n)) x = 0 := by
  rw [pow_add, mul_apply_eq_comp, hx, map_zero]

/-- Generalized right weight space `{x ∈ A | ∀ z, ∃ N, ((R_z - μ(z) id) ^ N) x = 0}` associated
to a scalar function `μ : A → k` on a left Novikov `k`-algebra `A`. -/
def genRightWeightSpace (k : Type*) {A : Type*} [CommRing k] [LeftNovikovRing A]
    [LeftNovikovAlgebra k A] (μ : A → k) : Submodule k A where
  carrier := {x : A | ∀ z : A, ∃ N : ℕ, (shiftMulRight k μ z ^ N) x = 0}
  zero_mem' _ := ⟨0, map_zero _⟩
  add_mem' {a b} ha hb z := by
    obtain ⟨N₁, h1⟩ := ha z
    obtain ⟨N₂, h2⟩ := hb z
    exact ⟨N₁ + N₂, by
      rw [map_add, pow_add_apply_zero_left _ h1, pow_add_apply_zero_right _ h2, add_zero]⟩
  smul_mem' r a ha z := by
    obtain ⟨N, hN⟩ := ha z
    exact ⟨N, by rw [map_smul, hN, smul_zero]⟩

@[simp]
theorem mem_genRightWeightSpace_iff {k A : Type*} [CommRing k] [LeftNovikovRing A]
    [LeftNovikovAlgebra k A] {μ : A → k} {x : A} :
    x ∈ genRightWeightSpace k μ ↔
      ∀ z : A, ∃ N : ℕ, ((LinearMap.mulRight k z - μ z • (1 : Module.End k A)) ^ N) x = 0 :=
  Iff.rfl

private lemma commute_mulRight_shiftMulRight (k : Type*) {A : Type*} [CommRing k]
    [LeftNovikovRing A] [LeftNovikovAlgebra k A] (μ : A → k) (w z : A) :
    Commute (LinearMap.mulRight k w) (shiftMulRight k μ z) :=
  (LeftNovikovAlgebra.mulRight_commute k w z).sub_right (LinearMap.ext fun _ ↦ by simp)

private lemma shiftMulRight_mul_left (k : Type*) {A : Type*} [CommRing k] [LeftNovikovRing A]
    [LeftNovikovAlgebra k A] (μ : A → k) (w x z : A) :
    shiftMulRight k μ z (w * x) = w * shiftMulRight k μ z x + ((x * z) * w - x * (w * z)) := by
  have h1 := LeftPreLieRing.assoc_symm w x z
  simp only [associator_apply] at h1
  rw [sub_eq_iff_eq_add] at h1
  have h2 := LeftNovikovRing.mul_right_comm x z w
  simp only [shiftMulRight_apply, mul_sub, mul_smul_comm, h2, h1]
  abel

/-- Every generalized right weight space `genRightWeightSpace k μ` of a left Novikov `k`-algebra
is a two-sided ideal submodule. -/
theorem isTwoSidedIdealSubmodule_genRightWeightSpace (k : Type*) {A : Type*} [CommRing k]
    [LeftNovikovRing A] [LeftNovikovAlgebra k A] (μ : A → k) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule k (genRightWeightSpace k μ) := by
  have hright : NonAssocAlgebra.IsRightIdealSubmodule k (genRightWeightSpace k μ) := by
    rw [NonAssocAlgebra.isRightIdealSubmodule_iff]
    intro x hx w z
    obtain ⟨N, hN⟩ := hx z
    refine ⟨N, ?_⟩
    have hcomm := (commute_mulRight_shiftMulRight k μ w z).pow_right N
    have happ := LinearMap.congr_fun hcomm.eq x
    simp only [mul_apply_eq_comp, LinearMap.mulRight_apply] at happ
    rw [← happ, hN, zero_mul]
  refine ⟨?_, hright⟩
  rw [NonAssocAlgebra.isLeftIdealSubmodule_iff]
  intro w x hx z
  obtain ⟨N, hN⟩ := hx z
  have hind : ∀ n : ℕ, ∀ y ∈ genRightWeightSpace k μ,
      (shiftMulRight k μ z ^ n) y = 0 →
      ∃ M : ℕ, (shiftMulRight k μ z ^ M) (w * y) = 0 := by
    intro n
    induction n with
    | zero =>
      intro y _ hy0
      simp only [pow_zero, one_apply_eq_self] at hy0
      exact ⟨0, by simp [hy0]⟩
    | succ n ih =>
      intro y hy hyn
      let y' := shiftMulRight k μ z y
      have hy'mem : y' ∈ genRightWeightSpace k μ :=
        Submodule.sub_mem _ (hright y hy z) (Submodule.smul_mem _ (μ z) hy)
      have hy'pow : (shiftMulRight k μ z ^ n) y' = 0 := by
        rw [← mul_apply_eq_comp, ← pow_succ, hyn]
      obtain ⟨M₀, hM₀⟩ := ih y' hy'mem hy'pow
      let u := (y * z) * w - y * (w * z)
      have humem : u ∈ genRightWeightSpace k μ :=
        Submodule.sub_mem _ (hright _ (hright y hy z) w) (hright y hy (w * z))
      obtain ⟨M₁, hM₁⟩ := humem z
      refine ⟨M₀ + M₁ + 1, ?_⟩
      rw [pow_succ, mul_apply_eq_comp, shiftMulRight_mul_left k μ w y z, map_add,
        pow_add_apply_zero_left _ hM₀, pow_add_apply_zero_right _ hM₁, add_zero]
  exact hind N x hx hN

private lemma exists_common_eigenvector_of_commute {k V : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ι : Type*}
    (S : ι → Module.End k V) (hcomm : ∀ i j, Commute (S i) (S j))
    {W : Submodule k V} (hW : W ≠ ⊥) (hinv : ∀ i, ∀ x ∈ W, S i x ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ i, ∃ c : k, S i v = c • v := by
  suffices ∀ n : ℕ, ∀ U : Submodule k V, Module.finrank k U = n → U ≠ ⊥ →
      (∀ i, ∀ x ∈ U, S i x ∈ U) → ∃ v ∈ U, v ≠ 0 ∧ ∀ i, ∃ c : k, S i v = c • v from
    this (Module.finrank k W) W rfl hW hinv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hdim hUne hUinv
    by_cases hscalar : ∀ i, ∃ c : k, ∀ x ∈ U, S i x = c • x
    · obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUne
      exact ⟨v, hvU, hv0, fun i ↦ let ⟨c, hc⟩ := hscalar i; ⟨c, hc v hvU⟩⟩
    · push Not at hscalar
      obtain ⟨i₀, hi₀⟩ := hscalar
      have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hUne
      let f : Module.End k U := (S i₀).restrict (hUinv i₀)
      obtain ⟨c₀, hc₀⟩ := Module.End.exists_eigenvalue f
      obtain ⟨w, hw⟩ := hc₀.exists_hasUnifEigenvector
      let U₀ : Submodule k U := LinearMap.ker (f - c₀ • (1 : Module.End k U))
      have hw_mem₀ : w ∈ U₀ := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
          sub_eq_zero]
        exact hw.apply_eq_smul
      have hU₀_ne_top : U₀ ≠ ⊤ := by
        intro htop
        obtain ⟨x, hxU, hxne⟩ := hi₀ c₀
        have hx₀ : (⟨x, hxU⟩ : U) ∈ U₀ := htop ▸ Submodule.mem_top
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
          sub_eq_zero] at hx₀
        exact hxne (congrArg Subtype.val hx₀)
      let U' : Submodule k V := U₀.map U.subtype
      have hU'ne : U' ≠ ⊥ := by
        intro hbot
        have hmem : w.1 ∈ U' := ⟨w, hw_mem₀, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact hw.2 (Subtype.ext hmem)
      have hdim_lt : Module.finrank k U' < n := by
        have heq := (Submodule.equivMapOfInjective U.subtype U.injective_subtype U₀).finrank_eq
        rw [← hdim, ← heq]
        exact Submodule.finrank_lt hU₀_ne_top
      have hU'inv : ∀ j, ∀ x ∈ U', S j x ∈ U' := by
        rintro j _ ⟨u, hu₀, rfl⟩
        refine ⟨⟨S j u.1, hUinv j u.1 u.2⟩, ?_, rfl⟩
        rw [SetLike.mem_coe] at hu₀ ⊢
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
          sub_eq_zero] at hu₀ ⊢
        apply Subtype.ext
        have hc := LinearMap.congr_fun (hcomm i₀ j).eq u.1
        simp only [mul_apply_eq_comp] at hc
        have hu₀_val : S i₀ u.1 = c₀ • u.1 := congrArg Subtype.val hu₀
        change S i₀ (S j u.1) = c₀ • S j u.1
        rw [hc, hu₀_val, map_smul]
      obtain ⟨v, ⟨u, _, rfl⟩, hv0, hveig⟩ := ih (Module.finrank k U') hdim_lt U' rfl hU'ne hU'inv
      exact ⟨u.1, u.2, hv0, hveig⟩

private lemma isTwoSidedIdealSubmodule_leftAnnihilator_univ (k A : Type*) [CommRing k]
    [LeftNovikovRing A] [LeftNovikovAlgebra k A] :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule k (leftAnnihilatorSubmodule k (Set.univ : Set A)) := by
  refine ⟨?_, ?_⟩
  · rw [NonAssocAlgebra.isLeftIdealSubmodule_iff]
    intro w a ha
    rw [mem_leftAnnihilatorSubmodule_iff] at ha ⊢
    intro z _
    have h1 := LeftPreLieRing.assoc_symm w a z
    simp only [associator_apply, ha z (Set.mem_univ z), ha w (Set.mem_univ w),
      ha (w * z) (Set.mem_univ (w * z)), mul_zero, zero_mul, sub_zero] at h1
    exact h1
  · rw [NonAssocAlgebra.isRightIdealSubmodule_iff]
    intro a ha w
    rw [mem_leftAnnihilatorSubmodule_iff] at ha ⊢
    intro z _
    rw [ha w (Set.mem_univ w), zero_mul]

private lemma nontrivial_of_isSimple {k A : Type*} [Semiring k] [NonUnitalNonAssocSemiring A]
    [Module k A] (hS : NonAssocAlgebra.IsSimple k A) : Nontrivial A := by
  obtain ⟨⟨x, y, hxy⟩, _⟩ := hS
  exact ⟨⟨0, x, fun h ↦ hxy (by rw [← h, zero_mul])⟩⟩

private lemma exists_rightWeightLinearForm_of_isSimple {k A : Type*} [Field k] [IsAlgClosed k]
    [LeftNovikovRing A] [LeftNovikovAlgebra k A] [FiniteDimensional k A]
    (hS : NonAssocAlgebra.IsSimple k A) :
    ∃ μ : A →ₗ[k] k, μ ≠ 0 ∧ genRightWeightSpace k μ = ⊤ := by
  classical
  have : Nontrivial A := nontrivial_of_isSimple hS
  obtain ⟨v, _, hv0, hveig⟩ := exists_common_eigenvector_of_commute
    (fun z : A ↦ LinearMap.mulRight k z) (LeftNovikovAlgebra.mulRight_commute k)
    (top_ne_bot : (⊤ : Submodule k A) ≠ ⊥) (fun _ _ _ ↦ Submodule.mem_top)
  let μ₀ : A → k := fun z ↦ Classical.choose (hveig z)
  have hμ₀ : ∀ z : A, v * z = μ₀ z • v := fun z ↦ Classical.choose_spec (hveig z)
  let μ : A →ₗ[k] k :=
    { toFun := μ₀
      map_add' := fun z₁ z₂ ↦ smul_left_injective k hv0 (by
        dsimp only
        rw [add_smul, ← hμ₀ z₁, ← hμ₀ z₂, ← mul_add, hμ₀ (z₁ + z₂)])
      map_smul' := fun r z ↦ smul_left_injective k hv0 (by
        dsimp only
        rw [RingHom.id_apply, smul_eq_mul, mul_smul, ← hμ₀ z, ← mul_smul_comm, hμ₀ (r • z)]) }
  have hv_mem : v ∈ genRightWeightSpace k μ := fun z ↦
    ⟨1, by simp [shiftMulRight_apply, μ, hμ₀ z]⟩
  have hW_ne_bot : genRightWeightSpace k μ ≠ ⊥ :=
    fun hbot ↦ hv0 ((Submodule.mem_bot k).mp (hbot ▸ hv_mem))
  have hW_top : genRightWeightSpace k μ = ⊤ :=
    (hS.2 _ (isTwoSidedIdealSubmodule_genRightWeightSpace k μ)).resolve_left hW_ne_bot
  refine ⟨μ, ?_, hW_top⟩
  intro hμ0
  have hv_ann : v ∈ leftAnnihilatorSubmodule k (Set.univ : Set A) := by
    rw [mem_leftAnnihilatorSubmodule_iff]
    intro z _
    have hz : μ₀ z = 0 := LinearMap.congr_fun hμ0 z
    rw [hμ₀ z, hz, zero_smul]
  have hann_ne : leftAnnihilatorSubmodule k (Set.univ : Set A) ≠ ⊥ :=
    fun hbot ↦ hv0 ((Submodule.mem_bot k).mp (hbot ▸ hv_ann))
  have hann_top : leftAnnihilatorSubmodule k (Set.univ : Set A) = ⊤ :=
    (hS.2 _ (isTwoSidedIdealSubmodule_leftAnnihilator_univ k A)).resolve_left hann_ne
  obtain ⟨x, y, hxy⟩ := hS.1
  have hx : x ∈ leftAnnihilatorSubmodule k (Set.univ : Set A) := hann_top ▸ Submodule.mem_top
  exact hxy ((mem_leftAnnihilatorSubmodule_iff.mp hx) y (Set.mem_univ y))

private lemma isNilpotent_of_forall_pow_eq_zero {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (T : Module.End k V)
    (h : ∀ x : V, ∃ N : ℕ, (T ^ N) x = 0) : IsNilpotent T := by
  classical
  let b := Module.finBasis k V
  choose N hN using fun i ↦ h (b i)
  refine ⟨Finset.univ.sup N, b.ext fun i ↦ ?_⟩
  have hle : N i ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ i)
  rw [show Finset.univ.sup N = N i + (Finset.univ.sup N - N i) by omega,
    pow_add_apply_zero_left T (hN i), LinearMap.zero_apply]

/-- Zel'manov's characteristic-zero theorem: every finite-dimensional simple left Novikov algebra
over an algebraically closed field of characteristic zero is one-dimensional. -/
theorem finrank_eq_one_of_isSimple_leftNovikovAlgebra {k A : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [LeftNovikovRing A] [LeftNovikovAlgebra k A] [FiniteDimensional k A]
    (hS : NonAssocAlgebra.IsSimple k A) :
    Module.finrank k A = 1 := by
  have : Nontrivial A := nontrivial_of_isSimple hS
  obtain ⟨μ, hμ_ne, hW_top⟩ := exists_rightWeightLinearForm_of_isSimple hS
  have hnil :
      ∀ z : A, IsNilpotent (LinearMap.mulRight k z - algebraMap k (Module.End k A) (μ z)) := by
    intro z
    refine isNilpotent_of_forall_pow_eq_zero _ fun x ↦ ?_
    have hx : x ∈ genRightWeightSpace k μ := hW_top ▸ Submodule.mem_top
    have halg : algebraMap k (Module.End k A) (μ z) = μ z • (1 : Module.End k A) :=
      LinearMap.ext fun _ ↦ rfl
    rw [halg]
    exact hx z
  have htr_single : ∀ z : A,
      LinearMap.trace k A (LinearMap.mulRight k z) = μ z * (Module.finrank k A : k) := by
    intro z
    have h1 := LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent (μ := μ z)
      (Commute.one_left (LinearMap.mulRight k z)) (hnil z)
    have hid : (1 : Module.End k A) ∘ₗ LinearMap.mulRight k z = LinearMap.mulRight k z :=
      LinearMap.id_comp _
    have htr1 : LinearMap.trace k A (1 : Module.End k A) = (Module.finrank k A : k) := by
      rw [Module.End.one_eq_id]
      exact LinearMap.trace_id k A
    rw [hid, htr1] at h1
    exact h1
  have hdim_pos : 0 < Module.finrank k A := Module.finrank_pos
  have hdim_ne : (Module.finrank k A : k) ≠ 0 := Nat.cast_ne_zero.mpr hdim_pos.ne'
  have hμ_mul : ∀ w z : A, μ (w * z) = μ w * μ z := by
    intro w z
    have hlie := LeftNovikovAlgebra.lie_mulLeft_mulRight k w z
    have hdecomp : LinearMap.mulRight k (w * z) =
        ⁅LinearMap.mulLeft k w, LinearMap.mulRight k z⁆ +
          LinearMap.mulRight k w ∘ₗ LinearMap.mulRight k z :=
      eq_add_of_sub_eq hlie.symm
    have htr := congrArg (LinearMap.trace k A) hdecomp
    rw [map_add, LinearMap.trace_lie, zero_add,
      LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent (μ := μ z)
        (LeftNovikovAlgebra.mulRight_commute k w z) (hnil z),
      htr_single (w * z), htr_single w] at htr
    exact mul_right_cancel₀ hdim_ne (by linear_combination htr)
  have hker_ideal : NonAssocAlgebra.IsTwoSidedIdealSubmodule k (LinearMap.ker μ) := by
    refine ⟨?_, ?_⟩ <;> simp only [NonAssocAlgebra.isLeftIdealSubmodule_iff,
      NonAssocAlgebra.isRightIdealSubmodule_iff, LinearMap.mem_ker]
    · intro w x hx; rw [hμ_mul, hx, mul_zero]
    · intro x hx w; rw [hμ_mul, hx, zero_mul]
  have hker_ne_top : LinearMap.ker μ ≠ ⊤ := by
    intro htop
    apply hμ_ne
    ext x
    exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
  have hker_bot : LinearMap.ker μ = ⊥ := (hS.2 _ hker_ideal).resolve_right hker_ne_top
  have hinj : Function.Injective μ := LinearMap.ker_eq_bot.mp hker_bot
  have hle : Module.finrank k A ≤ 1 := by
    simpa [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hinj
  omega

/-- Every finite-dimensional simple transposed Novikov-Poisson algebra over an algebraically
closed field of characteristic zero is one-dimensional. -/
theorem finrank_eq_one_of_isSimpleTransposedNovikovPoisson {k A : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    {dot circ : A →ₗ[k] A →ₗ[k] A} (hs : IsSimpleTransposedNovikovPoisson dot circ) :
    Module.finrank k A = 1 := by
  have hcirc_nov : IsLeftNovikovBilin circ :=
    (isSimpleTransposedNovikovPoisson_iff.mp hs).1.leftNovikov
  let _ : LeftNovikovRing (LinearMap.BilinAlg circ) := hcirc_nov.leftNovikovRing
  let _ : LeftNovikovAlgebra k (LinearMap.BilinAlg circ) := hcirc_nov.leftNovikovAlgebra
  have hsim_circ : IsSimpleBilin circ := isSimpleBilin_of_isSimpleTransposedNovikovPoisson hs
  obtain ⟨hc_ne, hc_ideal⟩ := isSimpleBilin_iff.mp hsim_circ
  have hsim_alg : NonAssocAlgebra.IsSimple k (LinearMap.BilinAlg circ) := by
    rw [NonAssocAlgebra.isSimple_iff]
    refine ⟨?_, fun J hJ ↦ ?_⟩
    · by_contra hz
      rw [NonAssocAlgebra.isNonZeroMul_iff] at hz
      push Not at hz
      apply hc_ne
      ext x y
      exact congrArg LinearMap.BilinAlg.val (hz ⟨x⟩ ⟨y⟩)
    · let e := LinearMap.ofBilinAlg circ
      have hI : IsIdealBilin circ (J.map e.toLinearMap) := by
        refine isIdealBilin_iff.mpr ⟨?_, ?_⟩
        · rintro a _ ⟨x, hx, rfl⟩
          exact ⟨⟨a⟩ * x, hJ.1 ⟨a⟩ x hx, rfl⟩
        · rintro _ ⟨x, hx, rfl⟩ a
          exact ⟨x * ⟨a⟩, hJ.2 x hx ⟨a⟩, rfl⟩
      rcases hc_ideal _ hI with hb | ht
      · refine Or.inl ((Submodule.eq_bot_iff _).mpr fun x hx ↦ e.injective ?_)
        have hmem : e x ∈ J.map e.toLinearMap := ⟨x, hx, rfl⟩
        rw [hb, Submodule.mem_bot] at hmem
        simpa using hmem
      · refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
        have hx : e x ∈ J.map e.toLinearMap := ht ▸ Submodule.mem_top
        rcases hx with ⟨y, hy, hyx⟩
        exact e.injective hyx ▸ hy
  have : FiniteDimensional k (LinearMap.BilinAlg circ) :=
    Module.Finite.equiv (LinearMap.toBilinAlg circ)
  rw [(LinearMap.toBilinAlg circ).finrank_eq]
  exact finrank_eq_one_of_isSimple_leftNovikovAlgebra hsim_alg

end WeightSpacesAndZelmanov

/-! ### 4. Finite-dimensional simple Novikov algebras and $\frac{1}{2}$-derivations
(Theorem 4.11 and Corollary 4.12) -/

section FiniteDimensionalSimpleHalfDerivations

private lemma mul_right_halfDerivation_swap {R A : Type*} [CommRing R] [LeftNovikovRing A]
    [Module R A] {φ : A →ₗ[R] A} (hφ : IsHalfDerivation φ) (x y z : A) :
    (x * y) * φ z = (x * φ y) * z := by
  have h1 := isHalfDerivation_iff.mp hφ (x * y) z
  have h2 := isHalfDerivation_iff.mp hφ (x * z) y
  have hxy := isHalfDerivation_iff.mp hφ x y
  have hxz := isHalfDerivation_iff.mp hφ x z
  have hrc : (x * y) * z = (x * z) * y := LeftNovikovRing.mul_right_comm x y z
  simp only [two_nsmul] at h1 h2 hxy hxz
  have h4a : (φ ((x * y) * z) + φ ((x * y) * z)) + (φ ((x * y) * z) + φ ((x * y) * z)) =
      (φ x * y) * z + (x * φ y) * z + ((x * y) * φ z + (x * y) * φ z) := by
    calc
      (φ ((x * y) * z) + φ ((x * y) * z)) + (φ ((x * y) * z) + φ ((x * y) * z))
        = (φ (x * y) + φ (x * y)) * z + ((x * y) * φ z + (x * y) * φ z) := by
          rw [h1, add_mul]; abel
      _ = (φ x * y) * z + (x * φ y) * z + ((x * y) * φ z + (x * y) * φ z) := by
          rw [hxy, add_mul]
  have h4b : (φ ((x * z) * y) + φ ((x * z) * y)) + (φ ((x * z) * y) + φ ((x * z) * y)) =
      (φ x * y) * z + (x * y) * φ z + ((x * φ y) * z + (x * φ y) * z) := by
    calc
      (φ ((x * z) * y) + φ ((x * z) * y)) + (φ ((x * z) * y) + φ ((x * z) * y))
        = (φ (x * z) + φ (x * z)) * y + ((x * z) * φ y + (x * z) * φ y) := by
          rw [h2, add_mul]; abel
      _ = (φ x * z) * y + (x * φ z) * y + ((x * z) * φ y + (x * z) * φ y) := by
          rw [hxz, add_mul]
      _ = (φ x * y) * z + (x * y) * φ z + ((x * φ y) * z + (x * φ y) * z) := by
          rw [LeftNovikovRing.mul_right_comm (φ x) z y,
            LeftNovikovRing.mul_right_comm x (φ z) y,
            LeftNovikovRing.mul_right_comm x z (φ y)]
  rw [hrc] at h4a
  have heq := h4a.symm.trans h4b
  rw [← sub_eq_zero] at heq ⊢
  convert heq using 1
  abel

private def halfDerivDefect {k A : Type*} [CommRing k] [LeftNovikovRing A] [LeftNovikovAlgebra k A]
    (φ : A →ₗ[k] A) (y : A) : A →ₗ[k] A :=
  LinearMap.mulRight k (φ y) - (LinearMap.mulRight k y).comp φ

private lemma halfDerivDefect_apply {k A : Type*} [CommRing k] [LeftNovikovRing A]
    [LeftNovikovAlgebra k A] (φ : A →ₗ[k] A) (y x : A) :
    halfDerivDefect φ y x = x * φ y - φ x * y := by rfl

private lemma halfDerivDefect_mul_right {k A : Type*} [CommRing k] [LeftNovikovRing A]
    [LeftNovikovAlgebra k A] {φ : A →ₗ[k] A} (hφ : IsHalfDerivation φ) (x y z : A) :
    halfDerivDefect φ y x * z = (2 : k) • halfDerivDefect φ y (x * z) := by
  have hswap := mul_right_halfDerivation_swap hφ x z y
  have hxz := isHalfDerivation_iff_two_smul.mp hφ x z
  simp only [halfDerivDefect_apply, sub_mul, smul_sub, ← smul_mul_assoc, hxz, add_mul,
    LeftNovikovRing.mul_right_comm x (φ y) z, LeftNovikovRing.mul_right_comm (φ x) y z,
    ← hswap, two_smul]
  abel

private lemma shiftMulRight_two_pow_halfDerivDefect {k A : Type*} [CommRing k] [LeftNovikovRing A]
    [LeftNovikovAlgebra k A] {φ : A →ₗ[k] A} (hφ : IsHalfDerivation φ) (μ : A → k)
    (y z : A) (N : ℕ) (x : A) :
    ((LinearMap.mulRight k z - (2 * μ z) • (1 : Module.End k A)) ^ N) (halfDerivDefect φ y x) =
      (2 : k) ^ N • halfDerivDefect φ y ((shiftMulRight k μ z ^ N) x) := by
  induction N generalizing x with
  | zero => simp [one_apply_eq_self]
  | succ N ih =>
    have hstep :
        (LinearMap.mulRight k z - (2 * μ z) • (1 : Module.End k A)) (halfDerivDefect φ y x) =
          (2 : k) • halfDerivDefect φ y (shiftMulRight k μ z x) := by
      simp only [LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.smul_apply,
        one_apply_eq_self, shiftMulRight_apply, halfDerivDefect_mul_right hφ x y z, map_sub,
        map_smul, smul_sub, mul_smul]
    rw [pow_succ, mul_apply_eq_comp, hstep, map_smul, ih (shiftMulRight k μ z x), smul_smul,
      mul_comm (2 : k) ((2 : k) ^ N), ← pow_succ]
    congr 2

private lemma neg_pow_apply_eq_zero {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (T : Module.End k V) (n : ℕ) {u : V} (hu : (T ^ n) u = 0) :
    ((-T) ^ n) u = 0 := by
  induction n generalizing u with
  | zero => simpa using hu
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, LinearMap.neg_apply, map_neg, neg_eq_zero]
    apply ih
    rwa [pow_succ, mul_apply_eq_comp] at hu

private lemma commute_add_pow_apply_eq_zero {k V : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] {f g : Module.End k V} (hcomm : Commute f g) {m n : ℕ} {u : V}
    (hf : (f ^ m) u = 0) (hg : (g ^ n) u = 0) :
    ((f + g) ^ (m + n)) u = 0 := by
  rw [hcomm.add_pow, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hcast : ∀ (F : Module.End k V) (c : ℕ),
      (F * (c : Module.End k V)) u = c • (F u) := fun F c ↦ by
    rw [mul_apply_eq_comp]
    induction c with
    | zero => simp
    | succ c ihc =>
      rw [Nat.cast_add, Nat.cast_one, LinearMap.add_apply, one_apply_eq_self, map_add, ihc,
        succ_nsmul]
  rw [hcast]
  by_cases hi : m ≤ i
  · have hcomm_pow : Commute (f ^ i) (g ^ (m + n - i)) := (hcomm.pow_left i).pow_right _
    have happ := LinearMap.congr_fun hcomm_pow.eq u
    simp only [mul_apply_eq_comp] at happ
    rw [mul_apply_eq_comp, happ, show i = m + (i - m) by omega,
      pow_add_apply_zero_left f hf, map_zero, smul_zero]
  · rw [mul_apply_eq_comp, show m + n - i = n + (m + n - i - n) by omega,
      pow_add_apply_zero_left g hg, map_zero, smul_zero]

private lemma isTwoSidedIdealSubmodule_ker_of_isCentroidMap {k A : Type*} [CommRing k]
    [NonUnitalNonAssocRing A] [Module k A] {ψ : A →ₗ[k] A}
    (hψ : NonAssocRing.IsCentroidMap ψ) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule k (LinearMap.ker ψ) := by
  refine ⟨?_, ?_⟩ <;> simp only [NonAssocAlgebra.isLeftIdealSubmodule_iff,
    NonAssocAlgebra.isRightIdealSubmodule_iff, LinearMap.mem_ker]
  · intro a x hx; rw [hψ.map_mul_left, hx, mul_zero]
  · intro x hx a; rw [hψ.map_mul_right, hx, zero_mul]

/-- Over an algebraically closed field `k` with `(2 : k) ≠ 0`, every $\frac{1}{2}$-derivation of
a finite-dimensional simple left Novikov `k`-algebra is trivial (scalar). -/
theorem isTrivialHalfDerivation_of_isSimple_leftNovikovAlgebra {k A : Type*} [Field k]
    [IsAlgClosed k] [LeftNovikovRing A] [LeftNovikovAlgebra k A] [FiniteDimensional k A]
    (h2 : (2 : k) ≠ 0) (hS : NonAssocAlgebra.IsSimple k A) {φ : A →ₗ[k] A}
    (hφ : IsHalfDerivation φ) :
    IsTrivialHalfDerivation φ := by
  have : Nontrivial A := nontrivial_of_isSimple hS
  obtain ⟨μ, hμ_ne, hW_top⟩ := exists_rightWeightLinearForm_of_isSimple hS
  have hex_z : ∃ z₀ : A, μ z₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hμ_ne (LinearMap.ext hall)
  obtain ⟨z₀, hz₀⟩ := hex_z
  have hdefect_zero : ∀ x y : A, halfDerivDefect φ y x = 0 := by
    intro x y
    have hx : x ∈ genRightWeightSpace k μ := hW_top ▸ Submodule.mem_top
    have hTx : halfDerivDefect φ y x ∈ genRightWeightSpace k μ := hW_top ▸ Submodule.mem_top
    obtain ⟨N₁, hN₁⟩ := hx z₀
    obtain ⟨N₂, hN₂⟩ := hTx z₀
    let A₁ : Module.End k A := LinearMap.mulRight k z₀ - μ z₀ • (1 : Module.End k A)
    let A₂ : Module.End k A := (2 * μ z₀) • (1 : Module.End k A) - LinearMap.mulRight k z₀
    have hA₂ : (A₂ ^ N₁) (halfDerivDefect φ y x) = 0 := by
      have hneg : A₂ = -(LinearMap.mulRight k z₀ - (2 * μ z₀) • (1 : Module.End k A)) := by
        ext u; simp [A₂]
      rw [hneg]
      apply neg_pow_apply_eq_zero
      rw [shiftMulRight_two_pow_halfDerivDefect hφ μ y z₀ N₁ x, hN₁, map_zero, smul_zero]
    have hcomm : Commute A₁ A₂ := by
      refine Commute.sub_left (Commute.sub_right ?_ (Commute.refl _)) ?_
      · exact LinearMap.ext fun u ↦ by simp
      · refine LinearMap.ext fun u ↦ ?_
        simp only [mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self]
        exact (map_smul A₂ (μ z₀) u).symm
    have hsum : A₁ + A₂ = μ z₀ • (1 : Module.End k A) := by
      ext u
      simp only [A₁, A₂, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self, two_mul, add_smul]
      abel
    have hpow := commute_add_pow_apply_eq_zero hcomm hN₂ hA₂
    rw [hsum, smul_pow, one_pow, LinearMap.smul_apply, one_apply_eq_self, smul_eq_zero] at hpow
    exact hpow.resolve_left (pow_ne_zero (N₂ + N₁) hz₀)
  have hcent : NonAssocRing.IsCentroidMap φ := by
    rw [NonAssocRing.isCentroidMap_iff]
    intro x y
    have hxy_eq : x * φ y = φ x * y := sub_eq_zero.mp (hdefect_zero x y)
    have h2φ := isHalfDerivation_iff_two_smul.mp hφ x y
    have hright : φ (x * y) = φ x * y := by
      apply smul_right_injective A h2
      dsimp only
      rw [h2φ, ← hxy_eq, two_smul]
    exact ⟨hright, hright.trans hxy_eq.symm⟩
  obtain ⟨α, hα⟩ := Module.End.exists_eigenvalue φ
  obtain ⟨w, hw⟩ := hα.exists_hasUnifEigenvector
  let ψ : A →ₗ[k] A := φ - α • LinearMap.id
  have hψ_cent : NonAssocRing.IsCentroidMap ψ :=
    hcent.sub (NonAssocRing.isCentroidMap_id.smul α)
  have hker_ne_bot : LinearMap.ker ψ ≠ ⊥ := by
    intro hbot
    have hw_ker : w ∈ LinearMap.ker ψ := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero]
      exact hw.apply_eq_smul
    exact hw.2 ((Submodule.mem_bot k).mp (hbot ▸ hw_ker))
  have hker_top : LinearMap.ker ψ = ⊤ :=
    (hS.2 _ (isTwoSidedIdealSubmodule_ker_of_isCentroidMap hψ_cent)).resolve_left hker_ne_bot
  refine isTrivialHalfDerivation_iff.mpr ⟨α, LinearMap.ext fun x ↦ ?_⟩
  have hx : x ∈ LinearMap.ker ψ := hker_top ▸ Submodule.mem_top
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp hx)

private lemma two_ne_zero_of_charP_gt_two {k : Type*} [Field k] {p : ℕ}
    [CharP k p] (hp : 2 < p) : (2 : k) ≠ 0 := by
  intro h2
  have hdiv : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp (by exact_mod_cast h2)
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdiv
  omega

/-- Characteristic `p > 2` specialization: there are no nontrivial $\frac{1}{2}$-derivations on
any finite-dimensional simple left Novikov algebra over an algebraically closed field of
characteristic `p > 2`. -/
theorem not_isNontrivialHalfDerivation_of_isSimple_charP {k A : Type*} [Field k] [IsAlgClosed k]
    {p : ℕ} [CharP k p] (hp : 2 < p) [LeftNovikovRing A] [LeftNovikovAlgebra k A]
    [FiniteDimensional k A] (hS : NonAssocAlgebra.IsSimple k A) (φ : A →ₗ[k] A) :
    ¬ IsNontrivialHalfDerivation φ := by
  rw [isNontrivialHalfDerivation_iff]
  rintro ⟨hφ, hnt⟩
  exact hnt (isTrivialHalfDerivation_of_isSimple_leftNovikovAlgebra
    (two_ne_zero_of_charP_gt_two hp) hS hφ)

private lemma dot_eq_zero_of_forall_isHalfDerivation_trivial {k A : Type*} [Field k]
    [LeftNovikovRing A] [LeftNovikovAlgebra k A]
    (hspan : ∀ x : A, Submodule.span k {x} ≠ ⊤)
    (htriv : ∀ φ : A →ₗ[k] A, IsHalfDerivation φ → IsTrivialHalfDerivation φ)
    {dot : A →ₗ[k] A →ₗ[k] A} (h : IsTransposedNovikovPoisson dot (LinearMap.mul k A)) :
    dot = 0 := by
  have hscalar : ∀ z : A, ∃ α : k, ∀ x : A, dot z x = α • x := by
    intro z
    have hhd : IsHalfDerivation (dot z) :=
      isHalfDerivation_iff.mpr fun x y ↦ h.two_nsmul_dot_circ x y z
    obtain ⟨α, hα⟩ := isTrivialHalfDerivation_iff.mp (htriv (dot z) hhd)
    exact ⟨α, fun x ↦ LinearMap.congr_fun hα x⟩
  choose α hα using hscalar
  refine LinearMap.ext fun z ↦ LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.zero_apply]
  have hαz : α z = 0 := by
    by_contra hz0
    apply hspan z
    rw [eq_top_iff]
    intro y _
    rw [Submodule.mem_span_singleton]
    refine ⟨(α z)⁻¹ * α y, ?_⟩
    rw [mul_smul, ← hα y z, h.commAssoc.comm y z, hα z y, inv_smul_smul₀ hz0]
  rw [hα z x, hαz, zero_smul]

private lemma span_singleton_ne_top_of_two_le_finrank {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] (hdim : 2 ≤ Module.finrank k V) (x : V) :
    Submodule.span k {x} ≠ ⊤ := by
  intro htop
  by_cases hx0 : x = 0
  · subst hx0
    rw [Submodule.span_zero_singleton] at htop
    have h0 : Module.finrank k (⊥ : Submodule k V) = 0 := finrank_bot k V
    rw [htop, finrank_top] at h0
    omega
  · have h1 : Module.finrank k (Submodule.span k {x}) = 1 := finrank_span_singleton hx0
    rw [htop, finrank_top] at h1
    omega

/-- Over an algebraically closed field `k` with `(2 : k) ≠ 0`, every finite-dimensional simple
left Novikov `k`-algebra of dimension at least `2` admits no nontrivial transposed Novikov-Poisson
algebra structure (`dot = 0`). -/
theorem dot_eq_zero_of_isSimple_leftNovikovAlgebra {k A : Type*} [Field k] [IsAlgClosed k]
    [LeftNovikovRing A] [LeftNovikovAlgebra k A] [FiniteDimensional k A]
    (h2 : (2 : k) ≠ 0) (hS : NonAssocAlgebra.IsSimple k A) (hdim : 2 ≤ Module.finrank k A)
    {dot : A →ₗ[k] A →ₗ[k] A} (h : IsTransposedNovikovPoisson dot (LinearMap.mul k A)) :
    dot = 0 :=
  dot_eq_zero_of_forall_isHalfDerivation_trivial
    (span_singleton_ne_top_of_two_le_finrank hdim)
    (fun _ hφ ↦ isTrivialHalfDerivation_of_isSimple_leftNovikovAlgebra h2 hS hφ) h

/-- Characteristic `p > 2` specialization: every finite-dimensional simple left Novikov algebra of
dimension at least `2` over an algebraically closed field of characteristic `p > 2` admits only
trivial transposed Novikov-Poisson structures. -/
theorem isTrivialTransposedNovikovPoisson_of_isSimple_charP {k A : Type*} [Field k]
    [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : 2 < p)
    [LeftNovikovRing A] [LeftNovikovAlgebra k A] [FiniteDimensional k A]
    (hS : NonAssocAlgebra.IsSimple k A) (hdim : 2 ≤ Module.finrank k A)
    {dot : A →ₗ[k] A →ₗ[k] A} (h : IsTransposedNovikovPoisson dot (LinearMap.mul k A)) :
    IsTrivialTransposedNovikovPoisson dot (LinearMap.mul k A) :=
  isTrivialTransposedNovikovPoisson_iff.mpr
    (Or.inl
      (dot_eq_zero_of_isSimple_leftNovikovAlgebra (two_ne_zero_of_charP_gt_two hp) hS hdim h))

end FiniteDimensionalSimpleHalfDerivations

end Papers.arxiv_2602_12519
