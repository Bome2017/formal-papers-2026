module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, Hridesh
   Kumar, Daniel Panario, Qiang Wang, "Constructions of complete permutations over
   $\mathbb{F}_q^n$", arXiv:2609.05564 (v1), https://arxiv.org/abs/2609.05564v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.CompleteMapping.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Foundations for Complete Permutations over $\mathbb{F}_q^n$

This module establishes the foundational definitions and preliminary criteria used throughout the
formalization of Hasan, Kaur, Kumar, Panario, and Wang (`arXiv:2609.05564v1`, Section 2):

1. **Complete permutations on additive groups (`IsCompletePermutation`)**: a bijection
   $\Phi : V \to V$ such that $X \mapsto \Phi(X) + X$ is also bijective, together with equivalence
   bridges to `Group.IsCompleteMapping` and `Group.IsOrthomorphism` on `Multiplicative V`.
2. **Orthogonal systems (`IsOrthogonalPolySystem`, `IsOrthogonalMapSystem`)**: systems of
   multivariate polynomials or maps over a finite field $\mathbb{F}_q$ whose fibers all have size
   $q^{s - r}$, together with equivalence to bijectivity when $r = s$.
3. **The AGW criterion (`agw_criterion`)**: the commutative-square bijection equivalence of
   Akbary, Ghioca, and Wang (2011) for maps between finite sets (generalizing the paper's
   statement by omitting the redundant surjectivity hypothesis on $\lambda$).
4. **Linear-algebraic rank and nullspace criteria**: surjectivity of full-rank matrices, existence
   and left-nullspace span of full-rank left-annihilators of $M + \mathbf{I}_n$, and the vertical
   row-stack rank characterization used in the completeness criteria.

## Main declarations

- `Papers.arxiv_2609_05564.IsCompletePermutation`,
  `Papers.arxiv_2609_05564.isCompletePermutation_def`,
  `Papers.arxiv_2609_05564.isCompletePermutation_iff`,
  `Papers.arxiv_2609_05564.isCompletePermutation_iff_isCompleteMapping_multiplicative`,
  `Papers.arxiv_2609_05564.isCompletePermutation_iff_isOrthomorphism_charTwo`: additive complete
  permutations and connections to multiplicative complete mappings and orthomorphisms.
- `Papers.arxiv_2609_05564.IsOrthogonalPolySystem`,
  `Papers.arxiv_2609_05564.isOrthogonalPolySystem_def`,
  `Papers.arxiv_2609_05564.isOrthogonalPolySystem_iff`,
  `Papers.arxiv_2609_05564.IsOrthogonalMapSystem`,
  `Papers.arxiv_2609_05564.isOrthogonalMapSystem_def`,
  `Papers.arxiv_2609_05564.isOrthogonalMapSystem_iff`,
  `Papers.arxiv_2609_05564.isOrthogonalMapSystem_iff_bijective`,
  `Papers.arxiv_2609_05564.isOrthogonalPolySystem_iff_bijective`: orthogonal systems over
  finite fields.
- `Papers.arxiv_2609_05564.agw_criterion`: the Akbary–Ghioca–Wang criterion on finite carriers.
- `Papers.arxiv_2609_05564.surjective_mulVec_of_rank_eq`,
  `Papers.arxiv_2609_05564.exists_fullRank_leftAnnihilator`,
  `Papers.arxiv_2609_05564.rank_stack_eq_iff_row_notMem_span`: rank and left-nullspace
  lemmas over fields.

## Source correspondence

- `FinalVersion.tex`:
  - Section 1 & Section 2 standing definitions: `IsCompletePermutation`,
    `isCompletePermutation_def`, `isCompletePermutation_iff`,
    `isCompletePermutation_iff_isCompleteMapping_multiplicative`,
    `isCompletePermutation_iff_isOrthomorphism_charTwo`.
  - Section 2 Definition 2.1 (`\cite{LNH_1997}`): `IsOrthogonalPolySystem`,
    `IsOrthogonalMapSystem`, `isOrthogonalMapSystem_iff_bijective`,
    `isOrthogonalPolySystem_iff_bijective`.
  - Section 2 Lemma 2.2 (`\label{AGW}`, `\cite{AGW}`): `agw_criterion`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2609_05564

/-! ### 1. Complete Permutations on Additive Groups -/

section CompletePermutation

open PaperLib

variable {V : Type*} [AddCommGroup V]

/-- A map $\Phi : V \to V$ on an additive commutative group is a *complete permutation* if both
$\Phi$ and $X \mapsto \Phi(X) + X$ are bijective. -/
def IsCompletePermutation (Φ : V → V) : Prop :=
  Function.Bijective Φ ∧ Function.Bijective (fun X ↦ Φ X + X)

/-- Definitional unfolding of `IsCompletePermutation`. -/
theorem isCompletePermutation_def (Φ : V → V) :
    IsCompletePermutation Φ ↔ Function.Bijective Φ ∧ Function.Bijective (fun X ↦ Φ X + X) :=
  Iff.rfl

/-- Characterization of `IsCompletePermutation`. -/
@[simp, grind =]
theorem isCompletePermutation_iff {Φ : V → V} :
    IsCompletePermutation Φ ↔ Function.Bijective Φ ∧ Function.Bijective (fun X ↦ Φ X + X) :=
  Iff.rfl

/-- A complete permutation $\Phi : V \to V$ is bijective. -/
theorem IsCompletePermutation.bijective {Φ : V → V} (hΦ : IsCompletePermutation Φ) :
    Function.Bijective Φ :=
  hΦ.1

/-- For a complete permutation $\Phi : V \to V$, the map $X \mapsto \Phi(X) + X$ is bijective. -/
theorem IsCompletePermutation.bijective_add_self {Φ : V → V} (hΦ : IsCompletePermutation Φ) :
    Function.Bijective (fun X ↦ Φ X + X) :=
  hΦ.2

/-- An additive map $\Phi : V \to V$ is a complete permutation if and only if its transport to
`Multiplicative V` is a `Group.IsCompleteMapping`. -/
theorem isCompletePermutation_iff_isCompleteMapping_multiplicative (Φ : V → V) :
    IsCompletePermutation Φ ↔
      Group.IsCompleteMapping
        (fun x : Multiplicative V ↦ Multiplicative.ofAdd (Φ (Multiplicative.toAdd x))) := by
  rw [isCompletePermutation_iff, Group.isCompleteMapping_iff]
  have h1 :
      Function.Bijective
        (fun x : Multiplicative V ↦ Multiplicative.ofAdd (Φ (Multiplicative.toAdd x))) ↔
      Function.Bijective Φ := by
    change Function.Bijective (Multiplicative.ofAdd ∘ (Φ ∘ Multiplicative.toAdd)) ↔ _
    rw [Multiplicative.ofAdd.bijective.of_comp_iff', Multiplicative.toAdd.bijective.of_comp_iff]
  have h2 :
      Function.Bijective
        (fun x : Multiplicative V ↦
          x * Multiplicative.ofAdd (Φ (Multiplicative.toAdd x))) ↔
      Function.Bijective (fun X : V ↦ Φ X + X) := by
    have heq :
        (fun x : Multiplicative V ↦
          x * Multiplicative.ofAdd (Φ (Multiplicative.toAdd x))) =
        Multiplicative.ofAdd ∘ ((fun X : V ↦ Φ X + X) ∘ Multiplicative.toAdd) := by
      funext x
      change Multiplicative.ofAdd (Multiplicative.toAdd x + Φ (Multiplicative.toAdd x)) =
        Multiplicative.ofAdd (Φ (Multiplicative.toAdd x) + Multiplicative.toAdd x)
      rw [add_comm]
    rw [heq, Multiplicative.ofAdd.bijective.of_comp_iff',
      Multiplicative.toAdd.bijective.of_comp_iff]
  exact and_congr h1.symm h2.symm

/-- Over a ring of characteristic $2$, a map $\Phi : V \to V$ on a module $V$ is a complete
permutation if and only if its transport to `Multiplicative V` is a `Group.IsOrthomorphism`. -/
theorem isCompletePermutation_iff_isOrthomorphism_charTwo {K : Type*} [Ring K] [CharP K 2]
    [Module K V] (Φ : V → V) :
    IsCompletePermutation Φ ↔
      Group.IsOrthomorphism
        (fun x : Multiplicative V ↦ Multiplicative.ofAdd (Φ (Multiplicative.toAdd x))) := by
  rw [isCompletePermutation_iff, Group.isOrthomorphism_iff]
  have h1 :
      Function.Bijective
        (fun x : Multiplicative V ↦ Multiplicative.ofAdd (Φ (Multiplicative.toAdd x))) ↔
      Function.Bijective Φ := by
    change Function.Bijective (Multiplicative.ofAdd ∘ (Φ ∘ Multiplicative.toAdd)) ↔ _
    rw [Multiplicative.ofAdd.bijective.of_comp_iff', Multiplicative.toAdd.bijective.of_comp_iff]
  have h2 :
      Function.Bijective
        (fun x : Multiplicative V ↦
          x⁻¹ * Multiplicative.ofAdd (Φ (Multiplicative.toAdd x))) ↔
      Function.Bijective (fun X : V ↦ Φ X + X) := by
    have heq :
        (fun x : Multiplicative V ↦ x⁻¹ * Multiplicative.ofAdd (Φ (Multiplicative.toAdd x))) =
        Multiplicative.ofAdd ∘ ((fun X : V ↦ Φ X + X) ∘ Multiplicative.toAdd) := by
      funext x
      change Multiplicative.ofAdd (-Multiplicative.toAdd x + Φ (Multiplicative.toAdd x)) =
        Multiplicative.ofAdd (Φ (Multiplicative.toAdd x) + Multiplicative.toAdd x)
      have hneg : -Multiplicative.toAdd x = Multiplicative.toAdd x := by
        have h2 : (2 : K) • Multiplicative.toAdd x = 0 := by
          rw [← Nat.cast_two (R := K), CharP.cast_eq_zero, zero_smul]
        rw [two_smul] at h2
        exact neg_eq_iff_add_eq_zero.mpr h2
      rw [hneg, add_comm]
    rw [heq, Multiplicative.ofAdd.bijective.of_comp_iff',
      Multiplicative.toAdd.bijective.of_comp_iff]
  exact and_congr h1.symm h2.symm

end CompletePermutation

/-! ### 2. Orthogonal Systems over Finite Fields -/

section OrthogonalSystem

/-- A tuple of $r$ multivariate polynomials $f_1, \dots, f_r \in K[X_1, \dots, X_s]$ over a
commutative ring $K$ is an *orthogonal system* if $r \le s$ and for every $a \in K^r$, the common
fiber $\{x \in K^s \mid \forall i,\, f_i(x) = a_i\}$ has cardinality $|K|^{s - r}$. -/
def IsOrthogonalPolySystem {K : Type*} [CommRing K] {r s : ℕ}
    (f : Fin r → MvPolynomial (Fin s) K) : Prop :=
  r ≤ s ∧ ∀ a : Fin r → K,
    Nat.card {x : Fin s → K // ∀ i, MvPolynomial.eval x (f i) = a i} = (Nat.card K) ^ (s - r)

/-- Definitional unfolding of `IsOrthogonalPolySystem`. -/
theorem isOrthogonalPolySystem_def {K : Type*} [CommRing K] {r s : ℕ}
    (f : Fin r → MvPolynomial (Fin s) K) :
    IsOrthogonalPolySystem f ↔
      r ≤ s ∧ ∀ a : Fin r → K,
        Nat.card {x : Fin s → K // ∀ i, MvPolynomial.eval x (f i) = a i} =
          (Nat.card K) ^ (s - r) :=
  Iff.rfl

/-- Characterization of `IsOrthogonalPolySystem`. -/
@[simp, grind =]
theorem isOrthogonalPolySystem_iff {K : Type*} [CommRing K] {r s : ℕ}
    {f : Fin r → MvPolynomial (Fin s) K} :
    IsOrthogonalPolySystem f ↔
      r ≤ s ∧ ∀ a : Fin r → K,
        Nat.card {x : Fin s → K // ∀ i, MvPolynomial.eval x (f i) = a i} =
          (Nat.card K) ^ (s - r) :=
  Iff.rfl

/-- A tuple of $r$ maps $g_1, \dots, g_r : K^s \to K$ is an *orthogonal system* if $r \le s$ and
for every $a \in K^r$, the common fiber $\{x \in K^s \mid \forall i,\, g_i(x) = a_i\}$ has
cardinality $|K|^{s - r}$. -/
def IsOrthogonalMapSystem {K : Type*} {r s : ℕ} (g : Fin r → (Fin s → K) → K) : Prop :=
  r ≤ s ∧ ∀ a : Fin r → K,
    Nat.card {x : Fin s → K // ∀ i, g i x = a i} = (Nat.card K) ^ (s - r)

/-- Definitional unfolding of `IsOrthogonalMapSystem`. -/
theorem isOrthogonalMapSystem_def {K : Type*} {r s : ℕ} (g : Fin r → (Fin s → K) → K) :
    IsOrthogonalMapSystem g ↔
      r ≤ s ∧ ∀ a : Fin r → K,
        Nat.card {x : Fin s → K // ∀ i, g i x = a i} = (Nat.card K) ^ (s - r) :=
  Iff.rfl

/-- Characterization of `IsOrthogonalMapSystem`. -/
@[simp, grind =]
theorem isOrthogonalMapSystem_iff {K : Type*} {r s : ℕ} {g : Fin r → (Fin s → K) → K} :
    IsOrthogonalMapSystem g ↔
      r ≤ s ∧ ∀ a : Fin r → K,
        Nat.card {x : Fin s → K // ∀ i, g i x = a i} = (Nat.card K) ^ (s - r) :=
  Iff.rfl

/-- For $k$ maps $g_1, \dots, g_k : K^k \to K$ over a finite type $K$, orthogonality is
equivalent to bijectivity of the bundled evaluation map $x \mapsto (g_1(x), \dots, g_k(x))$. -/
theorem isOrthogonalMapSystem_iff_bijective {K : Type*} [Finite K] {k : ℕ}
    (g : Fin k → (Fin k → K) → K) :
    IsOrthogonalMapSystem g ↔ Function.Bijective (fun x : Fin k → K ↦ fun i ↦ g i x) := by
  constructor
  · intro horth
    rw [Nat.bijective_iff_surjective_and_card]
    refine ⟨fun a ↦ ?_, rfl⟩
    have hcard := horth.2 a
    rw [Nat.sub_self, pow_zero] at hcard
    have hne : Nonempty {x : Fin k → K // ∀ i, g i x = a i} :=
      (Nat.card_pos_iff.mp (hcard ▸ Nat.zero_lt_one)).1
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, funext hx⟩
  · intro hbij
    refine ⟨le_rfl, fun a ↦ ?_⟩
    rw [Nat.sub_self, pow_zero]
    have hsub : Subsingleton {x : Fin k → K // ∀ i, g i x = a i} :=
      ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (hbij.1 (funext fun i ↦ (hx i).trans (hy i).symm))⟩
    obtain ⟨x, hx⟩ := hbij.2 a
    have hne : Nonempty {x : Fin k → K // ∀ i, g i x = a i} := ⟨⟨x, fun i ↦ congrFun hx i⟩⟩
    exact Nat.card_unique

/-- For $k$ multivariate polynomials $f_1, \dots, f_k \in K[X_1, \dots, X_k]$ over a finite
commutative ring $K$, orthogonality is equivalent to bijectivity of polynomial evaluation
$x \mapsto (f_1(x), \dots, f_k(x))$. -/
theorem isOrthogonalPolySystem_iff_bijective {K : Type*} [CommRing K] [Finite K] {k : ℕ}
    (f : Fin k → MvPolynomial (Fin k) K) :
    IsOrthogonalPolySystem f ↔
      Function.Bijective (fun x : Fin k → K ↦ fun i ↦ MvPolynomial.eval x (f i)) :=
  isOrthogonalMapSystem_iff_bijective (fun i x ↦ MvPolynomial.eval x (f i))

end OrthogonalSystem

/-! ### 3. The AGW Criterion -/

section AGWCriterion

/-- **Akbary–Ghioca–Wang (AGW) Criterion**: let $A, S, \bar{S}$ be finite types
with $|S| = |\bar{S}|$, and let $f : A \to A$, $h : S \to \bar{S}$, $\lambda : A \to S$,
$\bar{\lambda} : A \to \bar{S}$ satisfy $\bar{\lambda} \circ f = h \circ \lambda$ with
$\bar{\lambda}$ surjective. Then $f$ is bijective if and only if $h$ is bijective and $f$ is
injective on each fiber $\lambda^{-1}(s)$. -/
theorem agw_criterion {A S S' : Type*} [Finite A] [Finite S]
    (hcard : Nat.card S = Nat.card S')
    {f : A → A} {h : S → S'} {lam : A → S} {lam' : A → S'}
    (hcomm : lam' ∘ f = h ∘ lam)
    (hlam' : Function.Surjective lam') :
    Function.Bijective f ↔
      Function.Bijective h ∧ ∀ s : S, Set.InjOn f {x : A | lam x = s} := by
  constructor
  · intro hf
    have hh_surj : Function.Surjective h := by
      intro s'
      obtain ⟨x, rfl⟩ := hlam' s'
      obtain ⟨y, rfl⟩ := hf.2 x
      exact ⟨lam y, (congrFun hcomm y).symm⟩
    have hh_bij : Function.Bijective h :=
      (Nat.bijective_iff_surjective_and_card h).mpr ⟨hh_surj, hcard⟩
    exact ⟨hh_bij, fun _ _ _ _ _ hxy ↦ hf.1 hxy⟩
  · rintro ⟨hh, hfib⟩
    rw [← Finite.injective_iff_bijective]
    intro x y hxy
    have hlam_eq : lam x = lam y := by
      apply hh.1
      calc
        h (lam x) = lam' (f x) := (congrFun hcomm x).symm
        _ = lam' (f y) := congrArg lam' hxy
        _ = h (lam y) := congrFun hcomm y
    exact hfib (lam x) (Set.mem_ofPred.mpr rfl) (Set.mem_ofPred.mpr hlam_eq.symm) hxy

end AGWCriterion

/-! ### 4. Rank and Nullspace Auxiliary Lemmas -/

section LinearAlgebra

variable {K : Type*} [Field K]

/-- An $m \times n$ matrix over a field $K$ of rank $m$ induces a surjective multiplication map
$K^n \to K^m$. -/
theorem surjective_mulVec_of_rank_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) K}
    (hA : A.rank = m) : Function.Surjective A.mulVecLin := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have h1 := Matrix.rank_eq_finrank_range_toLin A (Pi.basisFun K (Fin m)) (Pi.basisFun K (Fin n))
  have h2 : Matrix.toLin (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin m)) A = A.mulVecLin := by
    ext x i
    simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h2] at h1
  rw [← h1, hA, Module.finrank_pi, Fintype.card_fin]

/-- Two matrices with equal row space induce the same linear kernel on column vectors. -/
theorem ker_mulVecLin_eq_of_span_row_eq {m₁ m₂ n : ℕ}
    {A : Matrix (Fin m₁) (Fin n) K} {B : Matrix (Fin m₂) (Fin n) K}
    (hspan : Submodule.span K (Set.range A.row) = Submodule.span K (Set.range B.row)) :
    LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hmem : ∀ {p : ℕ} (M : Matrix (Fin p) (Fin n) K),
      M.mulVec x = 0 ↔ ∀ v ∈ Submodule.span K (Set.range M.row), dotProduct v x = 0 := by
    intro p M
    constructor
    · intro hM v hv
      refine Submodule.span_induction (fun _ hw ↦ ?_) (zero_dotProduct x)
        (fun u w _ _ hu hw ↦ by rw [add_dotProduct, hu, hw, add_zero])
        (fun c u _ hu ↦ by rw [smul_dotProduct, hu, smul_zero]) hv
      rcases hw with ⟨i, rfl⟩
      exact congrFun hM i
    · intro hall
      ext i
      exact hall (M.row i) (Submodule.subset_span ⟨i, rfl⟩)
  rw [hmem A, hmem B, hspan]

/-- If $N \in K^{n \times n}$ has rank $k \le n$, there exists a full-rank $(n - k) \times n$
matrix $C$ whose rows span the left nullspace of $N$, i.e. $N^t C^t = 0$. -/
theorem exists_fullRank_leftAnnihilator {n k : ℕ} (N : Matrix (Fin n) (Fin n) K)
    (hN : N.rank = k) (hk : k ≤ n) :
    ∃ C : Matrix (Fin (n - k)) (Fin n) K, C.rank = n - k ∧ Nᵀ * Cᵀ = 0 := by
  let W : Submodule K (Fin n → K) := LinearMap.ker Nᵀ.mulVecLin
  have hrankT : Nᵀ.rank = k := by rw [Matrix.rank_transpose, hN]
  have hfinrank_range : Module.finrank K (LinearMap.range Nᵀ.mulVecLin) = k := by
    have h1 := Matrix.rank_eq_finrank_range_toLin Nᵀ (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n))
    have h2 : Matrix.toLin (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) Nᵀ = Nᵀ.mulVecLin := by
      ext x i
      simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h2] at h1
    rw [← h1, hrankT]
  have hfinrank_ker : Module.finrank K W = n - k := by
    have hnull := LinearMap.finrank_range_add_finrank_ker Nᵀ.mulVecLin
    simp only [Module.finrank_pi, Fintype.card_fin, hfinrank_range] at hnull
    change k + Module.finrank K W = n at hnull
    omega
  let b := Module.finBasisOfFinrankEq K W hfinrank_ker
  let C : Matrix (Fin (n - k)) (Fin n) K := Matrix.of fun i j ↦ (b i).1 j
  have hCrow : C.row = fun i : Fin (n - k) ↦ (b i).1 := by
    ext i j
    rfl
  have hli : LinearIndependent K C.row := by
    rw [hCrow]
    exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  refine ⟨C, ?_, ?_⟩
  · rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hli, Fintype.card_fin]
  · ext j i
    have hmem : (b i).1 ∈ W := (b i).2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
    have hcoord : (Nᵀ.mulVec (b i).1) j = 0 := congrFun hmem j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, C, dotProduct] using hcoord

/-- Any full-rank $(n - k) \times n$ matrix $C$ with $N^t C^t = 0$ (when
$\mathrm{rank}(N) = k$) has row space equal to $\ker(N^t)$. -/
theorem span_row_eq_ker_transpose_of_fullRank {n k : ℕ}
    {N : Matrix (Fin n) (Fin n) K} (hN : N.rank = k)
    {C : Matrix (Fin (n - k)) (Fin n) K} (hC : C.rank = n - k) (hNC : Nᵀ * Cᵀ = 0) :
    Submodule.span K (Set.range C.row) = LinearMap.ker Nᵀ.mulVecLin := by
  let W : Submodule K (Fin n → K) := LinearMap.ker Nᵀ.mulVecLin
  have hle : Submodule.span K (Set.range C.row) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext j
    have hcoord : (Nᵀ * Cᵀ) j i = 0 := congrFun (congrFun hNC j) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct] using hcoord
  have hhrank : Module.finrank K (Submodule.span K (Set.range C.row)) = Module.finrank K W := by
    rw [← Matrix.rank_eq_finrank_span_row, hC]
    have hrankT : Nᵀ.rank = k := by rw [Matrix.rank_transpose, hN]
    have hfinrank_range : Module.finrank K (LinearMap.range Nᵀ.mulVecLin) = k := by
      have h1 :=
        Matrix.rank_eq_finrank_range_toLin Nᵀ (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n))
      have h2 : Matrix.toLin (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) Nᵀ = Nᵀ.mulVecLin := by
        ext x i
        simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [h2] at h1
      rw [← h1, hrankT]
    have hnull := LinearMap.finrank_range_add_finrank_ker Nᵀ.mulVecLin
    simp only [Module.finrank_pi, Fintype.card_fin, hfinrank_range] at hnull
    change k + Module.finrank K W = n at hnull
    have hk_le : k ≤ n := hN ▸ N.rank_le_height
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle hhrank

/-- For an $n \times n$ matrix $N$ of rank $n - m$ and an $m \times n$ matrix $A$, the stacked
matrix $\begin{bmatrix} N \\ A \end{bmatrix}$ has rank $n$ if and only if every row $r_j$ of $A$
lies outside $\mathrm{span}(\{R_1, \dots, R_n\} \cup \{r_l \mid l \neq j\})$. -/
theorem rank_stack_eq_iff_row_notMem_span {m n : ℕ}
    {N : Matrix (Fin n) (Fin n) K} (hN : N.rank = n - m) (hm : m ≤ n)
    (A : Matrix (Fin m) (Fin n) K) :
    (Matrix.of (Sum.elim N.row A.row)).rank = n ↔
      ∀ j : Fin m,
        A.row j ∉ Submodule.span K (Set.range N.row ∪ (A.row '' {l : Fin m | l ≠ j})) := by
  classical
  let S : Matrix (Fin n ⊕ Fin m) (Fin n) K := Matrix.of (Sum.elim N.row A.row)
  let U : Submodule K (Fin n → K) := Submodule.span K (Set.range N.row)
  have hU_dim : Module.finrank K U = n - m := by
    rw [← Matrix.rank_eq_finrank_span_row, hN]
  have hS_span : Submodule.span K (Set.range S.row) = U ⊔ Submodule.span K (Set.range A.row) := by
    have hrange : Set.range S.row = Set.range N.row ∪ Set.range A.row := by
      ext v
      constructor
      · rintro ⟨i | j, rfl⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨j, rfl⟩
      · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨Sum.inl i, rfl⟩
        · exact ⟨Sum.inr j, rfl⟩
    rw [hrange, Submodule.span_union]
  rw [Matrix.rank_eq_finrank_span_row, hS_span]
  constructor
  · intro hdim j hj
    let Vj : Submodule K (Fin n → K) :=
      U ⊔ Submodule.span K (A.row '' {l : Fin m | l ≠ j})
    have hspan_eq : U ⊔ Submodule.span K (Set.range A.row) = Vj := by
      apply le_antisymm
      · refine sup_le le_sup_left ?_
        rw [Submodule.span_le]
        rintro _ ⟨l, rfl⟩
        by_cases hlj : l = j
        · subst hlj
          rw [Submodule.span_union] at hj
          exact hj
        · exact Submodule.mem_sup_right (Submodule.subset_span ⟨l, hlj, rfl⟩)
      · exact sup_le le_sup_left
          (le_sup_of_le_right (Submodule.span_mono (Set.image_subset_range _ _)))
    have hVj_dim : Module.finrank K Vj ≤ n - 1 := by
      have hsub := Submodule.finrank_sup_add_finrank_inf_eq U
        (Submodule.span K (A.row '' {l : Fin m | l ≠ j}))
      have hrange_j : A.row '' {l : Fin m | l ≠ j} =
          Set.range (fun l : {l : Fin m // l ≠ j} ↦ A.row l.1) := by
        ext v
        simp
      have hcard : Module.finrank K (Submodule.span K (A.row '' {l : Fin m | l ≠ j})) ≤ m - 1 := by
        rw [hrange_j]
        have h1 := finrank_span_le_card (R := K)
          (Set.range (fun l : {l : Fin m // l ≠ j} ↦ A.row l.1))
        rw [Set.toFinset_card] at h1
        have h2 : Fintype.card (Set.range (fun l : {l : Fin m // l ≠ j} ↦ A.row l.1)) ≤
            Fintype.card {l : Fin m // l ≠ j} := Fintype.card_range_le _
        have h3 : Fintype.card {l : Fin m // l ≠ j} = m - 1 := by
          simp [Fintype.card_subtype, Finset.filter_ne']
        exact h1.trans (h2.trans_eq h3)
      have hmj : 1 ≤ m := Nat.pos_of_ne_zero (Fin.pos j).ne'
      change Module.finrank K ↥(U ⊔ Submodule.span K (A.row '' {l : Fin m | l ≠ j})) ≤ n - 1
      omega
    have hmj : 1 ≤ m := Nat.pos_of_ne_zero (Fin.pos j).ne'
    rw [hspan_eq] at hdim
    change Module.finrank K ↥(U ⊔ Submodule.span K (A.row '' {l : Fin m | l ≠ j})) = n at hdim
    change Module.finrank K
        ↥(U ⊔ Submodule.span K (A.row '' {l : Fin m | l ≠ j})) ≤ n - 1 at hVj_dim
    omega
  · intro hnotMem
    have hli : LinearIndependent K (fun j : Fin m ↦ Submodule.Quotient.mk (p := U) (A.row j)) := by
      rw [linearIndependent_iff']
      intro s c hsum j hj
      by_contra hcj
      have hmem_U : ∑ l ∈ s, c l • A.row l ∈ U := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change U.mkQ (∑ l ∈ s, c l • A.row l) = 0
        rw [map_sum]
        simpa [map_smul] using hsum
      have hdecomp : A.row j =
          (c j)⁻¹ • (∑ l ∈ s, c l • A.row l) +
            ∑ l ∈ s.erase j, (-(c j)⁻¹ * c l) • A.row l := by
        rw [← Finset.add_sum_erase s _ hj, smul_add, inv_smul_smul₀ hcj, add_assoc]
        suffices hzero : (c j)⁻¹ • ∑ l ∈ s.erase j, c l • A.row l +
            ∑ l ∈ s.erase j, (-(c j)⁻¹ * c l) • A.row l = 0 by
          rw [hzero, add_zero]
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [smul_smul, ← add_smul]
        ring_nf
        simp
      apply hnotMem j
      rw [Submodule.span_union, hdecomp]
      refine Submodule.add_mem _
        (Submodule.mem_sup_left (U.smul_mem _ hmem_U)) ?_
      refine Submodule.sum_mem _ fun l hl ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.mem_sup_right
        (Submodule.subset_span ⟨l, (Finset.mem_erase.mp hl).1, rfl⟩)
    let W : Submodule K (Fin n → K) := U ⊔ Submodule.span K (Set.range A.row)
    have hrange_eq :
        Set.range (fun j : Fin m ↦ Submodule.Quotient.mk (p := U) (A.row j)) =
          U.mkQ '' Set.range A.row := by
      ext x
      simp
    have hmap : Submodule.map U.mkQ (Submodule.span K (Set.range A.row)) = ⊤ := by
      rw [Submodule.map_span, ← hrange_eq]
      have hfr : Module.finrank K (Submodule.span K
          (Set.range (fun j : Fin m ↦ Submodule.Quotient.mk (p := U) (A.row j)))) = m := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have htop_dim : Module.finrank K ((Fin n → K) ⧸ U) = m := by
        have hq := Submodule.finrank_quotient_add_finrank U
        simp only [Module.finrank_pi, Fintype.card_fin, hU_dim] at hq
        omega
      exact Submodule.eq_top_of_finrank_eq (hfr.trans htop_dim.symm)
    have hW_top : W = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : U.mkQ x ∈ Submodule.map U.mkQ (Submodule.span K (Set.range A.row)) := by
        rw [hmap]
        trivial
      rw [Submodule.mem_map] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      have hdiff : x - y ∈ U := (Submodule.Quotient.eq (p := U)).mp hyx.symm
      have hx_eq : x = (x - y) + y := by abel
      rw [hx_eq]
      exact Submodule.add_mem_sup hdiff hy
    change Module.finrank K ↥W = n
    rw [hW_top, finrank_top, Module.finrank_pi, Fintype.card_fin]

end LinearAlgebra

end Papers.arxiv_2609_05564
