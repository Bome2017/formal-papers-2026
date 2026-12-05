module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhu, Joschka Boedecker, "Generation of
   Custom Solvers in Rust for Convex Optimization", arXiv:2609.13875v1,
   https://arxiv.org/abs/2609.13875v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ExponentialCone
public import PaperLib.Optimization.Conic.NonnegativeLeastSquares
public import PaperLib.Optimization.Conic.PowerCone
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Papers.arxiv_2609_13875.ParameterizedConvex

/-!
# Clarabel Cone Components and Nonnegative Least Squares Canonicalization

This module formalizes the supported primitive and finite-product cone structure of Clarabel
quadratic cone programs together with the complete canonicalization, affine-solve-affine exactness,
attainment, uniqueness, and conic Karush–Kuhn–Tucker (KKT) theory of nonnegative least squares
(NNLS) under standard Lean axioms:

1. **Clarabel product cones and primitive cone components**: `Optimization.clarabelPiCone`
   constructs the indexed $L^2$ product proper cone $\prod_{i} \mathcal{K}_i \subseteq \Pi_2 E$
   over families of real inner product spaces, transferring topological interiors, salience,
   solidity, regularity (`Optimization.isRegular_clarabelPiCone_iff`), Hilbert inner duals
   (`Optimization.innerDual_clarabelPiCone`), and self-duality. Clarabel's six primitive cone
   components—the zero cone (`Optimization.clarabelZeroCone`), nonnegative orthant
   (`ProperCone.nonnegOrthant`), Lorentz second-order cone (`ProperCone.secondOrderCone`), positive
   semidefinite cone (`ProperCone.psdCone`), primal exponential cone
   (`ProperCone.exponentialCone`), and primal power cone (`ProperCone.powerCone`)—are verified for
   salience, regularity, symmetric self-duality versus nonsymmetry, indexed block products, and
   symmetric/nonsymmetric product assembly (`Optimization.clarabelSymmetricCone`,
   `Optimization.clarabelNonsymmetricCone`).
2. **Nonnegative least squares and convex parameterized family**: `Optimization.nnlsFeasibleSet`
   and `Optimization.nnlsObj` formalize $\min_{x \succeq 0} \|C x - d\|_2^2$ over finite index
   types, bridging to `NNLS.primalObj` and `NNLS.IsPrimalOptimal` and packaging the vectorized
   problem family `Optimization.nnlsParamFamily` with global family convexity
   `Optimization.isConvexFamily_nnlsParamFamily`.
3. **Clarabel canonical cone QP and affine-solve-affine canonicalization**: introducing the
   residual variable $t = C x - d$ yields canonical variable $\tilde{x} = [x; t]$, slack cone
   $\mathcal{K} = \{0\}^m \times \mathbb{R}_+^n$ (`Optimization.nnlsCanonCone`), block data
   `Optimization.nnlsCanonP`, `Optimization.nnlsCanonQ`, `Optimization.nnlsCanonA`,
   `Optimization.nnlsCanonB`, and `Optimization.nnlsCanonOp`, canonical program
   `Optimization.nnlsProgram`, homogeneous recovery matrix $G = [I_n\;\; 0\;\; 0]$
   (`Optimization.nnlsExtractHomogG`), and exact parameterized affine canonicalizers
   `Optimization.nnlsCanonicalizer` and `Optimization.nnlsVecCanonicalizer`.
4. **Canonical attainment, uniqueness under injectivity, and KKT active-set witness**:
   unconditional canonical attainment (`Optimization.exists_isOptimal_nnlsProgram`), unique
   canonical optimality when `C.mulVecLin` is injective
   (`Optimization.existsUnique_isOptimal_nnlsProgram_of_injective`), the explicit adjoint formula
   `Optimization.adjoint_nnlsCanonOp_apply`, and a coupled `Fin 2 × Fin 2` numerical instance
   certified directly via `Optimization.QuadraticConeProgram.isOptimal_of_kkt` with one strictly
   positive coordinate ($x^\star_0 = 2 > 0$) and one active boundary coordinate ($x^\star_1 = 0$).

## Main declarations

- **Clarabel product and primitive cones**: `Optimization.clarabelPiCone`,
  `Optimization.mem_clarabelPiCone_iff`, `Optimization.mem_interior_clarabelPiCone_iff`,
  `Optimization.isSalient_clarabelPiCone_iff`, `Optimization.isSolid_clarabelPiCone_iff`,
  `Optimization.isRegular_clarabelPiCone_iff`, `Optimization.innerDual_clarabelPiCone`,
  `Optimization.isSelfDual_clarabelPiCone_iff`, `Optimization.clarabelZeroCone`,
  `Optimization.isSalient_clarabelZeroCone`, `Optimization.innerDual_clarabelZeroCone`,
  `Optimization.clarabel_five_cones_isRegular`, `Optimization.clarabel_symmetric_cones_isSelfDual`,
  `Optimization.clarabel_nonsymmetric_cones_not_isSelfDual`,
  `Optimization.isRegular_clarabelPiCone_psd`, `Optimization.isSelfDual_clarabelPiCone_psd`,
  `Optimization.not_isSelfDual_clarabelPiCone_exp`, `Optimization.clarabelSymmetricCone`,
  `Optimization.isRegular_clarabelSymmetricCone`, `Optimization.isSelfDual_clarabelSymmetricCone`,
  `Optimization.clarabelNonsymmetricCone`, `Optimization.isRegular_clarabelNonsymmetricCone`,
  `Optimization.not_isSelfDual_clarabelNonsymmetricCone`,
  `Optimization.innerDual_clarabelNonsymmetricCone`.
- **NNLS problem family**: `Optimization.nnlsFeasibleSet`, `Optimization.nnlsObj`,
  `Optimization.nnlsObj_eq_two_mul_primalObj`, `Optimization.convexOn_nnlsObj`,
  `Optimization.nnls_mem_and_isMinOn_iff_isPrimalOptimal`, `Optimization.nnlsParamEquiv`,
  `Optimization.nnlsParamFamily`, `Optimization.feasibleSet_nnlsParamFamily`,
  `Optimization.isConvexFamily_nnlsParamFamily`.
- **Canonical cone QP and affine canonicalizer**: `Optimization.nnlsPair`, `Optimization.nnlsFst`,
  `Optimization.nnlsSnd`, `Optimization.nnlsCanonCone`, `Optimization.innerDual_nnlsCanonCone`,
  `Optimization.nnlsCanonP`, `Optimization.isSymm_nnlsCanonP`,
  `Optimization.posSemidef_nnlsCanonP`, `Optimization.not_posDef_nnlsCanonP`,
  `Optimization.nnlsCanonQ`, `Optimization.nnlsCanonA`, `Optimization.nnlsCanonB`,
  `Optimization.nnlsCanonOp`, `Optimization.nnlsSlackEquiv`,
  `Optimization.nnlsSlackEquiv_nnlsCanonOp_apply`, `Optimization.nnlsProgram`,
  `Optimization.isSlackFeasible_nnls_iff`, `Optimization.mem_feasibleSet_nnlsProgram_iff`,
  `Optimization.evalObj_nnlsProgram_eq`, `Optimization.evalObj_nnlsProgram_of_mem_feasibleSet`,
  `Optimization.nnlsExtractAffine`, `Optimization.nnlsExtractHomogG`,
  `Optimization.affineMapEquivHomogMatrix_nnlsExtractAffine`, `Optimization.nnlsCanonOpAffine`,
  `Optimization.nnlsCanonBAffine`, `Optimization.nnlsCanonicalizer`,
  `Optimization.isExactFamily_nnlsCanonicalizer`, `Optimization.optVal_nnlsProgram_eq`,
  `Optimization.nnlsVecCanonicalizer`, `Optimization.isExactFamily_nnlsVecCanonicalizer`.
- **Attainment, uniqueness, adjoint, and KKT witness**: `Optimization.adjoint_nnlsCanonOp_apply`,
  `Optimization.exists_isOptimal_nnlsProgram`,
  `Optimization.nnlsCanonicalizer_extract_mem_and_isMinOn`,
  `Optimization.isOptimal_nnlsProgram_iff_isPrimalOptimal`,
  `Optimization.existsUnique_isOptimal_nnlsProgram_of_injective`,
  `Optimization.nnlsWitnessC`, `Optimization.nnlsWitnessD`, `Optimization.nnlsWitnessX`,
  `Optimization.nnlsWitnessXt`, `Optimization.isOptimal_nnlsWitness_via_kkt`,
  `Optimization.eq_nnlsWitnessXt_of_isOptimal`, `Optimization.nnlsWitnessX_mem_and_isMinOn`.

## Source correspondence

Formalizes §2.1, §2.3, and §5.1 of Hao Zhu and Joschka Boedecker, *Generation of Custom Solvers in
Rust for Convex Optimization*, `article.tex` (`arXiv:2609.13875v1`):

- `\label{sec:quad_cone_prob}`, `\label{prob:cone_qp}` (§2.1, line 107 Clarabel product cone
  $\mathcal{K}$ and supported zero, nonnegative, second-order, positive semidefinite, exponential,
  and power cone components): `Optimization.clarabelPiCone`, `Optimization.clarabelZeroCone`,
  `Optimization.isRegular_clarabelPiCone_iff`, `Optimization.innerDual_clarabelPiCone`,
  `Optimization.isSalient_clarabelZeroCone`, `Optimization.clarabel_five_cones_isRegular`,
  `Optimization.clarabel_symmetric_cones_isSelfDual`,
  `Optimization.clarabel_nonsymmetric_cones_not_isSelfDual`,
  `Optimization.clarabelSymmetricCone`, and `Optimization.clarabelNonsymmetricCone`.
- `\label{prob:nnls}` (§2.3, lines 135–167 minimal worked NNLS canonicalization into Clarabel
  quadratic cone program form with $\tilde{x} = [x; t]$, $P = \mathrm{diag}(0, 2I)$, $q = 0$,
  $A = [C, -I; -I, 0]$, $b = [d; 0]$, and $\mathcal{K} = \{0\}^m \times \mathbb{R}_+^n$):
  `Optimization.nnlsFeasibleSet`, `Optimization.nnlsObj`, `Optimization.nnlsCanonCone`,
  `Optimization.nnlsCanonP`, `Optimization.nnlsCanonQ`, `Optimization.nnlsCanonA`,
  `Optimization.nnlsCanonB`, `Optimization.nnlsCanonOp`, `Optimization.nnlsProgram`,
  `Optimization.isSymm_nnlsCanonP`, `Optimization.posSemidef_nnlsCanonP`,
  `Optimization.isSlackFeasible_nnls_iff`, `Optimization.mem_feasibleSet_nnlsProgram_iff`,
  `Optimization.evalObj_nnlsProgram_eq`, `Optimization.nnlsExtractHomogG`,
  `Optimization.affineMapEquivHomogMatrix_nnlsExtractAffine`, `Optimization.nnlsCanonicalizer`,
  `Optimization.isExactFamily_nnlsCanonicalizer`, `Optimization.exists_isOptimal_nnlsProgram`,
  `Optimization.existsUnique_isOptimal_nnlsProgram_of_injective`, and
  `Optimization.isOptimal_nnlsWitness_via_kkt`.
- `\label{sec:bench_prob}` (§5.1, lines 260–270 nonnegative least squares benchmark problem family
  parameterized by matrix and right-hand-side vector): `Optimization.nnlsParamEquiv`,
  `Optimization.nnlsParamFamily`, `Optimization.isConvexFamily_nnlsParamFamily`,
  `Optimization.nnlsVecCanonicalizer`, and `Optimization.isExactFamily_nnlsVecCanonicalizer`.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2609_13875

namespace Optimization

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

/-! ### 1. Clarabel finite product cones and supported primitive cone components -/

section ClarabelPiConeBasic
variable {ι : Type*} {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Indexed $L^2$ product proper cone $\prod_{i : \iota} \mathcal{K}_i \subseteq \Pi_2 E$ assembling
families of proper cones in `PiLp 2 E`. -/
def clarabelPiCone (K : ∀ i, ProperCone ℝ (E i)) : ProperCone ℝ (PiLp 2 E) where
  carrier := {z | ∀ i, z.ofLp i ∈ K i}
  add_mem' ha hb i := (K i).add_mem (ha i) (hb i)
  zero_mem' i := (K i).zero_mem
  smul_mem' c _ ha i := (K i).smul_mem (ha i) c.2
  isClosed' := by
    rw [show {z : PiLp 2 E | ∀ i, z.ofLp i ∈ K i} =
      ⋂ i, {z : PiLp 2 E | z.ofLp i ∈ K i} by ext z; simp]
    exact isClosed_iInter fun i ↦ (K i).isClosed.preimage (PiLp.continuous_apply 2 E i)

lemma clarabelPiCone_def (K : ∀ i, ProperCone ℝ (E i)) :
    (clarabelPiCone K : Set (PiLp 2 E)) = {z | ∀ i, z.ofLp i ∈ K i} := rfl

@[simp, grind =] lemma mem_clarabelPiCone_iff {K : ∀ i, ProperCone ℝ (E i)} {z : PiLp 2 E} :
    z ∈ clarabelPiCone K ↔ ∀ i, z.ofLp i ∈ K i := .rfl

/-- `clarabelPiCone K` is salient if and only if every factor cone `K i` is salient. -/
theorem isSalient_clarabelPiCone_iff {K : ∀ i, ProperCone ℝ (E i)} :
    (clarabelPiCone K).IsSalient ↔ ∀ i, (K i).IsSalient := by
  classical
  simp only [ProperCone.isSalient_iff, mem_clarabelPiCone_iff]
  refine ⟨fun h i x hx hnx ↦ ?_, fun h z hz hnz ↦ ?_⟩
  · have hmem : ∀ j, (PiLp.single 2 i x).ofLp j ∈ K j := fun j ↦ by
      rcases eq_or_ne j i with rfl | hne
      · simpa using hx
      · simp [Pi.single_eq_of_ne hne]
    have hnmem : ∀ j, (-PiLp.single 2 i x).ofLp j ∈ K j := fun j ↦ by
      rcases eq_or_ne j i with rfl | hne
      · simpa using hnx
      · simp [Pi.single_eq_of_ne hne]
    simpa using congrArg (fun w : PiLp 2 E ↦ w.ofLp i) (h hmem hnmem)
  · ext i; exact h i (hz i) (hnz i)

end ClarabelPiConeBasic

section ClarabelPiConeFinite
variable {ι : Type*} [Finite ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- On a finite index type `ι`, the topological interior of `clarabelPiCone K` in `PiLp 2 E` is the
coordinatewise product of the interiors of the factor cones `K i`. -/
theorem mem_interior_clarabelPiCone_iff {K : ∀ i, ProperCone ℝ (E i)} {z : PiLp 2 E} :
    z ∈ interior (clarabelPiCone K : Set (PiLp 2 E)) ↔
      ∀ i, z.ofLp i ∈ interior (K i : Set (E i)) := by
  let e : PiLp 2 E ≃ₜ ∀ i, E i := PiLp.homeomorph 2 E
  have hset : (clarabelPiCone K : Set (PiLp 2 E)) =
      e ⁻¹' (Set.univ.pi fun i ↦ (K i : Set (E i))) := by
    ext w
    simp only [SetLike.mem_coe, mem_clarabelPiCone_iff, Set.mem_preimage, Set.mem_univ_pi]
    rfl
  rw [hset, ← e.preimage_interior, Set.mem_preimage, interior_pi_set Set.finite_univ,
    Set.mem_univ_pi]
  rfl

/-- On a finite index type `ι`, `clarabelPiCone K` is solid if and only if every factor cone `K i`
is solid. -/
theorem isSolid_clarabelPiCone_iff {K : ∀ i, ProperCone ℝ (E i)} :
    (clarabelPiCone K).IsSolid ↔ ∀ i, (K i).IsSolid := by
  simp only [ProperCone.isSolid_iff]
  refine ⟨fun ⟨z, hz⟩ i ↦ ⟨z.ofLp i, (mem_interior_clarabelPiCone_iff.mp hz) i⟩, fun h ↦ ?_⟩
  exact ⟨WithLp.toLp 2 (fun i ↦ (h i).some),
    mem_interior_clarabelPiCone_iff.mpr fun i ↦ (h i).some_mem⟩

/-- On a finite index type `ι`, `clarabelPiCone K` is regular (salient and solid) if and only if
every factor cone `K i` is regular. -/
theorem isRegular_clarabelPiCone_iff {K : ∀ i, ProperCone ℝ (E i)} :
    (clarabelPiCone K).IsRegular ↔ ∀ i, (K i).IsRegular := by
  simp only [ProperCone.isRegular_iff, isSalient_clarabelPiCone_iff, isSolid_clarabelPiCone_iff,
    forall_and]

end ClarabelPiConeFinite

section ClarabelPiConeDual
variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- The Hilbert inner dual of `clarabelPiCone K` in `PiLp 2 E` is the indexed $L^2$ product of the
factor inner dual cones. -/
@[simp] theorem innerDual_clarabelPiCone (K : ∀ i, ProperCone ℝ (E i)) :
    ProperCone.innerDual (clarabelPiCone K : Set (PiLp 2 E)) =
      clarabelPiCone (fun i ↦ ProperCone.innerDual (K i : Set (E i))) := by
  classical
  ext z
  simp only [ProperCone.mem_innerDual, SetLike.mem_coe, mem_clarabelPiCone_iff]
  refine ⟨fun h i x hx ↦ ?_, fun h w hw ↦ ?_⟩
  · have hmem : ∀ j, (PiLp.single 2 i x).ofLp j ∈ K j := fun j ↦ by
      rcases eq_or_ne j i with rfl | hne
      · simpa using hx
      · simp [Pi.single_eq_of_ne hne]
    have h0 := h hmem
    change 0 ≤ inner ℝ (PiLp.single 2 i x) z at h0
    rw [PiLp.inner_apply, Finset.sum_eq_single i] at h0
    · simpa using h0
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · change 0 ≤ inner ℝ w z
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ ↦ h i (hw i)

/-- `clarabelPiCone K` is Hilbert self-dual if and only if every factor cone `K i` is Hilbert
self-dual. -/
theorem isSelfDual_clarabelPiCone_iff {K : ∀ i, ProperCone ℝ (E i)} :
    (clarabelPiCone K).IsSelfDual ↔ ∀ i, (K i).IsSelfDual := by
  classical
  simp only [ProperCone.isSelfDual_iff, innerDual_clarabelPiCone]
  refine ⟨fun h i ↦ ?_, fun h ↦ by congr; funext i; exact h i⟩
  ext x
  have hmem : PiLp.single 2 i x ∈
      clarabelPiCone (fun j ↦ ProperCone.innerDual (K j : Set (E j))) ↔
      PiLp.single 2 i x ∈ clarabelPiCone K := by rw [h]
  simp only [mem_clarabelPiCone_iff] at hmem
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hall : ∀ j, (PiLp.single 2 i x).ofLp j ∈
        ProperCone.innerDual (K j : Set (E j)) := fun j ↦ by
      rcases eq_or_ne j i with rfl | hne
      · simpa using hx
      · simp [Pi.single_eq_of_ne hne]
    simpa using (hmem.mp hall) i
  · have hall : ∀ j, (PiLp.single 2 i x).ofLp j ∈ K j := fun j ↦ by
      rcases eq_or_ne j i with rfl | hne
      · simpa using hx
      · simp [Pi.single_eq_of_ne hne]
    simpa using (hmem.mpr hall) i

end ClarabelPiConeDual

section ClarabelPrimitiveCones

/-- Clarabel's zero cone `{0} ⊆ E` (`⊥ : ProperCone ℝ E`), enforcing affine equality constraints
`A₁ x̃ = b₁` via slack membership `s₁ ∈ {0}`. -/
def clarabelZeroCone (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ProperCone ℝ E := ⊥
lemma clarabelZeroCone_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    clarabelZeroCone E = (⊥ : ProperCone ℝ E) := rfl
@[simp, grind =] lemma mem_clarabelZeroCone_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : E} : x ∈ clarabelZeroCone E ↔ x = 0 := ClosedSubmodule.mem_bot

/-- `Optimization.clarabelZeroCone E` is always salient. -/
theorem isSalient_clarabelZeroCone (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (clarabelZeroCone E).IsSalient := ProperCone.isSalient_bot

/-- In any nontrivial real normed space `E`, `Optimization.clarabelZeroCone E` is not solid. -/
theorem not_isSolid_clarabelZeroCone (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ¬ (clarabelZeroCone E).IsSolid := ProperCone.not_isSolid_bot

/-- The Hilbert inner dual of `Optimization.clarabelZeroCone E` is the entire space `⊤`. -/
@[simp] theorem innerDual_clarabelZeroCone (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    ProperCone.innerDual (clarabelZeroCone E : Set E) = ⊤ := by ext y; simp [clarabelZeroCone_def]

/-- All five full-dimensional primitive cone families supported by Clarabel—the nonnegative orthant,
Lorentz second-order cone, positive semidefinite cone, primal exponential cone, and primal power
cone (`0 < α < 1`)—are regular (both salient and solid). -/
theorem clarabel_five_cones_isRegular (n : Type*) [Finite n]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Type*) [Fintype p]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (ProperCone.nonnegOrthant n).IsRegular ∧ (ProperCone.secondOrderCone E).IsRegular ∧
      (ProperCone.psdCone p).IsRegular ∧ ProperCone.exponentialCone.IsRegular ∧
      (ProperCone.powerCone α hα₀ hα₁).IsRegular :=
  ⟨ProperCone.isRegular_nonnegOrthant n, ProperCone.isRegular_secondOrderCone,
   ProperCone.isRegular_psdCone p, ProperCone.isRegular_exponentialCone,
   ProperCone.isRegular_powerCone hα₀ hα₁⟩

/-- Clarabel's three symmetric primitive cone families—the nonnegative orthant, Lorentz
second-order cone, and positive semidefinite cone—are Hilbert self-dual. -/
theorem clarabel_symmetric_cones_isSelfDual (n : Type*) [Fintype n]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p : Type*) [Fintype p] :
    (ProperCone.nonnegOrthant n).IsSelfDual ∧ (ProperCone.secondOrderCone E).IsSelfDual ∧
      (ProperCone.psdCone p).IsSelfDual :=
  ⟨ProperCone.isSelfDual_nonnegOrthant n, ProperCone.isSelfDual_secondOrderCone,
   ProperCone.isSelfDual_psdCone p⟩

/-- Clarabel's two nonsymmetric primitive cone families—the primal exponential cone and the primal
power cone (`0 < α < 1`)—are not Hilbert self-dual. -/
theorem clarabel_nonsymmetric_cones_not_isSelfDual {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ¬ ProperCone.exponentialCone.IsSelfDual ∧ ¬ (ProperCone.powerCone α hα₀ hα₁).IsSelfDual :=
  ⟨ProperCone.not_isSelfDual_exponentialCone, ProperCone.not_isSelfDual_powerCone hα₀ hα₁⟩

/-- Any finite indexed $L^2$ product of heterogeneous-dimension positive semidefinite cones
`ProperCone.psdCone (p i)` via `clarabelPiCone` is regular. -/
theorem isRegular_clarabelPiCone_psd {ι : Type*} [Finite ι] (p : ι → Type*) [∀ i, Fintype (p i)] :
    (clarabelPiCone (fun i ↦ ProperCone.psdCone (p i))).IsRegular :=
  isRegular_clarabelPiCone_iff.mpr fun i ↦ ProperCone.isRegular_psdCone (p i)

/-- Any finite indexed $L^2$ product of heterogeneous-dimension positive semidefinite cones
`ProperCone.psdCone (p i)` via `clarabelPiCone` is Hilbert self-dual. -/
theorem isSelfDual_clarabelPiCone_psd {ι : Type*} [Fintype ι] (p : ι → Type*)
    [∀ i, Fintype (p i)] :
    (clarabelPiCone (fun i ↦ ProperCone.psdCone (p i))).IsSelfDual :=
  isSelfDual_clarabelPiCone_iff.mpr fun i ↦ ProperCone.isSelfDual_psdCone (p i)

/-- Over any nonempty finite index type `ι`, the indexed $L^2$ product of primal exponential cones
via `clarabelPiCone` is regular yet not Hilbert self-dual. -/
theorem not_isSelfDual_clarabelPiCone_exp {ι : Type*} [Fintype ι] [Nonempty ι] :
    (clarabelPiCone (fun _ : ι ↦ ProperCone.exponentialCone)).IsRegular ∧
      ¬ (clarabelPiCone (fun _ : ι ↦ ProperCone.exponentialCone)).IsSelfDual := by
  refine ⟨isRegular_clarabelPiCone_iff.mpr fun _ ↦ ProperCone.isRegular_exponentialCone, ?_⟩
  rw [isSelfDual_clarabelPiCone_iff]
  exact fun hall ↦ ProperCone.not_isSelfDual_exponentialCone (hall (Classical.arbitrary ι))

/-- Heterogeneous $L^2$ product cone combining Clarabel's three symmetric primitive cone families
(`nonnegOrthant`, `secondOrderCone`, `psdCone`). -/
noncomputable def clarabelSymmetricCone (n d p : Type*) [Fintype n] [Fintype d] [Fintype p] :
    ProperCone ℝ (WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (WithLp 2 (ℝ × EuclideanSpace ℝ d) × Matrix.SymmFrobenius p))) :=
  (ProperCone.nonnegOrthant n).prodLp
    ((ProperCone.secondOrderCone (EuclideanSpace ℝ d)).prodLp (ProperCone.psdCone p))

/-- `Optimization.clarabelSymmetricCone` is regular. -/
theorem isRegular_clarabelSymmetricCone (n d p : Type*) [Fintype n] [Fintype d] [Fintype p] :
    (clarabelSymmetricCone n d p).IsRegular := by
  rw [clarabelSymmetricCone, ProperCone.isRegular_prodLp_iff, ProperCone.isRegular_prodLp_iff]
  exact ⟨ProperCone.isRegular_nonnegOrthant n, ProperCone.isRegular_secondOrderCone,
    ProperCone.isRegular_psdCone p⟩

/-- `Optimization.clarabelSymmetricCone` is Hilbert self-dual. -/
theorem isSelfDual_clarabelSymmetricCone (n d p : Type*) [Fintype n] [Fintype d] [Fintype p] :
    (clarabelSymmetricCone n d p).IsSelfDual := by
  rw [clarabelSymmetricCone, ProperCone.isSelfDual_prodLp_iff, ProperCone.isSelfDual_prodLp_iff]
  exact ⟨ProperCone.isSelfDual_nonnegOrthant n, ProperCone.isSelfDual_secondOrderCone,
    ProperCone.isSelfDual_psdCone p⟩

/-- $L^2$ product cone combining Clarabel's two nonsymmetric primitive cone families
(`exponentialCone` and `powerCone`). -/
noncomputable def clarabelNonsymmetricCone (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1) :
    ProperCone ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :=
  ProperCone.exponentialCone.prodLp (ProperCone.powerCone α hα₀ hα₁)

/-- `Optimization.clarabelNonsymmetricCone` is regular for every `0 < α < 1`. -/
theorem isRegular_clarabelNonsymmetricCone {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (clarabelNonsymmetricCone α hα₀ hα₁).IsRegular := by
  rw [clarabelNonsymmetricCone, ProperCone.isRegular_prodLp_iff]
  exact ⟨ProperCone.isRegular_exponentialCone, ProperCone.isRegular_powerCone hα₀ hα₁⟩

/-- `Optimization.clarabelNonsymmetricCone` is not Hilbert self-dual. -/
theorem not_isSelfDual_clarabelNonsymmetricCone {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ¬ (clarabelNonsymmetricCone α hα₀ hα₁).IsSelfDual := by
  rw [clarabelNonsymmetricCone, ProperCone.isSelfDual_prodLp_iff]
  exact fun h ↦ ProperCone.not_isSelfDual_exponentialCone h.1

/-- Exact Hilbert inner dual of `Optimization.clarabelNonsymmetricCone` as the $L^2$ product of
`dualExponentialCone` and `dualPowerCone`. -/
theorem innerDual_clarabelNonsymmetricCone {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ProperCone.innerDual (clarabelNonsymmetricCone α hα₀ hα₁ :
        Set (WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))) =
      ProperCone.dualExponentialCone.prodLp (ProperCone.dualPowerCone α hα₀ hα₁) := by
  rw [clarabelNonsymmetricCone, ProperCone.innerDual_prodLp, ProperCone.innerDual_exponentialCone,
    ProperCone.innerDual_powerCone hα₀ hα₁]

end ClarabelPrimitiveCones

/-! ### 2. Nonnegative least squares and parameterized convex problem family -/

section NNLSFormulation

/-- Nonnegative least-squares feasible set `{x ∈ ℝⁿ | ∀ j, 0 ≤ xⱼ}` modeled on
`ProperCone.nonnegOrthant n`. -/
def nnlsFeasibleSet (n : Type*) : Set (EuclideanSpace ℝ n) :=
  (ProperCone.nonnegOrthant n : Set (EuclideanSpace ℝ n))
lemma nnlsFeasibleSet_def (n : Type*) :
    nnlsFeasibleSet n = (ProperCone.nonnegOrthant n : Set (EuclideanSpace ℝ n)) := rfl
@[simp, grind =] lemma mem_nnlsFeasibleSet_iff {n : Type*} {x : EuclideanSpace ℝ n} :
    x ∈ nnlsFeasibleSet n ↔ ∀ j, 0 ≤ x.ofLp j := .rfl

/-- `0` is always feasible for nonnegative least squares. -/
theorem zero_mem_nnlsFeasibleSet (n : Type*) : (0 : EuclideanSpace ℝ n) ∈ nnlsFeasibleSet n :=
  (ProperCone.nonnegOrthant n).zero_mem

/-- `Optimization.nnlsFeasibleSet n` is convex. -/
theorem convex_nnlsFeasibleSet (n : Type*) : Convex ℝ (nnlsFeasibleSet n) :=
  (ProperCone.nonnegOrthant n).convex

/-- `Optimization.nnlsFeasibleSet n` is closed. -/
theorem isClosed_nnlsFeasibleSet (n : Type*) : IsClosed (nnlsFeasibleSet n) :=
  (ProperCone.nonnegOrthant n).isClosed

section FiniteIndices
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Nonnegative least-squares squared-residual objective `‖C x - d‖₂²` on `EuclideanSpace ℝ n`. -/
noncomputable def nnlsObj (C : Matrix m n ℝ) (d : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : ℝ :=
  ‖WithLp.toLp 2 (C *ᵥ x.ofLp) - d‖ ^ 2
lemma nnlsObj_def (C : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    nnlsObj C d x = ‖WithLp.toLp 2 (C *ᵥ x.ofLp) - d‖ ^ 2 := rfl

/-- `Optimization.nnlsObj C d x` is nonnegative. -/
theorem nnlsObj_nonneg (C : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    0 ≤ nnlsObj C d x := by rw [nnlsObj_def]; positivity

/-- Exact scaling bridge `nnlsObj C d x = 2 * NNLS.primalObj C d x`. -/
theorem nnlsObj_eq_two_mul_primalObj (C : Matrix m n ℝ) (d : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    nnlsObj C d x = 2 * NNLS.primalObj C d x := by rw [nnlsObj_def, NNLS.primalObj_def]; ring

/-- `Optimization.nnlsObj C d` is convex on the entire space `EuclideanSpace ℝ n`. -/
theorem convexOn_nnlsObj (C : Matrix m n ℝ) (d : EuclideanSpace ℝ m) :
    ConvexOn ℝ Set.univ (nnlsObj C d) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  change ‖WithLp.toLp 2 (C *ᵥ (a • x + b • y).ofLp) - d‖ ^ 2 ≤
    a * ‖WithLp.toLp 2 (C *ᵥ x.ofLp) - d‖ ^ 2 + b * ‖WithLp.toLp 2 (C *ᵥ y.ofLp) - d‖ ^ 2
  set rx : EuclideanSpace ℝ m := WithLp.toLp 2 (C *ᵥ x.ofLp) - d
  set ry : EuclideanSpace ℝ m := WithLp.toLp 2 (C *ᵥ y.ofLp) - d
  have hcomb : WithLp.toLp 2 (C *ᵥ (a • x + b • y).ofLp) - d = a • rx + b • ry := by
    ext i
    simp only [rx, ry, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
    have hd : d.ofLp i = (a + b) * d.ofLp i := by rw [hab, one_mul]
    conv_lhs => rw [hd]
    ring
  have htri : ‖a • rx + b • ry‖ ≤ a * ‖rx‖ + b * ‖ry‖ := by
    calc
      ‖a • rx + b • ry‖ ≤ ‖a • rx‖ + ‖b • ry‖ := norm_add_le _ _
      _ = a * ‖rx‖ + b * ‖ry‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • rx + b • ry‖ ^ 2 ≤ (a * ‖rx‖ + b * ‖ry‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hgap : a * ‖rx‖ ^ 2 + b * ‖ry‖ ^ 2 - (a * ‖rx‖ + b * ‖ry‖) ^ 2 =
      a * b * (‖rx‖ - ‖ry‖) ^ 2 := by
    calc
      a * ‖rx‖ ^ 2 + b * ‖ry‖ ^ 2 - (a * ‖rx‖ + b * ‖ry‖) ^ 2
        = (a + b) * (a * ‖rx‖ ^ 2 + b * ‖ry‖ ^ 2) - (a * ‖rx‖ + b * ‖ry‖) ^ 2 := by
            rw [hab, one_mul]
      _ = a * b * (‖rx‖ - ‖ry‖) ^ 2 := by ring
  have hnn : 0 ≤ a * b * (‖rx‖ - ‖ry‖) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  rw [hcomb]; linarith

/-- Equivalence between `IsMinOn (nnlsObj C d) (nnlsFeasibleSet n) x` on feasible `x` and
`NNLS.IsPrimalOptimal C d x`. -/
theorem nnls_mem_and_isMinOn_iff_isPrimalOptimal {C : Matrix m n ℝ} {d : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} :
    (x ∈ nnlsFeasibleSet n ∧ IsMinOn (nnlsObj C d) (nnlsFeasibleSet n) x) ↔
      NNLS.IsPrimalOptimal C d x := by
  rw [NNLS.isPrimalOptimal_iff, isMinOn_iff, nnlsFeasibleSet_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [nnlsObj_eq_two_mul_primalObj, nnlsObj_eq_two_mul_primalObj]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end FiniteIndices

/-- Linear equivalence vectorizing NNLS parameters `(C, d) ∈ ℝ^{m × n} × ℝ^m` into
`EuclideanSpace ℝ ((Fin m × Fin n) ⊕ Fin m)`. -/
noncomputable def nnlsParamEquiv (m n : ℕ) :
    (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ]
      EuclideanSpace ℝ ((Fin m × Fin n) ⊕ Fin m) where
  toFun ω := WithLp.toLp 2 (Sum.elim (fun ij ↦ ω.1 ij.1 ij.2) ω.2.ofLp)
  invFun v := (Matrix.of (fun i j ↦ v.ofLp (Sum.inl (i, j))),
    WithLp.toLp 2 (fun i ↦ v.ofLp (Sum.inr i)))
  map_add' u v := by ext (ij | i) <;> simp
  map_smul' r u := by ext (ij | i) <;> simp
  left_inv _ := by ext <;> rfl
  right_inv v := by ext (ij | i) <;> rfl

@[simp, grind =] lemma nnlsParamEquiv_apply_inl (m n : ℕ)
    (ω : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) (i : Fin m) (j : Fin n) :
    (nnlsParamEquiv m n ω).ofLp (Sum.inl (i, j)) = ω.1 i j := rfl
@[simp, grind =] lemma nnlsParamEquiv_apply_inr (m n : ℕ)
    (ω : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (nnlsParamEquiv m n ω).ofLp (Sum.inr i) = ω.2.ofLp i := rfl
@[simp, grind =] lemma nnlsParamEquiv_symm_fst_apply (m n : ℕ)
    (v : EuclideanSpace ℝ ((Fin m × Fin n) ⊕ Fin m)) (i : Fin m) (j : Fin n) :
    ((nnlsParamEquiv m n).symm v).1 i j = v.ofLp (Sum.inl (i, j)) := rfl
@[simp, grind =] lemma nnlsParamEquiv_symm_snd_apply (m n : ℕ)
    (v : EuclideanSpace ℝ ((Fin m × Fin n) ⊕ Fin m)) (i : Fin m) :
    ((nnlsParamEquiv m n).symm v).2.ofLp i = v.ofLp (Sum.inr i) := rfl

/-- Parameterized optimization problem family `ParamOptFamily` packaging nonnegative least squares
over `x ∈ ℝⁿ` and vectorized parameter `ω = vec(C, d) ∈ ℝ^{m n + m}` with `n` componentwise
inequality constraints `-xⱼ ≤ 0` and `0` equality constraints. -/
noncomputable def nnlsParamFamily (m n : ℕ) :
    ParamOptFamily (Fin n) ((Fin m × Fin n) ⊕ Fin m) n 0 where
  f₀ x ω := nnlsObj ((nnlsParamEquiv m n).symm ω).1 ((nnlsParamEquiv m n).symm ω).2 x
  f j x _ := -x.ofLp j
  h k := Fin.elim0 k

@[simp, grind =] lemma nnlsParamFamily_f₀ (m n : ℕ) (C : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    (nnlsParamFamily m n).f₀ x (nnlsParamEquiv m n (C, d)) = nnlsObj C d x := by
  simp [nnlsParamFamily]
@[simp, grind =] lemma nnlsParamFamily_f (m n : ℕ) (j : Fin n) (x : EuclideanSpace ℝ (Fin n))
    (ω : EuclideanSpace ℝ ((Fin m × Fin n) ⊕ Fin m)) :
    (nnlsParamFamily m n).f j x ω = -x.ofLp j := rfl

/-- At every parameter vector `ω`, the feasible set of `nnlsParamFamily m n` is
`nnlsFeasibleSet (Fin n)`. -/
@[simp] theorem feasibleSet_nnlsParamFamily (m n : ℕ)
    (ω : EuclideanSpace ℝ ((Fin m × Fin n) ⊕ Fin m)) :
    (nnlsParamFamily m n).feasibleSet ω = nnlsFeasibleSet (Fin n) := by
  ext x
  rw [ParamOptFamily.mem_feasibleSet_iff, mem_nnlsFeasibleSet_iff]
  refine ⟨fun ⟨hf, _⟩ j ↦ ?_, fun hx ↦ ⟨fun j ↦ ?_, fun k ↦ Fin.elim0 k⟩⟩
  · have hj := hf j; rw [nnlsParamFamily_f] at hj; linarith
  · rw [nnlsParamFamily_f]; linarith [hx j]

/-- Characterization of `optimalSet` for `nnlsParamFamily m n` at `nnlsParamEquiv m n (C, d)` via
`NNLS.IsPrimalOptimal C d`. -/
theorem optimalSet_nnlsParamFamily (m n : ℕ) (C : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m)) :
    (nnlsParamFamily m n).optimalSet (nnlsParamEquiv m n (C, d)) =
      {x | NNLS.IsPrimalOptimal C d x} := by
  ext x
  rw [ParamOptFamily.mem_optimalSet_iff, feasibleSet_nnlsParamFamily]
  simp only [nnlsParamFamily_f₀, Set.mem_ofPred_eq]
  exact nnls_mem_and_isMinOn_iff_isPrimalOptimal

/-- `Optimization.nnlsParamFamily m n` is a convex parameterized optimization problem family for all
dimensions `m, n : ℕ`. -/
theorem isConvexFamily_nnlsParamFamily (m n : ℕ) : (nnlsParamFamily m n).IsConvexFamily := by
  rw [ParamOptFamily.isConvexFamily_iff]; intro ω; rw [ParamOptFamily.isConvexInstance_iff]
  refine ⟨convexOn_nnlsObj _ _, fun j ↦ ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩,
    fun k ↦ Fin.elim0 k⟩
  simp only [nnlsParamFamily_f, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  linarith

end NNLSFormulation

/-! ### 3. Clarabel canonical quadratic cone program and affine-solve-affine canonicalization -/

section CanonicalNNLS

section SplitHelpers
variable {m n : Type*}

/-- Block vector `[x; t] ∈ EuclideanSpace ℝ (n ⊕ m)` combining primal variable `x` and residual
variable `t`. -/
def nnlsPair (x : EuclideanSpace ℝ n) (t : EuclideanSpace ℝ m) : EuclideanSpace ℝ (n ⊕ m) :=
  WithLp.toLp 2 (Sum.elim x.ofLp t.ofLp)
lemma nnlsPair_def (x : EuclideanSpace ℝ n) (t : EuclideanSpace ℝ m) :
    nnlsPair x t = WithLp.toLp 2 (Sum.elim x.ofLp t.ofLp) := rfl
@[simp, grind =] lemma nnlsPair_inl (x : EuclideanSpace ℝ n) (t : EuclideanSpace ℝ m) (j : n) :
    (nnlsPair x t).ofLp (Sum.inl j) = x.ofLp j := rfl
@[simp, grind =] lemma nnlsPair_inr (x : EuclideanSpace ℝ n) (t : EuclideanSpace ℝ m) (i : m) :
    (nnlsPair x t).ofLp (Sum.inr i) = t.ofLp i := rfl

/-- First block projection `x̃ ↦ x ∈ EuclideanSpace ℝ n` from canonical variable `x̃ = [x; t]`. -/
def nnlsFst (xt : EuclideanSpace ℝ (n ⊕ m)) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun j ↦ xt.ofLp (Sum.inl j))
lemma nnlsFst_def (xt : EuclideanSpace ℝ (n ⊕ m)) :
    nnlsFst xt = WithLp.toLp 2 (fun j ↦ xt.ofLp (Sum.inl j)) := rfl
@[simp, grind =] lemma nnlsFst_apply (xt : EuclideanSpace ℝ (n ⊕ m)) (j : n) :
    (nnlsFst xt).ofLp j = xt.ofLp (Sum.inl j) := rfl
@[simp] lemma nnlsFst_add (u v : EuclideanSpace ℝ (n ⊕ m)) :
    nnlsFst (u + v) = nnlsFst u + nnlsFst v := by ext j; rfl
@[simp] lemma nnlsFst_smul (r : ℝ) (u : EuclideanSpace ℝ (n ⊕ m)) :
    nnlsFst (r • u) = r • nnlsFst u := by ext j; rfl

/-- Second block projection `x̃ ↦ t ∈ EuclideanSpace ℝ m` from canonical variable `x̃ = [x; t]`. -/
def nnlsSnd (xt : EuclideanSpace ℝ (n ⊕ m)) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (fun i ↦ xt.ofLp (Sum.inr i))
lemma nnlsSnd_def (xt : EuclideanSpace ℝ (n ⊕ m)) :
    nnlsSnd xt = WithLp.toLp 2 (fun i ↦ xt.ofLp (Sum.inr i)) := rfl
@[simp, grind =] lemma nnlsSnd_apply (xt : EuclideanSpace ℝ (n ⊕ m)) (i : m) :
    (nnlsSnd xt).ofLp i = xt.ofLp (Sum.inr i) := rfl
@[simp] lemma nnlsSnd_add (u v : EuclideanSpace ℝ (n ⊕ m)) :
    nnlsSnd (u + v) = nnlsSnd u + nnlsSnd v := by ext i; rfl
@[simp] lemma nnlsSnd_smul (r : ℝ) (u : EuclideanSpace ℝ (n ⊕ m)) :
    nnlsSnd (r • u) = r • nnlsSnd u := by ext i; rfl

@[simp, grind =] lemma nnlsFst_nnlsPair (x : EuclideanSpace ℝ n) (t : EuclideanSpace ℝ m) :
    nnlsFst (nnlsPair x t) = x := rfl
@[simp, grind =] lemma nnlsSnd_nnlsPair (x : EuclideanSpace ℝ n) (t : EuclideanSpace ℝ m) :
    nnlsSnd (nnlsPair x t) = t := rfl
@[simp] lemma nnlsPair_nnlsFst_nnlsSnd (xt : EuclideanSpace ℝ (n ⊕ m)) :
    nnlsPair (nnlsFst xt) (nnlsSnd xt) = xt := by ext (j | i) <;> rfl

end SplitHelpers

/-- Canonical Clarabel product cone `K = {0}^m × ℝ₊^n` inside
`WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)` for nonnegative least squares. -/
noncomputable def nnlsCanonCone (m n : Type*) [Fintype m] [Fintype n] :
    ProperCone ℝ (WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) :=
  (clarabelZeroCone (EuclideanSpace ℝ m)).prodLp (ProperCone.nonnegOrthant n)
lemma nnlsCanonCone_def (m n : Type*) [Fintype m] [Fintype n] :
    nnlsCanonCone m n =
      (clarabelZeroCone (EuclideanSpace ℝ m)).prodLp (ProperCone.nonnegOrthant n) := rfl

@[simp, grind =] lemma mem_nnlsCanonCone_iff {m n : Type*} [Fintype m] [Fintype n]
    {s : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)} :
    s ∈ nnlsCanonCone m n ↔ s.fst = 0 ∧ ∀ j, 0 ≤ s.snd.ofLp j := by
  rw [nnlsCanonCone_def, ProperCone.mem_prodLp_iff, mem_clarabelZeroCone_iff,
    ProperCone.mem_nonnegOrthant_iff]

/-- `Optimization.nnlsCanonCone m n` is salient. -/
theorem isSalient_nnlsCanonCone (m n : Type*) [Fintype m] [Fintype n] :
    (nnlsCanonCone m n).IsSalient := by
  rw [nnlsCanonCone_def, ProperCone.isSalient_prodLp_iff]
  exact ⟨isSalient_clarabelZeroCone _, (ProperCone.isRegular_nonnegOrthant n).isSalient⟩

/-- The Hilbert inner dual of `nnlsCanonCone m n = {0}^m × ℝ₊^n` is `ℝ^m × ℝ₊^n`. -/
@[simp] theorem innerDual_nnlsCanonCone (m n : Type*) [Fintype m] [Fintype n] :
    ProperCone.innerDual (nnlsCanonCone m n :
        Set (WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n))) =
      (⊤ : ProperCone ℝ (EuclideanSpace ℝ m)).prodLp (ProperCone.nonnegOrthant n) := by
  rw [nnlsCanonCone_def, ProperCone.innerDual_prodLp, innerDual_clarabelZeroCone,
    (ProperCone.isSelfDual_nonnegOrthant n).innerDual_eq]

/-- Canonical NNLS quadratic objective block matrix
`P = Matrix.fromBlocks 0 0 0 (2 • 1)` on `(n ⊕ m) × (n ⊕ m)`. -/
def nnlsCanonP (m n : Type*) [DecidableEq m] : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks 0 0 0 ((2 : ℝ) • (1 : Matrix m m ℝ))
lemma nnlsCanonP_def (m n : Type*) [DecidableEq m] :
    nnlsCanonP m n = Matrix.fromBlocks 0 0 0 ((2 : ℝ) • (1 : Matrix m m ℝ)) := rfl

/-- `Optimization.nnlsCanonP m n` is symmetric. -/
theorem isSymm_nnlsCanonP (m n : Type*) [DecidableEq m] : (nnlsCanonP m n).IsSymm := by
  ext (j₁ | i₁) (j₂ | i₂) <;> simp [nnlsCanonP_def, Matrix.one_apply, eq_comm]

/-- `Optimization.nnlsCanonP m n` is positive semidefinite. -/
theorem posSemidef_nnlsCanonP (m n : Type*) [Finite m] [Finite n] [DecidableEq m] :
    (nnlsCanonP m n).PosSemidef := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  have hHerm : (nnlsCanonP m n).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_nnlsCanonP m n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun u ↦ ?_
  simp only [star_trivial, nnlsCanonP_def, dotProduct, Fintype.sum_sum_type, Matrix.mulVec,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    mul_zero, zero_add, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_nonneg fun i _ ↦ by nlinarith [sq_nonneg (u (Sum.inr i))]

/-- Whenever `n` is nonempty, `Optimization.nnlsCanonP m n` is not positive definite because its
`(n, n)` block is zero. -/
theorem not_posDef_nnlsCanonP (m n : Type*) [Finite m] [Finite n] [DecidableEq m] [Nonempty n] :
    ¬ (nnlsCanonP m n).PosDef := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  intro hPD
  let j₀ : n := Classical.arbitrary n
  let u : n ⊕ m → ℝ := Sum.elim (Pi.single j₀ 1) 0
  have hu : u ≠ 0 := fun h ↦ by have := congrFun h (Sum.inl j₀); simp [u] at this
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hPD).2 hu
  have hzero : dotProduct (star u) (nnlsCanonP m n *ᵥ u) = 0 := by
    simp [u, nnlsCanonP_def, dotProduct, Fintype.sum_sum_type, Matrix.mulVec]
  linarith

/-- Canonical NNLS linear objective vector `q = 0` in `EuclideanSpace ℝ (n ⊕ m)`. -/
def nnlsCanonQ (m n : Type*) : EuclideanSpace ℝ (n ⊕ m) := 0
lemma nnlsCanonQ_def (m n : Type*) : nnlsCanonQ m n = 0 := rfl

/-- Canonical NNLS constraint block matrix `A = Matrix.fromBlocks C (-1) (-1) 0` on
`(m ⊕ n) × (n ⊕ m)`. -/
def nnlsCanonA {m n : Type*} [DecidableEq m] [DecidableEq n] (C : Matrix m n ℝ) :
    Matrix (m ⊕ n) (n ⊕ m) ℝ :=
  Matrix.fromBlocks C (-1) (-1) 0
lemma nnlsCanonA_def {m n : Type*} [DecidableEq m] [DecidableEq n] (C : Matrix m n ℝ) :
    nnlsCanonA C = Matrix.fromBlocks C (-1) (-1) 0 := rfl

/-- Canonical NNLS right-hand-side vector `b = (d, 0)` in
`WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)`. -/
def nnlsCanonB {m : Type*} (n : Type*) (d : EuclideanSpace ℝ m) :
    WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n) :=
  WithLp.toLp 2 (d, 0)
lemma nnlsCanonB_def {m : Type*} (n : Type*) (d : EuclideanSpace ℝ m) :
    nnlsCanonB n d = WithLp.toLp 2 (d, 0) := rfl
@[simp, grind =] lemma nnlsCanonB_fst {m : Type*} (n : Type*) (d : EuclideanSpace ℝ m) :
    (nnlsCanonB n d).fst = d := rfl
@[simp, grind =] lemma nnlsCanonB_snd {m : Type*} (n : Type*) (d : EuclideanSpace ℝ m) :
    (nnlsCanonB n d).snd = 0 := rfl

/-- Continuous linear constraint operator `x̃ = [x; t] ↦ (C x - t, -x)` from
`EuclideanSpace ℝ (n ⊕ m)` to `WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)`. -/
noncomputable def nnlsCanonOp {m n : Type*} [Fintype m] [Fintype n] (C : Matrix m n ℝ) :
    EuclideanSpace ℝ (n ⊕ m) →L[ℝ] WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun xt ↦
        WithLp.toLp 2 (WithLp.toLp 2 (C *ᵥ (nnlsFst xt).ofLp) - nnlsSnd xt, -nnlsFst xt)
      map_add' := fun u v ↦ by
        refine prodLp_ext ?_ ?_
        · ext i; simp [Matrix.mulVec_add]; ring
        · ext j; simp; ring
      map_smul' := fun r u ↦ by
        refine prodLp_ext ?_ ?_
        · ext i; simp [Matrix.mulVec_smul]; ring
        · ext j; simp }

lemma nnlsCanonOp_def {m n : Type*} [Fintype m] [Fintype n] (C : Matrix m n ℝ)
    (xt : EuclideanSpace ℝ (n ⊕ m)) :
    nnlsCanonOp C xt =
      WithLp.toLp 2 (WithLp.toLp 2 (C *ᵥ (nnlsFst xt).ofLp) - nnlsSnd xt, -nnlsFst xt) := rfl
@[simp, grind =] lemma nnlsCanonOp_fst {m n : Type*} [Fintype m] [Fintype n] (C : Matrix m n ℝ)
    (xt : EuclideanSpace ℝ (n ⊕ m)) :
    (nnlsCanonOp C xt).fst = WithLp.toLp 2 (C *ᵥ (nnlsFst xt).ofLp) - nnlsSnd xt := rfl
@[simp, grind =] lemma nnlsCanonOp_snd {m n : Type*} [Fintype m] [Fintype n] (C : Matrix m n ℝ)
    (xt : EuclideanSpace ℝ (n ⊕ m)) :
    (nnlsCanonOp C xt).snd = -nnlsFst xt := rfl

/-- Surjective linear isometry identifying slack space
`WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)` with `EuclideanSpace ℝ (m ⊕ n)`. -/
noncomputable def nnlsSlackEquiv (m n : Type*) [Fintype m] [Fintype n] :
    WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (m ⊕ n) where
  toFun s := WithLp.toLp 2 (Sum.elim s.fst.ofLp s.snd.ofLp)
  invFun v := WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ v.ofLp (Sum.inl i)),
    WithLp.toLp 2 (fun j ↦ v.ofLp (Sum.inr j)))
  map_add' u v := by ext (i | j) <;> rfl
  map_smul' r u := by ext (i | j) <;> rfl
  left_inv s := by exact prodLp_ext rfl rfl
  right_inv v := by ext (i | j) <;> rfl
  norm_map' s := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, PiLp.inner_apply,
      Fintype.sum_sum_type, PiLp.inner_apply, PiLp.inner_apply]
    rfl

@[simp, grind =] lemma nnlsSlackEquiv_apply_inl {m n : Type*} [Fintype m] [Fintype n]
    (s : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) (i : m) :
    (nnlsSlackEquiv m n s).ofLp (Sum.inl i) = s.fst.ofLp i := rfl
@[simp, grind =] lemma nnlsSlackEquiv_apply_inr {m n : Type*} [Fintype m] [Fintype n]
    (s : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) (j : n) :
    (nnlsSlackEquiv m n s).ofLp (Sum.inr j) = s.snd.ofLp j := rfl

/-- Under `nnlsSlackEquiv`, `nnlsCanonOp C` acts identically as multiplication by the canonical
block matrix `nnlsCanonA C = Matrix.fromBlocks C (-1) (-1) 0`. -/
theorem nnlsSlackEquiv_nnlsCanonOp_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (C : Matrix m n ℝ) (xt : EuclideanSpace ℝ (n ⊕ m)) :
    nnlsSlackEquiv m n (nnlsCanonOp C xt) = WithLp.toLp 2 (nnlsCanonA C *ᵥ xt.ofLp) := by
  ext (i | j)
  · simp [nnlsCanonA_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
      sub_eq_add_neg]
  · simp [nnlsCanonA_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- Under `nnlsSlackEquiv`, `nnlsCanonB n d` corresponds to the block vector `[d; 0]`. -/
theorem nnlsSlackEquiv_nnlsCanonB {m n : Type*} [Fintype m] [Fintype n]
    (d : EuclideanSpace ℝ m) :
    nnlsSlackEquiv m n (nnlsCanonB n d) = WithLp.toLp 2 (Sum.elim d.ofLp 0) := by
  ext (i | j) <;> rfl

/-- Canonical Clarabel `QuadraticConeProgram` instance `(nnlsCanonP, nnlsCanonQ, nnlsCanonOp C,
nnlsCanonB n d)` associated to NNLS parameters `(C, d)`. -/
noncomputable def nnlsProgram {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (C : Matrix m n ℝ) (d : EuclideanSpace ℝ m) :
    QuadraticConeProgram (n ⊕ m) (WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) where
  P := nnlsCanonP m n
  q := nnlsCanonQ m n
  A := nnlsCanonOp C
  b := nnlsCanonB n d

lemma nnlsProgram_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (C : Matrix m n ℝ) (d : EuclideanSpace ℝ m) :
    nnlsProgram C d = ⟨nnlsCanonP m n, nnlsCanonQ m n, nnlsCanonOp C, nnlsCanonB n d⟩ := rfl
@[simp, grind =] lemma nnlsProgram_P {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (C : Matrix m n ℝ) (d : EuclideanSpace ℝ m) : (nnlsProgram C d).P = nnlsCanonP m n := rfl
@[simp, grind =] lemma nnlsProgram_q {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (C : Matrix m n ℝ) (d : EuclideanSpace ℝ m) : (nnlsProgram C d).q = nnlsCanonQ m n := rfl
@[simp, grind =] lemma nnlsProgram_A {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (C : Matrix m n ℝ) (d : EuclideanSpace ℝ m) : (nnlsProgram C d).A = nnlsCanonOp C := rfl
@[simp, grind =] lemma nnlsProgram_b {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (C : Matrix m n ℝ) (d : EuclideanSpace ℝ m) : (nnlsProgram C d).b = nnlsCanonB n d := rfl

/-- Exact primal–slack feasibility characterization for `nnlsProgram C d`:
`IsSlackFeasible` holds if and only if `s₁ = 0`, `t = C x - d`, `s₂ = x`, and `∀ j, 0 ≤ xⱼ`. -/
theorem isSlackFeasible_nnls_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {C : Matrix m n ℝ} {d : EuclideanSpace ℝ m} {xt : EuclideanSpace ℝ (n ⊕ m)}
    {s : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)} :
    (nnlsProgram C d).IsSlackFeasible (nnlsCanonCone m n) xt s ↔
      s.fst = 0 ∧ nnlsSnd xt = WithLp.toLp 2 (C *ᵥ (nnlsFst xt).ofLp) - d ∧
        s.snd = nnlsFst xt ∧ ∀ j, 0 ≤ (nnlsFst xt).ofLp j := by
  rw [QuadraticConeProgram.isSlackFeasible_def, mem_nnlsCanonCone_iff]
  refine ⟨fun ⟨heq, hs1, hs2⟩ ↦ ?_, fun ⟨hs1, ht, hs2, hnn⟩ ↦ ?_⟩
  · have h1 : (nnlsCanonOp C xt).fst + s.fst = d :=
      congrArg (fun w : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n) ↦ w.fst) heq
    have h2 : (nnlsCanonOp C xt).snd + s.snd = 0 :=
      congrArg (fun w : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n) ↦ w.snd) heq
    rw [nnlsCanonOp_fst, hs1, add_zero, sub_eq_iff_eq_add] at h1
    rw [nnlsCanonOp_snd, neg_add_eq_zero] at h2
    refine ⟨hs1, ?_, h2.symm, fun j ↦ ?_⟩
    · rw [h1, add_sub_cancel_left]
    · rw [h2]; exact hs2 j
  · refine ⟨prodLp_ext ?_ ?_, hs1, fun j ↦ by rw [hs2]; exact hnn j⟩
    · rw [WithLp.add_fst, nnlsProgram_A, nnlsCanonOp_fst, hs1, add_zero, ht, sub_sub_cancel,
        nnlsProgram_b, nnlsCanonB_fst]
    · rw [WithLp.add_snd, nnlsProgram_A, nnlsCanonOp_snd, hs2, neg_add_cancel, nnlsProgram_b,
        nnlsCanonB_snd]

/-- Primal feasibility in `(nnlsProgram C d).feasibleSet (nnlsCanonCone m n)` holds if and only if
the residual component satisfies `t = C x - d` and `x ∈ nnlsFeasibleSet n`. -/
theorem mem_feasibleSet_nnlsProgram_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {C : Matrix m n ℝ} {d : EuclideanSpace ℝ m} {xt : EuclideanSpace ℝ (n ⊕ m)} :
    xt ∈ (nnlsProgram C d).feasibleSet (nnlsCanonCone m n) ↔
      nnlsSnd xt = WithLp.toLp 2 (C *ᵥ (nnlsFst xt).ofLp) - d ∧
        nnlsFst xt ∈ nnlsFeasibleSet n := by
  rw [QuadraticConeProgram.feasibleSet_def, Set.mem_ofPred_eq]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨ht, hx⟩ ↦ ?_⟩
  · obtain ⟨_, ht, _, hnn⟩ := isSlackFeasible_nnls_iff.mp hs
    exact ⟨ht, hnn⟩
  · refine ⟨WithLp.toLp 2 (0, nnlsFst xt), isSlackFeasible_nnls_iff.mpr ⟨rfl, ht, rfl, hx⟩⟩

/-- At any canonical vector `xt = [x; t]`, `(nnlsProgram C d).evalObj xt` evaluates to `‖t‖₂²`
(`‖nnlsSnd xt‖ ^ 2`). -/
theorem evalObj_nnlsProgram_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (C : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (xt : EuclideanSpace ℝ (n ⊕ m)) :
    (nnlsProgram C d).evalObj xt = ‖nnlsSnd xt‖ ^ 2 := by
  rw [QuadraticConeProgram.evalObj_eq_dotProduct, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [nnlsProgram_P, nnlsProgram_q, nnlsCanonP_def, nnlsCanonQ_def, dotProduct,
    Fintype.sum_sum_type, Matrix.mulVec, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, mul_zero, zero_add, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    WithLp.ofLp_zero, Pi.zero_apply, RCLike.inner_apply, conj_trivial, nnlsSnd_apply]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- On every feasible point `xt` of `nnlsProgram C d`, the canonical objective equals the NNLS
objective `nnlsObj C d (nnlsFst xt) = ‖C x - d‖₂²`. -/
theorem evalObj_nnlsProgram_of_mem_feasibleSet {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {C : Matrix m n ℝ} {d : EuclideanSpace ℝ m} {xt : EuclideanSpace ℝ (n ⊕ m)}
    (hxt : xt ∈ (nnlsProgram C d).feasibleSet (nnlsCanonCone m n)) :
    (nnlsProgram C d).evalObj xt = nnlsObj C d (nnlsFst xt) := by
  rw [evalObj_nnlsProgram_eq, (mem_feasibleSet_nnlsProgram_iff.mp hxt).1, nnlsObj_def]

/-- Parameter-independent affine solution-recovery map `x̃ = [x; t] ↦ x` extracting the NNLS primal
vector from the canonical cone-QP variable. -/
noncomputable def nnlsExtractAffine (m n : Type*) [Fintype m] [Fintype n] :
    EuclideanSpace ℝ (n ⊕ m) →ᵃ[ℝ] EuclideanSpace ℝ n :=
  LinearMap.toAffineMap { toFun := nnlsFst, map_add' := nnlsFst_add, map_smul' := nnlsFst_smul }
@[simp, grind =] lemma nnlsExtractAffine_apply {m n : Type*} [Fintype m] [Fintype n]
    (xt : EuclideanSpace ℝ (n ⊕ m)) : nnlsExtractAffine m n xt = nnlsFst xt := rfl

/-- Homogeneous solution-recovery block matrix `G = [I_n  0  0]` in
`Matrix n ((n ⊕ m) ⊕ Unit) ℝ` representing `x⋆ = G [x̃⋆; 1]`. -/
def nnlsExtractHomogG (m n : Type*) [DecidableEq n] : Matrix n ((n ⊕ m) ⊕ Unit) ℝ :=
  Matrix.of fun j ↦ Sum.elim (Sum.elim ((1 : Matrix n n ℝ) j) 0) 0
lemma nnlsExtractHomogG_def (m n : Type*) [DecidableEq n] :
    nnlsExtractHomogG m n =
      Matrix.of fun j ↦ Sum.elim (Sum.elim ((1 : Matrix n n ℝ) j) 0) 0 := rfl

/-- Under `affineMapEquivHomogMatrix`, `nnlsExtractAffine m n` is represented by the sparse
homogeneous block matrix `nnlsExtractHomogG m n = [I_n  0  0]` (applicable directly to `Fin m` and
`Fin n`). -/
theorem affineMapEquivHomogMatrix_nnlsExtractAffine (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq n] :
    affineMapEquivHomogMatrix (n ⊕ m) n (nnlsExtractAffine m n) = nnlsExtractHomogG m n := by
  apply (affineMapEquivHomogMatrix (n ⊕ m) n).symm.injective
  rw [LinearEquiv.symm_apply_apply, affineMapEquivHomogMatrix_symm_apply]
  ext xt j
  simp [homogMatrixAffineMap_apply, nnlsExtractHomogG_def, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Matrix.one_apply]

/-- Linear part `C ↦ ([x; t] ↦ (C x, 0))` of the affine parameter map `(C, d) ↦ nnlsCanonOp C`. -/
noncomputable def nnlsCanonOpLinear (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (n ⊕ m) →L[ℝ] WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) where
  toFun C := LinearMap.toContinuousLinearMap
    { toFun := fun xt ↦ WithLp.toLp 2 (WithLp.toLp 2 (C *ᵥ (nnlsFst xt).ofLp), 0)
      map_add' := fun u v ↦ by exact prodLp_ext (by ext i; simp [Matrix.mulVec_add]) (by simp)
      map_smul' := fun r u ↦ by exact prodLp_ext (by ext i; simp [Matrix.mulVec_smul]) (by simp) }
  map_add' C₁ C₂ := by ext xt; exact prodLp_ext (by ext i; simp [Matrix.add_mulVec]) (by simp)
  map_smul' r C := by ext xt; exact prodLp_ext (by ext i; simp [Matrix.smul_mulVec]) (by simp)

/-- Affine parameter map `(C, d) ↦ nnlsCanonOp C` decomposing `A = [C, -I; -I, 0]` into linear part
`[C, 0; 0, 0]` plus constant offset `[0, -I; -I, 0]`. -/
noncomputable def nnlsCanonOpAffine (m n : Type*) [Fintype m] [Fintype n] :
    (Matrix m n ℝ × EuclideanSpace ℝ m) →ᵃ[ℝ]
      (EuclideanSpace ℝ (n ⊕ m) →L[ℝ] WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) where
  toFun ω := nnlsCanonOp ω.1
  linear := (nnlsCanonOpLinear m n).comp (LinearMap.fst ℝ (Matrix m n ℝ) (EuclideanSpace ℝ m))
  map_vadd' p v := by
    ext xt; refine prodLp_ext ?_ ?_
    · ext i
      change ((v.1 + p.1) *ᵥ (nnlsFst xt).ofLp) i - (nnlsSnd xt).ofLp i =
        (v.1 *ᵥ (nnlsFst xt).ofLp) i + ((p.1 *ᵥ (nnlsFst xt).ofLp) i - (nnlsSnd xt).ofLp i)
      rw [Matrix.add_mulVec, Pi.add_apply]; ring
    · ext j; simp [nnlsCanonOpLinear]

/-- Affine parameter map `(C, d) ↦ nnlsCanonB n d = (d, 0)`. -/
noncomputable def nnlsCanonBAffine (m n : Type*) [Fintype m] [Fintype n] :
    (Matrix m n ℝ × EuclideanSpace ℝ m) →ᵃ[ℝ]
      WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n) :=
  LinearMap.toAffineMap
    { toFun := fun ω ↦ nnlsCanonB n ω.2
      map_add' := fun u v ↦ by exact prodLp_ext (by simp) (by simp)
      map_smul' := fun r u ↦ by exact prodLp_ext (by simp) (by simp) }

/-- Affine-solve-affine canonicalizer `AffineCanonicalizer` for nonnegative least squares over
parameter space `Matrix m n ℝ × EuclideanSpace ℝ m`, mapping `(C, d)` affinely to `nnlsProgram C d`,
extracting `x` via `[x; t] ↦ x`, and lifting `x` to `[x; C x - d]`. -/
noncomputable def nnlsCanonicalizer (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m] :
    AffineCanonicalizer (Matrix m n ℝ × EuclideanSpace ℝ m) (EuclideanSpace ℝ n) (n ⊕ m)
      (WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) where
  paramMap := QuadraticConeProgram.mkAffineMap
    (AffineMap.const ℝ _ (nnlsCanonP m n))
    (AffineMap.const ℝ _ (nnlsCanonQ m n))
    (nnlsCanonOpAffine m n)
    (nnlsCanonBAffine m n)
  extract := nnlsExtractAffine m n
  lift ω x := nnlsPair x (WithLp.toLp 2 (ω.1 *ᵥ x.ofLp) - ω.2)

@[simp, grind =] lemma nnlsCanonicalizer_paramMap_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (ω : Matrix m n ℝ × EuclideanSpace ℝ m) :
    (nnlsCanonicalizer m n).paramMap ω = nnlsProgram ω.1 ω.2 := rfl
@[simp, grind =] lemma nnlsCanonicalizer_extract_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (xt : EuclideanSpace ℝ (n ⊕ m)) :
    (nnlsCanonicalizer m n).extract xt = nnlsFst xt := rfl
@[simp, grind =] lemma nnlsCanonicalizer_lift_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (ω : Matrix m n ℝ × EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    (nnlsCanonicalizer m n).lift ω x = nnlsPair x (WithLp.toLp 2 (ω.1 *ᵥ x.ofLp) - ω.2) := rfl

/-- `Optimization.nnlsCanonicalizer m n` is an exact affine canonicalizer across all parameters
`(C, d) : Matrix m n ℝ × EuclideanSpace ℝ m`. -/
theorem isExactFamily_nnlsCanonicalizer (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m] :
    (nnlsCanonicalizer m n).IsExactFamily (nnlsCanonCone m n)
      (fun _ ↦ nnlsFeasibleSet n) (fun ω ↦ nnlsObj ω.1 ω.2) := by
  rw [AffineCanonicalizer.isExactFamily_iff]
  intro ω
  rw [AffineCanonicalizer.isExactAt_iff, ConeQPReduction.isExact_iff,
    AffineCanonicalizer.toReduction_program, AffineCanonicalizer.toReduction_extract,
    AffineCanonicalizer.toReduction_lift, nnlsCanonicalizer_paramMap_apply]
  refine ⟨fun xt hxt ↦ ?_, fun x hx ↦ ?_⟩
  · rw [nnlsCanonicalizer_extract_apply]
    exact ⟨(mem_feasibleSet_nnlsProgram_iff.mp hxt).2,
      (evalObj_nnlsProgram_of_mem_feasibleSet hxt).symm.le⟩
  · rw [nnlsCanonicalizer_lift_apply, nnlsCanonicalizer_extract_apply]
    refine ⟨mem_feasibleSet_nnlsProgram_iff.mpr ⟨by simp, by simpa using hx⟩,
      nnlsFst_nnlsPair x _, ?_⟩
    rw [evalObj_nnlsProgram_eq, nnlsSnd_nnlsPair, nnlsObj_def]

/-- Equality of extended-real optimal values between NNLS and `nnlsProgram C d`. -/
theorem optVal_nnlsProgram_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (C : Matrix m n ℝ) (d : EuclideanSpace ℝ m) :
    sInf ((fun x ↦ (nnlsObj C d x : EReal)) '' nnlsFeasibleSet n) =
      (nnlsProgram C d).optVal (nnlsCanonCone m n) :=
  (isExactFamily_nnlsCanonicalizer m n).optVal_eq (C, d)

/-- Euclidean-vectorized `AffineCanonicalizer` on `Fin m` and `Fin n` matching
`nnlsParamFamily m n` over parameter space `EuclideanSpace ℝ ((Fin m × Fin n) ⊕ Fin m)`. -/
noncomputable def nnlsVecCanonicalizer (m n : ℕ) :
    AffineCanonicalizer (EuclideanSpace ℝ ((Fin m × Fin n) ⊕ Fin m)) (EuclideanSpace ℝ (Fin n))
      (Fin n ⊕ Fin m) (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) where
  paramMap := (nnlsCanonicalizer (Fin m) (Fin n)).paramMap.comp
    (nnlsParamEquiv m n).symm.toAffineMap
  extract := nnlsExtractAffine (Fin m) (Fin n)
  lift ω x := (nnlsCanonicalizer (Fin m) (Fin n)).lift ((nnlsParamEquiv m n).symm ω) x

/-- Family-wide exactness of `nnlsVecCanonicalizer m n` with respect to `nnlsParamFamily m n`. -/
theorem isExactFamily_nnlsVecCanonicalizer (m n : ℕ) :
    (nnlsVecCanonicalizer m n).IsExactFamily (nnlsCanonCone (Fin m) (Fin n))
      (nnlsParamFamily m n).feasibleSet (fun ω x ↦ (nnlsParamFamily m n).f₀ x ω) := by
  rw [AffineCanonicalizer.isExactFamily_iff]
  intro ω
  rw [feasibleSet_nnlsParamFamily]
  exact isExactFamily_nnlsCanonicalizer (Fin m) (Fin n) ((nnlsParamEquiv m n).symm ω)

end CanonicalNNLS

/-! ### 4. Attainment, uniqueness under injectivity, adjoint operator, and KKT witness -/

section AttainmentUniquenessAndKKT

/-- Explicit Hilbert adjoint of `nnlsCanonOp C`:
`(nnlsCanonOp C).adjoint (z₁, z₂) = [Cᵀ z₁ - z₂; -z₁]`. -/
theorem adjoint_nnlsCanonOp_apply {m n : Type*} [Fintype m] [Fintype n] (C : Matrix m n ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) :
    (nnlsCanonOp C).adjoint z =
      nnlsPair (WithLp.toLp 2 (Cᵀ *ᵥ z.fst.ofLp) - z.snd) (-z.fst) := by
  apply ext_inner_right ℝ
  intro xt
  rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply]
  change ⟪z.fst, WithLp.toLp 2 (C *ᵥ (nnlsFst xt).ofLp) - nnlsSnd xt⟫ +
      ⟪z.snd, -nnlsFst xt⟫ =
    ⟪nnlsPair (WithLp.toLp 2 (Cᵀ *ᵥ z.fst.ofLp) - z.snd) (-z.fst), xt⟫
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, RCLike.inner_apply, conj_trivial,
    nnlsPair_inl, nnlsPair_inr, nnlsFst_apply, nnlsSnd_apply, WithLp.ofLp_sub, WithLp.ofLp_neg,
    Pi.sub_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hswap : ∑ j : n, xt.ofLp (Sum.inl j) * ∑ i : m, C i j * z.fst.ofLp i =
      ∑ i : m, (∑ j : n, C i j * xt.ofLp (Sum.inl j)) * z.fst.ofLp i := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, mul_neg, neg_mul, Finset.sum_neg_distrib]
  rw [hswap]
  abel

/-- Every finite-dimensional canonical NNLS cone program `nnlsProgram C d` attains a globally
optimal solution `x̃⋆`. -/
theorem exists_isOptimal_nnlsProgram {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (C : Matrix m n ℝ) (d : EuclideanSpace ℝ m) :
    ∃ xt, (nnlsProgram C d).IsOptimal (nnlsCanonCone m n) xt := by
  obtain ⟨x, hx⟩ := NNLS.exists_isPrimalOptimal C d
  obtain ⟨hx_feas, hx_min⟩ := nnls_mem_and_isMinOn_iff_isPrimalOptimal.mpr hx
  exact ⟨(nnlsCanonicalizer m n).lift (C, d) x,
    (isExactFamily_nnlsCanonicalizer m n).isOptimal_lift_of_isMinOn (ω := (C, d)) hx_feas hx_min⟩

/-- Solution recovery for `nnlsProgram C d`: for every canonical optimal solution `xt`,
`extract xt = nnlsFst xt` is feasible and globally minimizes `nnlsObj C d` over `nnlsFeasibleSet n`
with matching objective value. -/
theorem nnlsCanonicalizer_extract_mem_and_isMinOn {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {C : Matrix m n ℝ} {d : EuclideanSpace ℝ m}
    {xt : EuclideanSpace ℝ (n ⊕ m)}
    (hopt : (nnlsProgram C d).IsOptimal (nnlsCanonCone m n) xt) :
    (nnlsCanonicalizer m n).extract xt ∈ nnlsFeasibleSet n ∧
      IsMinOn (nnlsObj C d) (nnlsFeasibleSet n) ((nnlsCanonicalizer m n).extract xt) ∧
      nnlsObj C d ((nnlsCanonicalizer m n).extract xt) = (nnlsProgram C d).evalObj xt :=
  (isExactFamily_nnlsCanonicalizer m n).extract_mem_and_isMinOn (ω := (C, d)) hopt

/-- Every canonical optimal solution `xt` of `nnlsProgram C d` projects to an NNLS primal optimal
solution `NNLS.IsPrimalOptimal C d (nnlsFst xt)`. -/
theorem isPrimalOptimal_nnlsFst_of_isOptimal_nnlsProgram {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {C : Matrix m n ℝ} {d : EuclideanSpace ℝ m}
    {xt : EuclideanSpace ℝ (n ⊕ m)}
    (hopt : (nnlsProgram C d).IsOptimal (nnlsCanonCone m n) xt) :
    NNLS.IsPrimalOptimal C d (nnlsFst xt) := by
  obtain ⟨hmem, hmin, _⟩ := nnlsCanonicalizer_extract_mem_and_isMinOn hopt
  exact nnls_mem_and_isMinOn_iff_isPrimalOptimal.mp ⟨hmem, hmin⟩

/-- Complete characterization of canonical optimality in `nnlsProgram C d`: `xt` is canonically
optimal if and only if `t = C x - d` and `NNLS.IsPrimalOptimal C d x`. -/
theorem isOptimal_nnlsProgram_iff_isPrimalOptimal {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {C : Matrix m n ℝ} {d : EuclideanSpace ℝ m}
    {xt : EuclideanSpace ℝ (n ⊕ m)} :
    (nnlsProgram C d).IsOptimal (nnlsCanonCone m n) xt ↔
      nnlsSnd xt = WithLp.toLp 2 (C *ᵥ (nnlsFst xt).ofLp) - d ∧
        NNLS.IsPrimalOptimal C d (nnlsFst xt) := by
  refine ⟨fun hopt ↦ ⟨(mem_feasibleSet_nnlsProgram_iff.mp hopt.1).1,
      isPrimalOptimal_nnlsFst_of_isOptimal_nnlsProgram hopt⟩,
    fun ⟨ht, hprim⟩ ↦ ?_⟩
  obtain ⟨hx_feas, hx_min⟩ := nnls_mem_and_isMinOn_iff_isPrimalOptimal.mpr hprim
  have hlift :=
    (isExactFamily_nnlsCanonicalizer m n).isOptimal_lift_of_isMinOn (ω := (C, d)) hx_feas hx_min
  have heq : (nnlsCanonicalizer m n).lift (C, d) (nnlsFst xt) = xt := by
    rw [nnlsCanonicalizer_lift_apply, ← ht, nnlsPair_nnlsFst_nnlsSnd]
  rwa [nnlsCanonicalizer_paramMap_apply, heq] at hlift

/-- When `C.mulVecLin` is injective (full column rank), the canonical Clarabel cone program
`nnlsProgram C d` admits a unique globally optimal solution `x̃⋆ = [x⋆; C x⋆ - d]`. -/
theorem existsUnique_isOptimal_nnlsProgram_of_injective {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {C : Matrix m n ℝ} (hinj : Function.Injective C.mulVecLin)
    (d : EuclideanSpace ℝ m) :
    ∃! xt, (nnlsProgram C d).IsOptimal (nnlsCanonCone m n) xt := by
  classical
  have hinjE : Function.Injective C.toEuclideanLin := fun u v huv ↦ by
    apply (WithLp.ofLp_injective 2)
    exact hinj (congrArg WithLp.ofLp huv)
  obtain ⟨x, hx, hx_uniq⟩ := NNLS.existsUnique_isPrimalOptimal_of_injective hinjE d
  refine ⟨(nnlsCanonicalizer m n).lift (C, d) x, ?_, fun yt hyt ↦ ?_⟩
  · dsimp only
    rw [isOptimal_nnlsProgram_iff_isPrimalOptimal, nnlsCanonicalizer_lift_apply,
      nnlsFst_nnlsPair, nnlsSnd_nnlsPair]
    exact ⟨rfl, hx⟩
  · obtain ⟨hyt_t, hyt_prim⟩ := isOptimal_nnlsProgram_iff_isPrimalOptimal.mp hyt
    have hx_eq : nnlsFst yt = x := hx_uniq (nnlsFst yt) hyt_prim
    rw [nnlsCanonicalizer_lift_apply, ← hx_eq, ← hyt_t, nnlsPair_nnlsFst_nnlsSnd]

/-- Coupled upper-triangular `Fin 2 × Fin 2` design matrix `C = [[1, 1], [0, 1]]` for the concrete
active-set NNLS KKT witness. -/
def nnlsWitnessC : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 0 else 1

/-- `nnlsWitnessC.mulVecLin` is injective. -/
theorem injective_mulVecLin_nnlsWitnessC : Function.Injective nnlsWitnessC.mulVecLin := by
  intro u v huv
  have h0 := congrFun huv 0
  have h1 := congrFun huv 1
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, nnlsWitnessC,
    Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero] at h0 h1
  ext j; fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.isValue] <;> linarith

/-- Concrete right-hand-side vector `d = [2, -1]` forcing unconstrained least squares `[3, -1]`
outside the nonnegative orthant so that `x₁ ≥ 0` becomes active and shifts `x₀` from `3` to `2`. -/
noncomputable def nnlsWitnessD : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), (-1 : ℝ)]

/-- Optimal NNLS primal solution `x⋆ = [2, 0]` with strictly positive first coordinate and active
zero second coordinate. -/
noncomputable def nnlsWitnessX : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), (0 : ℝ)]

/-- Optimal NNLS residual vector `t⋆ = C x⋆ - d = [0, 1]`. -/
noncomputable def nnlsWitnessT : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), (1 : ℝ)]

/-- Optimal canonical cone-QP primal vector `x̃⋆ = [x⋆; t⋆] = [[2, 0]; [0, 1]]`. -/
noncomputable def nnlsWitnessXt : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
  nnlsPair nnlsWitnessX nnlsWitnessT
lemma nnlsWitnessXt_def : nnlsWitnessXt = nnlsPair nnlsWitnessX nnlsWitnessT := rfl

/-- Optimal canonical slack vector `s⋆ = ([0, 0], [2, 0]) ∈ {0}² × ℝ₊²`. -/
noncomputable def nnlsWitnessSlack :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 (0, nnlsWitnessX)

/-- Optimal conic dual multiplier `z⋆ = ([0, 2], [0, 2]) ∈ ℝ² × ℝ₊²` exhibiting strict
complementarity (`s⋆₂ = [2, 0]`, `z⋆₂ = [0, 2]`). -/
noncomputable def nnlsWitnessDual :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 (!₂[(0 : ℝ), (2 : ℝ)], !₂[(0 : ℝ), (2 : ℝ)])

/-- First coordinate of `nnlsWitnessX` is strictly positive (`x⋆₀ = 2 > 0`). -/
theorem nnlsWitnessX_zero_pos : 0 < nnlsWitnessX.ofLp 0 := by simp [nnlsWitnessX]

/-- Second coordinate of `nnlsWitnessX` lies on the active boundary (`x⋆₁ = 0`). -/
theorem nnlsWitnessX_one_eq_zero : nnlsWitnessX.ofLp 1 = 0 := rfl

/-- Explicit conic Karush–Kuhn–Tucker certification via `QuadraticConeProgram.isOptimal_of_kkt` that
`nnlsWitnessXt` is globally optimal for `nnlsProgram nnlsWitnessC nnlsWitnessD`. -/
theorem isOptimal_nnlsWitness_via_kkt :
    (nnlsProgram nnlsWitnessC nnlsWitnessD).IsOptimal
      (nnlsCanonCone (Fin 2) (Fin 2)) nnlsWitnessXt := by
  refine QuadraticConeProgram.isOptimal_of_kkt
    (posSemidef_nnlsCanonP (Fin 2) (Fin 2))
    (s := nnlsWitnessSlack) (z := nnlsWitnessDual) ?_ ?_ ?_ ?_
  · rw [isSlackFeasible_nnls_iff]
    refine ⟨rfl, ?_, ?_, fun j ↦ by fin_cases j <;> simp [nnlsWitnessXt_def, nnlsWitnessX]⟩
    · ext i
      simp only [nnlsWitnessXt_def, nnlsFst_nnlsPair, nnlsSnd_nnlsPair, WithLp.ofLp_sub,
        Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, nnlsWitnessC, Matrix.of_apply,
        nnlsWitnessX, nnlsWitnessT, nnlsWitnessD]
      fin_cases i <;> norm_num
    · ext j; fin_cases j <;> simp [nnlsWitnessSlack, nnlsWitnessXt_def]
  · rw [innerDual_nnlsCanonCone, ProperCone.mem_prodLp_iff, ProperCone.mem_nonnegOrthant_iff]
    exact ⟨trivial, fun j ↦ by fin_cases j <;> simp [nnlsWitnessDual]⟩
  · rw [nnlsProgram_P, nnlsProgram_q, nnlsProgram_A, adjoint_nnlsCanonOp_apply]
    ext (j | i)
    · simp only [WithLp.ofLp_add, WithLp.ofLp_zero, Pi.add_apply, Pi.zero_apply, nnlsCanonP_def,
        nnlsCanonQ_def, nnlsPair_inl, WithLp.ofLp_sub, Pi.sub_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.transpose_apply, nnlsWitnessC,
        Matrix.of_apply, nnlsWitnessXt_def, nnlsWitnessDual]
      fin_cases j <;> norm_num
    · simp only [WithLp.ofLp_add, WithLp.ofLp_zero, Pi.add_apply, Pi.zero_apply, nnlsCanonP_def,
        nnlsCanonQ_def, nnlsPair_inr, WithLp.ofLp_neg, Pi.neg_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, nnlsWitnessXt_def, nnlsPair_inr, nnlsWitnessT, nnlsWitnessDual]
      fin_cases i <;> norm_num
  · rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
    simp [nnlsWitnessSlack, nnlsWitnessDual, nnlsWitnessX, Fin.sum_univ_two]

/-- `nnlsWitnessXt` is the unique canonical optimal solution of
`nnlsProgram nnlsWitnessC nnlsWitnessD`. -/
theorem eq_nnlsWitnessXt_of_isOptimal {xt : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)}
    (hxt : (nnlsProgram nnlsWitnessC nnlsWitnessD).IsOptimal
      (nnlsCanonCone (Fin 2) (Fin 2)) xt) :
    xt = nnlsWitnessXt := by
  obtain ⟨xt₀, _, huniq⟩ :=
    existsUnique_isOptimal_nnlsProgram_of_injective injective_mulVecLin_nnlsWitnessC nnlsWitnessD
  exact (huniq xt hxt).trans (huniq nnlsWitnessXt isOptimal_nnlsWitness_via_kkt).symm

/-- Recovery via `nnlsCanonicalizer` certifies that `nnlsWitnessX = [2, 0]` is feasible, globally
minimizes `nnlsObj nnlsWitnessC nnlsWitnessD` over `nnlsFeasibleSet (Fin 2)`, and achieves optimal
squared error `1`. -/
theorem nnlsWitnessX_mem_and_isMinOn :
    nnlsWitnessX ∈ nnlsFeasibleSet (Fin 2) ∧
      IsMinOn (nnlsObj nnlsWitnessC nnlsWitnessD) (nnlsFeasibleSet (Fin 2)) nnlsWitnessX ∧
      nnlsObj nnlsWitnessC nnlsWitnessD nnlsWitnessX = 1 := by
  obtain ⟨hmem, hmin, hval⟩ :=
    nnlsCanonicalizer_extract_mem_and_isMinOn isOptimal_nnlsWitness_via_kkt
  simp only [nnlsCanonicalizer_extract_apply, nnlsWitnessXt_def, nnlsFst_nnlsPair] at hmem hmin hval
  refine ⟨hmem, hmin, hval.trans ?_⟩
  rw [evalObj_nnlsProgram_eq, nnlsSnd_nnlsPair, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [nnlsWitnessT, Fin.sum_univ_two]

end AttainmentUniquenessAndKKT

end Optimization

end Papers.arxiv_2609_13875
