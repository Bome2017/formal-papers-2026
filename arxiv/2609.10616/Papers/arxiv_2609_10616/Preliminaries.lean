module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Dbeibia, "A note on the Browder
   S-spectrum of a bounded quaternionic operator", arXiv:2609.10616,
   https://arxiv.org/abs/2609.10616. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Quaternion.AxialSphere
public import PaperLib.Analysis.Quaternion.SSpectrum
public import PaperLib.Analysis.Quaternion.SliceComplexification
public import PaperLib.Analysis.Quaternion.Fredholm
public import PaperLib.Analysis.Quaternion.RieszProjection
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Preliminaries and Notation for the Browder $S$-Spectrum

This module sets up the operator classes, spectral sets, background properties **(R1)**–**(R8)**,
real-sphere remarks (`rem:reel`), and perturbation identities (`rem:pert`) from Section 2 of
Mohamed Ali Dbeibia, *"A note on the Browder S-spectrum of a bounded quaternionic operator"*
(`arXiv:2609.10616`).

## Main declarations

- `Papers.arxiv_2609_10616.Bo`, `Boo`, `F`, `W`, `G`, `Br`, `CA`: bounded compact, finite-rank,
  Fredholm, Weyl, invertible, Browder, and commuting compact operator sets on `V →L[ℍᵐᵒᵖ] V`.
- `Papers.arxiv_2609_10616.sS`, `rS`, `sigb`, `sd`: the $S$-spectrum, $S$-resolvent set, Browder
  $S$-spectrum, and $S$-eigenvalues of finite type.
- `Papers.arxiv_2609_10616.sQuadraticPoly`, `aeval_sQuadraticPoly`,
  `commute_sQuadraticPencil_of_commute`: real polynomial interpretation of $Q_q(A)$.
- `Papers.arxiv_2609_10616.R1_riesz_splitting`,
  `Papers.arxiv_2609_10616.R1_riesz_splitting_of_mem_Br` through
  `Papers.arxiv_2609_10616.R8_mem_sd_iff_sQuadraticPencil_mem_W`: background properties
  **(R1)**–**(R8)** in the paper's notation.
- `Papers.arxiv_2609_10616.degenerate_sphere_real`, `R5_real_singleton`, `R7_real_singleton`,
  `R8_real_singleton`: degenerate real-sphere specialization (`rem:reel`).
- `Papers.arxiv_2609_10616.perturbation_identity`,
  `Papers.arxiv_2609_10616.perturbation_identity_idempotent`:
  perturbation identities (`rem:pert`).

## Source correspondence

- `Arxiv_paper.tex`:
  - Operator classes and spectral sets (lines 99–121)
  - Properties **(R1)**–**(R8)** (lines 125–156)
  -  (lines 157–159)
  -  and  (lines 163–169).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Submodule Module.End Polynomial
open scoped Quaternion

namespace Papers.arxiv_2609_10616

/-! ### 1. Operator classes and spectral sets -/

section OperatorSets

section AlgebraicOperatorSets

variable (V : Type*) [NormedAddCommGroup V] [Module ℍᵐᵒᵖ V]

/-- The set $\mathcal{B}_0(V)$ of bounded compact right $\mathbb{H}$-linear operators on $V$. -/
def Bo : Set (V →L[ℍᵐᵒᵖ] V) := {K | IsCompactOperator K}

/-- Definitional unfolding of `Bo`. -/
theorem Bo_def : Bo V = {K : V →L[ℍᵐᵒᵖ] V | IsCompactOperator K} := rfl

/-- Membership in $\mathcal{B}_0(V)$. -/
@[simp]
theorem mem_Bo_iff {K : V →L[ℍᵐᵒᵖ] V} : K ∈ Bo V ↔ IsCompactOperator K := Iff.rfl

/-- The set $\mathcal{B}_{00}(V)$ of bounded finite-rank right $\mathbb{H}$-linear operators on
$V$. -/
def Boo : Set (V →L[ℍᵐᵒᵖ] V) := {K | LinearMap.HasFiniteRange (K : V →ₗ[ℍᵐᵒᵖ] V)}

/-- Definitional unfolding of `Boo`. -/
theorem Boo_def : Boo V = {K : V →L[ℍᵐᵒᵖ] V | LinearMap.HasFiniteRange (K : V →ₗ[ℍᵐᵒᵖ] V)} := rfl

/-- Membership in $\mathcal{B}_{00}(V)$. -/
@[simp]
theorem mem_Boo_iff {K : V →L[ℍᵐᵒᵖ] V} :
    K ∈ Boo V ↔ LinearMap.HasFiniteRange (K : V →ₗ[ℍᵐᵒᵖ] V) := Iff.rfl

/-- The set $\mathcal{F}(V)$ of bounded Fredholm right $\mathbb{H}$-linear operators on $V$. -/
def F : Set (V →L[ℍᵐᵒᵖ] V) := {B | (B : V →ₗ[ℍᵐᵒᵖ] V).IsFredholmLinearMap}

/-- Definitional unfolding of `F`. -/
theorem F_def : F V = {B : V →L[ℍᵐᵒᵖ] V | (B : V →ₗ[ℍᵐᵒᵖ] V).IsFredholmLinearMap} := rfl

/-- Membership in $\mathcal{F}(V)$. -/
@[simp]
theorem mem_F_iff {B : V →L[ℍᵐᵒᵖ] V} :
    B ∈ F V ↔ (B : V →ₗ[ℍᵐᵒᵖ] V).IsFredholmLinearMap := Iff.rfl

/-- The set $\mathcal{W}(V)$ of bounded Weyl right $\mathbb{H}$-linear operators on $V$. -/
def W : Set (V →L[ℍᵐᵒᵖ] V) := {B | (B : V →ₗ[ℍᵐᵒᵖ] V).IsWeylLinearMap}

/-- Definitional unfolding of `W`. -/
theorem W_def : W V = {B : V →L[ℍᵐᵒᵖ] V | (B : V →ₗ[ℍᵐᵒᵖ] V).IsWeylLinearMap} := rfl

/-- Membership in $\mathcal{W}(V)$: Fredholm of index $0$. -/
@[simp]
theorem mem_W_iff {B : V →L[ℍᵐᵒᵖ] V} :
    B ∈ W V ↔ (B : V →ₗ[ℍᵐᵒᵖ] V).IsWeylLinearMap := Iff.rfl

/-- Characterization of $\mathcal{W}(V) = \{B \in \mathcal{F}(V) : \mathrm{ind}(B) = 0\}$. -/
theorem mem_W_iff_mem_F_and_index_eq_zero {B : V →L[ℍᵐᵒᵖ] V} :
    B ∈ W V ↔ B ∈ F V ∧ (B : V →ₗ[ℍᵐᵒᵖ] V).index = 0 :=
  LinearMap.isWeylLinearMap_iff _

/-- The set $\mathcal{G}(V)$ of invertible bounded right $\mathbb{H}$-linear operators on $V$. -/
def G : Set (V →L[ℍᵐᵒᵖ] V) := {B | IsUnit B}

/-- Definitional unfolding of `G`. -/
theorem G_def : G V = {B : V →L[ℍᵐᵒᵖ] V | IsUnit B} := rfl

/-- Membership in $\mathcal{G}(V)$. -/
@[simp]
theorem mem_G_iff {B : V →L[ℍᵐᵒᵖ] V} : B ∈ G V ↔ IsUnit B := Iff.rfl

/-- The set $\mathfrak{Br}(V)$ of bounded Browder right $\mathbb{H}$-linear operators on $V$. -/
def Br : Set (V →L[ℍᵐᵒᵖ] V) := {B | (B : Module.End ℍᵐᵒᵖ V).IsBrowderLinearMap}

/-- Definitional unfolding of `Br`. -/
theorem Br_def : Br V = {B : V →L[ℍᵐᵒᵖ] V | (B : Module.End ℍᵐᵒᵖ V).IsBrowderLinearMap} := rfl

/-- Membership in $\mathfrak{Br}(V)$: Fredholm with finite ascent and finite descent. -/
@[simp]
theorem mem_Br_iff {B : V →L[ℍᵐᵒᵖ] V} :
    B ∈ Br V ↔ (B : Module.End ℍᵐᵒᵖ V).IsBrowderLinearMap := Iff.rfl

/-- Unfolded characterization of $\mathfrak{Br}(V)$ as Fredholmness with finite ascent and
descent. -/
theorem mem_Br_iff_mem_F_and_ascent_descent {B : V →L[ℍᵐᵒᵖ] V} :
    B ∈ Br V ↔ B ∈ F V ∧ HasFiniteAscent (B : Module.End ℍᵐᵒᵖ V) ∧
      HasFiniteDescent (B : Module.End ℍᵐᵒᵖ V) :=
  LinearMap.isBrowderLinearMap_iff _

variable {V}

/-- The set $\mathcal{C}_A = \{K \in \mathcal{B}_0(V) : AK = KA\}$ of compact operators commuting
with $A$. -/
def CA (A : V →L[ℍᵐᵒᵖ] V) : Set (V →L[ℍᵐᵒᵖ] V) := {K | K ∈ Bo V ∧ Commute A K}

/-- Definitional unfolding of `CA`. -/
theorem CA_def (A : V →L[ℍᵐᵒᵖ] V) :
    CA A = {K : V →L[ℍᵐᵒᵖ] V | K ∈ Bo V ∧ Commute A K} := rfl

/-- Membership in $\mathcal{C}_A$. -/
@[simp]
theorem mem_CA_iff {A K : V →L[ℍᵐᵒᵖ] V} : K ∈ CA A ↔ K ∈ Bo V ∧ Commute A K := Iff.rfl

end AlgebraicOperatorSets

section SpectralSets

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Module ℍᵐᵒᵖ V]
  [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- The $S$-spectrum $\sigma_S(A)$ of $A \in \mathcal{B}(V)$. -/
def sS (A : V →L[ℍᵐᵒᵖ] V) : Set ℍ := Quaternion.sSpectrum (V →L[ℍᵐᵒᵖ] V) A

/-- Definitional unfolding of `sS`. -/
theorem sS_def (A : V →L[ℍᵐᵒᵖ] V) : sS A = Quaternion.sSpectrum (V →L[ℍᵐᵒᵖ] V) A := rfl

/-- Membership in $\sigma_S(A)$. -/
@[simp]
theorem mem_sS_iff {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ} :
    q ∈ sS A ↔ ¬ IsUnit (Quaternion.sQuadraticPencil q A) :=
  Quaternion.mem_sSpectrum_iff

/-- The $S$-resolvent set $\rho_S(A)$ of $A \in \mathcal{B}(V)$. -/
def rS (A : V →L[ℍᵐᵒᵖ] V) : Set ℍ := Quaternion.sResolventSet (V →L[ℍᵐᵒᵖ] V) A

/-- Definitional unfolding of `rS`. -/
theorem rS_def (A : V →L[ℍᵐᵒᵖ] V) : rS A = Quaternion.sResolventSet (V →L[ℍᵐᵒᵖ] V) A := rfl

/-- Membership in $\rho_S(A)$. -/
@[simp]
theorem mem_rS_iff {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ} :
    q ∈ rS A ↔ IsUnit (Quaternion.sQuadraticPencil q A) :=
  Quaternion.mem_sResolventSet_iff

/-- Complement relation between $\rho_S(A)$ and $\sigma_S(A)$. -/
theorem compl_sS (A : V →L[ℍᵐᵒᵖ] V) : (sS A)ᶜ = rS A := Quaternion.compl_sSpectrum A

/-- Complement relation between $\sigma_S(A)$ and $\rho_S(A)$. -/
theorem compl_rS (A : V →L[ℍᵐᵒᵖ] V) : (rS A)ᶜ = sS A := Quaternion.compl_sResolventSet A

/-- The Browder $S$-spectrum
$\sigma_b^S(A) = \{q \in \mathbb{H} : Q_q(A) \notin \mathfrak{Br}(V)\}$. -/
def sigb (A : V →L[ℍᵐᵒᵖ] V) : Set ℍ := {q | Quaternion.sQuadraticPencil q A ∉ Br V}

/-- Definitional unfolding of `sigb`. -/
theorem sigb_def (A : V →L[ℍᵐᵒᵖ] V) :
    sigb A = {q : ℍ | Quaternion.sQuadraticPencil q A ∉ Br V} := rfl

/-- Membership in $\sigma_b^S(A)$. -/
@[simp]
theorem mem_sigb_iff {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ} :
    q ∈ sigb A ↔ Quaternion.sQuadraticPencil q A ∉ Br V := Iff.rfl

section SpectralFiniteType

variable [CompleteSpace V] [IsBoundedSMul ℍᵐᵒᵖ V]

/-- The set $\sigma_d^S(A)$ of $S$-eigenvalues of finite type of $A$: those $q \in \sigma_S(A)$
whose sphere $[q]$ is isolated in $\sigma_S(A)$ and whose Riesz projector $P_{[q]}$ has finite
rank. -/
def sd (A : V →L[ℍᵐᵒᵖ] V) : Set ℍ :=
  {q | Quaternion.IsIsolatedAxialSphere A q ∧ Quaternion.rieszSphereProjection A q ∈ Boo V}

/-- Definitional unfolding of `sd`. -/
theorem sd_def (A : V →L[ℍᵐᵒᵖ] V) :
    sd A = {q : ℍ | Quaternion.IsIsolatedAxialSphere A q ∧
      Quaternion.rieszSphereProjection A q ∈ Boo V} := rfl

/-- Membership in $\sigma_d^S(A)$. -/
@[simp]
theorem mem_sd_iff {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ} :
    q ∈ sd A ↔ Quaternion.IsIsolatedAxialSphere A q ∧
      Quaternion.rieszSphereProjection A q ∈ Boo V := Iff.rfl

end SpectralFiniteType

end SpectralSets

end OperatorSets

/-! ### 2. Real polynomial evaluation and ascent/descent equality -/

section PolynomialAndAscent

/-- The real quadratic polynomial $Q_q(x) = x^2 - 2\mathrm{Re}(q) x + |q|^2 \in \mathbb{R}[x]$. -/
noncomputable def sQuadraticPoly (q : ℍ) : ℝ[X] :=
  X ^ 2 - C (2 * q.re) * X + C (‖q‖ ^ 2)

/-- Definitional unfolding of `sQuadraticPoly`. -/
theorem sQuadraticPoly_def (q : ℍ) :
    sQuadraticPoly q = X ^ 2 - C (2 * q.re) * X + C (‖q‖ ^ 2) := rfl

/-- Evaluating `sQuadraticPoly q` at an element $A$ of a unital $\mathbb{R}$-algebra yields
$Q_q(A)$. -/
@[simp]
theorem aeval_sQuadraticPoly {R : Type*} [Ring R] [Algebra ℝ R] (q : ℍ) (A : R) :
    Polynomial.aeval A (sQuadraticPoly q) = Quaternion.sQuadraticPencil q A := by
  rw [sQuadraticPoly_def, Quaternion.sQuadraticPencil_def]
  simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, smul_pow, one_pow, smul_smul]

/-- Any operator commuting with $A$ also commutes with $Q_q(A)$. -/
theorem commute_sQuadraticPencil_of_commute {R : Type*} [Ring R] [Algebra ℝ R]
    {A K : R} (q : ℍ) (hcomm : Commute A K) :
    Commute (Quaternion.sQuadraticPencil q A) K := by
  rw [Quaternion.sQuadraticPencil_def]
  exact (((hcomm.pow_left 2).sub_left (hcomm.smul_left (2 * q.re))).add_left
    ((Commute.one_left K).smul_left (‖q‖ ^ 2)))

/-- For any Browder operator $B \in \mathfrak{Br}(V)$, its ascent and descent coincide. -/
theorem ascent_eq_descent_of_mem_Br {V : Type*} [NormedAddCommGroup V] [Module ℍᵐᵒᵖ V]
    {B : V →L[ℍᵐᵒᵖ] V} (hB : B ∈ Br V) :
    Module.End.ascent (B : Module.End ℍᵐᵒᵖ V) = Module.End.descent (B : Module.End ℍᵐᵒᵖ V) :=
  Module.End.ascent_eq_descent hB.2.1 hB.2.2

end PolynomialAndAscent

/-! ### 3. Background properties (R1)–(R8) -/

section BackgroundProperties

section AlgebraicProps

variable {V : Type*} [NormedAddCommGroup V] [Module ℍᵐᵒᵖ V]

/-- **(R2)** (part 4a): a product of Fredholm operators is Fredholm. -/
theorem R2_mul_mem_F {A B : V →L[ℍᵐᵒᵖ] V} (hA : A ∈ F V) (hB : B ∈ F V) : A * B ∈ F V :=
  Quaternion.isFredholmLinearMap_mul hA hB

/-- **(R2)** (part 4b): the Fredholm index is additive on products. -/
theorem R2_index_mul {A B : V →L[ℍᵐᵒᵖ] V} (hA : A ∈ F V) (hB : B ∈ F V) :
    (A * B).index = A.index + B.index :=
  Quaternion.index_mul_clm hA hB

/-- **(R2)** (part 6a): every natural power of a Fredholm operator is Fredholm. -/
theorem R2_pow_mem_F {A : V →L[ℍᵐᵒᵖ] V} (hA : A ∈ F V) (n : ℕ) : A ^ n ∈ F V :=
  Quaternion.isFredholmLinearMap_pow hA n

/-- **(R2)** (part 6b): $\mathrm{ind}(A^n) = n \cdot \mathrm{ind}(A)$ for Fredholm $A$. -/
theorem R2_index_pow {A : V →L[ℍᵐᵒᵖ] V} (hA : A ∈ F V) (n : ℕ) :
    (A ^ n).index = n * A.index :=
  Quaternion.index_pow_clm hA n

/-- **(R3)** (middle inclusion): $\mathfrak{Br}(V) \subseteq \mathcal{W}(V)$. -/
theorem R3_Br_subset_W : Br V ⊆ W V := fun _ hB ↦
  Quaternion.isWeylLinearMap_of_isBrowderLinearMap hB

/-- **(R3)** (right inclusion): $\mathcal{W}(V) \subseteq \mathcal{F}(V)$. -/
theorem R3_W_subset_F : W V ⊆ F V := fun _ hB ↦
  Quaternion.isFredholmLinearMap_of_isWeylLinearMap hB

/-- **(R1)**: if $\mathrm{asc}(B) = \mathrm{dsc}(B) = m < \infty$, then
$V = \mathrm{ran}(B^m) \oplus \ker(B^m)$ is an algebraic direct sum into $B$-invariant
subspaces. -/
theorem R1_riesz_splitting {B : V →L[ℍᵐᵒᵖ] V} {m : ℕ}
    (hasc : Module.End.ascent (B : Module.End ℍᵐᵒᵖ V) = m)
    (hdsc : Module.End.descent (B : Module.End ℍᵐᵒᵖ V) = m) :
    IsCompl (LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m))
      (LinearMap.ker ((B : Module.End ℍᵐᵒᵖ V) ^ m)) ∧
      (∀ x ∈ LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m),
        B x ∈ LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m)) ∧
      (∀ x ∈ LinearMap.ker ((B : Module.End ℍᵐᵒᵖ V) ^ m),
        B x ∈ LinearMap.ker ((B : Module.End ℍᵐᵒᵖ V) ^ m)) := by
  have hap : HasAscentAt (B : Module.End ℍᵐᵒᵖ V) m := (ascent_le_natCast_iff _ m).mp hasc.le
  have hdp : HasDescentAt (B : Module.End ℍᵐᵒᵖ V) m := (descent_le_natCast_iff _ m).mp hdsc.le
  refine ⟨(Module.End.isCompl_ker_pow_range_pow_of_hasAscentAt_of_hasDescentAt hap hdp).symm,
    ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨B y, ?_⟩
    have hc : (B : Module.End ℍᵐᵒᵖ V) * (B : Module.End ℍᵐᵒᵖ V) ^ m =
        (B : Module.End ℍᵐᵒᵖ V) ^ m * (B : Module.End ℍᵐᵒᵖ V) :=
      (pow_succ' _ _).symm.trans (pow_succ _ _)
    exact (LinearMap.congr_fun hc y).symm
  · intro x hx
    change ((B : Module.End ℍᵐᵒᵖ V) ^ m) (B x) = 0
    have hc : (B : Module.End ℍᵐᵒᵖ V) ^ m * (B : Module.End ℍᵐᵒᵖ V) =
        (B : Module.End ℍᵐᵒᵖ V) * (B : Module.End ℍᵐᵒᵖ V) ^ m :=
      (pow_succ _ _).symm.trans (pow_succ' _ _)
    have hx' : ((B : Module.End ℍᵐᵒᵖ V) ^ m) x = 0 := hx
    change ((B : Module.End ℍᵐᵒᵖ V) ^ m * (B : Module.End ℍᵐᵒᵖ V)) x = 0
    rw [hc]
    change B (((B : Module.End ℍᵐᵒᵖ V) ^ m) x) = 0
    rw [hx', B.map_zero]

end AlgebraicProps

section RealNormedProps

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Module ℍᵐᵒᵖ V]
  [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- **(R2)** (part 1): every finite-rank operator is compact. -/
theorem R2_Boo_subset_Bo : Boo V ⊆ Bo V := fun _ hK ↦
  Quaternion.isCompactOperator_of_hasFiniteRange_clm hK

/-- **(R4)** (zero-space case): on a subsingleton space, $\sigma_S(A) = \emptyset$. -/
theorem R4_sS_eq_empty_of_subsingleton [Subsingleton V] (A : V →L[ℍᵐᵒᵖ] V) : sS A = ∅ := by
  rw [sS_def]
  exact Quaternion.sSpectrum_eq_empty_of_subsingleton A

/-- **(R4)** (axial symmetry): $\sigma_S(A)$ is axially symmetric for every $A \in \mathcal{B}(V)$.
-/
theorem R4_isAxiallySymmetric_sS (A : V →L[ℍᵐᵒᵖ] V) : Quaternion.IsAxiallySymmetric (sS A) := by
  rw [sS_def]
  exact Quaternion.isAxiallySymmetric_sSpectrum A

end RealNormedProps

section Banach

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [Module ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- **(R1) (Browder topological splitting)**: if $B \in \mathfrak{Br}(V)$ with
$m = \mathrm{asc}(B) = \mathrm{dsc}(B) < \infty$, then $\mathrm{ran}(B^m)$ and $\ker(B^m)$
are closed complementary $B$-invariant subspaces admitting a real topological splitting. -/
theorem R1_riesz_splitting_of_mem_Br {B : V →L[ℍᵐᵒᵖ] V} (hB : B ∈ Br V) :
    let m := (Module.End.ascent (B : Module.End ℍᵐᵒᵖ V)).toNat
    IsCompl (LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m))
      (LinearMap.ker ((B : Module.End ℍᵐᵒᵖ V) ^ m)) ∧
      IsClosed (LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m) : Set V) ∧
      IsClosed (LinearMap.ker ((B : Module.End ℍᵐᵒᵖ V) ^ m) : Set V) ∧
      (LinearMap.range (((B.restrictScalars ℝ : V →ₗ[ℝ] V)) ^ m)).IsTopCompl
        (LinearMap.ker (((B.restrictScalars ℝ : V →ₗ[ℝ] V)) ^ m)) ∧
      (∀ x ∈ LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m),
        B x ∈ LinearMap.range ((B : Module.End ℍᵐᵒᵖ V) ^ m)) ∧
      (∀ x ∈ LinearMap.ker ((B : Module.End ℍᵐᵒᵖ V) ^ m),
        B x ∈ LinearMap.ker ((B : Module.End ℍᵐᵒᵖ V) ^ m)) := by
  intro m
  have ha_lt : Module.End.ascent (B : Module.End ℍᵐᵒᵖ V) < ⊤ :=
    (ascent_lt_top_iff _).mpr hB.2.1
  have ha_eq : Module.End.ascent (B : Module.End ℍᵐᵒᵖ V) = m :=
    (ENat.natCast_toNat ha_lt.ne).symm
  have hd_eq : Module.End.descent (B : Module.End ℍᵐᵒᵖ V) = m :=
    (ascent_eq_descent_of_mem_Br hB).symm.trans ha_eq
  have h1 := R1_riesz_splitting ha_eq hd_eq
  have h2 := Quaternion.isTopCompl_range_ker_pow_of_isBrowderLinearMap hB
  exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, h1.2.1, h1.2.2⟩

/-- **(R2)** (part 2): every Fredholm operator has closed range. -/
theorem R2_isClosed_range_of_mem_F {B : V →L[ℍᵐᵒᵖ] V} (hB : B ∈ F V) :
    IsClosed (LinearMap.range (B : V →ₗ[ℍᵐᵒᵖ] V) : Set V) :=
  Quaternion.isClosed_range_of_isFredholmLinearMap hB

/-- **(R2)** (part 3): if $A$ is invertible and $K$ is compact, then $A + K$ is Fredholm. -/
theorem R2_add_mem_F_of_isUnit_of_mem_Bo {A K : V →L[ℍᵐᵒᵖ] V} (hA : A ∈ G V) (hK : K ∈ Bo V) :
    A + K ∈ F V :=
  Quaternion.isFredholmLinearMap_add_of_isCompactOperator
    (Quaternion.isFredholmLinearMap_of_isWeylLinearMap
      (Quaternion.isWeylLinearMap_of_isBrowderLinearMap
        (Quaternion.isBrowderLinearMap_of_isUnit hA)))
    hK

/-- **(R2)** (part 5a): Fredholmness is stable under compact perturbation. -/
theorem R2_add_mem_F_of_mem_Bo {A K : V →L[ℍᵐᵒᵖ] V} (hA : A ∈ F V) (hK : K ∈ Bo V) :
    A + K ∈ F V :=
  Quaternion.isFredholmLinearMap_add_of_isCompactOperator hA hK

/-- **(R2)** (part 5b): the Fredholm index is stable under compact perturbation. -/
theorem R2_index_add_of_mem_Bo {A K : V →L[ℍᵐᵒᵖ] V} (hA : A ∈ F V) (hK : K ∈ Bo V) :
    (A + K).index = A.index :=
  Quaternion.index_add_of_isCompactOperator hA hK

/-- **(R2)** (Weyl stability): the Weyl property is stable under compact perturbation. -/
theorem R2_add_mem_W_of_mem_Bo {A K : V →L[ℍᵐᵒᵖ] V} (hA : A ∈ W V) (hK : K ∈ Bo V) :
    A + K ∈ W V :=
  Quaternion.isWeylLinearMap_add_of_isCompactOperator hA hK

/-- **(R3)** (left inclusion): $\mathcal{G}(V) \subseteq \mathfrak{Br}(V)$. -/
theorem R3_G_subset_Br : G V ⊆ Br V := fun _ hA ↦
  Quaternion.isBrowderLinearMap_of_isUnit hA

/-- **(R4)** (closedness): $\sigma_S(A)$ is closed in $\mathbb{H}$. -/
theorem R4_isClosed_sS (A : V →L[ℍᵐᵒᵖ] V) : IsClosed (sS A) := by
  rw [sS_def]
  exact Quaternion.isClosed_sSpectrum_clm A

omit [CompleteSpace V] in
/-- **(R6)**: for every bounded idempotent $P \in \mathcal{B}(V)$ commuting with $A$,
$\sigma_S(A) = \sigma_S(A|_{\mathrm{ran}\,P}) \cup \sigma_S(A|_{\ker P})$. -/
theorem R6_spectral_splitting (A P : V →L[ℍᵐᵒᵖ] V) (hP : P * P = P) (hcomm : Commute P A) :
    let M := LinearMap.range (P : V →ₗ[ℍᵐᵒᵖ] V)
    let N := LinearMap.ker (P : V →ₗ[ℍᵐᵒᵖ] V)
    let hM : ∀ x ∈ M, A x ∈ M := by
      rintro x ⟨y, rfl⟩
      exact ⟨A y, (DFunLike.congr_fun hcomm.eq.symm y).symm⟩
    let hN : ∀ x ∈ N, A x ∈ N := by
      intro x hx
      change P (A x) = 0
      have hc : P (A x) = A (P x) := DFunLike.congr_fun hcomm.eq x
      rw [hc, show P x = 0 from hx, A.map_zero]
    sS A = Quaternion.sSpectrum (M →L[ℍᵐᵒᵖ] M) (Quaternion.restrictCLM A hM) ∪
      Quaternion.sSpectrum (N →L[ℍᵐᵒᵖ] N) (Quaternion.restrictCLM A hN) := by
  rw [sS_def]
  exact Quaternion.sSpectrum_eq_union_of_isIdempotentElem_commute A P hP hcomm

end Banach

section BoundedSMulBanach

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- **(R4)** (nonemptiness and compactness): on a nonzero right quaternionic Banach space,
$\sigma_S(A)$ is nonempty and compact. -/
theorem R4_sS_nonempty_compact [Nontrivial V] (A : V →L[ℍᵐᵒᵖ] V) :
    (sS A).Nonempty ∧ IsCompact (sS A) := by
  rw [sS_def]
  exact ⟨Quaternion.sSpectrum_nonempty_clm A, Quaternion.isCompact_sSpectrum_clm A⟩

/-- **(R5)**: if $[q]$ is an isolated sphere of $\sigma_S(A)$, then $P_{[q]}$ is a nonzero
bounded idempotent commuting with $A$, and its range and kernel are closed and $A$-invariant. -/
theorem R5_riesz_projection {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ}
    (hq : Quaternion.IsIsolatedAxialSphere A q) :
    let P := Quaternion.rieszSphereProjection A q
    P * P = P ∧ Commute P A ∧ P ≠ 0 ∧
      IsClosed (LinearMap.range (P : V →ₗ[ℍᵐᵒᵖ] V) : Set V) ∧
      IsClosed (LinearMap.ker (P : V →ₗ[ℍᵐᵒᵖ] V) : Set V) ∧
      (∀ x ∈ LinearMap.range (P : V →ₗ[ℍᵐᵒᵖ] V), A x ∈ LinearMap.range (P : V →ₗ[ℍᵐᵒᵖ] V)) ∧
      (∀ x ∈ LinearMap.ker (P : V →ₗ[ℍᵐᵒᵖ] V), A x ∈ LinearMap.ker (P : V →ₗ[ℍᵐᵒᵖ] V)) :=
  ⟨Quaternion.rieszSphereProjection_mul_self hq,
    Quaternion.commute_rieszSphereProjection hq,
    Quaternion.rieszSphereProjection_ne_zero hq,
    Quaternion.isClosed_range_rieszSphereProjection hq,
    Quaternion.isClosed_ker_rieszSphereProjection A q,
    Quaternion.range_rieszSphereProjection_invariant hq,
    Quaternion.ker_rieszSphereProjection_invariant hq⟩

/-- **(R7)**: if $[q]$ is an isolated sphere of $\sigma_S(A)$, then
$Q_q(A) + [2A + (1 - 2\mathrm{Re}(q))\mathrm{id}]P_{[q]}$ is invertible. -/
theorem R7_riesz_invertibility {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ}
    (hq : Quaternion.IsIsolatedAxialSphere A q) :
    Quaternion.sQuadraticPencil q A +
      ((2 : ℝ) • A + (1 - 2 * q.re) • (1 : V →L[ℍᵐᵒᵖ] V)) *
        Quaternion.rieszSphereProjection A q ∈ G V :=
  Quaternion.isUnit_sQuadraticPencil_add_correction_rieszSphereProjection hq

/-- **(R8)**: if $[q]$ is an isolated sphere of $\sigma_S(A)$, then $q \in \sigma_d^S(A)$ if and
only if $Q_q(A) \in \mathcal{W}(V)$. -/
theorem R8_mem_sd_iff_sQuadraticPencil_mem_W {A : V →L[ℍᵐᵒᵖ] V} {q : ℍ}
    (hq : Quaternion.IsIsolatedAxialSphere A q) :
    q ∈ sd A ↔ Quaternion.sQuadraticPencil q A ∈ W V := by
  rw [mem_sd_iff, mem_Boo_iff, mem_W_iff,
    Quaternion.hasFiniteRange_rieszSphereProjection_iff_isWeylLinearMap hq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hq, h⟩⟩

end BoundedSMulBanach

end BackgroundProperties

/-! ### 4. Degenerate sphere remark (`rem:reel`) and perturbation identity (`rem:pert`) -/

section Remarks

/-- **Remark (`rem:reel`, degenerate sphere case)**: for real $q \in \mathbb{R}$, the axial sphere
$[(q : \mathbb{H})]$ reduces to the singleton $\{(q : \mathbb{H})\}$, and the scalar expression
$1 - 2\mathrm{Re}(q) + 2q$ equals $1$. -/
theorem degenerate_sphere_real (r : ℝ) :
    Quaternion.sAxialSphere (r : ℍ) = {(r : ℍ)} ∧
      (1 : ℍ) - ((2 * (r : ℍ).re : ℝ) : ℍ) + (2 : ℝ) • (r : ℍ) = 1 := by
  refine ⟨Quaternion.sAxialSphere_coe_real r, ?_⟩
  ext <;> simp

section RealSingleton

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [Module ℍᵐᵒᵖ V] [IsBoundedSMul ℍᵐᵒᵖ V] [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- **Remark (`rem:reel`, (R5) for real isolated points)**: if $r \in \mathbb{R}$ is an isolated
point of $\sigma_S(A)$, then $[(r : \mathbb{H})] = \{(r : \mathbb{H})\}$ is an isolated sphere and
all conclusions of **(R5)** hold verbatim. -/
theorem R5_real_singleton {A : V →L[ℍᵐᵒᵖ] V} {r : ℝ}
    (hr : (r : ℍ) ∈ sS A ∧ ∃ U : Set ℍ, IsOpen U ∧ U ∩ sS A = {(r : ℍ)}) :
    let P := Quaternion.rieszSphereProjection A (r : ℍ)
    P * P = P ∧ Commute P A ∧ P ≠ 0 ∧
      IsClosed (LinearMap.range (P : V →ₗ[ℍᵐᵒᵖ] V) : Set V) ∧
      IsClosed (LinearMap.ker (P : V →ₗ[ℍᵐᵒᵖ] V) : Set V) ∧
      (∀ x ∈ LinearMap.range (P : V →ₗ[ℍᵐᵒᵖ] V), A x ∈ LinearMap.range (P : V →ₗ[ℍᵐᵒᵖ] V)) ∧
      (∀ x ∈ LinearMap.ker (P : V →ₗ[ℍᵐᵒᵖ] V), A x ∈ LinearMap.ker (P : V →ₗ[ℍᵐᵒᵖ] V)) := by
  have hiso : Quaternion.IsIsolatedAxialSphere A (r : ℍ) := by
    rw [Quaternion.isIsolatedAxialSphere_iff, Quaternion.sAxialSphere_coe_real, ← sS_def]
    exact hr
  exact R5_riesz_projection hiso

/-- **Remark (`rem:reel`, (R7) for real isolated points)**: if $r \in \mathbb{R}$ is an isolated
point of $\sigma_S(A)$, then **(R7)** applies to $P_{\{r\}}$. -/
theorem R7_real_singleton {A : V →L[ℍᵐᵒᵖ] V} {r : ℝ}
    (hr : (r : ℍ) ∈ sS A ∧ ∃ U : Set ℍ, IsOpen U ∧ U ∩ sS A = {(r : ℍ)}) :
    Quaternion.sQuadraticPencil (r : ℍ) A +
      ((2 : ℝ) • A + (1 - 2 * r) • (1 : V →L[ℍᵐᵒᵖ] V)) *
        Quaternion.rieszSphereProjection A (r : ℍ) ∈ G V := by
  have hiso : Quaternion.IsIsolatedAxialSphere A (r : ℍ) := by
    rw [Quaternion.isIsolatedAxialSphere_iff, Quaternion.sAxialSphere_coe_real, ← sS_def]
    exact hr
  simpa using R7_riesz_invertibility hiso

/-- **Remark (`rem:reel`, (R8) for real isolated points)**: if $r \in \mathbb{R}$ is an isolated
point of $\sigma_S(A)$, then $r \in \sigma_d^S(A) \iff Q_r(A) \in \mathcal{W}(V)$. -/
theorem R8_real_singleton {A : V →L[ℍᵐᵒᵖ] V} {r : ℝ}
    (hr : (r : ℍ) ∈ sS A ∧ ∃ U : Set ℍ, IsOpen U ∧ U ∩ sS A = {(r : ℍ)}) :
    (r : ℍ) ∈ sd A ↔ Quaternion.sQuadraticPencil (r : ℍ) A ∈ W V := by
  have hiso : Quaternion.IsIsolatedAxialSphere A (r : ℍ) := by
    rw [Quaternion.isIsolatedAxialSphere_iff, Quaternion.sAxialSphere_coe_real, ← sS_def]
    exact hr
  exact R8_mem_sd_iff_sQuadraticPencil_mem_W hiso

end RealSingleton

section PerturbationIdentity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Module ℍᵐᵒᵖ V]
  [IsScalarTower ℝ ℍᵐᵒᵖ V]

/-- **Remark (`rem:pert`, `eq:pert`)**: if $A, K \in \mathcal{B}(V)$ commute, then
$Q_q(A + K) = Q_q(A) + 2AK + K^2 - 2\mathrm{Re}(q)K$. -/
theorem perturbation_identity {A K : V →L[ℍᵐᵒᵖ] V} (hcomm : Commute A K) (q : ℍ) :
    Quaternion.sQuadraticPencil q (A + K) =
      Quaternion.sQuadraticPencil q A + ((2 : ℝ) • (A * K) + K ^ 2 - (2 * q.re) • K) :=
  Quaternion.sQuadraticPencil_add_of_commute q hcomm

/-- **Remark (`rem:pert`, projector specialization)**: if $A, K \in \mathcal{B}(V)$ commute and
$K^2 = K$, then $Q_q(A + K) = Q_q(A) + [2A + (1 - 2\mathrm{Re}(q))\mathrm{id}]K$. -/
theorem perturbation_identity_idempotent {A K : V →L[ℍᵐᵒᵖ] V} (hK : K * K = K)
    (hcomm : Commute A K) (q : ℍ) :
    Quaternion.sQuadraticPencil q (A + K) =
      Quaternion.sQuadraticPencil q A +
        ((2 : ℝ) • A + (1 - 2 * q.re) • (1 : V →L[ℍᵐᵒᵖ] V)) * K :=
  Quaternion.sQuadraticPencil_add_of_isIdempotentElem_commute q hK hcomm

end PerturbationIdentity

end Remarks

end Papers.arxiv_2609_10616
