module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayanava Dasgupta, Naqueeb Ahmad Warsi,
   Premanshu Chatterjee, "Uniqueness, Cramér-Rao Efficiency and Concentration Bounds for Quantum
   U-Statistics", arXiv:2609.08745 (v1), https://arxiv.org/abs/2609.08745. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08745.Concentration
public import Papers.arxiv_2609_08745.PolyKernel
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Born-Rule Tail Concentration and Closed-Form Bernstein Bound

Formalizes the finite-sample tail and Bernstein concentration bounds of Section V of
`arXiv:2609.08745v1` (lines 1771–1805 and 1875–1934) under standard Lean axioms:
1. **Born-rule eigenbasis measurement distribution (`Z_A`) and Quantum Markov bound**
   (lines 1771–1791): `bornEigenWeight`, `eigenBasisProj`, `bornTailProb`, inner-product and
   continuous-functional-calculus spectral-projector characterizations, basis-independent shift
   and negation equivariance, moment and MGF identities, and Quantum Chernoff/Markov bounds.
2. **Finite-sample rate function and tail concentration**
(`\label{col:upper_tail_concentration}`, lines 1783–1801): `finiteSampleRateObj`,
   `finiteSampleRateI`, Corollary 7 (`upper_tail_concentration`), and Corollary 8
   (`two_sided_concentration`).
3. **Closed-form Bernstein-type concentration bound** (`\label{cor:closed_form_conc}`,
   lines 1875–1931): rationalized quadratic critical point identity
   (`bernsteinCriticalPoint_eq_quadratic_root`) and Corollary 9 (`closed_form_bernstein_bound`).

Asymptotic large-deviation rates and the Moderate
Deviation Principle are proved in `ModerateDeviations.lean`.

## Source correspondence & errata

Source: `main.tex` (`arXiv:2609.08745v1`, Section V,
lines 1771–1805 and 1875–1934). Errata in this portion: none.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix
  Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2609_08745

/-! ### Born-Rule Eigenbasis Measurement Distribution (`Z_A`) and Spectral Identities -/

section BornMeasurement

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Born-rule probability weight `(Uᴴ ρ U)_{ii}` of outcome index `i : α` when measuring state `ρ`
in the orthonormal eigenbasis `U = hA.eigenvectorUnitary` of a Hermitian observable `A`. -/
def bornEigenWeight (ρ : Matrix α α ℂ) {A : Matrix α α ℂ} (hA : A.IsHermitian) (i : α) : ℝ :=
  RCLike.re (((hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ * ρ *
    (hA.eigenvectorUnitary : Matrix α α ℂ)) i i)

theorem bornEigenWeight_def (ρ : Matrix α α ℂ) {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    bornEigenWeight ρ hA = fun i ↦
      RCLike.re (((hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ * ρ *
        (hA.eigenvectorUnitary : Matrix α α ℂ)) i i) := by
  rfl

@[simp]
theorem bornEigenWeight_apply (ρ : Matrix α α ℂ) {A : Matrix α α ℂ} (hA : A.IsHermitian)
    (i : α) :
    bornEigenWeight ρ hA i =
      RCLike.re (((hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ * ρ *
        (hA.eigenvectorUnitary : Matrix α α ℂ)) i i) := by
  rfl

/-- Rank-one orthogonal projector `|u_i⟩⟨u_i| = U E_{ii} Uᴴ` onto the `i`-th basis eigenvector of
`hA.eigenvectorUnitary`. -/
def eigenBasisProj {A : Matrix α α ℂ} (hA : A.IsHermitian) (i : α) : Matrix α α ℂ :=
  (hA.eigenvectorUnitary : Matrix α α ℂ) * Matrix.single i i (1 : ℂ) *
    (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ

theorem eigenBasisProj_def {A : Matrix α α ℂ} (hA : A.IsHermitian) (i : α) :
    eigenBasisProj hA i =
      (hA.eigenvectorUnitary : Matrix α α ℂ) * Matrix.single i i (1 : ℂ) *
        (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
  rfl

private lemma trace_single_mul (M : Matrix α α ℂ) (i : α) :
    (Matrix.single i i (1 : ℂ) * M).trace = M i i := by
  rw [Matrix.trace, Finset.sum_eq_single i]
  · simp [Matrix.mul_apply, Matrix.single]
  · intro j _ hji
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.single, hji.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Trace-projector Born-rule characterization: `bornEigenWeight ρ hA i = Re Tr(ρ |u_i⟩⟨u_i|)`. -/
theorem bornEigenWeight_eq_re_trace_mul_eigenBasisProj (ρ : Matrix α α ℂ) {A : Matrix α α ℂ}
    (hA : A.IsHermitian) (i : α) :
    bornEigenWeight ρ hA i = RCLike.re (ρ * eigenBasisProj hA i).trace := by
  let U : Matrix α α ℂ := hA.eigenvectorUnitary
  have htr : (ρ * (U * Matrix.single i i (1 : ℂ) * Uᴴ)).trace =
      (Matrix.single i i (1 : ℂ) * (Uᴴ * ρ * U)).trace := by
    calc (ρ * (U * Matrix.single i i (1 : ℂ) * Uᴴ)).trace
        = ((ρ * (U * Matrix.single i i (1 : ℂ))) * Uᴴ).trace := by simp [Matrix.mul_assoc]
      _ = (Uᴴ * (ρ * (U * Matrix.single i i (1 : ℂ)))).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * ρ * U) * Matrix.single i i (1 : ℂ)).trace := by simp [Matrix.mul_assoc]
      _ = (Matrix.single i i (1 : ℂ) * (Uᴴ * ρ * U)).trace := Matrix.trace_mul_comm _ _
  rw [bornEigenWeight_apply, eigenBasisProj_def]
  change RCLike.re ((Uᴴ * ρ * U) i i) = RCLike.re (ρ * (U * Matrix.single i i (1 : ℂ) * Uᴴ)).trace
  rw [htr, trace_single_mul]

/-- Inner-product Born-rule characterization:
`bornEigenWeight ρ hA i = Re ⟪u_i, ρ u_i⟫_ℂ` in `EuclideanSpace ℂ α`. -/
theorem bornEigenWeight_eq_re_inner_eigenvectorBasis (ρ : Matrix α α ℂ) {A : Matrix α α ℂ}
    (hA : A.IsHermitian) (i : α) :
    bornEigenWeight ρ hA i =
      RCLike.re ⟪hA.eigenvectorBasis i, ρ.toEuclideanLin (hA.eigenvectorBasis i)⟫_ℂ := by
  rw [bornEigenWeight_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Matrix.toLpLin_apply, Matrix.mulVec, Finset.sum_mul, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- For positive semidefinite `ρ`, every Born eigenweight is nonnegative. -/
theorem bornEigenWeight_nonneg_of_posSemidef {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef)
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (i : α) :
    0 ≤ bornEigenWeight ρ hA i := by
  rw [bornEigenWeight_apply]
  have hpsd :
      ((hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ * ρ *
        (hA.eigenvectorUnitary : Matrix α α ℂ)).PosSemidef :=
    hρ.conjTranspose_mul_mul_same (hA.eigenvectorUnitary : Matrix α α ℂ)
  exact (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).1

/-- For a density matrix `ρ`, every Born eigenweight is nonnegative. -/
theorem bornEigenWeight_nonneg {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix)
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (i : α) :
    0 ≤ bornEigenWeight ρ hA i :=
  bornEigenWeight_nonneg_of_posSemidef hρ.posSemidef hA i

/-- **Master spectral expectation identity**: for any Hermitian matrix `A` and any `f : ℝ → ℝ`,
`Re Tr(ρ * cfc f A) = ∑ i, bornEigenWeight ρ hA i * f (hA.eigenvalues i)`. -/
theorem re_trace_mul_cfc_eq_sum_bornEigenWeight (ρ : Matrix α α ℂ) {A : Matrix α α ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    RCLike.re (ρ * cfc f A).trace =
      ∑ i : α, bornEigenWeight ρ hA i * f (hA.eigenvalues i) := by
  let U : Matrix α α ℂ := hA.eigenvectorUnitary
  let D : Matrix α α ℂ := Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues)
  have hcfc : cfc f A = U * D * Uᴴ := by
    simpa [U, D, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose] using hA.cfc_eq (f := f)
  have htr : (ρ * (U * D * Uᴴ)).trace = (D * (Uᴴ * ρ * U)).trace := by
    calc (ρ * (U * D * Uᴴ)).trace
        = ((ρ * (U * D)) * Uᴴ).trace := by simp [Matrix.mul_assoc]
      _ = (Uᴴ * (ρ * (U * D))).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * ρ * U) * D).trace := by simp [Matrix.mul_assoc]
      _ = (D * (Uᴴ * ρ * U)).trace := Matrix.trace_mul_comm _ _
  rw [hcfc, htr, Matrix.trace]
  simp only [D, Matrix.diag_apply, Matrix.diagonal_mul, Function.comp_apply, map_sum,
    RCLike.re_eq_complex_re, bornEigenWeight_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (RCLike.ofReal (f (hA.eigenvalues i)) : ℂ) = ((f (hA.eigenvalues i) : ℝ) : ℂ) from rfl,
    Complex.re_ofReal_mul, mul_comm]

/-- Sum of Born eigenweights equals `Re Tr(ρ)`. -/
theorem sum_bornEigenWeight_eq_re_trace (ρ : Matrix α α ℂ) {A : Matrix α α ℂ}
    (hA : A.IsHermitian) :
    ∑ i : α, bornEigenWeight ρ hA i = RCLike.re ρ.trace := by
  have h := re_trace_mul_cfc_eq_sum_bornEigenWeight ρ hA (fun _ : ℝ ↦ (1 : ℝ))
  rw [cfc_const 1 A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, one_smul,
    Matrix.mul_one] at h
  simpa using h.symm

/-- For a density matrix `ρ`, the Born eigenweights form a probability distribution summing to `1`.
-/
theorem sum_bornEigenWeight_eq_one {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix)
    {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    ∑ i : α, bornEigenWeight ρ hA i = 1 := by
  rw [sum_bornEigenWeight_eq_re_trace ρ hA, hρ.re_trace]

/-- First-moment Born-rule identity: `∑ i, bornEigenWeight ρ hA i * λ_i = qExpect ρ A`. -/
theorem sum_bornEigenWeight_mul_eigenvalues (ρ : Matrix α α ℂ) {A : Matrix α α ℂ}
    (hA : A.IsHermitian) :
    ∑ i : α, bornEigenWeight ρ hA i * hA.eigenvalues i = qExpect ρ A := by
  have h := re_trace_mul_cfc_eq_sum_bornEigenWeight ρ hA (fun x : ℝ ↦ x)
  rw [cfc_id' ℝ A hA.isSelfAdjoint, Matrix.trace_mul_comm, ← qExpect_def] at h
  exact h.symm

private lemma cfc_comp_hermitian {A : Matrix α α ℂ} (hA : A.IsHermitian) (g f : ℝ → ℝ) :
    cfc g (cfc f A) = cfc (g ∘ f) A :=
  (cfc_comp' g f A ((A.finite_real_spectrum.image f).continuousOn g)
    (A.finite_real_spectrum.continuousOn f) hA.isSelfAdjoint).symm

/-- Moment-generating-function spectral identity:
`∑ i, bornEigenWeight ρ hA i * exp(t * λ_i) = Re Tr(ρ * exp(t • A))`. -/
theorem sum_bornEigenWeight_mul_exp (ρ : Matrix α α ℂ) {A : Matrix α α ℂ}
    (hA : A.IsHermitian) (t : ℝ) :
    ∑ i : α, bornEigenWeight ρ hA i * Real.exp (t * hA.eigenvalues i) =
      RCLike.re (ρ * NormedSpace.exp ((t : ℂ) • A)).trace := by
  have hsmul : (t : ℂ) • A = cfc (fun x : ℝ ↦ t * x) A := by
    have h1 := cfc_const_mul_id t A hA.isSelfAdjoint
    have h2 : t • A = (t : ℂ) • A := by ext; simp [Complex.real_smul]
    rw [← h2, ← h1]
  have htA : ((t : ℂ) • A).IsHermitian := by
    rw [show (t : ℂ) • A = t • A by ext; simp [Complex.real_smul]]
    exact hA.smul (IsSelfAdjoint.all t)
  have hexp : NormedSpace.exp ((t : ℂ) • A) = cfc (fun x : ℝ ↦ Real.exp (t * x)) A := by
    rw [← htA.cfc_exp, hsmul, cfc_comp_hermitian hA Real.exp (fun x : ℝ ↦ t * x)]
    rfl
  rw [hexp, re_trace_mul_cfc_eq_sum_bornEigenWeight ρ hA]

/-- Event probability `Pr(Z_A ∈ {x | P x})` under a global projective measurement of state `ρ` in
the eigenbasis of Hermitian observable `A` (lines 1771–1789). -/
def bornTailProb (ρ : Matrix α α ℂ) {A : Matrix α α ℂ} (hA : A.IsHermitian)
    (P : ℝ → Prop) : ℝ :=
  ∑ i : α, ({x : ℝ | P x}.indicator (fun _ ↦ bornEigenWeight ρ hA i) (hA.eigenvalues i))

theorem bornTailProb_def (ρ : Matrix α α ℂ) {A : Matrix α α ℂ} (hA : A.IsHermitian)
    (P : ℝ → Prop) :
    bornTailProb ρ hA P =
      ∑ i : α, ({x : ℝ | P x}.indicator (fun _ ↦ bornEigenWeight ρ hA i) (hA.eigenvalues i)) := by
  rfl

/-- Explicit `if ... then ... else` sum formula for `bornTailProb` whenever `P` is decidable. -/
theorem bornTailProb_eq_sum_ite (ρ : Matrix α α ℂ) {A : Matrix α α ℂ} (hA : A.IsHermitian)
    (P : ℝ → Prop) [DecidablePred P] :
    bornTailProb ρ hA P =
      ∑ i : α, if P (hA.eigenvalues i) then bornEigenWeight ρ hA i else 0 := by
  rw [bornTailProb_def]
  exact Finset.sum_congr rfl fun i _ ↦ Set.indicator_apply {x : ℝ | P x} _ (hA.eigenvalues i)

/-- **Basis-independent spectral-projector characterization** of `bornTailProb`:
`bornTailProb ρ hA P = Re Tr(ρ * cfc ({x | P x}.indicator 1) A)`. In particular, `bornTailProb`
depends only on the spectral subspace of `A` and is completely independent of any choice of
orthonormal eigenbasis on degenerate eigenspaces. -/
theorem bornTailProb_eq_re_trace_cfc_indicator (ρ : Matrix α α ℂ) {A : Matrix α α ℂ}
    (hA : A.IsHermitian) (P : ℝ → Prop) :
    bornTailProb ρ hA P = RCLike.re (ρ * cfc ({x : ℝ | P x}.indicator 1) A).trace := by
  classical
  rw [re_trace_mul_cfc_eq_sum_bornEigenWeight ρ hA ({x : ℝ | P x}.indicator 1),
    bornTailProb_eq_sum_ite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hP : P (hA.eigenvalues i) <;> simp [Set.indicator, hP]

/-- Proof-irrelevance / basis-independence of `bornTailProb` with respect to `hA`. -/
theorem bornTailProb_congr_hA (ρ : Matrix α α ℂ) {A : Matrix α α ℂ}
    (hA₁ hA₂ : A.IsHermitian) (P : ℝ → Prop) :
    bornTailProb ρ hA₁ P = bornTailProb ρ hA₂ P :=
  rfl

/-- Congruence of `bornTailProb` under operator equality for a fixed event `P`. -/
theorem bornTailProb_congr_op (ρ : Matrix α α ℂ) {A B : Matrix α α ℂ}
    (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) (P : ℝ → Prop) :
    bornTailProb ρ hA P = bornTailProb ρ hB P := by
  subst hAB
  rfl

/-- Congruence of `bornTailProb` under operator equality and pointwise event equivalence. -/
theorem bornTailProb_congr (ρ : Matrix α α ℂ) {A B : Matrix α α ℂ}
    (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    {P Q : ℝ → Prop} (hPQ : ∀ x, P x ↔ Q x) :
    bornTailProb ρ hA P = bornTailProb ρ hB Q := by
  subst hAB
  have hPQ_eq : P = Q := funext fun x ↦ propext (hPQ x)
  subst hPQ_eq
  rfl

/-- Nonnegativity of `bornTailProb` for positive semidefinite `ρ`. -/
theorem bornTailProb_nonneg_of_posSemidef {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef)
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (P : ℝ → Prop) :
    0 ≤ bornTailProb ρ hA P := by
  classical
  rw [bornTailProb_eq_sum_ite]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact bornEigenWeight_nonneg_of_posSemidef hρ hA i
  · exact le_rfl

/-- Nonnegativity of `bornTailProb` for any density matrix `ρ`. -/
theorem bornTailProb_nonneg {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix)
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (P : ℝ → Prop) :
    0 ≤ bornTailProb ρ hA P :=
  bornTailProb_nonneg_of_posSemidef hρ.posSemidef hA P

/-- Upper bound `bornTailProb ρ hA P ≤ 1` for any density matrix `ρ`. -/
theorem bornTailProb_le_one {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix)
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (P : ℝ → Prop) :
    bornTailProb ρ hA P ≤ 1 := by
  classical
  rw [bornTailProb_eq_sum_ite, ← sum_bornEigenWeight_eq_one hρ hA]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact bornEigenWeight_nonneg hρ hA i

/-- Monotonicity of `bornTailProb` in the event predicate `P`. -/
theorem bornTailProb_mono {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef)
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {P Q : ℝ → Prop} (hPQ : ∀ x, P x → Q x) :
    bornTailProb ρ hA P ≤ bornTailProb ρ hA Q := by
  classical
  rw [bornTailProb_eq_sum_ite, bornTailProb_eq_sum_ite]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hP : P (hA.eigenvalues i)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h,
      ite_eq_left_iff.mpr fun h ↦ absurd (hPQ _ hP) h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP]
    split_ifs
    · exact bornEigenWeight_nonneg_of_posSemidef hρ hA i
    · exact le_rfl

/-- Union bound for `bornTailProb` on a disjunction of events. -/
theorem bornTailProb_or_le_add {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef)
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (P Q : ℝ → Prop) :
    bornTailProb ρ hA (fun x ↦ P x ∨ Q x) ≤
      bornTailProb ρ hA P + bornTailProb ρ hA Q := by
  classical
  rw [bornTailProb_eq_sum_ite, bornTailProb_eq_sum_ite, bornTailProb_eq_sum_ite,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hw := bornEigenWeight_nonneg_of_posSemidef hρ hA i
  by_cases hP : P (hA.eigenvalues i) <;> by_cases hQ : Q (hA.eigenvalues i)
  · have hPQ : P (hA.eigenvalues i) ∨ Q (hA.eigenvalues i) := Or.inl hP
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hPQ h,
      ite_eq_left_iff.mpr fun h ↦ absurd hP h,
      ite_eq_left_iff.mpr fun h ↦ absurd hQ h]
    linarith
  · have hPQ : P (hA.eigenvalues i) ∨ Q (hA.eigenvalues i) := Or.inl hP
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hPQ h,
      ite_eq_left_iff.mpr fun h ↦ absurd hP h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hQ]
    linarith
  · have hPQ : P (hA.eigenvalues i) ∨ Q (hA.eigenvalues i) := Or.inr hQ
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hPQ h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hP,
      ite_eq_left_iff.mpr fun h ↦ absurd hQ h]
    linarith
  · have hPQ : ¬ (P (hA.eigenvalues i) ∨ Q (hA.eigenvalues i)) := by tauto
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hPQ,
      ite_eq_right_iff.mpr fun h ↦ absurd h hP,
      ite_eq_right_iff.mpr fun h ↦ absurd h hQ]
    linarith

/-- Two-sided tail union bound:
`Pr(|Z_A - c| ≥ ε) ≤ Pr(Z_A - c ≥ ε) + Pr(Z_A - c ≤ -ε)` (line 1800). -/
theorem bornTailProb_abs_sub_ge_le_add {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef)
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (c ε : ℝ) :
    bornTailProb ρ hA (fun x ↦ ε ≤ |x - c|) ≤
      bornTailProb ρ hA (fun x ↦ ε ≤ x - c) +
        bornTailProb ρ hA (fun x ↦ x - c ≤ -ε) := by
  refine (bornTailProb_mono hρ hA fun x hx ↦ ?_).trans
    (bornTailProb_or_le_add hρ hA (fun x ↦ ε ≤ x - c) (fun x ↦ x - c ≤ -ε))
  rcases le_abs.mp hx with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (by linarith)

/-- **Shift equivariance** (line 1781): measuring `A - c • 1` for event `P` has the exact same Born
probability as measuring `A` for the shifted event `x ↦ P (x - c)`. -/
theorem bornTailProb_sub_smul_one (ρ : Matrix α α ℂ) {A : Matrix α α ℂ} (hA : A.IsHermitian)
    (c : ℝ) (hA' : (A - (c : ℂ) • 1).IsHermitian) (P : ℝ → Prop) :
    bornTailProb ρ hA' P = bornTailProb ρ hA (fun x ↦ P (x - c)) := by
  classical
  have hshift : A - (c : ℂ) • 1 = cfc (fun x : ℝ ↦ x - c) A := by
    have hsub := cfc_sub (fun x : ℝ ↦ x) (fun _ : ℝ ↦ c) A
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)
    rw [cfc_id' ℝ A hA.isSelfAdjoint, cfc_const c A hA.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one] at hsub
    have hc : c • (1 : Matrix α α ℂ) = (c : ℂ) • (1 : Matrix α α ℂ) := by
      ext; simp [Complex.real_smul]
    rw [← hc, ← hsub]
  have hind :
      (({y : ℝ | P y}.indicator (1 : ℝ → ℝ)) ∘ fun x : ℝ ↦ x - c) =
        {x : ℝ | P (x - c)}.indicator 1 := by
    ext x; by_cases hPx : P (x - c) <;> simp [Set.indicator, hPx]
  rw [bornTailProb_eq_re_trace_cfc_indicator ρ hA' P,
    bornTailProb_eq_re_trace_cfc_indicator ρ hA (fun x ↦ P (x - c)), hshift,
    cfc_comp_hermitian hA ({y : ℝ | P y}.indicator 1) (fun x : ℝ ↦ x - c), hind]

/-- **Negation equivariance** (lines 1791 & 1800): measuring `-A` for event `P` has the exact same
Born probability as measuring `A` for the negated event `x ↦ P (-x)`. -/
theorem bornTailProb_neg (ρ : Matrix α α ℂ) {A : Matrix α α ℂ} (hA : A.IsHermitian)
    (hA_neg : (-A).IsHermitian) (P : ℝ → Prop) :
    bornTailProb ρ hA_neg P = bornTailProb ρ hA (fun x ↦ P (-x)) := by
  classical
  have hneg : -A = cfc (fun x : ℝ ↦ -x) A := by
    have hn := cfc_neg (fun x : ℝ ↦ x) A
    rw [cfc_id' ℝ A hA.isSelfAdjoint] at hn
    exact hn.symm
  have hind :
      (({y : ℝ | P y}.indicator (1 : ℝ → ℝ)) ∘ fun x : ℝ ↦ -x) =
        {x : ℝ | P (-x)}.indicator 1 := by
    ext x; by_cases hPx : P (-x) <;> simp [Set.indicator, hPx]
  rw [bornTailProb_eq_re_trace_cfc_indicator ρ hA_neg P,
    bornTailProb_eq_re_trace_cfc_indicator ρ hA (fun x ↦ P (-x)), hneg,
    cfc_comp_hermitian hA ({y : ℝ | P y}.indicator 1) (fun x : ℝ ↦ -x), hind]

/-- **Quantum Chernoff / Markov inequality** (line 1772): for positive semidefinite `ρ`, Hermitian
`A`, threshold `ε : ℝ`, and `0 ≤ t`,
`Pr(Z_A ≥ ε) ≤ exp(-t ε) * Re Tr(ρ * exp(t • A))`. -/
theorem bornTailProb_ge_le_exp_mul_mgf {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef)
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bornTailProb ρ hA (fun x ↦ ε ≤ x) ≤
      Real.exp (-t * ε) * RCLike.re (ρ * NormedSpace.exp ((t : ℂ) • A)).trace := by
  classical
  rw [bornTailProb_eq_sum_ite, ← sum_bornEigenWeight_mul_exp ρ hA t, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hw := bornEigenWeight_nonneg_of_posSemidef hρ hA i
  have hexp_eq :
      Real.exp (-t * ε) * (bornEigenWeight ρ hA i * Real.exp (t * hA.eigenvalues i)) =
        bornEigenWeight ρ hA i * Real.exp (t * (hA.eigenvalues i - ε)) := by
    calc Real.exp (-t * ε) * (bornEigenWeight ρ hA i * Real.exp (t * hA.eigenvalues i))
        = bornEigenWeight ρ hA i * (Real.exp (-t * ε) * Real.exp (t * hA.eigenvalues i)) := by ring
      _ = bornEigenWeight ρ hA i * Real.exp (-t * ε + t * hA.eigenvalues i) := by
          rw [← Real.exp_add]
      _ = bornEigenWeight ρ hA i * Real.exp (t * (hA.eigenvalues i - ε)) := by ring_nf
  rw [hexp_eq]
  split_ifs with hle
  · have h1 : 1 ≤ Real.exp (t * (hA.eigenvalues i - ε)) :=
      Real.one_le_exp (mul_nonneg ht (sub_nonneg.mpr hle))
    nlinarith
  · exact mul_nonneg hw (Real.exp_pos _).le

end BornMeasurement

/-! ### Finite-Sample Rate Function `finiteSampleRateI` and Corollaries 2 & 3 -/

section FiniteSampleConcentration

/-- Objective inside the finite-sample rate function `I_n(ε)`
(`\label{col:upper_tail_concentration}`, line 1787): `s ε - (n V_n / 2) s^2 - Ψ(s)`. -/
def finiteSampleRateObj (n k : ℕ) (Vn normO ε s : ℝ) : ℝ :=
  s * ε - ((n : ℝ) * Vn / 2) * s ^ 2 - auxPenaltyPsi k normO s

theorem finiteSampleRateObj_def (n k : ℕ) (Vn normO ε : ℝ) :
    finiteSampleRateObj n k Vn normO ε =
      fun s ↦ s * ε - ((n : ℝ) * Vn / 2) * s ^ 2 - auxPenaltyPsi k normO s := by
  rfl

@[simp]
theorem finiteSampleRateObj_apply (n k : ℕ) (Vn normO ε s : ℝ) :
    finiteSampleRateObj n k Vn normO ε s =
      s * ε - ((n : ℝ) * Vn / 2) * s ^ 2 - auxPenaltyPsi k normO s := by
  rfl

/-- Optimal finite-sample rate function `I_n(ε)` (`\label{col:upper_tail_concentration}`,
line 1787): supremum of `finiteSampleRateObj` over `[0, 1 / (2 e k^2 normO))`. -/
def finiteSampleRateI (n k : ℕ) (Vn normO ε : ℝ) : ℝ :=
  sSup (finiteSampleRateObj n k Vn normO ε ''
    Set.Ico 0 (1 / (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO)))

theorem finiteSampleRateI_def (n k : ℕ) (Vn normO ε : ℝ) :
    finiteSampleRateI n k Vn normO ε =
      sSup (finiteSampleRateObj n k Vn normO ε ''
        Set.Ico 0 (1 / (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO))) := by
  rfl

/-- Zero belongs to the admissible optimization interval `[0, 1 / (2 e k^2 normO))` whenever
`1 ≤ k` and `0 < normO`. -/
theorem zero_mem_rateDomain {k : ℕ} {normO : ℝ} (hk : 1 ≤ k) (hO : 0 < normO) :
    (0 : ℝ) ∈ Set.Ico 0 (1 / (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  exact ⟨le_rfl, by positivity⟩

/-- `finiteSampleRateObj` is bounded above on `[0, 1 / (2 e k^2 normO))` whenever `0 ≤ Vn` and
`0 ≤ normO`. -/
theorem bddAbove_finiteSampleRateObj_image {n k : ℕ} {Vn normO : ℝ}
    (hVn : 0 ≤ Vn) (hO : 0 ≤ normO) (ε : ℝ) :
    BddAbove (finiteSampleRateObj n k Vn normO ε ''
      Set.Ico 0 (1 / (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO))) := by
  let R := 1 / (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO)
  refine ⟨max 0 (R * ε), ?_⟩
  rintro _ ⟨s, ⟨hs0, hsR⟩, rfl⟩
  rw [finiteSampleRateObj_apply]
  have hquad : 0 ≤ ((n : ℝ) * Vn / 2) * s ^ 2 := by positivity
  have hpsi : 0 ≤ auxPenaltyPsi k normO s := auxPenaltyPsi_nonneg hO hs0
  have hsε : s * ε ≤ max 0 (R * ε) := by
    rcases le_or_gt 0 ε with hε | hε
    · exact (mul_le_mul_of_nonneg_right hsR.le hε).trans (le_max_right _ _)
    · exact (mul_nonpos_of_nonneg_of_nonpos hs0 hε.le).trans (le_max_left _ _)
  linarith

/-- Evaluating `finiteSampleRateObj` at any admissible `s ∈ [0, 1 / (2 e k^2 normO))` lower-bounds
`finiteSampleRateI`. -/
theorem le_finiteSampleRateI {n k : ℕ} {Vn normO ε s : ℝ}
    (hVn : 0 ≤ Vn) (hO : 0 ≤ normO)
    (hs : s ∈ Set.Ico 0 (1 / (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO))) :
    finiteSampleRateObj n k Vn normO ε s ≤ finiteSampleRateI n k Vn normO ε :=
  le_csSup (bddAbove_finiteSampleRateObj_image hVn hO ε) ⟨s, hs, rfl⟩

/-- `0 ≤ finiteSampleRateI n k Vn normO ε` for `1 ≤ k`, `0 < normO`, and `0 ≤ Vn`. -/
theorem finiteSampleRateI_nonneg {n k : ℕ} {Vn normO : ℝ}
    (hk : 1 ≤ k) (hO : 0 < normO) (hVn : 0 ≤ Vn) (ε : ℝ) :
    0 ≤ finiteSampleRateI n k Vn normO ε := by
  have h0 := le_finiteSampleRateI (n := n) (ε := ε) hVn hO.le (zero_mem_rateDomain hk hO)
  simpa [finiteSampleRateObj_apply] using h0

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Generic Markov + variance-sensitive MGF tail inequality before parameter optimization
(display on line 1772, series form). -/
theorem centredUStat_tail_le_exp_mgf_bound {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : K.IsHermitian) (hK_perm : IsPermInvariant K)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) (hK_pos : 0 < ‖K‖)
    (ε : ℝ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : (2 * Real.exp 1 * (k : ℝ) ^ 2 * t * ‖K‖) / (n : ℝ) < 1) :
    bornTailProb (ρ.kroneckerPower (Fin n)) (isHermitian_centredUStat n hK ρ) (fun z ↦ ε ≤ z) ≤
      Real.exp (-t * ε + t ^ 2 * qVar (ρ.kroneckerPower (Fin n)) (uStat n K) / 2 +
        ∑' r : ℕ, if 3 ≤ r then
          (t ^ r * 2 ^ r * (r : ℝ) ^ (r - 2) * (k : ℝ) ^ (2 * r - 2) * ‖K‖ ^ r) /
            ((r.factorial : ℝ) * (n : ℝ) ^ (r - 1)) else 0) := by
  have hρn : (ρ.kroneckerPower (Fin n)).IsDensityMatrix := kroneckerPower_isDensityMatrix hρ
  have ht_abs : (2 * Real.exp 1 * (k : ℝ) ^ 2 * |t| * ‖K‖) / (n : ℝ) < 1 := by
    rwa [abs_of_nonneg ht0]
  have hmarkov := bornTailProb_ge_le_exp_mul_mgf hρn.posSemidef
    (isHermitian_centredUStat n hK ρ) ε ht0
  have hmgf := var_sensitive_exponential_bound_tsum hk hkn hK hK_perm hρ hK_pos ht_abs
  simp only [abs_of_nonneg ht0] at hmgf
  calc bornTailProb (ρ.kroneckerPower (Fin n)) (isHermitian_centredUStat n hK ρ) (fun z ↦ ε ≤ z)
      ≤ Real.exp (-t * ε) *
          RCLike.re (ρ.kroneckerPower (Fin n) *
            NormedSpace.exp ((t : ℂ) • centredUStat n K ρ)).trace := hmarkov
    _ ≤ Real.exp (-t * ε) *
          Real.exp (t ^ 2 * qVar (ρ.kroneckerPower (Fin n)) (uStat n K) / 2 +
            ∑' r : ℕ, if 3 ≤ r then
              (t ^ r * 2 ^ r * (r : ℝ) ^ (r - 2) * (k : ℝ) ^ (2 * r - 2) * ‖K‖ ^ r) /
                ((r.factorial : ℝ) * (n : ℝ) ^ (r - 1)) else 0) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_assoc]

/-- **Corollary 7: Upper-tail concentration** (`\label{col:upper_tail_concentration}`,
lines 1783–1789): for `1 ≤ k ≤ n`, Hermitian permutation-invariant `K` with `0 < ‖K‖`, density
matrix `ρ`, and any threshold `ε : ℝ`,
`Pr(Z_{U_{n,k}} - f(ρ) ≥ ε) ≤ exp(-n I_n(ε))`. -/
theorem upper_tail_concentration {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : K.IsHermitian) (hK_perm : IsPermInvariant K)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) (hK_pos : 0 < ‖K‖) (ε : ℝ) :
    bornTailProb (ρ.kroneckerPower (Fin n)) (isHermitian_uStat hK)
      (fun z ↦ ε ≤ z - qExpect (ρ.kroneckerPower (Fin k)) K) ≤
      Real.exp (-(n : ℝ) *
        finiteSampleRateI n k (qVar (ρ.kroneckerPower (Fin n)) (uStat n K)) ‖K‖ ε) := by
  let ρn := ρ.kroneckerPower (Fin n)
  have hρn : ρn.IsDensityMatrix := kroneckerPower_isDensityMatrix hρ
  let Vn := qVar ρn (uStat n K)
  let D := Set.Ico (0 : ℝ) (1 / (2 * Real.exp 1 * (k : ℝ) ^ 2 * ‖K‖))
  let p := bornTailProb ρn (isHermitian_uStat hK)
    (fun z ↦ ε ≤ z - qExpect (ρ.kroneckerPower (Fin k)) K)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hk hkn)
  have hp_eq : p = bornTailProb ρn (isHermitian_centredUStat n hK ρ) (fun y ↦ ε ≤ y) := by
    have hsub : (uStat n K - (qExpect (ρ.kroneckerPower (Fin k)) K : ℂ) • 1).IsHermitian := by
      rw [← centredUStat_eq_uStat_sub_smul_one hkn K ρ]
      exact isHermitian_centredUStat n hK ρ
    have hshift := bornTailProb_sub_smul_one ρn (isHermitian_uStat hK)
      (qExpect (ρ.kroneckerPower (Fin k)) K) hsub (fun y ↦ ε ≤ y)
    have hcongr := bornTailProb_congr_op ρn
      (centredUStat_eq_uStat_sub_smul_one hkn K ρ).symm
      hsub (isHermitian_centredUStat n hK ρ) (fun y ↦ ε ≤ y)
    exact hshift.symm.trans hcongr
  have hp_pointwise : ∀ s ∈ D, p ≤ Real.exp (-(n : ℝ) * finiteSampleRateObj n k Vn ‖K‖ ε s) := by
    rintro s ⟨hs0, hsR⟩
    let t := s * (n : ℝ)
    have ht0 : 0 ≤ t := mul_nonneg hs0 hn_pos.le
    have hB_pos : 0 < 2 * Real.exp 1 * (k : ℝ) ^ 2 * ‖K‖ := by
      have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      positivity
    have hs_mul : 2 * Real.exp 1 * (k : ℝ) ^ 2 * ‖K‖ * s < 1 :=
      (lt_div_iff₀' hB_pos).mp hsR
    have ht_rad : (2 * Real.exp 1 * (k : ℝ) ^ 2 * |t| * ‖K‖) / (n : ℝ) < 1 := by
      rw [abs_of_nonneg ht0]
      have hrew : (2 * Real.exp 1 * (k : ℝ) ^ 2 * (s * (n : ℝ)) * ‖K‖) / (n : ℝ) =
          2 * Real.exp 1 * (k : ℝ) ^ 2 * ‖K‖ * s := by
        field_simp [hn_pos.ne']
      rwa [hrew]
    have hmarkov := bornTailProb_ge_le_exp_mul_mgf hρn.posSemidef
      (isHermitian_centredUStat n hK ρ) ε ht0
    have hmgf := var_sensitive_exponential_bound hk hkn hK hK_perm hρ hK_pos ht_rad
    have ht_div : |t| / (n : ℝ) = s := by
      rw [abs_of_nonneg ht0]
      exact mul_div_cancel_right₀ s hn_pos.ne'
    rw [ht_div] at hmgf
    rw [hp_eq]
    calc bornTailProb ρn (isHermitian_centredUStat n hK ρ) (fun y ↦ ε ≤ y)
        ≤ Real.exp (-t * ε) *
            RCLike.re (ρn * NormedSpace.exp ((t : ℂ) • centredUStat n K ρ)).trace := hmarkov
      _ ≤ Real.exp (-t * ε) *
            Real.exp (t ^ 2 * Vn / 2 + (n : ℝ) * auxPenaltyPsi k ‖K‖ s) :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = Real.exp (-(n : ℝ) * finiteSampleRateObj n k Vn ‖K‖ ε s) := by
          rw [← Real.exp_add, finiteSampleRateObj_apply]
          dsimp [t]
          ring_nf
  have hp_nonneg : 0 ≤ p := bornTailProb_nonneg hρn (isHermitian_uStat hK) _
  change p ≤ Real.exp (-(n : ℝ) * finiteSampleRateI n k Vn ‖K‖ ε)
  rcases hp_nonneg.eq_or_lt with hp0 | hp_pos
  · rw [← hp0]
    exact (Real.exp_pos _).le
  · have hsup_le : finiteSampleRateI n k Vn ‖K‖ ε ≤ -Real.log p / (n : ℝ) := by
      rw [finiteSampleRateI_def]
      refine csSup_le ⟨_, ⟨0, zero_mem_rateDomain hk hK_pos, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      have hlog : Real.log p ≤ -(n : ℝ) * finiteSampleRateObj n k Vn ‖K‖ ε s :=
        (Real.log_le_iff_le_exp hp_pos).mpr (hp_pointwise s hs)
      rw [le_div_iff₀ hn_pos]
      linarith
    have hlog_le : Real.log p ≤ -(n : ℝ) * finiteSampleRateI n k Vn ‖K‖ ε := by
      have := (le_div_iff₀ hn_pos).mp hsup_le
      linarith
    exact (Real.log_le_iff_le_exp hp_pos).mp hlog_le

/-- Polynomial-functional specialization of **Corollary 7**: for `P : InterleavedPoly d` real on
Hermitian matrices
with `1 ≤ P.maxDeg ≤ n` and `0 < ‖genericSymKernel P‖`,
`Pr(Z_{U_{n,k}} - Re f(ρ) ≥ ε) ≤ exp(-n I_n(ε))`. -/
theorem upper_tail_concentration_poly {n : ℕ} {P : InterleavedPoly d}
    (hk : 1 ≤ P.maxDeg) (hkn : P.maxDeg ≤ n) (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    (hK_pos : 0 < ‖genericSymKernel P‖) (ε : ℝ) :
    bornTailProb (ρ.kroneckerPower (Fin n)) (isHermitian_uStat (isHermitian_genericSymKernel P))
      (fun z ↦ ε ≤ z - RCLike.re (evalPoly P ρ)) ≤
      Real.exp (-(n : ℝ) *
        finiteSampleRateI n P.maxDeg
          (qVar (ρ.kroneckerPower (Fin n)) (uStat n (genericSymKernel P)))
          ‖genericSymKernel P‖ ε) := by
  rw [← qExpect_genericSymKernel hP hρ.isHermitian hρ.trace]
  exact upper_tail_concentration hk hkn (isHermitian_genericSymKernel P)
    (isPermInvariant_genericSymKernel P) hρ hK_pos ε

/-- **Corollary 8: Two-sided concentration** (`\label{col:two_sided_concentration}`,
lines 1793–1801): for `1 ≤ k ≤ n`, Hermitian permutation-invariant `K` with `0 < ‖K‖`, density
matrix `ρ`, and any threshold `ε : ℝ`,
`Pr(|Z_{U_{n,k}} - f(ρ)| ≥ ε) ≤ 2 exp(-n I_n(ε))`. -/
theorem two_sided_concentration {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : K.IsHermitian) (hK_perm : IsPermInvariant K)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) (hK_pos : 0 < ‖K‖) (ε : ℝ) :
    bornTailProb (ρ.kroneckerPower (Fin n)) (isHermitian_uStat hK)
      (fun z ↦ ε ≤ |z - qExpect (ρ.kroneckerPower (Fin k)) K|) ≤
      2 * Real.exp (-(n : ℝ) *
        finiteSampleRateI n k (qVar (ρ.kroneckerPower (Fin n)) (uStat n K)) ‖K‖ ε) := by
  let ρn := ρ.kroneckerPower (Fin n)
  have hρn : ρn.IsDensityMatrix := kroneckerPower_isDensityMatrix hρ
  let fρ := qExpect (ρ.kroneckerPower (Fin k)) K
  have hunion := bornTailProb_abs_sub_ge_le_add hρn.posSemidef (isHermitian_uStat hK) fρ ε
  have hright := upper_tail_concentration hk hkn hK hK_perm hρ hK_pos ε
  have hK_neg_perm : IsPermInvariant (-K) := by
    rw [show -K = (-1 : ℂ) • K by simp]
    exact isPermInvariant_smul (-1 : ℂ) hK_perm
  have hK_neg_pos : 0 < ‖-K‖ := by rwa [norm_neg]
  have hleft_raw := upper_tail_concentration hk hkn hK.neg hK_neg_perm hρ hK_neg_pos ε
  have huStat_neg : uStat n (-K) = -uStat n K := by
    rw [show -K = (-1 : ℂ) • K by simp, uStat_smul, neg_one_smul]
  have hqVar_neg : qVar ρn (uStat n (-K)) = qVar ρn (uStat n K) := by
    rw [huStat_neg, show -uStat n K = (-1 : ℝ) • uStat n K by simp, qVar_smul_real]
    ring
  have hprob_neg :
      bornTailProb ρn (isHermitian_uStat hK.neg)
        (fun y ↦ ε ≤ y - qExpect (ρ.kroneckerPower (Fin k)) (-K)) =
      bornTailProb ρn (isHermitian_uStat hK) (fun z ↦ z - fρ ≤ -ε) := by
    have hneg_u : (-uStat n K).IsHermitian := (isHermitian_uStat hK).neg
    have h1 := bornTailProb_congr_op ρn huStat_neg (isHermitian_uStat hK.neg) hneg_u
      (fun y ↦ ε ≤ y - qExpect (ρ.kroneckerPower (Fin k)) (-K))
    have h2 := bornTailProb_neg ρn (isHermitian_uStat hK) hneg_u
      (fun y ↦ ε ≤ y - qExpect (ρ.kroneckerPower (Fin k)) (-K))
    have h3 := bornTailProb_congr ρn rfl (isHermitian_uStat hK) (isHermitian_uStat hK)
      (P := fun x ↦ ε ≤ -x - qExpect (ρ.kroneckerPower (Fin k)) (-K))
      (Q := fun z ↦ z - fρ ≤ -ε)
      (fun z ↦ by
        rw [qExpect_neg]
        dsimp [fρ]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
    exact (h1.trans h2).trans h3
  change bornTailProb ρn (isHermitian_uStat hK.neg)
      (fun y ↦ ε ≤ y - qExpect (ρ.kroneckerPower (Fin k)) (-K)) ≤
    Real.exp (-(n : ℝ) * finiteSampleRateI n k (qVar ρn (uStat n (-K))) ‖-K‖ ε) at hleft_raw
  rw [hprob_neg, hqVar_neg, norm_neg] at hleft_raw
  linarith

/-- Polynomial-functional specialization of **Corollary 8**: for `P : InterleavedPoly d` real on
Hermitian matrices
with `1 ≤ P.maxDeg ≤ n` and `0 < ‖genericSymKernel P‖`,
`Pr(|Z_{U_{n,k}} - Re f(ρ)| ≥ ε) ≤ 2 exp(-n I_n(ε))`. -/
theorem two_sided_concentration_poly {n : ℕ} {P : InterleavedPoly d}
    (hk : 1 ≤ P.maxDeg) (hkn : P.maxDeg ≤ n) (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    (hK_pos : 0 < ‖genericSymKernel P‖) (ε : ℝ) :
    bornTailProb (ρ.kroneckerPower (Fin n)) (isHermitian_uStat (isHermitian_genericSymKernel P))
      (fun z ↦ ε ≤ |z - RCLike.re (evalPoly P ρ)|) ≤
      2 * Real.exp (-(n : ℝ) *
        finiteSampleRateI n P.maxDeg
          (qVar (ρ.kroneckerPower (Fin n)) (uStat n (genericSymKernel P)))
          ‖genericSymKernel P‖ ε) := by
  rw [← qExpect_genericSymKernel hP hρ.isHermitian hρ.trace]
  exact two_sided_concentration hk hkn (isHermitian_genericSymKernel P)
    (isPermInvariant_genericSymKernel P) hρ hK_pos ε

end FiniteSampleConcentration

/-! ### Closed-Form Bernstein-Type Bound -/

section ClosedFormBernstein

/-- Rationalized positive root of the cubic-approximation derivative equation
`6 A s^2 + nVn s - ε = 0` (`\label{cor:closed_form_conc}`, lines 1889–1896), avoiding catastrophic
cancellation as `ε → 0`. -/
def bernsteinCriticalPoint (nVn A ε : ℝ) : ℝ :=
  (2 * ε) / (nVn + Real.sqrt (nVn ^ 2 + 24 * A * ε))

theorem bernsteinCriticalPoint_def (nVn A ε : ℝ) :
    bernsteinCriticalPoint nVn A ε =
      (2 * ε) / (nVn + Real.sqrt (nVn ^ 2 + 24 * A * ε)) := by
  rfl

/-- Algebraic rationalization identity from lines 1890–1895:
`(-nVn + √(nVn^2 + 24 A ε)) / (12 A) = 2 ε / (nVn + √(nVn^2 + 24 A ε))`. -/
theorem bernsteinCriticalPoint_eq_quadratic_root {nVn A ε : ℝ}
    (hnVn : 0 ≤ nVn) (hA : 0 < A) (hε : 0 < ε) :
    (-nVn + Real.sqrt (nVn ^ 2 + 24 * A * ε)) / (12 * A) =
      bernsteinCriticalPoint nVn A ε := by
  rw [bernsteinCriticalPoint_def]
  have hrad_pos : 0 < nVn ^ 2 + 24 * A * ε := by positivity
  have hsqrt_pos : 0 < Real.sqrt (nVn ^ 2 + 24 * A * ε) := Real.sqrt_pos.mpr hrad_pos
  have hden1 : (12 * A) ≠ 0 := by positivity
  have hden2 : nVn + Real.sqrt (nVn ^ 2 + 24 * A * ε) ≠ 0 := by linarith
  rw [div_eq_div_iff hden1 hden2]
  have hsq : Real.sqrt (nVn ^ 2 + 24 * A * ε) ^ 2 = nVn ^ 2 + 24 * A * ε :=
    Real.sq_sqrt hrad_pos.le
  nlinarith

/-- `bernsteinCriticalPoint nVn A ε` solves the critical-point equation
`6 A s^2 + nVn s - ε = 0` (line 1889). -/
theorem bernsteinCriticalPoint_quadratic_eq_zero {nVn A ε : ℝ}
    (hnVn : 0 ≤ nVn) (hA : 0 < A) (hε : 0 < ε) :
    6 * A * (bernsteinCriticalPoint nVn A ε) ^ 2 +
      nVn * bernsteinCriticalPoint nVn A ε - ε = 0 := by
  rw [← bernsteinCriticalPoint_eq_quadratic_root hnVn hA hε]
  let R := Real.sqrt (nVn ^ 2 + 24 * A * ε)
  have hrad_nonneg : 0 ≤ nVn ^ 2 + 24 * A * ε := by positivity
  have hsq : R ^ 2 = nVn ^ 2 + 24 * A * ε := Real.sq_sqrt hrad_nonneg
  change 6 * A * ((-nVn + R) / (12 * A)) ^ 2 + nVn * ((-nVn + R) / (12 * A)) - ε = 0
  have hA_ne : A ≠ 0 := hA.ne'
  have hrew :
      6 * A * ((-nVn + R) / (12 * A)) ^ 2 + nVn * ((-nVn + R) / (12 * A)) - ε =
        (R ^ 2 - (nVn ^ 2 + 24 * A * ε)) / (24 * A) := by
    field_simp [hA_ne]
    ring
  rw [hrew, hsq, sub_self, zero_div]

/-- Closed-form Bernstein lower bound on `finiteSampleRateI` (line 1924). -/
theorem bernstein_finiteSampleRateI_ge {n k : ℕ} {Vn normO ε : ℝ}
    (hk : 1 ≤ k) (hO : 0 < normO) (hVn : 0 ≤ Vn) (hε : 0 < ε) :
    ε ^ 2 / (2 * (n : ℝ) * Vn +
        4 * Real.sqrt (8 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3 * ε) +
        8 * Real.exp 1 * (k : ℝ) ^ 2 * normO * ε) ≤
      finiteSampleRateI n k Vn normO ε := by
  let A := 8 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3
  let B := 2 * Real.exp 1 * (k : ℝ) ^ 2 * normO
  let sStar := bernsteinTestParam n Vn A B ε
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hs_pos : 0 < sStar := bernsteinTestParam_pos hVn hB_pos hε
  have hs_le : sStar ≤ 1 / (2 * B) := bernsteinTestParam_le_inv_two_mul hVn hB_pos hε
  have hhalf_lt : 1 / (2 * B) < 1 / B := by
    rw [div_lt_div_iff₀ (by positivity) hB_pos]
    linarith
  have hs_mem : sStar ∈ Set.Ico 0 (1 / (2 * Real.exp 1 * (k : ℝ) ^ 2 * normO)) :=
    ⟨hs_pos.le, hs_le.trans_lt hhalf_lt⟩
  have hlb := bernsteinTestParam_rate_lower_bound (n := n) hk hO hVn hε
  have hsup := le_finiteSampleRateI (n := n) (ε := ε) hVn hO.le hs_mem
  rw [finiteSampleRateObj_apply] at hsup
  have h4B : 4 * B * ε = 8 * Real.exp 1 * (k : ℝ) ^ 2 * normO * ε := by dsimp [B]; ring
  calc ε ^ 2 / (2 * (n : ℝ) * Vn +
          4 * Real.sqrt (8 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * normO ^ 3 * ε) +
          8 * Real.exp 1 * (k : ℝ) ^ 2 * normO * ε)
      = ε ^ 2 / (2 * (n : ℝ) * Vn + 4 * Real.sqrt (A * ε) + 4 * B * ε) := by rw [h4B]
    _ ≤ sStar * ε - ((n : ℝ) * Vn / 2) * sStar ^ 2 - auxPenaltyPsi k normO sStar := hlb
    _ ≤ finiteSampleRateI n k Vn normO ε := hsup

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Corollary 9: Closed-Form Bernstein-Type Bound** (`\label{cor:closed_form_conc}`,
lines 1875–1931): for `1 ≤ k ≤ n`, Hermitian permutation-invariant `K` with `0 < ‖K‖`, density
matrix `ρ`, and precision `0 < ε`,
`Pr(|Z_{U_{n,k}} - f(ρ)| ≥ ε) ≤ 2 exp(- n ε^2 / (2 n Var(U_{n,k}) + 4 √(8 e^3 k^4 ‖K‖^3 ε) +
8 e k^2 ‖K‖ ε))`. -/
theorem closed_form_bernstein_bound {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : K.IsHermitian) (hK_perm : IsPermInvariant K)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) (hK_pos : 0 < ‖K‖) {ε : ℝ} (hε : 0 < ε) :
    bornTailProb (ρ.kroneckerPower (Fin n)) (isHermitian_uStat hK)
      (fun z ↦ ε ≤ |z - qExpect (ρ.kroneckerPower (Fin k)) K|) ≤
      2 * Real.exp (-((n : ℝ) * ε ^ 2) /
        (2 * (n : ℝ) * qVar (ρ.kroneckerPower (Fin n)) (uStat n K) +
          4 * Real.sqrt (8 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * ‖K‖ ^ 3 * ε) +
          8 * Real.exp 1 * (k : ℝ) ^ 2 * ‖K‖ * ε)) := by
  have hρn : (ρ.kroneckerPower (Fin n)).IsDensityMatrix := kroneckerPower_isDensityMatrix hρ
  have hVn : 0 ≤ qVar (ρ.kroneckerPower (Fin n)) (uStat n K) :=
    qVar_nonneg hρn (isHermitian_uStat hK)
  have h2side := two_sided_concentration hk hkn hK hK_perm hρ hK_pos ε
  have hrate := bernstein_finiteSampleRateI_ge (n := n) hk hK_pos hVn hε
  refine h2side.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul := mul_le_mul_of_nonneg_left hrate hn_nonneg
  have hrew :
      -((n : ℝ) * ε ^ 2) /
          (2 * (n : ℝ) * qVar (ρ.kroneckerPower (Fin n)) (uStat n K) +
            4 * Real.sqrt (8 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * ‖K‖ ^ 3 * ε) +
            8 * Real.exp 1 * (k : ℝ) ^ 2 * ‖K‖ * ε) =
        -((n : ℝ) * (ε ^ 2 /
          (2 * (n : ℝ) * qVar (ρ.kroneckerPower (Fin n)) (uStat n K) +
            4 * Real.sqrt (8 * Real.exp 1 ^ 3 * (k : ℝ) ^ 4 * ‖K‖ ^ 3 * ε) +
            8 * Real.exp 1 * (k : ℝ) ^ 2 * ‖K‖ * ε))) := by
    ring
  linarith

/-- Polynomial-functional specialization of **Corollary 9**:
for `P : InterleavedPoly d` real on Hermitian matrices with `1 ≤ P.maxDeg ≤ n` and
`0 < ‖genericSymKernel P‖`, the closed-form Bernstein inequality holds for estimating
`Re (evalPoly P ρ)`. -/
theorem closed_form_bernstein_bound_poly {n : ℕ} {P : InterleavedPoly d}
    (hk : 1 ≤ P.maxDeg) (hkn : P.maxDeg ≤ n) (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    (hK_pos : 0 < ‖genericSymKernel P‖) {ε : ℝ} (hε : 0 < ε) :
    bornTailProb (ρ.kroneckerPower (Fin n)) (isHermitian_uStat (isHermitian_genericSymKernel P))
      (fun z ↦ ε ≤ |z - RCLike.re (evalPoly P ρ)|) ≤
      2 * Real.exp (-((n : ℝ) * ε ^ 2) /
        (2 * (n : ℝ) *
            qVar (ρ.kroneckerPower (Fin n)) (uStat n (genericSymKernel P)) +
          4 * Real.sqrt
            (8 * Real.exp 1 ^ 3 * (P.maxDeg : ℝ) ^ 4 * ‖genericSymKernel P‖ ^ 3 * ε) +
          8 * Real.exp 1 * (P.maxDeg : ℝ) ^ 2 * ‖genericSymKernel P‖ * ε)) := by
  rw [← qExpect_genericSymKernel hP hρ.isHermitian hρ.trace]
  exact closed_form_bernstein_bound hk hkn (isHermitian_genericSymKernel P)
    (isPermInvariant_genericSymKernel P) hρ hK_pos hε

end ClosedFormBernstein

end Papers.arxiv_2609_08745
