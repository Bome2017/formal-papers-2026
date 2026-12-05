module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Komech, E. A. Kopylova, "On dynamical
   semigroup for damped driven Jaynes-Cummings equations", arXiv:2603.17553 (v1),
   https://arxiv.org/abs/2603.17553. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Papers.arxiv_2603_17553.Dissipator

/-!
# Dissipator Counterexamples, Sharp Lindblad Repairs, and Unitary Conjugation

This module formalizes the failure of nonpositivity (**H3**) for the unshifted dissipator $D_1$,
the sharp threshold repair $c \ge 1/2$ for $D_1 - c I$, nonpositivity of $D_{a^\dagger}$ and
$D_{\mathrm{sym}}$, counterexamples and general Lindblad sufficient conditions for **H1–H3**,
the non-Hermitian trace counterexample, and pumping / unitary-evolution invariance:
* Concrete instantiation `CanonicalBosonSpace := lp (fun _ : ℕ ↦ ℂ) 2` with its canonical Fock
  Hilbert basis `canonicalBosonBasis`.
* Explicit rank-two counterexample $\rho = 2 |0, s_+\rangle\langle 0, s_+| + |1, s_+\rangle\langle
  1, s_+|$ showing $\langle \rho, D_1 \rho \rangle_{\mathrm{HS}} = 1 > 0$ (and likewise for
  $D_1^\dagger$), refuting unshifted nonpositivity of $D_1$.
* Exact formula and sharp equivalence: `shiftedBasicDissipator ket c` satisfies **H3** if and
  only if $1 / 2 \le c$ (using the $N$-mode ramp state $\rho_N$ for the converse), together with
  exact commutator-norm identities and **H3** for `adjointSwapDissipator` and
  `symmetricDissipator`.
* Counterexamples for `LinearMap.id` and `-sandwichBosonPoly ket (bosonPolyStar R) R` with
  $R = \sigma_1$, plus genuine sufficient conditions for **H1–H3**: anticommutator damping,
  self-adjoint Lindblad generators, general symmetrized-anticommutator Lindblad channels (which
  specialize at $L = a$ to $D_1 - \frac{1}{2}I$ and in paired form to $D_{\mathrm{sym}}$), and
  finite list sums.
* Non-Hermitian trace counterexample $T = i |0, s_+\rangle\langle 0, s_+|$ giving
  $\mathrm{Re}\,\mathrm{tr}(T \cdot D_{\mathrm{sym}} T) = 1 > 0$.
* Pumping verification (**H1–H2**) for $a + a^\dagger$ and $a^\dagger a$, and unitary conjugation
  `unitaryConjHS U` on `HermitianHS F` conserving trace class, `operatorTrace`, and operator
  positivity.

## Source correspondence

* Section 2, Lemma 2.2 (counterexample and sharp threshold $c \ge 1/2$, eq. `(1.8)` / `(3.4)`
  repaired): `rampCounterexampleState`, `inner_basicDissipator_rampCounterexampleState_eq_one`,
  `not_isNonposDissipator_basicDissipator`, `inner_shiftedBasicDissipator_eq`,
  `isNonposDissipator_shiftedBasicDissipator_iff`,
  `inner_adjointSwapDissipator_eq_commutator_norm_sq`, `inner_symmetricDissipator_eq`,
  `isNonposDissipator_symmetricDissipator`.
* Section 2, Remark 2.1(ii): `not_isNonposDissipator_id`,
  `not_isNonposDissipator_negPauliSigma1Sandwich`,
  `isNonposDissipator_anticommutatorDampingDissipator`,
  `isNonposDissipator_selfAdjointLindbladDissipator`, `isNonposDissipator_lindbladDissipator`,
  `isNonposDissipator_pairedLindbladDissipator`, `isNonposDissipator_list_sum`.
* Section 3, Remark 3.1: `nonHermitianCoreCounterexample_not_selfAdjoint`,
  `re_operatorTrace_nonHermitianCoreCounterexample`.
* Section 1, eq. `(1.7)` and Section 2 (pumping and $\gamma = 0$ unitary evolution):
  `isPolynomialPumping_quadrature`, `isSymmetricPumping_quadrature`,
  `isPolynomialPumping_numberOp`, `isSymmetricPumping_numberOp`, `unitaryConjHS`,
  `unitaryConjHS_mem_traceClass_iff`, `operatorTrace_unitaryConjHS`,
  `isPositive_toCLM_unitaryConjHS_iff`.

All results in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_17553
noncomputable section
open scoped InnerProductSpace
universe u

section ConcreteBosonSpace

/-- Concrete single-mode bosonic Fock Hilbert space $\ell^2(\mathbb{N}; \mathbb{C})$. -/
abbrev CanonicalBosonSpace : Type := lp (fun _ : ℕ ↦ ℂ) 2

private lemma orthonormal_canonicalBosonVec :
    Orthonormal ℂ (fun n : ℕ ↦ (lp.single 2 n (1 : ℂ) : CanonicalBosonSpace)) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [lp.inner_single_left]
  simp only [lp.single_apply]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn]

private lemma orthogonal_span_canonicalBosonVec_eq_bot :
    (Submodule.span ℂ
      (Set.range fun n : ℕ ↦ (lp.single 2 n (1 : ℂ) : CanonicalBosonSpace)))ᗮ = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro f hf
  rw [Submodule.mem_bot]
  apply lp.ext
  funext n
  have h0 : ⟪(lp.single 2 n (1 : ℂ) : CanonicalBosonSpace), f⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ f).mp hf _ (Submodule.subset_span ⟨n, rfl⟩)
  rw [lp.inner_single_left] at h0
  simpa using h0

/-- Canonical Fock orthonormal Hilbert basis $\{|n\rangle\}_{n \in \mathbb{N}}$ of
`CanonicalBosonSpace`. -/
def canonicalBosonBasis : HilbertBasis ℕ ℂ CanonicalBosonSpace :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_canonicalBosonVec
    orthogonal_span_canonicalBosonVec_eq_bot

@[simp, grind =] theorem canonicalBosonBasis_apply (n : ℕ) :
    canonicalBosonBasis n = lp.single 2 n (1 : ℂ) := by
  rw [canonicalBosonBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

end ConcreteBosonSpace

section CoreCalculationHelpers
variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private lemma sandwichBosonPoly_bpAnnihil_one_ketBraOpMem (ket : HilbertBasis ℕ ℂ F)
    (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    sandwichBosonPoly ket bpAnnihil 1 (ketBraOpMem ket n s n' s') =
      (Real.sqrt (n : ℝ) : ℂ) • ketBraOpMem ket (n - 1) s n' s' := by
  rw [sandwichBosonPoly_ketBraOpMem, bosonPolyStar_one, map_one, one_apply_eq_self,
    evalBosonPoly_bpAnnihil, annihilOp_basisKetMem]
  apply Subtype.ext
  rw [coe_rankOneCore, Submodule.coe_smul_of_tower, coe_basisKetMem,
    Submodule.coe_smul_of_tower, coe_basisKetMem, TauCeti.HilbertSchmidtOp.rankOne_smul_right,
    coe_ketBraOpMem, ketBraOp_def]

private lemma sandwichBosonPoly_one_bpAnnihil_ketBraOpMem (ket : HilbertBasis ℕ ℂ F)
    (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    sandwichBosonPoly ket 1 bpAnnihil (ketBraOpMem ket n s n' s') =
      (Real.sqrt (n' + 1 : ℝ) : ℂ) • ketBraOpMem ket n s (n' + 1) s' := by
  rw [sandwichBosonPoly_ketBraOpMem, bosonPolyStar_bpAnnihil, evalBosonPoly_bpCreate,
    createOp_basisKetMem, map_one, one_apply_eq_self]
  apply Subtype.ext
  rw [coe_rankOneCore, Submodule.coe_smul_of_tower, coe_basisKetMem,
    Submodule.coe_smul_of_tower, coe_basisKetMem, TauCeti.HilbertSchmidtOp.rankOne_smul_left,
    Complex.conj_ofReal, coe_ketBraOpMem, ketBraOp_def]

private lemma norm_sq_sum_ketBraOp_of_injective (ket : HilbertBasis ℕ ℂ F) (N : ℕ) (c : ℕ → ℂ)
    (f : ℕ → (ℕ × SpinSign) × (ℕ × SpinSign)) (hf : Function.Injective f) :
    ‖∑ n ∈ Finset.range N,
      c n • ketBraOp ket (f n).1.1 (f n).1.2 (f n).2.1 (f n).2.2‖ ^ 2 =
      ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [inner_sum, Complex.re_sum, Finset.sum_eq_single n]
  · rw [inner_smul_left, inner_smul_right, inner_ketBraOp]
    simp only [and_self, ↓reduceIte, mul_one]
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  · intro m _ hmn
    rw [inner_smul_left, inner_smul_right, inner_ketBraOp]
    have hneq : ¬(((f n).1.1 = (f m).1.1 ∧ (f n).1.2 = (f m).1.2) ∧
        ((f n).2.1 = (f m).2.1 ∧ (f n).2.2 = (f m).2.2)) := by
      intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact hmn (hf (Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4))).symm
    simp [hneq]
  · intro hn'
    exact absurd hn hn'

private lemma inner_sandwich_left_self (ket : HilbertBasis ℕ ℂ F) (P : BosonPoly)
    (ρ : finiteRankCore ket) :
    ⟪(sandwichBosonPoly ket P 1 (toComplexCore ket ρ) : ComplexHSOp F),
      (sandwichBosonPoly ket P 1 (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ =
      ⟪(sandwichBosonPoly ket (bosonPolyStar P * P) 1 (toComplexCore ket ρ) : ComplexHSOp F),
        (toComplexCore ket ρ : ComplexHSOp F)⟫_ℂ := by
  rw [inner_sandwichBosonPoly_right, bosonPolyStar_one, sandwichBosonPoly_sandwichBosonPoly,
    one_mul]

private lemma inner_sandwich_right_self (ket : HilbertBasis ℕ ℂ F) (P : BosonPoly)
    (ρ : finiteRankCore ket) :
    ⟪(sandwichBosonPoly ket 1 P (toComplexCore ket ρ) : ComplexHSOp F),
      (sandwichBosonPoly ket 1 P (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ =
      ⟪(sandwichBosonPoly ket 1 (P * bosonPolyStar P) (toComplexCore ket ρ) : ComplexHSOp F),
        (toComplexCore ket ρ : ComplexHSOp F)⟫_ℂ := by
  rw [inner_sandwichBosonPoly_right, bosonPolyStar_one, sandwichBosonPoly_sandwichBosonPoly,
    one_mul]

private lemma isNonposDissipator_of_inner_le {ket : HilbertBasis ℕ ℂ F}
    {D : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket}
    (hD1 : IsPolynomialDissipator ket D) (hD2 : IsSymmetricDissipator ket D)
    (h : ∀ ρ : finiteRankCore ket,
      ⟪(ρ : HermitianHS F), dissipatorOnCore ket D hD2 ρ⟫_ℝ ≤ 0) :
    IsNonposDissipator ket D hD1 hD2 :=
  (isNonposDissipator_iff ket D hD1 hD2).mpr fun ρ ↦
    ⟨h ρ, by rw [inner_formalAdjointOnCore_self]; exact h ρ⟩

end CoreCalculationHelpers

section BasicDissipatorCounterexample
variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Rank-two Hermitian core operator $\rho = 2 |0, s_+\rangle\langle 0, s_+| +
|1, s_+\rangle\langle 1, s_+|$ witnessing positivity of `basicDissipator`. -/
def rampCounterexampleState (ket : HilbertBasis ℕ ℂ F) : finiteRankCore ket :=
  (2 : ℝ) • ⟨ketBraDiag ket 0 .plus, ketBraDiag_mem_finiteRankCore ket 0 .plus⟩ +
    ⟨ketBraDiag ket 1 .plus, ketBraDiag_mem_finiteRankCore ket 1 .plus⟩

theorem rampCounterexampleState_def (ket : HilbertBasis ℕ ℂ F) :
    rampCounterexampleState ket = (2 : ℝ) • ⟨ketBraDiag ket 0 .plus,
      ketBraDiag_mem_finiteRankCore ket 0 .plus⟩ +
      ⟨ketBraDiag ket 1 .plus, ketBraDiag_mem_finiteRankCore ket 1 .plus⟩ := by rfl

@[simp, grind =] theorem coe_rampCounterexampleState (ket : HilbertBasis ℕ ℂ F) :
    (rampCounterexampleState ket : HermitianHS F) =
      (2 : ℝ) • ketBraDiag ket 0 .plus + ketBraDiag ket 1 .plus := by rfl

theorem norm_sq_rampCounterexampleState (ket : HilbertBasis ℕ ℂ F) :
    ‖(rampCounterexampleState ket : HermitianHS F)‖ ^ 2 = 5 := by
  rw [HermitianHS.norm_def, coe_rampCounterexampleState, HermitianHS.toHilbertSchmidtOp_add,
    HermitianHS.toHilbertSchmidtOp_smul, toHilbertSchmidtOp_ketBraDiag,
    toHilbertSchmidtOp_ketBraDiag, norm_sq_eq_re_inner (𝕜 := ℂ), inner_add_left,
    inner_add_right, inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left,
    inner_smul_right, inner_ketBraOp, inner_ketBraOp, inner_ketBraOp, inner_ketBraOp]
  norm_num

theorem norm_sq_commutator_rampCounterexampleState (ket : HilbertBasis ℕ ℂ F) :
    ‖(commutatorAnnihilCore ket (rampCounterexampleState ket) : ComplexHSOp F)‖ ^ 2 = 3 := by
  have hcore : toComplexCore ket (rampCounterexampleState ket) =
      (2 : ℂ) • ketBraOpMem ket 0 .plus 0 .plus + ketBraOpMem ket 1 .plus 1 .plus := by
    apply Subtype.ext
    rw [coe_toComplexCore, coe_rampCounterexampleState, HermitianHS.toHilbertSchmidtOp_add,
      HermitianHS.toHilbertSchmidtOp_smul, toHilbertSchmidtOp_ketBraDiag,
      toHilbertSchmidtOp_ketBraDiag, Submodule.coe_add, Submodule.coe_smul_of_tower,
      coe_ketBraOpMem, coe_ketBraOpMem]
    rfl
  have hcomm : commutatorAnnihilCore ket (rampCounterexampleState ket) =
      -ketBraOpMem ket 0 .plus 1 .plus -
        (Real.sqrt 2 : ℂ) • ketBraOpMem ket 1 .plus 2 .plus := by
    rw [commutatorAnnihilCore_def, hcore, map_add, map_smul, map_add, map_smul,
      sandwichBosonPoly_bpAnnihil_one_ketBraOpMem,
      sandwichBosonPoly_bpAnnihil_one_ketBraOpMem,
      sandwichBosonPoly_one_bpAnnihil_ketBraOpMem,
      sandwichBosonPoly_one_bpAnnihil_ketBraOpMem]
    norm_num
    module
  rw [hcomm, Submodule.coe_sub, Submodule.coe_neg, Submodule.coe_smul_of_tower,
    coe_ketBraOpMem, coe_ketBraOpMem, norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left,
    inner_sub_right, inner_sub_right, inner_neg_left, inner_neg_right, inner_neg_left,
    inner_neg_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_ketBraOp, inner_ketBraOp, inner_ketBraOp, inner_ketBraOp]
  simp [Complex.conj_ofReal]
  norm_num

/-- On `rampCounterexampleState ket`, the quadratic form of `basicDissipator ket` evaluates to
`1 > 0`. -/
theorem inner_basicDissipator_rampCounterexampleState_eq_one (ket : HilbertBasis ℕ ℂ F) :
    ⟪(rampCounterexampleState ket : HermitianHS F),
      dissipatorOnCore ket (basicDissipator ket)
        (isSymmetricDissipator_basicDissipator ket) (rampCounterexampleState ket)⟫_ℝ = 1 := by
  rw [inner_basicDissipator_eq_commutator_norm_sq, norm_sq_commutator_rampCounterexampleState,
    norm_sq_rampCounterexampleState]
  norm_num

/-- On `rampCounterexampleState ket`, the quadratic form of `formalAdjointOnCore` for
`basicDissipator ket` also evaluates to `1 > 0`. -/
theorem inner_formalAdjointBasicDissipator_rampCounterexampleState_eq_one
    (ket : HilbertBasis ℕ ℂ F) :
    ⟪(rampCounterexampleState ket : HermitianHS F),
      formalAdjointOnCore ket (basicDissipator ket)
        (isPolynomialDissipator_basicDissipator ket)
        (isSymmetricDissipator_basicDissipator ket) (rampCounterexampleState ket)⟫_ℝ = 1 := by
  rw [inner_formalAdjointOnCore_self, inner_basicDissipator_rampCounterexampleState_eq_one]

/-- The unshifted dissipator `basicDissipator ket` violates **H3**. -/
theorem not_isNonposDissipator_basicDissipator (ket : HilbertBasis ℕ ℂ F) :
    ¬ IsNonposDissipator ket (basicDissipator ket)
      (isPolynomialDissipator_basicDissipator ket) (isSymmetricDissipator_basicDissipator ket) := by
  rw [isNonposDissipator_iff]
  intro h
  have hle := (h (rampCounterexampleState ket)).1
  rw [inner_basicDissipator_rampCounterexampleState_eq_one] at hle
  norm_num at hle

/-- Concrete instantiation of the failure of **H3** for `basicDissipator` on
`CanonicalBosonSpace`. -/
theorem exists_counterexample_canonicalBosonSpace :
    ∃ ρ : finiteRankCore canonicalBosonBasis,
      ⟪(ρ : HermitianHS CanonicalBosonSpace),
        dissipatorOnCore canonicalBosonBasis (basicDissipator canonicalBosonBasis)
          (isSymmetricDissipator_basicDissipator canonicalBosonBasis) ρ⟫_ℝ = 1 ∧
      ¬ IsNonposDissipator canonicalBosonBasis (basicDissipator canonicalBosonBasis)
        (isPolynomialDissipator_basicDissipator canonicalBosonBasis)
        (isSymmetricDissipator_basicDissipator canonicalBosonBasis) :=
  ⟨rampCounterexampleState canonicalBosonBasis,
    inner_basicDissipator_rampCounterexampleState_eq_one canonicalBosonBasis,
    not_isNonposDissipator_basicDissipator canonicalBosonBasis⟩

end BasicDissipatorCounterexample

section SharpRepairAndSymmetricDissipator
variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Exact quadratic-form formula for the shifted dissipator $D_1 - c I$ on `finiteRankCore ket`. -/
theorem inner_shiftedBasicDissipator_eq (ket : HilbertBasis ℕ ℂ F) (c : ℝ)
    (ρ : finiteRankCore ket) :
    ⟪(ρ : HermitianHS F), dissipatorOnCore ket (shiftedBasicDissipator ket c)
        (isSymmetricDissipator_shiftedBasicDissipator ket c) ρ⟫_ℝ =
      -(1 / 2 : ℝ) * ‖(commutatorAnnihilCore ket ρ : ComplexHSOp F)‖ ^ 2 +
        (1 / 2 - c) * ‖(ρ : HermitianHS F)‖ ^ 2 := by
  have hsplit : dissipatorOnCore ket (shiftedBasicDissipator ket c)
        (isSymmetricDissipator_shiftedBasicDissipator ket c) ρ =
      dissipatorOnCore ket (basicDissipator ket) (isSymmetricDissipator_basicDissipator ket) ρ -
        c • (ρ : HermitianHS F) := by
    apply HermitianHS.ext
    rw [HermitianHS.toHilbertSchmidtOp_sub, HermitianHS.toHilbertSchmidtOp_smul,
      toHilbertSchmidtOp_dissipatorOnCore, toHilbertSchmidtOp_dissipatorOnCore,
      shiftedBasicDissipator_apply, Submodule.coe_sub, Submodule.coe_smul_of_tower,
      coe_toComplexCore]
  rw [hsplit, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    inner_basicDissipator_eq_commutator_norm_sq]
  ring

/-- The shifted dissipator $D_1 - c I$ satisfies **H3** whenever $1 / 2 \le c$. -/
theorem isNonposDissipator_shiftedBasicDissipator_of_half_le (ket : HilbertBasis ℕ ℂ F)
    {c : ℝ} (hc : 1 / 2 ≤ c) :
    IsNonposDissipator ket (shiftedBasicDissipator ket c)
      (isPolynomialDissipator_shiftedBasicDissipator ket c)
      (isSymmetricDissipator_shiftedBasicDissipator ket c) :=
  isNonposDissipator_of_inner_le _ _ fun ρ ↦ by
    rw [inner_shiftedBasicDissipator_eq]
    have hsq1 : 0 ≤ ‖(commutatorAnnihilCore ket ρ : ComplexHSOp F)‖ ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ ‖(ρ : HermitianHS F)‖ ^ 2 := sq_nonneg _
    have hc' : 1 / 2 - c ≤ 0 := sub_nonpos.mpr hc
    nlinarith

/-- $N$-mode diagonal ramp state $\rho_N = \sum_{n=0}^{N-1} (N - n) |n, s_+\rangle\langle n, s_+|$
in `finiteRankCore ket`. -/
def rampCoreState (ket : HilbertBasis ℕ ℂ F) (N : ℕ) : finiteRankCore ket :=
  ∑ n ∈ Finset.range N,
    ((N - n : ℕ) : ℝ) • ⟨ketBraDiag ket n .plus, ketBraDiag_mem_finiteRankCore ket n .plus⟩

theorem rampCoreState_def (ket : HilbertBasis ℕ ℂ F) (N : ℕ) :
    rampCoreState ket N = ∑ n ∈ Finset.range N, ((N - n : ℕ) : ℝ) •
      ⟨ketBraDiag ket n .plus, ketBraDiag_mem_finiteRankCore ket n .plus⟩ := by rfl

@[simp, grind =] theorem coe_rampCoreState (ket : HilbertBasis ℕ ℂ F) (N : ℕ) :
    (rampCoreState ket N : HermitianHS F) = ∑ n ∈ Finset.range N,
      ((N - n : ℕ) : ℝ) • ketBraDiag ket n .plus := by
  rw [rampCoreState_def, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun n _ ↦ Submodule.coe_smul_of_tower _ _

theorem norm_sq_rampCoreState (ket : HilbertBasis ℕ ℂ F) (N : ℕ) :
    ‖(rampCoreState ket N : HermitianHS F)‖ ^ 2 = ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ 2 := by
  rw [HermitianHS.norm_def, coe_rampCoreState, HermitianHS.toHilbertSchmidtOp_sum]
  simp_rw [HermitianHS.toHilbertSchmidtOp_smul, toHilbertSchmidtOp_ketBraDiag]
  have hnorm : ‖∑ n ∈ Finset.range N, (((N - n : ℕ) : ℝ) : ℂ) • ketBraOp ket n .plus n .plus‖ ^ 2 =
      ∑ n ∈ Finset.range N, ‖(((N - n : ℕ) : ℝ) : ℂ)‖ ^ 2 :=
    norm_sq_sum_ketBraOp_of_injective ket N (fun n ↦ (((N - n : ℕ) : ℝ) : ℂ))
      (fun n ↦ ((n, .plus), (n, .plus))) fun _ _ h ↦ (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).1
  rw [hnorm]; clear hnorm
  simp_rw [Complex.norm_real, Real.norm_natCast]
  induction N with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ', Nat.sub_zero]
    have hstep : ∑ k ∈ Finset.range M, ((M + 1 - (k + 1) : ℕ) : ℝ) ^ 2 =
        ∑ k ∈ Finset.range M, ((M - k : ℕ) : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Nat.succ_sub_succ_eq_sub]
    rw [hstep, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 M)]

theorem six_mul_norm_sq_rampCoreState (ket : HilbertBasis ℕ ℂ F) (N : ℕ) :
    6 * ‖(rampCoreState ket N : HermitianHS F)‖ ^ 2 =
      (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) := by
  rw [norm_sq_rampCoreState]
  induction N with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 M), mul_add, ih]; push_cast; ring

private lemma toComplexCore_rampCoreState (ket : HilbertBasis ℕ ℂ F) (N : ℕ) :
    toComplexCore ket (rampCoreState ket N) =
      ∑ n ∈ Finset.range N, (((N - n : ℕ) : ℝ) : ℂ) • ketBraOpMem ket n .plus n .plus := by
  refine Subtype.ext ?_
  rw [coe_toComplexCore, coe_rampCoreState, HermitianHS.toHilbertSchmidtOp_sum, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [HermitianHS.toHilbertSchmidtOp_smul,
    toHilbertSchmidtOp_ketBraDiag, Submodule.coe_smul_of_tower, coe_ketBraOpMem]

private lemma sandwich_bpAnnihil_one_rampCoreState (ket : HilbertBasis ℕ ℂ F) (N : ℕ) :
    sandwichBosonPoly ket bpAnnihil 1 (toComplexCore ket (rampCoreState ket N)) =
      ∑ m ∈ Finset.range N,
        ((((N - m : ℕ) : ℂ) - 1) * (Real.sqrt (m + 1 : ℝ) : ℂ)) •
          ketBraOpMem ket m .plus (m + 1) .plus := by
  rw [toComplexCore_rampCoreState, map_sum]
  simp_rw [LinearMap.map_smul, sandwichBosonPoly_bpAnnihil_one_ketBraOpMem, smul_smul,
    Complex.ofReal_natCast]
  cases N with
  | zero => simp
  | succ M =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : (((M + 1 - 0 : ℕ) : ℂ) * (Real.sqrt ((0 : ℕ) : ℝ) : ℂ)) •
        ketBraOpMem ket (0 - 1) .plus 0 .plus = 0 := by simp
    have hM : ((((M + 1 - M : ℕ) : ℂ) - 1) * (Real.sqrt ((M : ℝ) + 1) : ℂ)) •
        ketBraOpMem ket M .plus (M + 1) .plus = 0 := by
      have h1 : M + 1 - M = 1 := by omega
      simp [h1]
    rw [h0, hM, add_zero, add_zero]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m < M := Finset.mem_range.mp hm
    have hnat : M + 1 - m = (M - m) + 1 := by omega
    rw [Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub, hnat, Nat.cast_add, Nat.cast_add,
      Nat.cast_one, Nat.cast_one, add_sub_cancel_right]

private lemma sandwich_one_bpAnnihil_rampCoreState (ket : HilbertBasis ℕ ℂ F) (N : ℕ) :
    sandwichBosonPoly ket 1 bpAnnihil (toComplexCore ket (rampCoreState ket N)) =
      ∑ m ∈ Finset.range N,
        (((N - m : ℕ) : ℂ) * (Real.sqrt (m + 1 : ℝ) : ℂ)) •
          ketBraOpMem ket m .plus (m + 1) .plus := by
  rw [toComplexCore_rampCoreState, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [LinearMap.map_smul, sandwichBosonPoly_one_bpAnnihil_ketBraOpMem, smul_smul,
      Complex.ofReal_natCast]

theorem two_mul_norm_sq_commutator_rampCoreState (ket : HilbertBasis ℕ ℂ F) (N : ℕ) :
    2 * ‖(commutatorAnnihilCore ket (rampCoreState ket N) : ComplexHSOp F)‖ ^ 2 =
      (N : ℝ) * ((N : ℝ) + 1) := by
  have hcomm : commutatorAnnihilCore ket (rampCoreState ket N) =
      -∑ m ∈ Finset.range N,
        (Real.sqrt (m + 1 : ℝ) : ℂ) • ketBraOpMem ket m .plus (m + 1) .plus := by
    rw [commutatorAnnihilCore_def, sandwich_bpAnnihil_one_rampCoreState,
      sandwich_one_bpAnnihil_rampCoreState, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← sub_smul, ← neg_smul]; congr 1; ring
  have hcoe : (commutatorAnnihilCore ket (rampCoreState ket N) : ComplexHSOp F) =
      -∑ m ∈ Finset.range N,
        (Real.sqrt (m + 1 : ℝ) : ℂ) • ketBraOp ket m .plus (m + 1) .plus := by
    rw [hcomm, Submodule.coe_neg, Submodule.coe_sum]
    exact congrArg Neg.neg <| Finset.sum_congr rfl fun m _ ↦ by
      rw [Submodule.coe_smul_of_tower, coe_ketBraOpMem]
  have hnorm := norm_sq_sum_ketBraOp_of_injective ket N
    (fun m ↦ (Real.sqrt (m + 1 : ℝ) : ℂ))
    (fun m ↦ ((m, .plus), (m + 1, .plus))) fun _ _ h ↦ (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).1
  have hsq : ∀ m : ℕ, ‖(Real.sqrt (m + 1 : ℝ) : ℂ)‖ ^ 2 = (m : ℝ) + 1 := fun m ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  rw [hcoe, norm_neg, hnorm]; simp_rw [hsq]
  clear hcomm hcoe hnorm hsq
  induction N with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- Sharp characterization of **H3** for the shifted dissipator `shiftedBasicDissipator ket c`:
nonpositivity holds on `finiteRankCore ket` if and only if $1 / 2 \le c$. -/
theorem isNonposDissipator_shiftedBasicDissipator_iff (ket : HilbertBasis ℕ ℂ F) (c : ℝ) :
    IsNonposDissipator ket (shiftedBasicDissipator ket c)
      (isPolynomialDissipator_shiftedBasicDissipator ket c)
      (isSymmetricDissipator_shiftedBasicDissipator ket c) ↔ 1 / 2 ≤ c := by
  refine ⟨fun h ↦ ?_, isNonposDissipator_shiftedBasicDissipator_of_half_le ket⟩
  rw [isNonposDissipator_iff] at h
  by_contra hc
  have hcpos : 0 < 1 / 2 - c := sub_pos.mpr (lt_of_not_ge hc)
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / (2 * (1 / 2 - c)) + 1)
  have hinner := (h (rampCoreState ket N)).1
  have hval : 12 * ⟪(rampCoreState ket N : HermitianHS F),
      dissipatorOnCore ket (shiftedBasicDissipator ket c)
        (isSymmetricDissipator_shiftedBasicDissipator ket c) (rampCoreState ket N)⟫_ℝ =
      (N : ℝ) * ((N : ℝ) + 1) * (2 * (1 / 2 - c) * (2 * (N : ℝ) + 1) - 3) := by
    rw [inner_shiftedBasicDissipator_eq]
    have h1 : ‖(commutatorAnnihilCore ket (rampCoreState ket N) : ComplexHSOp F)‖ ^ 2 =
        (N : ℝ) * ((N : ℝ) + 1) / 2 := by
      linarith [two_mul_norm_sq_commutator_rampCoreState ket N]
    have h2 : ‖(rampCoreState ket N : HermitianHS F)‖ ^ 2 =
        (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) / 6 := by
      linarith [six_mul_norm_sq_rampCoreState ket N]
    rw [h1, h2]; ring
  have hpos_factor : 0 < 2 * (1 / 2 - c) * (2 * (N : ℝ) + 1) - 3 := by
    have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * (1 / 2 - c))).mp
      (by linarith : 3 / (2 * (1 / 2 - c)) < 2 * (N : ℝ) + 1)
    linarith
  have hNN1 : (0 : ℝ) < (N : ℝ) * ((N : ℝ) + 1) := by
    have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
    positivity
  linarith [mul_pos hNN1 hpos_factor]

private lemma complexCoreStar_commutatorAnnihilCore (ket : HilbertBasis ℕ ℂ F)
    (ρ : finiteRankCore ket) :
    complexCoreStar ket (commutatorAnnihilCore ket ρ) =
      -commutatorPoly ket bpCreate (toComplexCore ket ρ) := by
  rw [commutatorAnnihilCore_def, commutatorPoly_apply, map_sub,
    complexCoreStar_sandwichBosonPoly, complexCoreStar_sandwichBosonPoly,
    bosonPolyStar_one, bosonPolyStar_bpAnnihil, complexCoreStar_toComplexCore, neg_sub]

/-- For every $\rho \in \mathcal{D}$, $\|[a^\dagger, \rho]\|_{\mathrm{HS}} =
\|[a, \rho]\|_{\mathrm{HS}}$. -/
theorem norm_commutatorPoly_bpCreate_eq (ket : HilbertBasis ℕ ℂ F) (ρ : finiteRankCore ket) :
    ‖(commutatorPoly ket bpCreate (toComplexCore ket ρ) : ComplexHSOp F)‖ =
      ‖(commutatorAnnihilCore ket ρ : ComplexHSOp F)‖ := by
  have h := congrArg (fun T : finiteRankComplexCore ket ↦ ‖(T : ComplexHSOp F)‖)
    (complexCoreStar_commutatorAnnihilCore ket ρ)
  rw [Submodule.coe_neg, norm_neg, coe_complexCoreStar, hsAdjoint.norm_map] at h
  exact h.symm

/-- Exact commutator-norm identity for the adjoint-swap dissipator $D_{a^\dagger}$ on
`finiteRankCore ket`. -/
theorem inner_adjointSwapDissipator_eq_commutator_norm_sq (ket : HilbertBasis ℕ ℂ F)
    (ρ : finiteRankCore ket) :
    ⟪(ρ : HermitianHS F), dissipatorOnCore ket (adjointSwapDissipator ket)
        (isSymmetricDissipator_adjointSwapDissipator ket) ρ⟫_ℝ =
      -(1 / 2 : ℝ) * ‖(commutatorPoly ket bpCreate (toComplexCore ket ρ) : ComplexHSOp F)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖(ρ : HermitianHS F)‖ ^ 2 := by
  have hdiff : dissipatorOnCore ket (adjointSwapDissipator ket)
        (isSymmetricDissipator_adjointSwapDissipator ket) ρ =
      formalAdjointOnCore ket (basicDissipator ket) (isPolynomialDissipator_basicDissipator ket)
        (isSymmetricDissipator_basicDissipator ket) ρ - (ρ : HermitianHS F) := by
    apply HermitianHS.ext
    rw [HermitianHS.toHilbertSchmidtOp_sub, toHilbertSchmidtOp_dissipatorOnCore,
      toHilbertSchmidtOp_formalAdjointOnCore_basicDissipator_eq_adjointSwap, Submodule.coe_add,
      coe_toComplexCore, add_sub_cancel_right]
  rw [hdiff, inner_sub_right, real_inner_self_eq_norm_sq,
    inner_formalAdjointBasicDissipator_eq_commutator_norm_sq, norm_commutatorPoly_bpCreate_eq]
  ring

/-- Exact commutator-norm identity $\langle \rho, D_{\mathrm{sym}} \rho \rangle_{\mathrm{HS}} =
-\|[a, \rho]\|_{\mathrm{HS}}^2$ on `finiteRankCore ket`. -/
theorem inner_symmetricDissipator_eq (ket : HilbertBasis ℕ ℂ F) (ρ : finiteRankCore ket) :
    ⟪(ρ : HermitianHS F), dissipatorOnCore ket (symmetricDissipator ket)
        (isSymmetricDissipator_symmetricDissipator ket) ρ⟫_ℝ =
      -‖(commutatorAnnihilCore ket ρ : ComplexHSOp F)‖ ^ 2 := by
  have hsum : dissipatorOnCore ket (symmetricDissipator ket)
        (isSymmetricDissipator_symmetricDissipator ket) ρ =
      dissipatorOnCore ket (basicDissipator ket) (isSymmetricDissipator_basicDissipator ket) ρ +
        dissipatorOnCore ket (adjointSwapDissipator ket)
          (isSymmetricDissipator_adjointSwapDissipator ket) ρ := by
    apply HermitianHS.ext
    rw [HermitianHS.toHilbertSchmidtOp_add, toHilbertSchmidtOp_dissipatorOnCore,
      toHilbertSchmidtOp_dissipatorOnCore, toHilbertSchmidtOp_dissipatorOnCore,
      symmetricDissipator_apply, Submodule.coe_add]
  rw [hsum, inner_add_right, inner_basicDissipator_eq_commutator_norm_sq,
    inner_adjointSwapDissipator_eq_commutator_norm_sq, norm_commutatorPoly_bpCreate_eq]
  ring

/-- The symmetrized dissipator `symmetricDissipator ket` satisfies **H3**. -/
theorem isNonposDissipator_symmetricDissipator (ket : HilbertBasis ℕ ℂ F) :
    IsNonposDissipator ket (symmetricDissipator ket)
      (isPolynomialDissipator_symmetricDissipator ket)
      (isSymmetricDissipator_symmetricDissipator ket) :=
  isNonposDissipator_of_inner_le _ _ fun ρ ↦ by
    rw [inner_symmetricDissipator_eq]
    exact neg_nonpos.mpr (sq_nonneg _)

end SharpRepairAndSymmetricDissipator

section RemarkCounterexamplesAndLindbladRepairs
variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The identity dissipator `LinearMap.id` (corresponding to $Q = R = 1$ with $Q = R^*$)
satisfies **H1–H2** yet violates **H3**. -/
theorem not_isNonposDissipator_id (ket : HilbertBasis ℕ ℂ F) :
    ¬ IsNonposDissipator ket LinearMap.id
      (isPolynomialDissipator_id ket) (isSymmetricDissipator_id ket) := by
  rw [isNonposDissipator_iff]; intro h
  let ρ : finiteRankCore ket :=
    ⟨ketBraDiag ket 0 .plus, ketBraDiag_mem_finiteRankCore ket 0 .plus⟩
  have hle := (h ρ).1
  have hid : dissipatorOnCore ket LinearMap.id (isSymmetricDissipator_id ket) ρ =
      (ρ : HermitianHS F) := HermitianHS.ext <| by
    rw [toHilbertSchmidtOp_dissipatorOnCore, LinearMap.id_apply, coe_toComplexCore]
  have hval : ⟪(ρ : HermitianHS F), (ρ : HermitianHS F)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, HermitianHS.norm_def]
    change ‖(ketBraDiag ket 0 .plus).toHilbertSchmidtOp‖ ^ 2 = 1
    rw [toHilbertSchmidtOp_ketBraDiag, norm_ketBraOp, one_pow]
  rw [hid, hval] at hle; norm_num at hle

/-- Negated sandwich dissipator $- \sigma_1 T \sigma_1$ on `finiteRankComplexCore ket`. -/
def negPauliSigma1Sandwich (ket : HilbertBasis ℕ ℂ F) :
    finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket :=
  -sandwichBosonPoly ket (bosonPolyStar (bpMat pauliSigma1Mat)) (bpMat pauliSigma1Mat)

theorem negPauliSigma1Sandwich_def (ket : HilbertBasis ℕ ℂ F) :
    negPauliSigma1Sandwich ket = -sandwichBosonPoly ket (bosonPolyStar (bpMat pauliSigma1Mat))
      (bpMat pauliSigma1Mat) := by rfl

theorem isPolynomialDissipator_negPauliSigma1Sandwich (ket : HilbertBasis ℕ ℂ F) :
    IsPolynomialDissipator ket (negPauliSigma1Sandwich ket) :=
  (isPolynomialDissipator_sandwichBosonPoly ket _ _).neg

theorem isSymmetricDissipator_negPauliSigma1Sandwich (ket : HilbertBasis ℕ ℂ F) :
    IsSymmetricDissipator ket (negPauliSigma1Sandwich ket) := by
  rw [isSymmetricDissipator_iff_complexCoreStar]; intro T
  rw [negPauliSigma1Sandwich_def, LinearMap.neg_apply, LinearMap.neg_apply, map_neg,
    complexCoreStar_sandwichBosonPoly, bosonPolyStar_bosonPolyStar]

private lemma eval_bpMat_pauliSigma1_plus (ket : HilbertBasis ℕ ℂ F) :
    evalBosonPoly ket (bpMat pauliSigma1Mat) (basisKetMem ket 0 .plus) =
      basisKetMem ket 0 .minus := Subtype.ext <| by
  rw [evalBosonPoly_bpMat, coe_spinMatOp_apply, coe_basisKetMem, basisKet_def,
    HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply, pauliSigma1_spinVec_plus,
    ← basisKet_def, coe_basisKetMem]

private lemma eval_bpMat_pauliSigma1_minus (ket : HilbertBasis ℕ ℂ F) :
    evalBosonPoly ket (bpMat pauliSigma1Mat) (basisKetMem ket 0 .minus) =
      basisKetMem ket 0 .plus := Subtype.ext <| by
  rw [evalBosonPoly_bpMat, coe_spinMatOp_apply, coe_basisKetMem, basisKet_def,
    HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply, pauliSigma1_spinVec_minus,
    ← basisKet_def, coe_basisKetMem]

private lemma rankOneCore_basisKetMem (ket : HilbertBasis ℕ ℂ F)
    (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign) :
    rankOneCore ket (basisKetMem ket n' s') (basisKetMem ket n s) =
      ketBraOpMem ket n s n' s' := Subtype.ext <| by
  rw [coe_rankOneCore, coe_basisKetMem, coe_basisKetMem, coe_ketBraOpMem, ketBraOp_def]

/-- Hermitian state $|0, s_+\rangle\langle 0, s_+| - |0, s_-\rangle\langle 0, s_-|$ witnessing
failure of **H3** for `negPauliSigma1Sandwich`. -/
def sigma1CounterexampleState (ket : HilbertBasis ℕ ℂ F) : finiteRankCore ket :=
  ⟨ketBraDiag ket 0 .plus - ketBraDiag ket 0 .minus,
    Submodule.sub_mem _ (ketBraDiag_mem_finiteRankCore ket 0 .plus)
      (ketBraDiag_mem_finiteRankCore ket 0 .minus)⟩

theorem sigma1CounterexampleState_def (ket : HilbertBasis ℕ ℂ F) :
    sigma1CounterexampleState ket = ⟨ketBraDiag ket 0 .plus - ketBraDiag ket 0 .minus,
      Submodule.sub_mem _ (ketBraDiag_mem_finiteRankCore ket 0 .plus)
        (ketBraDiag_mem_finiteRankCore ket 0 .minus)⟩ := by rfl

theorem not_isNonposDissipator_negPauliSigma1Sandwich (ket : HilbertBasis ℕ ℂ F) :
    ¬ IsNonposDissipator ket (negPauliSigma1Sandwich ket)
      (isPolynomialDissipator_negPauliSigma1Sandwich ket)
      (isSymmetricDissipator_negPauliSigma1Sandwich ket) := by
  rw [isNonposDissipator_iff]; intro h
  have hle := (h (sigma1CounterexampleState ket)).1
  have hcore : toComplexCore ket (sigma1CounterexampleState ket) =
      ketBraOpMem ket 0 .plus 0 .plus - ketBraOpMem ket 0 .minus 0 .minus := Subtype.ext <| by
    rw [coe_toComplexCore, sigma1CounterexampleState_def]
    change (ketBraDiag ket 0 .plus - ketBraDiag ket 0 .minus).toHilbertSchmidtOp = _
    rw [HermitianHS.toHilbertSchmidtOp_sub, toHilbertSchmidtOp_ketBraDiag,
      toHilbertSchmidtOp_ketBraDiag, Submodule.coe_sub, coe_ketBraOpMem, coe_ketBraOpMem]
  have hs1 : sandwichBosonPoly ket (bosonPolyStar (bpMat pauliSigma1Mat)) (bpMat pauliSigma1Mat)
      (ketBraOpMem ket 0 .plus 0 .plus) = ketBraOpMem ket 0 .minus 0 .minus := by
    rw [sandwichBosonPoly_ketBraOpMem, bosonPolyStar_bpMat, conjTranspose_pauliSigma1Mat,
      eval_bpMat_pauliSigma1_plus, rankOneCore_basisKetMem]
  have hs2 : sandwichBosonPoly ket (bosonPolyStar (bpMat pauliSigma1Mat)) (bpMat pauliSigma1Mat)
      (ketBraOpMem ket 0 .minus 0 .minus) = ketBraOpMem ket 0 .plus 0 .plus := by
    rw [sandwichBosonPoly_ketBraOpMem, bosonPolyStar_bpMat, conjTranspose_pauliSigma1Mat,
      eval_bpMat_pauliSigma1_minus, rankOneCore_basisKetMem]
  have hfix : dissipatorOnCore ket (negPauliSigma1Sandwich ket)
        (isSymmetricDissipator_negPauliSigma1Sandwich ket) (sigma1CounterexampleState ket) =
      (sigma1CounterexampleState ket : HermitianHS F) := HermitianHS.ext <| by
    rw [toHilbertSchmidtOp_dissipatorOnCore, negPauliSigma1Sandwich_def, hcore,
      LinearMap.neg_apply, map_sub, hs1, hs2, neg_sub, ← hcore, coe_toComplexCore]
  have hnorm : ⟪(sigma1CounterexampleState ket : HermitianHS F),
      (sigma1CounterexampleState ket : HermitianHS F)⟫_ℝ = 2 := by
    rw [real_inner_self_eq_norm_sq, HermitianHS.norm_def]
    change ‖(ketBraDiag ket 0 .plus - ketBraDiag ket 0 .minus).toHilbertSchmidtOp‖ ^ 2 = 2
    rw [HermitianHS.toHilbertSchmidtOp_sub, toHilbertSchmidtOp_ketBraDiag,
      toHilbertSchmidtOp_ketBraDiag, norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left,
      inner_sub_right, inner_sub_right, inner_ketBraOp, inner_ketBraOp, inner_ketBraOp,
      inner_ketBraOp]
    norm_num
  rw [hfix, hnorm] at hle; norm_num at hle

/-- Pure anticommutator damping $-\frac{1}{2}(R^* R T + T R^* R)$ on
`finiteRankComplexCore ket`. -/
def anticommutatorDampingDissipator (ket : HilbertBasis ℕ ℂ F) (R : BosonPoly) :
    finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket :=
  -(1 / 2 : ℂ) • (sandwichBosonPoly ket (bosonPolyStar R * R) 1 +
    sandwichBosonPoly ket 1 (bosonPolyStar R * R))

theorem anticommutatorDampingDissipator_def (ket : HilbertBasis ℕ ℂ F) (R : BosonPoly) :
    anticommutatorDampingDissipator ket R = -(1 / 2 : ℂ) •
      (sandwichBosonPoly ket (bosonPolyStar R * R) 1 +
        sandwichBosonPoly ket 1 (bosonPolyStar R * R)) := by rfl

theorem isPolynomialDissipator_anticommutatorDampingDissipator (ket : HilbertBasis ℕ ℂ F)
    (R : BosonPoly) :
    IsPolynomialDissipator ket (anticommutatorDampingDissipator ket R) := by
  rw [anticommutatorDampingDissipator_def]
  exact ((isPolynomialDissipator_sandwichBosonPoly ket _ _).add
    (isPolynomialDissipator_sandwichBosonPoly ket _ _)).smul _

theorem isSymmetricDissipator_anticommutatorDampingDissipator (ket : HilbertBasis ℕ ℂ F)
    (R : BosonPoly) :
    IsSymmetricDissipator ket (anticommutatorDampingDissipator ket R) := by
  rw [isSymmetricDissipator_iff_complexCoreStar]
  intro T
  have hstar : bosonPolyStar (bosonPolyStar R * R) = bosonPolyStar R * R := by
    rw [bosonPolyStar_mul, bosonPolyStar_bosonPolyStar]
  have hs : (starRingEnd ℂ) (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
    rw [map_neg, one_div, map_inv₀, map_ofNat, ← one_div]
  simp only [anticommutatorDampingDissipator_def, LinearMap.smul_apply, LinearMap.add_apply,
    map_smulₛₗ, map_add, complexCoreStar_sandwichBosonPoly, bosonPolyStar_one, hstar, hs,
    add_comm]

theorem inner_anticommutatorDampingDissipator_eq (ket : HilbertBasis ℕ ℂ F) (R : BosonPoly)
    (ρ : finiteRankCore ket) :
    ⟪(ρ : HermitianHS F), dissipatorOnCore ket (anticommutatorDampingDissipator ket R)
        (isSymmetricDissipator_anticommutatorDampingDissipator ket R) ρ⟫_ℝ =
      -‖(sandwichBosonPoly ket R 1 (toComplexCore ket ρ) : ComplexHSOp F)‖ ^ 2 := by
  have h1 : ⟪(ρ : HermitianHS F).toHilbertSchmidtOp,
      (sandwichBosonPoly ket (bosonPolyStar R * R) 1 (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ =
      ⟪(sandwichBosonPoly ket R 1 (toComplexCore ket ρ) : ComplexHSOp F),
        (sandwichBosonPoly ket R 1 (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ := by
    rw [← coe_toComplexCore ket ρ, ← inner_conj_symm (𝕜 := ℂ), ← inner_sandwich_left_self]
    exact Complex.conj_eq_iff_im.mpr (inner_self_im (𝕜 := ℂ) _)
  have h2 : ⟪(ρ : HermitianHS F).toHilbertSchmidtOp,
      (sandwichBosonPoly ket 1 (bosonPolyStar R * R) (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ =
      ⟪(sandwichBosonPoly ket 1 (bosonPolyStar R) (toComplexCore ket ρ) : ComplexHSOp F),
        (sandwichBosonPoly ket 1 (bosonPolyStar R) (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ := by
    have hst : bosonPolyStar R * R = bosonPolyStar R * bosonPolyStar (bosonPolyStar R) := by
      rw [bosonPolyStar_bosonPolyStar]
    rw [← coe_toComplexCore ket ρ, ← inner_conj_symm (𝕜 := ℂ), hst, ← inner_sandwich_right_self]
    exact Complex.conj_eq_iff_im.mpr (inner_self_im (𝕜 := ℂ) _)
  have hstar_norm : ‖(sandwichBosonPoly ket 1 (bosonPolyStar R) (toComplexCore ket ρ) :
      ComplexHSOp F)‖ =
      ‖(sandwichBosonPoly ket R 1 (toComplexCore ket ρ) : ComplexHSOp F)‖ := by
    have hcs : complexCoreStar ket (sandwichBosonPoly ket R 1 (toComplexCore ket ρ)) =
        sandwichBosonPoly ket 1 (bosonPolyStar R) (toComplexCore ket ρ) := by
      rw [complexCoreStar_sandwichBosonPoly, bosonPolyStar_one, complexCoreStar_toComplexCore]
    rw [← hcs, coe_complexCoreStar, hsAdjoint.norm_map]
  have hinner : ∀ v : ComplexHSOp F, ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := fun v ↦
    Complex.ext (by rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ), Complex.ofReal_re])
      (by rw [← RCLike.im_to_complex, inner_self_im, Complex.ofReal_im])
  have hhalf : -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [HermitianHS.inner_def, toHilbertSchmidtOp_dissipatorOnCore,
    anticommutatorDampingDissipator_def, LinearMap.smul_apply, LinearMap.add_apply,
    Submodule.coe_smul_of_tower, Submodule.coe_add, inner_smul_right, inner_add_right, h1, h2,
    hinner, hinner, hstar_norm, hhalf, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  ring

/-- Anticommutator damping satisfies **H3**. -/
theorem isNonposDissipator_anticommutatorDampingDissipator (ket : HilbertBasis ℕ ℂ F)
    (R : BosonPoly) :
    IsNonposDissipator ket (anticommutatorDampingDissipator ket R)
      (isPolynomialDissipator_anticommutatorDampingDissipator ket R)
      (isSymmetricDissipator_anticommutatorDampingDissipator ket R) :=
  isNonposDissipator_of_inner_le _ _ fun ρ ↦ by
    rw [inner_anticommutatorDampingDissipator_eq]
    exact neg_nonpos.mpr (sq_nonneg _)

private lemma sandwichBosonPoly_add_left_apply (ket : HilbertBasis ℕ ℂ F) (Q₁ Q₂ R : BosonPoly)
    (T : finiteRankComplexCore ket) :
    sandwichBosonPoly ket (Q₁ + Q₂) R T =
      sandwichBosonPoly ket Q₁ R T + sandwichBosonPoly ket Q₂ R T := by
  rw [sandwichBosonPoly_add_left, LinearMap.add_apply]

private lemma sandwichBosonPoly_add_right_apply (ket : HilbertBasis ℕ ℂ F) (Q R₁ R₂ : BosonPoly)
    (T : finiteRankComplexCore ket) :
    sandwichBosonPoly ket Q (R₁ + R₂) T =
      sandwichBosonPoly ket Q R₁ T + sandwichBosonPoly ket Q R₂ T := by
  rw [sandwichBosonPoly_add_right, LinearMap.add_apply]

private lemma sandwichBosonPoly_annihil_create_one_apply (ket : HilbertBasis ℕ ℂ F)
    (T : finiteRankComplexCore ket) :
    sandwichBosonPoly ket (bpAnnihil * bpCreate) 1 T =
      sandwichBosonPoly ket bpNumber 1 T + T := by
  rw [sandwichBosonPoly_annihil_create_one, LinearMap.add_apply, LinearMap.id_apply]

private lemma sandwichBosonPoly_one_annihil_create_apply (ket : HilbertBasis ℕ ℂ F)
    (T : finiteRankComplexCore ket) :
    sandwichBosonPoly ket 1 (bpAnnihil * bpCreate) T =
      sandwichBosonPoly ket 1 bpNumber T + T := by
  rw [sandwichBosonPoly_one_annihil_create, LinearMap.add_apply, LinearMap.id_apply]

private lemma re_inner_self_eq_of_star {ket : HilbertBasis ℕ ℂ F}
    {S T : finiteRankComplexCore ket} (h : complexCoreStar ket S = T) :
    (⟪(S : ComplexHSOp F), (S : ComplexHSOp F)⟫_ℂ).re =
      (⟪(T : ComplexHSOp F), (T : ComplexHSOp F)⟫_ℂ).re := by
  have ha := norm_sq_eq_re_inner (𝕜 := ℂ) (S : ComplexHSOp F)
  have hb := norm_sq_eq_re_inner (𝕜 := ℂ) (T : ComplexHSOp F)
  rw [RCLike.re_to_complex] at ha hb
  rw [← ha, ← hb, ← h, coe_complexCoreStar, hsAdjoint.norm_map]

/-- Self-adjoint Lindblad generator $L T L - \frac{1}{2}(L^2 T + T L^2)$ on
`finiteRankComplexCore ket`. -/
def selfAdjointLindbladDissipator (ket : HilbertBasis ℕ ℂ F) (L : BosonPoly) :
    finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket :=
  sandwichBosonPoly ket L L - (1 / 2 : ℂ) • sandwichBosonPoly ket (L * L) 1 -
    (1 / 2 : ℂ) • sandwichBosonPoly ket 1 (L * L)

theorem selfAdjointLindbladDissipator_def (ket : HilbertBasis ℕ ℂ F) (L : BosonPoly) :
    selfAdjointLindbladDissipator ket L = sandwichBosonPoly ket L L -
      (1 / 2 : ℂ) • sandwichBosonPoly ket (L * L) 1 -
      (1 / 2 : ℂ) • sandwichBosonPoly ket 1 (L * L) := by rfl

@[simp, grind =] theorem selfAdjointLindbladDissipator_apply (ket : HilbertBasis ℕ ℂ F)
    (L : BosonPoly) (T : finiteRankComplexCore ket) :
    selfAdjointLindbladDissipator ket L T = sandwichBosonPoly ket L L T -
      (1 / 2 : ℂ) • sandwichBosonPoly ket (L * L) 1 T -
      (1 / 2 : ℂ) • sandwichBosonPoly ket 1 (L * L) T := by rfl

theorem isPolynomialDissipator_selfAdjointLindbladDissipator (ket : HilbertBasis ℕ ℂ F)
    (L : BosonPoly) : IsPolynomialDissipator ket (selfAdjointLindbladDissipator ket L) := by
  rw [selfAdjointLindbladDissipator_def]
  exact ((isPolynomialDissipator_sandwichBosonPoly ket L L).sub
    ((isPolynomialDissipator_sandwichBosonPoly ket (L * L) 1).smul _)).sub
    ((isPolynomialDissipator_sandwichBosonPoly ket 1 (L * L)).smul _)

theorem isSymmetricDissipator_selfAdjointLindbladDissipator (ket : HilbertBasis ℕ ℂ F)
    {L : BosonPoly} (hL : bosonPolyStar L = L) :
    IsSymmetricDissipator ket (selfAdjointLindbladDissipator ket L) := by
  rw [isSymmetricDissipator_iff_complexCoreStar]
  intro T
  have hL2 : bosonPolyStar (L * L) = L * L := by rw [bosonPolyStar_mul, hL]
  have hs : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
    rw [one_div, map_inv₀, map_ofNat, ← one_div]
  simp only [selfAdjointLindbladDissipator_apply, map_sub, map_smulₛₗ,
    complexCoreStar_sandwichBosonPoly, hL, bosonPolyStar_one, hL2, hs]
  exact sub_right_comm _ _ _

/-- General symmetrized-anticommutator Lindblad channel
$L T L^* - \frac{1}{4}(L^* L + L L^*) T - \frac{1}{4} T (L^* L + L L^*)$ on
`finiteRankComplexCore ket`. -/
def lindbladDissipator (ket : HilbertBasis ℕ ℂ F) (L : BosonPoly) :
    finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket :=
  sandwichBosonPoly ket L (bosonPolyStar L) -
    (1 / 4 : ℂ) • sandwichBosonPoly ket (bosonPolyStar L * L + L * bosonPolyStar L) 1 -
    (1 / 4 : ℂ) • sandwichBosonPoly ket 1 (bosonPolyStar L * L + L * bosonPolyStar L)

theorem lindbladDissipator_def (ket : HilbertBasis ℕ ℂ F) (L : BosonPoly) :
    lindbladDissipator ket L = sandwichBosonPoly ket L (bosonPolyStar L) -
      (1 / 4 : ℂ) • sandwichBosonPoly ket (bosonPolyStar L * L + L * bosonPolyStar L) 1 -
      (1 / 4 : ℂ) • sandwichBosonPoly ket 1 (bosonPolyStar L * L + L * bosonPolyStar L) := by rfl

@[simp, grind =] theorem lindbladDissipator_apply (ket : HilbertBasis ℕ ℂ F) (L : BosonPoly)
    (T : finiteRankComplexCore ket) :
    lindbladDissipator ket L T = sandwichBosonPoly ket L (bosonPolyStar L) T -
      (1 / 4 : ℂ) • sandwichBosonPoly ket (bosonPolyStar L * L + L * bosonPolyStar L) 1 T -
      (1 / 4 : ℂ) • sandwichBosonPoly ket 1 (bosonPolyStar L * L + L * bosonPolyStar L) T := by rfl

private lemma lindbladDissipator_apply_expand (ket : HilbertBasis ℕ ℂ F) (L : BosonPoly)
    (T : finiteRankComplexCore ket) :
    lindbladDissipator ket L T = sandwichBosonPoly ket L (bosonPolyStar L) T -
      (1 / 4 : ℂ) • (sandwichBosonPoly ket (bosonPolyStar L * L) 1 T +
        sandwichBosonPoly ket (L * bosonPolyStar L) 1 T) -
      (1 / 4 : ℂ) • (sandwichBosonPoly ket 1 (bosonPolyStar L * L) T +
        sandwichBosonPoly ket 1 (L * bosonPolyStar L) T) := by
  rw [lindbladDissipator_apply, sandwichBosonPoly_add_left_apply, sandwichBosonPoly_add_right_apply]

theorem isPolynomialDissipator_lindbladDissipator (ket : HilbertBasis ℕ ℂ F) (L : BosonPoly) :
    IsPolynomialDissipator ket (lindbladDissipator ket L) := by
  rw [lindbladDissipator_def]
  exact ((isPolynomialDissipator_sandwichBosonPoly ket _ _).sub
    ((isPolynomialDissipator_sandwichBosonPoly ket _ _).smul _)).sub
    ((isPolynomialDissipator_sandwichBosonPoly ket _ _).smul _)

theorem isSymmetricDissipator_lindbladDissipator (ket : HilbertBasis ℕ ℂ F) (L : BosonPoly) :
    IsSymmetricDissipator ket (lindbladDissipator ket L) := by
  rw [isSymmetricDissipator_iff_complexCoreStar]
  intro T
  have hstar : bosonPolyStar (bosonPolyStar L * L + L * bosonPolyStar L) =
      bosonPolyStar L * L + L * bosonPolyStar L := by
    rw [bosonPolyStar_add, bosonPolyStar_mul, bosonPolyStar_mul, bosonPolyStar_bosonPolyStar,
      add_comm]
  have hs : (starRingEnd ℂ) (1 / 4 : ℂ) = 1 / 4 := by
    rw [one_div, map_inv₀, map_ofNat, ← one_div]
  simp only [lindbladDissipator_apply, map_sub, map_smulₛₗ, complexCoreStar_sandwichBosonPoly,
    bosonPolyStar_bosonPolyStar, bosonPolyStar_one, hstar, hs]
  exact sub_right_comm _ _ _

theorem formalAdjointComplexDissipator_lindbladDissipator (ket : HilbertBasis ℕ ℂ F)
    (L : BosonPoly) :
    formalAdjointComplexDissipator ket (lindbladDissipator ket L) =
      lindbladDissipator ket (bosonPolyStar L) := by
  refine formalAdjointComplexDissipator_eq_of_inner ket _ _
    (isPolynomialDissipator_lindbladDissipator ket L) fun S T ↦ ?_
  have hstar : bosonPolyStar (bosonPolyStar L * L + L * bosonPolyStar L) =
      bosonPolyStar L * L + L * bosonPolyStar L := by
    rw [bosonPolyStar_add, bosonPolyStar_mul, bosonPolyStar_mul, bosonPolyStar_bosonPolyStar,
      add_comm]
  have hs : (starRingEnd ℂ) (1 / 4 : ℂ) = 1 / 4 := by
    rw [one_div, map_inv₀, map_ofNat, ← one_div]
  simp only [lindbladDissipator_apply, Submodule.coe_sub, Submodule.coe_smul_of_tower,
    inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left, hs,
    inner_sandwichBosonPoly_right, bosonPolyStar_bosonPolyStar, bosonPolyStar_one, hstar]
  rw [add_comm (L * bosonPolyStar L)]

private lemma lindblad_left_norm_re (ket : HilbertBasis ℕ ℂ F) (L : BosonPoly)
    (ρ : finiteRankCore ket) :
    (⟪(sandwichBosonPoly ket (bosonPolyStar L) 1 (toComplexCore ket ρ) : ComplexHSOp F),
      (sandwichBosonPoly ket (bosonPolyStar L) 1 (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re =
      (⟪(ρ : HermitianHS F).toHilbertSchmidtOp,
        (sandwichBosonPoly ket (L * bosonPolyStar L) 1 (toComplexCore ket ρ) :
          ComplexHSOp F)⟫_ℂ).re := by
  have h := inner_sandwich_left_self ket (bosonPolyStar L) ρ
  rw [bosonPolyStar_bosonPolyStar] at h
  rw [h, ← inner_conj_symm (𝕜 := ℂ), Complex.conj_re, coe_toComplexCore]

private lemma lindblad_right_norm_re (ket : HilbertBasis ℕ ℂ F) (L : BosonPoly)
    (ρ : finiteRankCore ket) :
    (⟪(sandwichBosonPoly ket 1 (bosonPolyStar L) (toComplexCore ket ρ) : ComplexHSOp F),
      (sandwichBosonPoly ket 1 (bosonPolyStar L) (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re =
      (⟪(ρ : HermitianHS F).toHilbertSchmidtOp,
        (sandwichBosonPoly ket 1 (bosonPolyStar L * L) (toComplexCore ket ρ) :
          ComplexHSOp F)⟫_ℂ).re := by
  have h := inner_sandwich_right_self ket (bosonPolyStar L) ρ
  rw [bosonPolyStar_bosonPolyStar] at h
  rw [h, ← inner_conj_symm (𝕜 := ℂ), Complex.conj_re, coe_toComplexCore]

private lemma lindblad_star_left_re (ket : HilbertBasis ℕ ℂ F) (L : BosonPoly)
    (ρ : finiteRankCore ket) :
    (⟪(sandwichBosonPoly ket (bosonPolyStar L) 1 (toComplexCore ket ρ) : ComplexHSOp F),
      (sandwichBosonPoly ket (bosonPolyStar L) 1 (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re =
      (⟪(ρ : HermitianHS F).toHilbertSchmidtOp,
        (sandwichBosonPoly ket 1 (L * bosonPolyStar L) (toComplexCore ket ρ) :
          ComplexHSOp F)⟫_ℂ).re := by
  have hcs : complexCoreStar ket (sandwichBosonPoly ket (bosonPolyStar L) 1 (toComplexCore ket ρ)) =
      sandwichBosonPoly ket 1 L (toComplexCore ket ρ) := by
    rw [complexCoreStar_sandwichBosonPoly, bosonPolyStar_one, bosonPolyStar_bosonPolyStar,
      complexCoreStar_toComplexCore]
  rw [re_inner_self_eq_of_star hcs, inner_sandwich_right_self, ← inner_conj_symm (𝕜 := ℂ),
    Complex.conj_re, coe_toComplexCore]

private lemma lindblad_star_right_re (ket : HilbertBasis ℕ ℂ F) (L : BosonPoly)
    (ρ : finiteRankCore ket) :
    (⟪(sandwichBosonPoly ket 1 (bosonPolyStar L) (toComplexCore ket ρ) : ComplexHSOp F),
      (sandwichBosonPoly ket 1 (bosonPolyStar L) (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re =
      (⟪(ρ : HermitianHS F).toHilbertSchmidtOp,
        (sandwichBosonPoly ket (bosonPolyStar L * L) 1 (toComplexCore ket ρ) :
          ComplexHSOp F)⟫_ℂ).re := by
  have hcs : complexCoreStar ket (sandwichBosonPoly ket 1 (bosonPolyStar L) (toComplexCore ket ρ)) =
      sandwichBosonPoly ket L 1 (toComplexCore ket ρ) := by
    rw [complexCoreStar_sandwichBosonPoly, bosonPolyStar_one, bosonPolyStar_bosonPolyStar,
      complexCoreStar_toComplexCore]
  rw [re_inner_self_eq_of_star hcs, inner_sandwich_left_self, ← inner_conj_symm (𝕜 := ℂ),
    Complex.conj_re, coe_toComplexCore]

private lemma norm_sq_commutatorPoly_expand (ket : HilbertBasis ℕ ℂ F) (P : BosonPoly)
    (ρ : finiteRankCore ket) :
    ‖(commutatorPoly ket P (toComplexCore ket ρ) : ComplexHSOp F)‖ ^ 2 =
      (⟪(sandwichBosonPoly ket P 1 (toComplexCore ket ρ) : ComplexHSOp F),
        (sandwichBosonPoly ket P 1 (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re +
      (⟪(sandwichBosonPoly ket 1 P (toComplexCore ket ρ) : ComplexHSOp F),
        (sandwichBosonPoly ket 1 P (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re -
      2 * (⟪(sandwichBosonPoly ket P 1 (toComplexCore ket ρ) : ComplexHSOp F),
        (sandwichBosonPoly ket 1 P (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), commutatorPoly_apply, Submodule.coe_sub, inner_sub_left,
    inner_sub_right, inner_sub_right, RCLike.re_to_complex]
  simp only [Complex.sub_re]
  have hBA :
      (⟪(sandwichBosonPoly ket 1 P (toComplexCore ket ρ) : ComplexHSOp F),
        (sandwichBosonPoly ket P 1 (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re =
      (⟪(sandwichBosonPoly ket P 1 (toComplexCore ket ρ) : ComplexHSOp F),
        (sandwichBosonPoly ket 1 P (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re := by
    rw [← inner_conj_symm (𝕜 := ℂ), Complex.conj_re]
  linarith

private lemma re_inner_lindblad_shape (R A B C D E : ComplexHSOp F) :
    (⟪R, A - (1 / 4 : ℂ) • (B + C) - (1 / 4 : ℂ) • (D + E)⟫_ℂ).re =
      (⟪R, A⟫_ℂ).re - (1 / 4 : ℝ) * ((⟪R, B⟫_ℂ).re + (⟪R, C⟫_ℂ).re) -
        (1 / 4 : ℝ) * ((⟪R, D⟫_ℂ).re + (⟪R, E⟫_ℂ).re) := by
  have h4 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; rfl
  simp only [inner_sub_right, inner_smul_right, inner_add_right, Complex.sub_re, h4,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]

private lemma coe_lindbladDissipator_apply (ket : HilbertBasis ℕ ℂ F) (L : BosonPoly)
    (T : finiteRankComplexCore ket) :
    (lindbladDissipator ket L T : ComplexHSOp F) =
      (sandwichBosonPoly ket L (bosonPolyStar L) T : ComplexHSOp F) -
        (1 / 4 : ℂ) • ((sandwichBosonPoly ket (bosonPolyStar L * L) 1 T : ComplexHSOp F) +
          (sandwichBosonPoly ket (L * bosonPolyStar L) 1 T : ComplexHSOp F)) -
        (1 / 4 : ℂ) • ((sandwichBosonPoly ket 1 (bosonPolyStar L * L) T : ComplexHSOp F) +
          (sandwichBosonPoly ket 1 (L * bosonPolyStar L) T : ComplexHSOp F)) := by
  rw [lindbladDissipator_apply_expand, Submodule.coe_sub, Submodule.coe_sub,
    Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, Submodule.coe_add, Submodule.coe_add]

private lemma lindblad_alg_combine {a p q rA rB rC rD rE : ℝ}
    (hA : a = rA) (hC : p = rC) (hD : q = rD) (hE : p = rE) (hB : q = rB) :
    rA - (1 / 4 : ℝ) * (rB + rC) - (1 / 4 : ℝ) * (rD + rE) =
      -(1 / 2 : ℝ) * (p + q - 2 * a) := by
  subst_vars; ring

theorem inner_lindbladDissipator_eq (ket : HilbertBasis ℕ ℂ F) (L : BosonPoly)
    (ρ : finiteRankCore ket) :
    ⟪(ρ : HermitianHS F), dissipatorOnCore ket (lindbladDissipator ket L)
        (isSymmetricDissipator_lindbladDissipator ket L) ρ⟫_ℝ =
      -(1 / 2 : ℝ) * ‖(commutatorPoly ket (bosonPolyStar L) (toComplexCore ket ρ) :
        ComplexHSOp F)‖ ^ 2 := by
  have hAB : (⟪(sandwichBosonPoly ket (bosonPolyStar L) 1 (toComplexCore ket ρ) : ComplexHSOp F),
      (sandwichBosonPoly ket 1 (bosonPolyStar L) (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re =
      (⟪(ρ : HermitianHS F).toHilbertSchmidtOp,
        (sandwichBosonPoly ket L (bosonPolyStar L) (toComplexCore ket ρ) :
          ComplexHSOp F)⟫_ℂ).re := by
    have hcs1 : complexCoreStar ket (sandwichBosonPoly ket 1 L (toComplexCore ket ρ)) =
        sandwichBosonPoly ket (bosonPolyStar L) 1 (toComplexCore ket ρ) := by
      rw [complexCoreStar_sandwichBosonPoly, bosonPolyStar_one, complexCoreStar_toComplexCore]
    have hcs2 : complexCoreStar ket
        (sandwichBosonPoly ket 1 (bosonPolyStar L) (toComplexCore ket ρ)) =
        sandwichBosonPoly ket L 1 (toComplexCore ket ρ) := by
      rw [complexCoreStar_sandwichBosonPoly, bosonPolyStar_one, bosonPolyStar_bosonPolyStar,
        complexCoreStar_toComplexCore]
    rw [← hcs1, coe_complexCoreStar, inner_hsAdjoint_left, ← coe_complexCoreStar, hcs2,
      inner_sandwichBosonPoly_right, bosonPolyStar_one, sandwichBosonPoly_sandwichBosonPoly,
      one_mul, one_mul, ← inner_conj_symm (𝕜 := ℂ), Complex.conj_re, coe_toComplexCore]
  rw [HermitianHS.inner_def, toHilbertSchmidtOp_dissipatorOnCore, coe_lindbladDissipator_apply,
    re_inner_lindblad_shape, norm_sq_commutatorPoly_expand]
  exact lindblad_alg_combine hAB (lindblad_left_norm_re ket L ρ)
    (lindblad_right_norm_re ket L ρ) (lindblad_star_left_re ket L ρ)
    (lindblad_star_right_re ket L ρ)

/-- Every general Lindblad channel `lindbladDissipator ket L` satisfies **H3**. -/
theorem isNonposDissipator_lindbladDissipator (ket : HilbertBasis ℕ ℂ F) (L : BosonPoly) :
    IsNonposDissipator ket (lindbladDissipator ket L)
      (isPolynomialDissipator_lindbladDissipator ket L)
      (isSymmetricDissipator_lindbladDissipator ket L) :=
  isNonposDissipator_of_inner_le _ _ fun ρ ↦ by
    rw [inner_lindbladDissipator_eq]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

private lemma half_smul_eq_quarter_add_self {ket : HilbertBasis ℕ ℂ F}
    (x : finiteRankComplexCore ket) : (1 / 2 : ℂ) • x = (1 / 4 : ℂ) • (x + x) := by
  rw [smul_add, ← add_smul]; norm_num

private lemma quarter_add_double {ket : HilbertBasis ℕ ℂ F} (x y : finiteRankComplexCore ket) :
    (1 / 4 : ℂ) • (x + (x + y)) = (1 / 2 : ℂ) • x + (1 / 4 : ℂ) • y := by
  rw [smul_add, smul_add, ← add_assoc, ← add_smul]; norm_num

private lemma quarter_double_add_left {ket : HilbertBasis ℕ ℂ F}
    (x y : finiteRankComplexCore ket) :
    (1 / 4 : ℂ) • (x + y + x) = (1 / 2 : ℂ) • x + (1 / 4 : ℂ) • y := by
  rw [add_right_comm, smul_add, smul_add, ← add_smul]; norm_num

private lemma lindblad_bpAnnihil_alg {ket : HilbertBasis ℕ ℂ F}
    (a b c d : finiteRankComplexCore ket) :
    a - ((1 / 2 : ℂ) • b + (1 / 4 : ℂ) • d) - ((1 / 2 : ℂ) • c + (1 / 4 : ℂ) • d) =
      a - (1 / 2 : ℂ) • b - (1 / 2 : ℂ) • c - (1 / 2 : ℂ) • d := by
  have hd : (1 / 2 : ℂ) • d = (1 / 4 : ℂ) • d + (1 / 4 : ℂ) • d := by
    rw [← add_smul]; norm_num
  rw [hd]; abel

private lemma paired_bpAnnihil_alg {ket : HilbertBasis ℕ ℂ F}
    (b0 s1 s2 s3 t : finiteRankComplexCore ket) :
    (b0 - (1 / 2 : ℂ) • t) + (s1 - ((1 / 2 : ℂ) • s2 + (1 / 4 : ℂ) • t) -
      ((1 / 2 : ℂ) • s3 + (1 / 4 : ℂ) • t)) =
      b0 + (s1 - (1 / 2 : ℂ) • (s2 + t) - (1 / 2 : ℂ) • (s3 + t)) := by
  have h1 : (1 / 2 : ℂ) • t = (1 / 4 : ℂ) • t + (1 / 4 : ℂ) • t := by
    rw [← add_smul]; norm_num
  rw [smul_add, smul_add, h1]; abel

/-- Every self-adjoint Lindblad channel `selfAdjointLindbladDissipator ket L` agrees with
`lindbladDissipator ket L` and satisfies **H3**. -/
theorem isNonposDissipator_selfAdjointLindbladDissipator (ket : HilbertBasis ℕ ℂ F)
    {L : BosonPoly} (hL : bosonPolyStar L = L) :
    IsNonposDissipator ket (selfAdjointLindbladDissipator ket L)
      (isPolynomialDissipator_selfAdjointLindbladDissipator ket L)
      (isSymmetricDissipator_selfAdjointLindbladDissipator ket hL) := by
  have heq : selfAdjointLindbladDissipator ket L = lindbladDissipator ket L := by
    refine LinearMap.ext fun T ↦ ?_
    rw [selfAdjointLindbladDissipator_apply, lindbladDissipator_apply_expand, hL,
      ← half_smul_eq_quarter_add_self, ← half_smul_eq_quarter_add_self]
  refine isNonposDissipator_of_inner_le _ _ fun ρ ↦ ?_
  have hcongr : dissipatorOnCore ket (selfAdjointLindbladDissipator ket L)
        (isSymmetricDissipator_selfAdjointLindbladDissipator ket hL) ρ =
      dissipatorOnCore ket (lindbladDissipator ket L)
        (isSymmetricDissipator_lindbladDissipator ket L) ρ :=
    HermitianHS.ext (by
      rw [toHilbertSchmidtOp_dissipatorOnCore, toHilbertSchmidtOp_dissipatorOnCore, heq])
  rw [hcongr]
  exact ((isNonposDissipator_iff _ _ _ _).mp (isNonposDissipator_lindbladDissipator ket L) ρ).1

private lemma lindblad_bpAnnihil_step (ket : HilbertBasis ℕ ℂ F) (T : finiteRankComplexCore ket) :
    lindbladDissipator ket bpAnnihil T =
      sandwichBosonPoly ket bpAnnihil bpCreate T -
        ((1 / 2 : ℂ) • sandwichBosonPoly ket bpNumber 1 T + (1 / 4 : ℂ) • T) -
        ((1 / 2 : ℂ) • sandwichBosonPoly ket 1 bpNumber T + (1 / 4 : ℂ) • T) := by
  have hL : lindbladDissipator ket bpAnnihil T =
      sandwichBosonPoly ket bpAnnihil bpCreate T -
        (1 / 4 : ℂ) • (sandwichBosonPoly ket bpNumber 1 T +
          sandwichBosonPoly ket (bpAnnihil * bpCreate) 1 T) -
        (1 / 4 : ℂ) • (sandwichBosonPoly ket 1 bpNumber T +
          sandwichBosonPoly ket 1 (bpAnnihil * bpCreate) T) := by
    rw [lindbladDissipator_apply_expand, bosonPolyStar_bpAnnihil, ← bpNumber_def]
  rw [hL, sandwichBosonPoly_annihil_create_one_apply, sandwichBosonPoly_one_annihil_create_apply,
    quarter_add_double, quarter_add_double]

/-- For `L = bpAnnihil`, `lindbladDissipator ket bpAnnihil` equals the sharp-threshold shifted
dissipator `shiftedBasicDissipator ket (1 / 2)`. -/
theorem lindbladDissipator_bpAnnihil_eq (ket : HilbertBasis ℕ ℂ F) :
    lindbladDissipator ket bpAnnihil = shiftedBasicDissipator ket (1 / 2) := by
  have hc : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; rfl
  refine LinearMap.ext fun T ↦ ?_
  rw [lindblad_bpAnnihil_step, shiftedBasicDissipator_apply, basicDissipator_apply, hc,
    lindblad_bpAnnihil_alg]

/-- Paired symmetric Lindblad channel `lindbladDissipator ket L + lindbladDissipator ket L*`. -/
def pairedLindbladDissipator (ket : HilbertBasis ℕ ℂ F) (L : BosonPoly) :
    finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket :=
  lindbladDissipator ket L + lindbladDissipator ket (bosonPolyStar L)

theorem pairedLindbladDissipator_def (ket : HilbertBasis ℕ ℂ F) (L : BosonPoly) :
    pairedLindbladDissipator ket L =
      lindbladDissipator ket L + lindbladDissipator ket (bosonPolyStar L) := by rfl

@[simp, grind =] theorem pairedLindbladDissipator_apply (ket : HilbertBasis ℕ ℂ F)
    (L : BosonPoly) (T : finiteRankComplexCore ket) :
    pairedLindbladDissipator ket L T =
      lindbladDissipator ket L T + lindbladDissipator ket (bosonPolyStar L) T := by rfl

private lemma lindblad_bpCreate_step (ket : HilbertBasis ℕ ℂ F) (T : finiteRankComplexCore ket) :
    lindbladDissipator ket bpCreate T =
      sandwichBosonPoly ket bpCreate bpAnnihil T -
        ((1 / 2 : ℂ) • sandwichBosonPoly ket bpNumber 1 T + (1 / 4 : ℂ) • T) -
        ((1 / 2 : ℂ) • sandwichBosonPoly ket 1 bpNumber T + (1 / 4 : ℂ) • T) := by
  have hL : lindbladDissipator ket bpCreate T =
      sandwichBosonPoly ket bpCreate bpAnnihil T -
        (1 / 4 : ℂ) • (sandwichBosonPoly ket (bpAnnihil * bpCreate) 1 T +
          sandwichBosonPoly ket bpNumber 1 T) -
        (1 / 4 : ℂ) • (sandwichBosonPoly ket 1 (bpAnnihil * bpCreate) T +
          sandwichBosonPoly ket 1 bpNumber T) := by
    rw [lindbladDissipator_apply_expand, bosonPolyStar_bpCreate, ← bpNumber_def]
  rw [hL, sandwichBosonPoly_annihil_create_one_apply, sandwichBosonPoly_one_annihil_create_apply,
    quarter_double_add_left, quarter_double_add_left]

theorem pairedLindbladDissipator_bpAnnihil_eq (ket : HilbertBasis ℕ ℂ F) :
    pairedLindbladDissipator ket bpAnnihil = symmetricDissipator ket := by
  have hc : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; rfl
  refine LinearMap.ext fun T ↦ ?_
  rw [pairedLindbladDissipator_apply, lindbladDissipator_bpAnnihil_eq, bosonPolyStar_bpAnnihil,
    lindblad_bpCreate_step, shiftedBasicDissipator_apply, symmetricDissipator_apply,
    adjointSwapDissipator_apply, sandwichBosonPoly_annihil_create_one_apply,
    sandwichBosonPoly_one_annihil_create_apply, hc, paired_bpAnnihil_alg]

/-- Sum of two **H3** dissipators satisfies **H3**. -/
theorem isNonposDissipator_add {ket : HilbertBasis ℕ ℂ F}
    {D₁ D₂ : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket}
    {hD₁1 : IsPolynomialDissipator ket D₁} {hD₁2 : IsSymmetricDissipator ket D₁}
    {hD₂1 : IsPolynomialDissipator ket D₂} {hD₂2 : IsSymmetricDissipator ket D₂}
    (hn₁ : IsNonposDissipator ket D₁ hD₁1 hD₁2) (hn₂ : IsNonposDissipator ket D₂ hD₂1 hD₂2) :
    IsNonposDissipator ket (D₁ + D₂) (hD₁1.add hD₂1) (isSymmetricDissipator_add hD₁2 hD₂2) :=
  isNonposDissipator_of_inner_le _ _ fun ρ ↦ by
    rw [HermitianHS.inner_def, toHilbertSchmidtOp_dissipatorOnCore, LinearMap.add_apply,
      Submodule.coe_add, inner_add_right, Complex.add_re]
    have h1' := ((isNonposDissipator_iff _ _ _ _).mp hn₁ ρ).1
    have h2' := ((isNonposDissipator_iff _ _ _ _).mp hn₂ ρ).1
    rw [HermitianHS.inner_def, toHilbertSchmidtOp_dissipatorOnCore] at h1' h2'
    exact add_nonpos h1' h2'

/-- Nonnegative real scalar multiple of an **H3** dissipator satisfies **H3**. -/
theorem isNonposDissipator_nonneg_smul {ket : HilbertBasis ℕ ℂ F}
    {D : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket}
    {hD1 : IsPolynomialDissipator ket D} {hD2 : IsSymmetricDissipator ket D}
    (hn : IsNonposDissipator ket D hD1 hD2) {r : ℝ} (hr : 0 ≤ r) :
    IsNonposDissipator ket ((r : ℂ) • D) (hD1.smul _) (isSymmetricDissipator_real_smul hD2 r) :=
  isNonposDissipator_of_inner_le _ _ fun ρ ↦ by
    rw [HermitianHS.inner_def, toHilbertSchmidtOp_dissipatorOnCore, LinearMap.smul_apply,
      Submodule.coe_smul_of_tower, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have h0 := ((isNonposDissipator_iff _ _ _ _).mp hn ρ).1
    rw [HermitianHS.inner_def, toHilbertSchmidtOp_dissipatorOnCore] at h0
    exact mul_nonpos_of_nonneg_of_nonpos hr h0

/-- Finite list sum of dissipators satisfying **H1–H3** satisfies **H3**. -/
theorem isNonposDissipator_list_sum (ket : HilbertBasis ℕ ℂ F)
    (L : List (finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket))
    (hL : ∀ D ∈ L, ∃ (h1 : IsPolynomialDissipator ket D) (h2 : IsSymmetricDissipator ket D),
      IsNonposDissipator ket D h1 h2) :
    IsNonposDissipator ket L.sum
      (isPolynomialDissipator_list_sum ket L fun D hD ↦ (hL D hD).1)
      (isSymmetricDissipator_list_sum ket L fun D hD ↦ (hL D hD).2.1) :=
  isNonposDissipator_of_inner_le _ _ fun ρ ↦ by
    rw [HermitianHS.inner_def, toHilbertSchmidtOp_dissipatorOnCore]
    induction L with
    | nil => simp
    | cons D L' ih =>
      obtain ⟨hD1, hD2, hD3⟩ := hL D (by simp)
      have hhd := ((isNonposDissipator_iff _ _ _ _).mp hD3 ρ).1
      rw [HermitianHS.inner_def, toHilbertSchmidtOp_dissipatorOnCore] at hhd
      rw [List.sum_cons, LinearMap.add_apply, Submodule.coe_add, inner_add_right, Complex.add_re]
      exact add_nonpos hhd (ih fun D' hD' ↦ hL D' (by simp [hD']))

/-- Every finite list sum of `lindbladDissipator` channels satisfies **H1–H3**. -/
theorem isNonposDissipator_lindblad_list_sum (ket : HilbertBasis ℕ ℂ F) (Ls : List BosonPoly) :
    IsNonposDissipator ket (Ls.map (lindbladDissipator ket)).sum
      (isPolynomialDissipator_list_sum ket _ fun _ hD ↦ by
        rcases List.mem_map.mp hD with ⟨L, _, rfl⟩
        exact isPolynomialDissipator_lindbladDissipator ket L)
      (isSymmetricDissipator_list_sum ket _ fun _ hD ↦ by
        rcases List.mem_map.mp hD with ⟨L, _, rfl⟩
        exact isSymmetricDissipator_lindbladDissipator ket L) :=
  isNonposDissipator_list_sum ket _ fun _ hD ↦ by
    rcases List.mem_map.mp hD with ⟨L, _, rfl⟩
    exact ⟨isPolynomialDissipator_lindbladDissipator ket L,
      isSymmetricDissipator_lindbladDissipator ket L,
      isNonposDissipator_lindbladDissipator ket L⟩

theorem isPolynomialDissipator_pairedLindbladDissipator (ket : HilbertBasis ℕ ℂ F)
    (L : BosonPoly) : IsPolynomialDissipator ket (pairedLindbladDissipator ket L) :=
  (isPolynomialDissipator_lindbladDissipator ket L).add
    (isPolynomialDissipator_lindbladDissipator ket (bosonPolyStar L))

theorem isSymmetricDissipator_pairedLindbladDissipator (ket : HilbertBasis ℕ ℂ F)
    (L : BosonPoly) : IsSymmetricDissipator ket (pairedLindbladDissipator ket L) :=
  isSymmetricDissipator_add (isSymmetricDissipator_lindbladDissipator ket L)
    (isSymmetricDissipator_lindbladDissipator ket (bosonPolyStar L))

/-- Every `pairedLindbladDissipator ket L` satisfies **H3**. -/
theorem isNonposDissipator_pairedLindbladDissipator (ket : HilbertBasis ℕ ℂ F) (L : BosonPoly) :
    IsNonposDissipator ket (pairedLindbladDissipator ket L)
      (isPolynomialDissipator_pairedLindbladDissipator ket L)
      (isSymmetricDissipator_pairedLindbladDissipator ket L) :=
  isNonposDissipator_add (isNonposDissipator_lindbladDissipator ket L)
    (isNonposDissipator_lindbladDissipator ket (bosonPolyStar L))

end RemarkCounterexamplesAndLindbladRepairs

section NonHermitianTraceCounterexample
variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Non-Hermitian complex core operator $T = i |0, s_+\rangle\langle 0, s_+|$ witnessing failure
of nonpositivity for the bilinear trace form on non-Hermitian operators. -/
def nonHermitianCoreCounterexample (ket : HilbertBasis ℕ ℂ F) : finiteRankComplexCore ket :=
  Complex.I • ketBraOpMem ket 0 .plus 0 .plus

theorem nonHermitianCoreCounterexample_def (ket : HilbertBasis ℕ ℂ F) :
    nonHermitianCoreCounterexample ket = Complex.I • ketBraOpMem ket 0 .plus 0 .plus := by rfl

theorem nonHermitianCoreCounterexample_not_selfAdjoint (ket : HilbertBasis ℕ ℂ F) :
    complexCoreStar ket (nonHermitianCoreCounterexample ket) ≠
      nonHermitianCoreCounterexample ket := by
  intro h
  have hL : complexCoreStar ket (nonHermitianCoreCounterexample ket) =
      -nonHermitianCoreCounterexample ket := by
    rw [nonHermitianCoreCounterexample_def, map_smulₛₗ, Complex.conj_I,
      complexCoreStar_ketBraOpMem, neg_smul]
  rw [hL] at h
  have hI := congrArg (fun S : finiteRankComplexCore ket ↦
    ⟪(ketBraOpMem ket 0 .plus 0 .plus : ComplexHSOp F), (S : ComplexHSOp F)⟫_ℂ) h
  rw [nonHermitianCoreCounterexample_def, Submodule.coe_neg, Submodule.coe_smul_of_tower,
    coe_ketBraOpMem, inner_neg_right, inner_smul_right, inner_ketBraOp] at hI
  simp only [and_self, ↓reduceIte, mul_one] at hI
  have hI0 : Complex.I = 0 := by
    have : (2 : ℂ) * Complex.I = 0 := by linear_combination -hI
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  exact Complex.I_ne_zero hI0

private lemma symmetricDissipator_ketBraOpMem_zero (ket : HilbertBasis ℕ ℂ F) :
    symmetricDissipator ket (ketBraOpMem ket 0 .plus 0 .plus) =
      ketBraOpMem ket 1 .plus 1 .plus - ketBraOpMem ket 0 .plus 0 .plus := by
  have h1 : sandwichBosonPoly ket bpAnnihil bpCreate (ketBraOpMem ket 0 .plus 0 .plus) = 0 := by
    rw [sandwichBosonPoly_ketBraOpMem, bosonPolyStar_bpCreate, evalBosonPoly_bpAnnihil,
      annihilOp_basisKetMem_zero]
    exact Subtype.ext <| by rw [coe_rankOneCore, Submodule.coe_zero,
      TauCeti.HilbertSchmidtOp.rankOne_zero_left, Submodule.coe_zero]
  have h2 : sandwichBosonPoly ket bpNumber 1 (ketBraOpMem ket 0 .plus 0 .plus) = 0 := by
    rw [sandwichBosonPoly_ketBraOpMem, bosonPolyStar_one, map_one, one_apply_eq_self,
      evalBosonPoly_bpNumber, numberOp_basisKetMem, Nat.cast_zero, zero_smul]
    exact Subtype.ext <| by rw [coe_rankOneCore, Submodule.coe_zero,
      TauCeti.HilbertSchmidtOp.rankOne_zero_right, Submodule.coe_zero]
  have h3 : sandwichBosonPoly ket 1 bpNumber (ketBraOpMem ket 0 .plus 0 .plus) = 0 := by
    rw [sandwichBosonPoly_ketBraOpMem, bosonPolyStar_bpNumber, map_one, one_apply_eq_self,
      evalBosonPoly_bpNumber, numberOp_basisKetMem, Nat.cast_zero, zero_smul]
    exact Subtype.ext <| by rw [coe_rankOneCore, Submodule.coe_zero,
      TauCeti.HilbertSchmidtOp.rankOne_zero_left, Submodule.coe_zero]
  have h4 : sandwichBosonPoly ket bpCreate bpAnnihil (ketBraOpMem ket 0 .plus 0 .plus) =
      ketBraOpMem ket 1 .plus 1 .plus := by
    rw [sandwichBosonPoly_ketBraOpMem, bosonPolyStar_bpAnnihil, evalBosonPoly_bpCreate,
      createOp_basisKetMem]
    refine Subtype.ext ?_
    rw [coe_rankOneCore, Submodule.coe_smul_of_tower, coe_basisKetMem,
      TauCeti.HilbertSchmidtOp.rankOne_smul_left, TauCeti.HilbertSchmidtOp.rankOne_smul_right]
    simp [coe_ketBraOpMem, ketBraOp_def]
  have hb : basicDissipator ket (ketBraOpMem ket 0 .plus 0 .plus) = 0 := by
    rw [basicDissipator_apply, h1, h2, h3, smul_zero, sub_zero, sub_zero]
  have ha : adjointSwapDissipator ket (ketBraOpMem ket 0 .plus 0 .plus) =
      ketBraOpMem ket 1 .plus 1 .plus - ketBraOpMem ket 0 .plus 0 .plus := by
    have hadd : (1 / 2 : ℂ) • ketBraOpMem ket 0 .plus 0 .plus +
        (1 / 2 : ℂ) • ketBraOpMem ket 0 .plus 0 .plus = ketBraOpMem ket 0 .plus 0 .plus := by
      rw [← add_smul]; norm_num
    rw [adjointSwapDissipator_apply, sandwichBosonPoly_annihil_create_one_apply,
      sandwichBosonPoly_one_annihil_create_apply, h2, h3, h4, zero_add, sub_sub, hadd]
  rw [symmetricDissipator_apply, hb, ha, zero_add]

/-- For the non-Hermitian operator $T = i |0, s_+\rangle\langle 0, s_+|$, the trace form
$\mathrm{Re}\,\mathrm{tr}(T \cdot D_{\mathrm{sym}} T)$ equals $1 > 0$. -/
theorem re_operatorTrace_nonHermitianCoreCounterexample (ket : HilbertBasis ℕ ℂ F) :
    (((nonHermitianCoreCounterexample ket : ComplexHSOp F).toContinuousLinearMap ∘L
      (symmetricDissipator ket (nonHermitianCoreCounterexample ket) :
        ComplexHSOp F).toContinuousLinearMap).operatorTrace).re = 1 := by
  have hD : (symmetricDissipator ket (nonHermitianCoreCounterexample ket) : ComplexHSOp F) =
      Complex.I • (ketBraOp ket 1 .plus 1 .plus - ketBraOp ket 0 .plus 0 .plus) := by
    rw [nonHermitianCoreCounterexample_def, LinearMap.map_smul,
      symmetricDissipator_ketBraOpMem_zero, Submodule.coe_smul_of_tower, Submodule.coe_sub,
      coe_ketBraOpMem, coe_ketBraOpMem]
  have hcomp :
      (nonHermitianCoreCounterexample ket : ComplexHSOp F).toContinuousLinearMap ∘L
        (symmetricDissipator ket (nonHermitianCoreCounterexample ket) :
          ComplexHSOp F).toContinuousLinearMap = (ketBraDiag ket 0 .plus).toCLM := by
    ext x
    rw [ContinuousLinearMap.comp_apply, hD, nonHermitianCoreCounterexample_def,
      Submodule.coe_smul_of_tower, coe_ketBraOpMem,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
      smul_apply, smul_apply, sub_apply, toContinuousLinearMap_ketBraOp_apply,
      toContinuousLinearMap_ketBraOp_apply, toContinuousLinearMap_ketBraOp_apply,
      HermitianHS.toCLM_def, toHilbertSchmidtOp_ketBraDiag,
      toContinuousLinearMap_ketBraOp_apply, inner_smul_right, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_basisKet, inner_basisKet]
    simp only [Nat.zero_ne_one, false_and, ↓reduceIte, mul_zero, and_self, mul_one, zero_sub]
    rw [smul_smul, mul_neg, mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  have hsq : (ketBraDiag ket 0 .plus).toCLM ∘L (ketBraDiag ket 0 .plus).toCLM =
      (ketBraDiag ket 0 .plus).toCLM := by
    ext x; rw [ContinuousLinearMap.comp_apply, HermitianHS.toCLM_def, toHilbertSchmidtOp_ketBraDiag,
      toContinuousLinearMap_ketBraOp_apply, toContinuousLinearMap_ketBraOp_apply, inner_smul_right,
      inner_basisKet]
    simp
  have hnorm : ‖ketBraDiag ket 0 .plus‖ ^ 2 = 1 := by
    rw [HermitianHS.norm_def, toHilbertSchmidtOp_ketBraDiag, norm_ketBraOp, one_pow]
  rw [hcomp, ← hsq, ← norm_sq_eq_operatorTrace_sq, hnorm, Complex.ofReal_one, Complex.one_re]

end NonHermitianTraceCounterexample

section PumpingAndUnitaryConjugation
variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The bosonic quadrature $a + a^\dagger$ satisfies **H1**. -/
theorem isPolynomialPumping_quadrature (ket : HilbertBasis ℕ ℂ F) :
    IsPolynomialPumping ket (evalBosonPoly ket (bpAnnihil + bpCreate)) :=
  isPolynomialPumping_evalBosonPoly ket (bpAnnihil + bpCreate)

/-- The bosonic quadrature $a + a^\dagger$ satisfies **H2**. -/
theorem isSymmetricPumping_quadrature (ket : HilbertBasis ℕ ℂ F) :
    IsSymmetricPumping ket (evalBosonPoly ket (bpAnnihil + bpCreate)) :=
  isSymmetricPumping_evalBosonPoly_of_star_eq ket <| by
    rw [bosonPolyStar_add, bosonPolyStar_bpAnnihil, bosonPolyStar_bpCreate, add_comm]

/-- The bosonic number operator $a^\dagger a$ satisfies **H1**. -/
theorem isPolynomialPumping_numberOp (ket : HilbertBasis ℕ ℂ F) :
    IsPolynomialPumping ket (numberOp ket) := by
  rw [← evalBosonPoly_bpNumber ket]
  exact isPolynomialPumping_evalBosonPoly ket bpNumber

/-- The bosonic number operator $a^\dagger a$ satisfies **H2**. -/
theorem isSymmetricPumping_numberOp (ket : HilbertBasis ℕ ℂ F) :
    IsSymmetricPumping ket (numberOp ket) := by
  rw [← evalBosonPoly_bpNumber ket]
  exact isSymmetricPumping_evalBosonPoly_of_star_eq ket bosonPolyStar_bpNumber

private lemma adjoint_linearIsometryEquiv_toCLM (U : JCStateSpace F ≃ₗᵢ[ℂ] JCStateSpace F) :
    ContinuousLinearMap.adjoint (U.toContinuousLinearEquiv : JCStateSpace F →L[ℂ] JCStateSpace F) =
      (U.symm.toContinuousLinearEquiv : JCStateSpace F →L[ℂ] JCStateSpace F) := by
  ext x; refine ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪x, U y⟫_ℂ = ⟪U.symm x, y⟫_ℂ
  rw [← U.inner_map_map (U.symm x) y, U.apply_symm_apply]

private lemma adjoint_linearIsometryEquiv_symm_toCLM
    (U : JCStateSpace F ≃ₗᵢ[ℂ] JCStateSpace F) :
    ContinuousLinearMap.adjoint
        ((U.toContinuousLinearEquiv).symm : JCStateSpace F →L[ℂ] JCStateSpace F) =
      (U.toContinuousLinearEquiv : JCStateSpace F →L[ℂ] JCStateSpace F) := by
  ext x; refine ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪x, U.symm y⟫_ℂ = ⟪U x, y⟫_ℂ
  rw [← U.inner_map_map x (U.symm y), U.apply_symm_apply]

private def unitaryConjComplexHSOp (U : JCStateSpace F ≃ₗᵢ[ℂ] JCStateSpace F) :
    ComplexHSOp F ≃ₗᵢ[ℂ] ComplexHSOp F :=
  (TauCeti.HilbertSchmidtOp.postCompLinearIsometryEquiv U).trans
    (LinearIsometryEquiv.mk
      { toFun T := hsAdjoint (TauCeti.HilbertSchmidtOp.postCompLinearIsometryEquiv U (hsAdjoint T))
        invFun T :=
          hsAdjoint (TauCeti.HilbertSchmidtOp.postCompLinearIsometryEquiv U.symm (hsAdjoint T))
        map_add' _ _ := by simp
        map_smul' _ _ := by simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_self_apply]
        left_inv _ := TauCeti.OperatorGauge.Carrier.ext <| by
          ext x; simp [adjoint_linearIsometryEquiv_symm_toCLM]
        right_inv _ := TauCeti.OperatorGauge.Carrier.ext <| by
          ext x; simp [adjoint_linearIsometryEquiv_symm_toCLM] }
      fun _ ↦ by simp)

private lemma toCLM_unitaryConjComplexHSOp (U : JCStateSpace F ≃ₗᵢ[ℂ] JCStateSpace F)
    (T : ComplexHSOp F) :
    (unitaryConjComplexHSOp U T).toContinuousLinearMap =
      (U.toContinuousLinearEquiv : JCStateSpace F →L[ℂ] JCStateSpace F) ∘L
        T.toContinuousLinearMap ∘L
          (U.symm.toContinuousLinearEquiv : JCStateSpace F →L[ℂ] JCStateSpace F) := by
  ext x; simp [unitaryConjComplexHSOp, adjoint_linearIsometryEquiv_symm_toCLM]

private lemma isSelfAdjoint_unitaryConjComplexHSOp
    (U : JCStateSpace F ≃ₗᵢ[ℂ] JCStateSpace F) (ρ : HermitianHS F) :
    IsSelfAdjoint (unitaryConjComplexHSOp U ρ.toHilbertSchmidtOp).toContinuousLinearMap := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, toCLM_unitaryConjComplexHSOp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_linearIsometryEquiv_toCLM, adjoint_linearIsometryEquiv_toCLM,
    LinearIsometryEquiv.symm_symm, ← HermitianHS.toCLM_def, ρ.adjoint_toCLM,
    ContinuousLinearMap.comp_assoc]

/-- Unitary conjugation $\rho \mapsto U \rho U^*$ as an $\mathbb{R}$-linear isometric equivalence on
`HermitianHS F`. -/
def unitaryConjHS (U : JCStateSpace F ≃ₗᵢ[ℂ] JCStateSpace F) :
    HermitianHS F ≃ₗᵢ[ℝ] HermitianHS F where
  toLinearEquiv :=
    { toFun ρ := ⟨unitaryConjComplexHSOp U ρ.toHilbertSchmidtOp,
        isSelfAdjoint_unitaryConjComplexHSOp U ρ⟩
      invFun ρ := ⟨unitaryConjComplexHSOp U.symm ρ.toHilbertSchmidtOp,
        isSelfAdjoint_unitaryConjComplexHSOp U.symm ρ⟩
      map_add' _ _ := HermitianHS.ext (map_add _ _ _)
      map_smul' r ρ := HermitianHS.ext <| by
        change unitaryConjComplexHSOp U ((r : ℂ) • ρ.toHilbertSchmidtOp) =
          (r : ℂ) • unitaryConjComplexHSOp U ρ.toHilbertSchmidtOp
        exact map_smul _ _ _
      left_inv _ := HermitianHS.ext_toCLM <| by
        ext x; simp [HermitianHS.toCLM_def, toCLM_unitaryConjComplexHSOp]
      right_inv _ := HermitianHS.ext_toCLM <| by
        ext x; simp [HermitianHS.toCLM_def, toCLM_unitaryConjComplexHSOp] }
  norm_map' ρ := by
    change ‖unitaryConjComplexHSOp U ρ.toHilbertSchmidtOp‖ = ‖ρ‖
    rw [HermitianHS.norm_def, (unitaryConjComplexHSOp U).norm_map]

@[simp, grind =] theorem toCLM_unitaryConjHS (U : JCStateSpace F ≃ₗᵢ[ℂ] JCStateSpace F)
    (ρ : HermitianHS F) :
    (unitaryConjHS U ρ).toCLM =
      (U.toContinuousLinearEquiv : JCStateSpace F →L[ℂ] JCStateSpace F) ∘L ρ.toCLM ∘L
        (U.symm.toContinuousLinearEquiv : JCStateSpace F →L[ℂ] JCStateSpace F) := by
  rw [HermitianHS.toCLM_def]
  change (unitaryConjComplexHSOp U ρ.toHilbertSchmidtOp).toContinuousLinearMap = _
  rw [toCLM_unitaryConjComplexHSOp, ← HermitianHS.toCLM_def]

@[simp, grind =] theorem unitaryConjHS_symm (U : JCStateSpace F ≃ₗᵢ[ℂ] JCStateSpace F) :
    (unitaryConjHS U).symm = unitaryConjHS U.symm := by
  refine LinearIsometryEquiv.ext fun ρ ↦ HermitianHS.ext_toCLM ?_
  rw [HermitianHS.toCLM_def]
  change (unitaryConjComplexHSOp U.symm ρ.toHilbertSchmidtOp).toContinuousLinearMap = _
  rw [toCLM_unitaryConjComplexHSOp, ← HermitianHS.toCLM_def, toCLM_unitaryConjHS,
    LinearIsometryEquiv.symm_symm]

private lemma unitaryConjHS_mem_traceClass (U : JCStateSpace F ≃ₗᵢ[ℂ] JCStateSpace F)
    {ρ : HermitianHS F}
    (hρ : ρ.toCLM ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (JCStateSpace F) (JCStateSpace F)).finiteSubmodule) :
    (unitaryConjHS U ρ).toCLM ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (JCStateSpace F) (JCStateSpace F)).finiteSubmodule := by
  rw [toCLM_unitaryConjHS]
  rw [← TauCeti.mem_nuclearOperators_iff_mem_traceClass,
    TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top] at hρ
  have hr := ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hρ
    (U.symm.toContinuousLinearEquiv : JCStateSpace F →L[ℂ] JCStateSpace F)
  rw [← TauCeti.mem_nuclearOperators_iff_mem_traceClass,
    TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top] at hr
  exact ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hr
    (U.toContinuousLinearEquiv : JCStateSpace F →L[ℂ] JCStateSpace F)

/-- Unitary conjugation preserves trace-class membership on `HermitianHS F`. -/
theorem unitaryConjHS_mem_traceClass_iff (U : JCStateSpace F ≃ₗᵢ[ℂ] JCStateSpace F)
    (ρ : HermitianHS F) :
    (unitaryConjHS U ρ).toCLM ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (JCStateSpace F) (JCStateSpace F)).finiteSubmodule ↔
      ρ.toCLM ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (JCStateSpace F) (JCStateSpace F)).finiteSubmodule :=
  ⟨fun h ↦ by simpa [← unitaryConjHS_symm] using unitaryConjHS_mem_traceClass U.symm h,
    unitaryConjHS_mem_traceClass U⟩

/-- Unitary conjugation conserves the operator trace of trace-class states. -/
theorem operatorTrace_unitaryConjHS (U : JCStateSpace F ≃ₗᵢ[ℂ] JCStateSpace F)
    {ρ : HermitianHS F}
    (hρ : ρ.toCLM ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (JCStateSpace F) (JCStateSpace F)).finiteSubmodule) :
    (unitaryConjHS U ρ).toCLM.operatorTrace = ρ.toCLM.operatorTrace := by
  rw [toCLM_unitaryConjHS]
  rw [← TauCeti.mem_nuclearOperators_iff_mem_traceClass,
    TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top] at hρ
  have hr := ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hρ
    (U.symm.toContinuousLinearEquiv : JCStateSpace F →L[ℂ] JCStateSpace F)
  rw [ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hr,
    ContinuousLinearMap.comp_assoc]
  have hid :
      (U.symm.toContinuousLinearEquiv : JCStateSpace F →L[ℂ] JCStateSpace F) ∘L
        (U.toContinuousLinearEquiv : JCStateSpace F →L[ℂ] JCStateSpace F) =
      ContinuousLinearMap.id ℂ (JCStateSpace F) := by ext x; simp
  rw [hid, ContinuousLinearMap.comp_id]

/-- Unitary conjugation preserves operator positivity (`ContinuousLinearMap.IsPositive`). -/
theorem isPositive_toCLM_unitaryConjHS_iff (U : JCStateSpace F ≃ₗᵢ[ℂ] JCStateSpace F)
    (ρ : HermitianHS F) :
    (unitaryConjHS U ρ).toCLM.IsPositive ↔ ρ.toCLM.IsPositive := by
  have hfwd : ∀ (V : JCStateSpace F ≃ₗᵢ[ℂ] JCStateSpace F) (σ : HermitianHS F),
      σ.toCLM.IsPositive → (unitaryConjHS V σ).toCLM.IsPositive := by
    intro V σ hσ
    rw [toCLM_unitaryConjHS, ← adjoint_linearIsometryEquiv_toCLM V]
    exact ContinuousLinearMap.IsPositive.conj_adjoint hσ
      (V.toContinuousLinearEquiv : JCStateSpace F →L[ℂ] JCStateSpace F)
  exact ⟨fun h ↦ by simpa [← unitaryConjHS_symm] using hfwd U.symm _ h, hfwd U ρ⟩

end PumpingAndUnitaryConjugation

end
end Papers.arxiv_2603_17553
