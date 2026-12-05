module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nur Mohammad Sanfui, Supriyo Dutta,
   "Quantum State Routing and Perfect State Transfer on Signed Graphs under Environmental
   Noise", arXiv:2609.39890 (v1), https://arxiv.org/abs/2609.39890v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2609_39890.StateTransfer

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Noisy Quantum Walk Evolution, Amplitude Damping, and Phase Dephasing

Open-system quantum walk evolution under Kraus completely positive trace-preserving (CPTP) noise
channels, generalized multi-mode amplitude damping, discrete Weyl noise operators, per-step pure
dephasing, two-path interferometer coherence decay, and classical `2/3`-fidelity hop horizons
(`arXiv:2609.39890v1`, Section 6).

## Main declarations

- `Papers.arxiv_2609_39890.pureStateDensity`, `Papers.arxiv_2609_39890.pureTargetFidelity`,
  `Papers.arxiv_2609_39890.krausChannel`, `Papers.arxiv_2609_39890.IsTracePreservingKraus`,
  `Papers.arxiv_2609_39890.noisyWalkStep`, `Papers.arxiv_2609_39890.noisyWalkEvol`: pure-state
  projectors, target fidelity, Kraus CPTP channels, and noisy discrete-time walk evolution.
- `Papers.arxiv_2609_39890.liftUnitaryWithVacuum`, `Papers.arxiv_2609_39890.adcKraus`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.adcEvolvedDensity`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.adcStateFidelity`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.adcStateFidelity_eq`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.HasPST.adcStateFidelity_eq`,
  `Papers.arxiv_2609_39890.adcHorizon_threshold_iff`,
  `Papers.arxiv_2609_39890.adc_benchmark_one_fiftieth`: vacuum-extended amplitude damping,
  exact `(1 - λ)^t` fidelity scaling law, small-loss asymptotics, and `20`-hop (`d ≤ 10`) limit.
- `Papers.arxiv_2609_39890.weylMatrix`, `Papers.arxiv_2609_39890.weylNoiseKraus`,
  `Papers.arxiv_2609_39890.pureWeylKraus`, `Papers.arxiv_2609_39890.pureDephasingChannel`,
  `Papers.arxiv_2609_39890.pureDephasingKraus`,
  `Papers.arxiv_2609_39890.SignedSimpleGraph.dephasingStateFidelity_twoPath_eq`,
  `Papers.arxiv_2609_39890.two_mul_adcHorizon_lt_dephasingHorizon`,
  `Papers.arxiv_2609_39890.dephasing_benchmark_one_fiftieth`: Weyl unitaries, pure-dephasing
  Kraus realization, two-path `1/2 + (1/2)(1 - p)^τ` fidelity, and `> 2×` (`54`-hop) horizon.

## Source correspondence

Corresponds to `Glued_Tree.tex` (`arXiv:2609.39890v1`), Section 6:
- `Glued_Tree.tex:1114–1118` (Equation 9): `krausChannel`, `IsTracePreservingKraus`,
  `noisyWalkStep`, `noisyWalkEvol`, `noisyWalkEvol_isDensityMatrix`.
- `Glued_Tree.tex:1119–1143` (Section 6.1, Amplitude Damping): `adcKraus`,
  `isTracePreservingKraus_adcKraus`, `SignedSimpleGraph.adcEvolvedDensity_some_some`,
  `SignedSimpleGraph.adcEvolvedDensity_none_none`, `SignedSimpleGraph.adcStateFidelity_eq`,
  `SignedSimpleGraph.HasPST.adcStateFidelity_eq`, `adcHorizon_threshold_iff`,
  `abs_log_two_div_three`, `adcHorizon_le_small_loss`, `tendsto_adcHorizon_small_loss`,
  `log_three_div_two_bounds`, `adc_benchmark_one_fiftieth`, `adc_gluedTree_depth_one_fiftieth`.
- `Glued_Tree.tex:1145–1174` (Section 6.2, Phase Damping, Equations 10–13): `weylMatrix`,
  `weylNoiseKraus`, `pureWeylKraus`, `pureDephasingChannel`, `pureDephasingKraus`,
  `iterate_pureDephasingChannel_apply`, `iterate_pureDephasing_twoMode_offDiag`,
  `pureTargetFidelity_iterate_pureDephasing_twoMode`,
  `SignedSimpleGraph.dephasingStateFidelity_twoPath_eq`,
  `dephasing_gt_two_thirds_iff_pow_gt_one_third`, `dephasingHorizon_threshold_iff`,
  `dephasingHorizon_le_small_noise`, `tendsto_dephasingHorizon_small_noise`, `log_three_bounds`,
  `two_mul_log_three_div_two_lt_log_three`, `two_mul_adcHorizon_lt_dephasingHorizon`,
  `dephasing_benchmark_one_fiftieth`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for topology remarks in Section 6.2).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39890

open Matrix SimpleGraph
open scoped ComplexOrder Matrix

/-! ### Section 6: Kraus CPTP Channels and Discrete-Time Noisy Walk Evolution -/

section KrausNoisyWalk

/-- Rank-one projector matrix `|ψ⟩⟨ψ| = ψ ψ†` associated with state vector `ψ : ι → ℂ`. -/
def pureStateDensity {ι : Type*} (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec ψ (star ψ)

theorem pureStateDensity_def {ι : Type*} (ψ : ι → ℂ) :
    pureStateDensity ψ = Matrix.vecMulVec ψ (star ψ) := by rfl

@[simp]
theorem pureStateDensity_apply {ι : Type*} (ψ : ι → ℂ) (i j : ι) :
    pureStateDensity ψ i j = ψ i * star (ψ j) := by rfl

theorem trace_pureStateDensity {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    (pureStateDensity ψ).trace = star ψ ⬝ᵥ ψ := by
  simp only [Matrix.trace, Matrix.diag_apply, pureStateDensity_apply, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem posSemidef_pureStateDensity {ι : Type*} [Finite ι] (ψ : ι → ℂ) :
    (pureStateDensity ψ).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star ψ

/-- For any unit state `ψ` (`star ψ ⬝ᵥ ψ = 1`), `pureStateDensity ψ` is a density matrix. -/
theorem isDensityMatrix_pureStateDensity {ι : Type*} [Fintype ι] {ψ : ι → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) : (pureStateDensity ψ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_pureStateDensity ψ,
    (trace_pureStateDensity ψ).trans hψ⟩

private theorem mul_vecMulVec_star_conjTranspose {ι ι' : Type*} [Fintype ι]
    (U : Matrix ι' ι ℂ) (x y : ι → ℂ) :
    U * Matrix.vecMulVec x (star y) * Uᴴ =
      Matrix.vecMulVec (U.mulVec x) (star (U.mulVec y)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem mul_pureStateDensity_conjTranspose {ι ι' : Type*} [Fintype ι]
    (U : Matrix ι' ι ℂ) (ψ : ι → ℂ) :
    U * pureStateDensity ψ * Uᴴ = pureStateDensity (U.mulVec ψ) :=
  mul_vecMulVec_star_conjTranspose U ψ ψ

/-- Pure-target state fidelity `⟨ψ | ρ | ψ⟩ = Re (ψ† ρ ψ)` of `ρ` against target vector `ψ`. -/
def pureTargetFidelity {ι : Type*} [Fintype ι] (ψ : ι → ℂ) (ρ : Matrix ι ι ℂ) : ℝ :=
  RCLike.re (star ψ ⬝ᵥ ρ.mulVec ψ)

theorem pureTargetFidelity_def {ι : Type*} [Fintype ι] (ψ : ι → ℂ) (ρ : Matrix ι ι ℂ) :
    pureTargetFidelity ψ ρ = RCLike.re (star ψ ⬝ᵥ ρ.mulVec ψ) := by rfl

/-- On a pure state `ρ = |φ⟩⟨φ|`, `pureTargetFidelity ψ ρ` reduces to `‖⟨ψ | φ⟩‖^2`. -/
theorem pureTargetFidelity_pureStateDensity {ι : Type*} [Fintype ι] (ψ φ : ι → ℂ) :
    pureTargetFidelity ψ (pureStateDensity φ) = ‖star ψ ⬝ᵥ φ‖ ^ 2 := by
  have hmul : (pureStateDensity φ).mulVec ψ = (star φ ⬝ᵥ ψ) • φ := by
    ext i
    simp only [Matrix.mulVec, dotProduct, pureStateDensity_apply, Pi.smul_apply, Pi.star_apply,
      smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hstar : star φ ⬝ᵥ ψ = star (star ψ ⬝ᵥ φ) := by rw [star_dotProduct]
  rw [pureTargetFidelity_def, hmul, dotProduct_smul, smul_eq_mul, hstar, Complex.star_def,
    mul_comm, Complex.mul_conj, RCLike.re_eq_complex_re, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- Operator-sum Kraus superoperator `ℰ(ρ) = ∑_k E_k ρ E_k†`. -/
def krausChannel {ι κ : Type*} [Fintype ι] [Fintype κ] (E : κ → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ k : κ, E k * ρ * (E k)ᴴ

theorem krausChannel_def {ι κ : Type*} [Fintype ι] [Fintype κ] (E : κ → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) : krausChannel E ρ = ∑ k : κ, E k * ρ * (E k)ᴴ := by rfl

/-- Trace-preserving completeness relation `∑_k E_k† E_k = I` for a Kraus family `E`. -/
def IsTracePreservingKraus {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (E : κ → Matrix ι ι ℂ) : Prop :=
  ∑ k : κ, (E k)ᴴ * E k = 1

theorem isTracePreservingKraus_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (E : κ → Matrix ι ι ℂ) : IsTracePreservingKraus E = (∑ k : κ, (E k)ᴴ * E k = 1) := by rfl

@[simp]
theorem isTracePreservingKraus_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {E : κ → Matrix ι ι ℂ} : IsTracePreservingKraus E ↔ ∑ k : κ, (E k)ᴴ * E k = 1 := by rfl

theorem posSemidef_krausChannel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : κ → Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (krausChannel E ρ).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun k _ ↦ hρ.mul_mul_conjTranspose_same (E k)

theorem trace_krausChannel {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {E : κ → Matrix ι ι ℂ} (hE : IsTracePreservingKraus E) (ρ : Matrix ι ι ℂ) :
    (krausChannel E ρ).trace = ρ.trace := by
  rw [krausChannel_def, Matrix.trace_sum]
  have hcyc : ∀ k : κ, (E k * ρ * (E k)ᴴ).trace = ((E k)ᴴ * E k * ρ).trace := fun k ↦ by
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
  simp_rw [hcyc]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hE, Matrix.one_mul]

/-- Every trace-preserving Kraus channel maps density matrices to density matrices. -/
theorem krausChannel_isDensityMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {E : κ → Matrix ι ι ℂ} (hE : IsTracePreservingKraus E) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.IsDensityMatrix) : (krausChannel E ρ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_krausChannel E hρ.posSemidef,
    (trace_krausChannel hE ρ).trans hρ.trace⟩

/-- Single noisy quantum walk step `ρ ↦ ℰ(U ρ U†)` applying unitary evolution followed by a Kraus
noise channel. -/
def noisyWalkStep {ι κ : Type*} [Fintype ι] [Fintype κ] (U : Matrix ι ι ℂ)
    (E : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  krausChannel E (U * ρ * Uᴴ)

theorem noisyWalkStep_def {ι κ : Type*} [Fintype ι] [Fintype κ] (U : Matrix ι ι ℂ)
    (E : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    noisyWalkStep U E ρ = krausChannel E (U * ρ * Uᴴ) := by rfl

/-- Iterated `t`-step noisy quantum walk evolution `(noisyWalkStep U E)^[t] ρ`. -/
@[irreducible]
def noisyWalkEvol {ι κ : Type*} [Fintype ι] [Fintype κ] (U : Matrix ι ι ℂ)
    (E : κ → Matrix ι ι ℂ) (t : ℕ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (noisyWalkStep U E)^[t] ρ

theorem noisyWalkEvol_def {ι κ : Type*} [Fintype ι] [Fintype κ] (U : Matrix ι ι ℂ)
    (E : κ → Matrix ι ι ℂ) (t : ℕ) (ρ : Matrix ι ι ℂ) :
    noisyWalkEvol U E t ρ = (noisyWalkStep U E)^[t] ρ := by
  with_unfolding_all rfl

@[simp]
theorem noisyWalkEvol_zero {ι κ : Type*} [Fintype ι] [Fintype κ] (U : Matrix ι ι ℂ)
    (E : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) : noisyWalkEvol U E 0 ρ = ρ := by
  rw [noisyWalkEvol_def, Function.iterate_zero, id_eq]

theorem noisyWalkEvol_succ {ι κ : Type*} [Fintype ι] [Fintype κ] (U : Matrix ι ι ℂ)
    (E : κ → Matrix ι ι ℂ) (t : ℕ) (ρ : Matrix ι ι ℂ) :
    noisyWalkEvol U E (t + 1) ρ = noisyWalkStep U E (noisyWalkEvol U E t ρ) := by
  rw [noisyWalkEvol_def, Function.iterate_succ_apply', ← noisyWalkEvol_def]

/-- Single-step noisy evolution preserves `Matrix.IsDensityMatrix` for unitary `U` and CPTP `E`. -/
theorem noisyWalkStep_isDensityMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) {E : κ → Matrix ι ι ℂ}
    (hE : IsTracePreservingKraus E) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) :
    (noisyWalkStep U E ρ).IsDensityMatrix := by
  have hU' : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU
  exact krausChannel_isDensityMatrix hE (hρ.conj_of_conjTranspose_mul_self hU')

/-- Iterated `t`-step noisy evolution preserves `Matrix.IsDensityMatrix`. -/
theorem noisyWalkEvol_isDensityMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) {E : κ → Matrix ι ι ℂ}
    (hE : IsTracePreservingKraus E) (t : ℕ) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) :
    (noisyWalkEvol U E t ρ).IsDensityMatrix := by
  induction t with
  | zero => rw [noisyWalkEvol_zero]; exact hρ
  | succ t ih => rw [noisyWalkEvol_succ]; exact noisyWalkStep_isDensityMatrix hU hE ih

end KrausNoisyWalk

/-! ### Section 6.1: Generalized Amplitude Damping Channel and Fidelity Scaling -/

section AmplitudeDamping

/-- Direct-sum extension `1 ⊕ U` of `U` on `ι` to `Option ι` (`none` = vacuum `|0⟩`). -/
def liftUnitaryWithVacuum {ι : Type*} (U : Matrix ι ι ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun x y ↦
    match x, y with
    | none, none => 1
    | some f, some e => U f e
    | _, _ => 0

theorem liftUnitaryWithVacuum_def {ι : Type*} (U : Matrix ι ι ℂ) :
    liftUnitaryWithVacuum U =
      Matrix.of fun x y ↦
        match x, y with | none, none => 1 | some f, some e => U f e | _, _ => 0 := by rfl

@[simp] theorem liftUnitaryWithVacuum_none_none {ι : Type*} (U : Matrix ι ι ℂ) :
    liftUnitaryWithVacuum U none none = 1 := by rfl

@[simp] theorem liftUnitaryWithVacuum_none_some {ι : Type*} (U : Matrix ι ι ℂ) (e : ι) :
    liftUnitaryWithVacuum U none (some e) = 0 := by rfl

@[simp] theorem liftUnitaryWithVacuum_some_none {ι : Type*} (U : Matrix ι ι ℂ) (f : ι) :
    liftUnitaryWithVacuum U (some f) none = 0 := by rfl

@[simp] theorem liftUnitaryWithVacuum_some_some {ι : Type*} (U : Matrix ι ι ℂ) (f e : ι) :
    liftUnitaryWithVacuum U (some f) (some e) = U f e := by rfl

theorem conjTranspose_liftUnitaryWithVacuum {ι : Type*} (U : Matrix ι ι ℂ) :
    (liftUnitaryWithVacuum U)ᴴ = liftUnitaryWithVacuum Uᴴ := by
  ext (_ | f) (_ | e) <;> simp

theorem liftUnitaryWithVacuum_mul {ι : Type*} [Fintype ι] (U V : Matrix ι ι ℂ) :
    liftUnitaryWithVacuum U * liftUnitaryWithVacuum V = liftUnitaryWithVacuum (U * V) := by
  ext (_ | f) (_ | e) <;> simp [Matrix.mul_apply, Fintype.sum_option]

theorem liftUnitaryWithVacuum_one {ι : Type*} [DecidableEq ι] :
    liftUnitaryWithVacuum (1 : Matrix ι ι ℂ) = 1 := by
  ext (_ | f) (_ | e) <;> simp [Matrix.one_apply]

/-- Extending a unitary operator `U` by `1` on the vacuum state yields a unitary on `Option ι`. -/
theorem liftUnitaryWithVacuum_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    liftUnitaryWithVacuum U ∈ Matrix.unitaryGroup (Option ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [star_eq_conjTranspose, conjTranspose_liftUnitaryWithVacuum, ← star_eq_conjTranspose,
    liftUnitaryWithVacuum_mul, hU, liftUnitaryWithVacuum_one]

/-- Embedding of an active-space vector `ψ : ι → ℂ` into `Option ι → ℂ` with zero vacuum weight. -/
def liftStateWithVacuum {ι : Type*} (ψ : ι → ℂ) : Option ι → ℂ
  | none => 0
  | some e => ψ e

theorem liftStateWithVacuum_def {ι : Type*} (ψ : ι → ℂ) :
    liftStateWithVacuum ψ = fun x ↦ match x with | none => 0 | some e => ψ e := by rfl

@[simp] theorem liftStateWithVacuum_none {ι : Type*} (ψ : ι → ℂ) :
    liftStateWithVacuum ψ none = 0 := by rfl

@[simp] theorem liftStateWithVacuum_some {ι : Type*} (ψ : ι → ℂ) (e : ι) :
    liftStateWithVacuum ψ (some e) = ψ e := by rfl

@[simp] theorem dotProduct_star_liftStateWithVacuum {ι : Type*} [Fintype ι] (ψ φ : ι → ℂ) :
    star (liftStateWithVacuum ψ) ⬝ᵥ liftStateWithVacuum φ = star ψ ⬝ᵥ φ := by
  simp [dotProduct, Fintype.sum_option]

/-- Generalized multi-mode amplitude damping Kraus family on `Option ι` with photon loss `lam`:
`E_none = |none⟩⟨none| + √(1 - lam) ∑_i |some i⟩⟨some i|` and `E_{some i} = √lam |none⟩⟨some i|`. -/
def adcKraus {ι : Type*} [DecidableEq ι] (lam : ℝ) :
    Option ι → Matrix (Option ι) (Option ι) ℂ
  | none =>
    Matrix.of fun x y ↦
      match x, y with
      | none, none => 1
      | some f, some e => if f = e then (Real.sqrt (1 - lam) : ℂ) else 0
      | _, _ => 0
  | some i =>
    Matrix.of fun x y ↦
      match x, y with
      | none, some e => if e = i then (Real.sqrt lam : ℂ) else 0
      | _, _ => 0

@[simp] theorem adcKraus_none_none_none {ι : Type*} [DecidableEq ι] (lam : ℝ) :
    adcKraus (ι := ι) lam none none none = 1 := by rfl

@[simp] theorem adcKraus_none_none_some {ι : Type*} [DecidableEq ι] (lam : ℝ) (e : ι) :
    adcKraus lam none none (some e) = 0 := by rfl

@[simp] theorem adcKraus_none_some_none {ι : Type*} [DecidableEq ι] (lam : ℝ) (f : ι) :
    adcKraus lam none (some f) none = 0 := by rfl

@[simp] theorem adcKraus_none_some_some {ι : Type*} [DecidableEq ι] (lam : ℝ) (f e : ι) :
    adcKraus lam none (some f) (some e) = if f = e then (Real.sqrt (1 - lam) : ℂ) else 0 := by rfl

@[simp] theorem adcKraus_some_none_none {ι : Type*} [DecidableEq ι] (lam : ℝ) (i : ι) :
    adcKraus lam (some i) none none = 0 := by rfl

@[simp] theorem adcKraus_some_none_some {ι : Type*} [DecidableEq ι] (lam : ℝ) (i e : ι) :
    adcKraus lam (some i) none (some e) = if e = i then (Real.sqrt lam : ℂ) else 0 := by rfl

@[simp] theorem adcKraus_some_some_apply {ι : Type*} [DecidableEq ι] (lam : ℝ) (i f : ι)
    (y : Option ι) : adcKraus lam (some i) (some f) y = 0 := by
  cases y <;> rfl

/-- The generalized amplitude damping Kraus family `adcKraus lam` is trace-preserving for
`lam ∈ [0, 1]`. -/
theorem isTracePreservingKraus_adcKraus {ι : Type*} [Fintype ι] [DecidableEq ι] {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsTracePreservingKraus (adcKraus (ι := ι) lam) := by
  rw [isTracePreservingKraus_iff, Fintype.sum_option]
  have hsq1 :
      star (Real.sqrt (1 - lam) : ℂ) * (Real.sqrt (1 - lam) : ℂ) = ((1 - lam : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sub_nonneg.mpr hlam1)]
  have hsq2 : star (Real.sqrt lam : ℂ) * (Real.sqrt lam : ℂ) = (lam : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hlam0]
  ext (_ | f) (_ | e)
  · simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_option]
  · simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_option]
  · simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_option]
  · simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fintype.sum_option, adcKraus_none_none_some, adcKraus_none_some_some,
      adcKraus_some_none_some, adcKraus_some_some_apply, star_zero, zero_mul, zero_add, add_zero,
      Finset.sum_const_zero, Option.some.injEq]
    by_cases hfe : f = e
    · subst hfe
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single f (fun b _ hb ↦ by simp [hb]) (fun hm ↦ False.elim (hm (by simp))),
        Finset.sum_eq_single f (fun b _ hb ↦ by simp [hb.symm])
          (fun hm ↦ False.elim (hm (by simp)))]
      simp only [↓reduceIte, hsq1, hsq2]
      push_cast; ring
    · simp only [hfe, ↓reduceIte]
      have hs1 : ∑ a : ι, star (if a = f then (Real.sqrt (1 - lam) : ℂ) else 0) *
          (if a = e then (Real.sqrt (1 - lam) : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        by_cases h : a = f
        · subst h; simp [hfe]
        · simp [h]
      have hs2 : ∑ i : ι, star (if f = i then (Real.sqrt lam : ℂ) else 0) *
          (if e = i then (Real.sqrt lam : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases h : f = i
        · subst h; simp [Ne.symm hfe]
        · simp [h]
      rw [hs1, hs2, add_zero]

private def adcBlockState {ι : Type*} (vacPop activeScale : ℝ) (ψ : ι → ℂ) :
    Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun x y ↦
    match x, y with
    | none, none => (vacPop : ℂ)
    | some f, some e => (activeScale : ℂ) * (ψ f * star (ψ e))
    | _, _ => 0

@[simp] private theorem adcBlockState_none_none {ι : Type*} (v a : ℝ) (ψ : ι → ℂ) :
    adcBlockState v a ψ none none = (v : ℂ) := by rfl

@[simp] private theorem adcBlockState_none_some {ι : Type*} (v a : ℝ) (ψ : ι → ℂ) (e : ι) :
    adcBlockState v a ψ none (some e) = 0 := by rfl

@[simp] private theorem adcBlockState_some_none {ι : Type*} (v a : ℝ) (ψ : ι → ℂ) (f : ι) :
    adcBlockState v a ψ (some f) none = 0 := by rfl

@[simp] private theorem adcBlockState_some_some {ι : Type*} (v a : ℝ) (ψ : ι → ℂ) (f e : ι) :
    adcBlockState v a ψ (some f) (some e) = (a : ℂ) * (ψ f * star (ψ e)) := by rfl

private theorem noisyWalkStep_adcBlockState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (vacPop activeScale : ℝ) (ψ : ι → ℂ) :
    noisyWalkStep (liftUnitaryWithVacuum U) (adcKraus lam)
        (adcBlockState vacPop activeScale ψ) =
      adcBlockState
        (vacPop + lam * activeScale * RCLike.re (star (U.mulVec ψ) ⬝ᵥ U.mulVec ψ))
        ((1 - lam) * activeScale) (U.mulVec ψ) := by
  set φ := U.mulVec ψ
  have hconj :
      liftUnitaryWithVacuum U * adcBlockState vacPop activeScale ψ * (liftUnitaryWithVacuum U)ᴴ =
        adcBlockState vacPop activeScale φ := by
    ext (_ | f) (_ | e)
    · simp [Matrix.mul_apply, Fintype.sum_option]
    · simp [Matrix.mul_apply, Fintype.sum_option]
    · simp [Matrix.mul_apply, Fintype.sum_option]
    · simp only [adcBlockState_some_some, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_option, liftUnitaryWithVacuum_some_none, liftUnitaryWithVacuum_some_some,
        adcBlockState_some_none, zero_mul, mul_zero, zero_add, Finset.sum_const_zero, φ,
        Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [noisyWalkStep_def, hconj, krausChannel_def, Fintype.sum_option]
  have hsq1 :
      (Real.sqrt (1 - lam) : ℂ) * star (Real.sqrt (1 - lam) : ℂ) = ((1 - lam : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sub_nonneg.mpr hlam1)]
  have hsq2 : (Real.sqrt lam : ℂ) * star (Real.sqrt lam : ℂ) = (lam : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hlam0]
  ext (_ | f) (_ | e)
  · simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_option, adcKraus_none_none_none, adcKraus_none_none_some, adcKraus_some_none_none,
      adcKraus_some_none_some, adcBlockState_none_none, adcBlockState_none_some,
      adcBlockState_some_none, adcBlockState_some_some, star_one, star_zero, one_mul, mul_one,
      zero_mul, mul_zero, add_zero, zero_add, Finset.sum_const_zero]
    have hsum :
        ∑ i : ι, ∑ a : ι,
          (∑ b : ι, (if b = i then (Real.sqrt lam : ℂ) else 0) *
            ((activeScale : ℂ) * (φ b * star (φ a)))) *
            star (if a = i then (Real.sqrt lam : ℂ) else 0) =
          (lam : ℂ) * (activeScale : ℂ) * (star φ ⬝ᵥ φ) := by
      have hi : ∀ i : ι,
          ∑ a : ι, (∑ b : ι, (if b = i then (Real.sqrt lam : ℂ) else 0) *
            ((activeScale : ℂ) * (φ b * star (φ a)))) *
            star (if a = i then (Real.sqrt lam : ℂ) else 0) =
            (lam : ℂ) * (activeScale : ℂ) * (star (φ i) * φ i) := fun i ↦ by
        rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha]) (fun hm ↦ False.elim (hm (by simp))),
          Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb]) (fun hm ↦ False.elim (hm (by simp)))]
        simp only [↓reduceIte]
        linear_combination (activeScale : ℂ) * (star (φ i) * φ i) * hsq2
      simp_rw [hi, ← Finset.mul_sum]; rfl
    have hre : ((RCLike.re (star φ ⬝ᵥ φ) : ℝ) : ℂ) = star φ ⬝ᵥ φ := by
      apply Complex.ext
      · simp
      · simp only [Complex.ofReal_im, dotProduct, Pi.star_apply, Complex.im_sum]
        exact (Finset.sum_eq_zero fun i _ ↦ by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]).symm
    rw [hsum]
    push_cast
    rw [hre]
  · simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_option]
  · simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_option]
  · simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_option, adcKraus_none_some_none, adcKraus_none_some_some,
      adcKraus_some_some_apply, adcBlockState_some_none, adcBlockState_some_some,
      zero_mul, mul_zero, zero_add, add_zero, Finset.sum_const_zero]
    rw [Finset.sum_eq_single e (fun a _ ha ↦ by simp [Ne.symm ha])
          (fun hm ↦ False.elim (hm (by simp))),
      Finset.sum_eq_single f (fun b _ hb ↦ by simp [Ne.symm hb])
        (fun hm ↦ False.elim (hm (by simp)))]
    simp only [↓reduceIte]
    have hc : (((1 - lam) * activeScale : ℝ) : ℂ) = ((1 - lam : ℝ) : ℂ) * (activeScale : ℂ) := by
      push_cast; rfl
    rw [hc]
    linear_combination (activeScale : ℂ) * (φ f * star (φ e)) * hsq1

namespace SignedSimpleGraph

section AmplitudeDampingGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (S : SignedSimpleGraph V)
  [DecidableRel S.graph.Adj]

/-- Density matrix at discrete time `t` on `Option S.graph.Dart` evolved under
`liftUnitaryWithVacuum (S.szegedyWalk α)` and `adcKraus lam` from `|u⟩`. -/
def adcEvolvedDensity (α lam : ℝ) (u : V) (t : ℕ) :
    Matrix (Option S.graph.Dart) (Option S.graph.Dart) ℂ :=
  noisyWalkEvol (liftUnitaryWithVacuum (S.szegedyWalk α)) (adcKraus lam) t
    (pureStateDensity (liftStateWithVacuum (S.vertexState u)))

theorem adcEvolvedDensity_def (α lam : ℝ) (u : V) (t : ℕ) :
    S.adcEvolvedDensity α lam u t =
      noisyWalkEvol (liftUnitaryWithVacuum (S.szegedyWalk α)) (adcKraus lam) t
        (pureStateDensity (liftStateWithVacuum (S.vertexState u))) := by rfl

/-- End-to-end pure-target state fidelity `F_{u → v}(t; λ) = ⟨v | ρ_ADC(t) | v⟩`. -/
def adcStateFidelity (α lam : ℝ) (u v : V) (t : ℕ) : ℝ :=
  pureTargetFidelity (liftStateWithVacuum (S.vertexState v)) (S.adcEvolvedDensity α lam u t)

theorem adcStateFidelity_def (α lam : ℝ) (u v : V) (t : ℕ) :
    S.adcStateFidelity α lam u v t =
      pureTargetFidelity (liftStateWithVacuum (S.vertexState v))
        (S.adcEvolvedDensity α lam u t) := by rfl

theorem adcEvolvedDensity_isDensityMatrix {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {u : V} (hu : 0 < S.graph.degree u) (t : ℕ) :
    (S.adcEvolvedDensity α lam u t).IsDensityMatrix := by
  refine noisyWalkEvol_isDensityMatrix
    (liftUnitaryWithVacuum_mem_unitaryGroup (S.szegedyWalk_mem_unitaryGroup hα0 hα1))
    (isTracePreservingKraus_adcKraus hlam0 hlam1) t (isDensityMatrix_pureStateDensity ?_)
  rw [dotProduct_star_liftStateWithVacuum, S.dotProduct_star_vertexState_self hu]

private theorem adcEvolvedDensity_eq_block {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {u : V} (hu : 0 < S.graph.degree u) (t : ℕ) :
    S.adcEvolvedDensity α lam u t =
      adcBlockState (1 - (1 - lam) ^ t) ((1 - lam) ^ t)
        (((S.szegedyWalk α) ^ t).mulVec (S.vertexState u)) := by
  rw [adcEvolvedDensity_def]
  induction t with
  | zero => ext (_ | f) (_ | e) <;> simp
  | succ t ih =>
    rw [noisyWalkEvol_succ, ih, noisyWalkStep_adcBlockState _ hlam0 hlam1]
    have hmul : (S.szegedyWalk α).mulVec (((S.szegedyWalk α) ^ t).mulVec (S.vertexState u)) =
        ((S.szegedyWalk α) ^ (t + 1)).mulVec (S.vertexState u) := by
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    have hnorm : RCLike.re
        (star (((S.szegedyWalk α) ^ (t + 1)).mulVec (S.vertexState u)) ⬝ᵥ
          ((S.szegedyWalk α) ^ (t + 1)).mulVec (S.vertexState u)) = 1 := by
      rw [unitary_dotProduct_mulVec (S.szegedyWalk_pow_mem_unitaryGroup hα0 hα1 (t + 1)),
        S.dotProduct_star_vertexState_self hu, RCLike.one_re]
    rw [hmul, hnorm]
    congr 1 <;> ring

/-- Active-arc submatrix `(some f, some e)` of `S.adcEvolvedDensity α lam u t`. -/
theorem adcEvolvedDensity_some_some {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {u : V} (hu : 0 < S.graph.degree u) (t : ℕ)
    (f e : S.graph.Dart) :
    S.adcEvolvedDensity α lam u t (some f) (some e) =
      (((1 - lam) ^ t : ℝ) •
        pureStateDensity (((S.szegedyWalk α) ^ t).mulVec (S.vertexState u))) f e := by
  rw [S.adcEvolvedDensity_eq_block hα0 hα1 hlam0 hlam1 hu t]
  simp [Complex.real_smul]

/-- Vacuum population `1 - (1 - lam)^t` at `(none, none)` of `S.adcEvolvedDensity α lam u t`. -/
theorem adcEvolvedDensity_none_none {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {u : V} (hu : 0 < S.graph.degree u) (t : ℕ) :
    S.adcEvolvedDensity α lam u t none none = ((1 - (1 - lam) ^ t : ℝ) : ℂ) := by
  rw [S.adcEvolvedDensity_eq_block hα0 hα1 hlam0 hlam1 hu t, adcBlockState_none_none]

/-- Exact amplitude-damping fidelity scaling law `F(t; λ) = (1 - λ)^t · F_unitary(t)` for every
`α ∈ [0, 1]` and `lam ∈ [0, 1]`. -/
theorem adcStateFidelity_eq {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (u v : V) (t : ℕ) :
    S.adcStateFidelity α lam u v t = (1 - lam) ^ t * S.stateFidelity α u v t := by
  by_cases hu : 0 < S.graph.degree u
  · rw [adcStateFidelity_def, S.adcEvolvedDensity_eq_block hα0 hα1 hlam0 hlam1 hu t,
      pureTargetFidelity_def]
    set ψt := ((S.szegedyWalk α) ^ t).mulVec (S.vertexState u)
    have hdot :
        star (liftStateWithVacuum (S.vertexState v)) ⬝ᵥ
          (adcBlockState (1 - (1 - lam) ^ t) ((1 - lam) ^ t) ψt).mulVec
            (liftStateWithVacuum (S.vertexState v)) =
        (((1 - lam) ^ t : ℝ) : ℂ) *
          (star (S.vertexState v) ⬝ᵥ (pureStateDensity ψt).mulVec (S.vertexState v)) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Fintype.sum_option,
        liftStateWithVacuum_none, liftStateWithVacuum_some, adcBlockState_none_some,
        adcBlockState_some_some, pureStateDensity_apply, star_zero, zero_mul, mul_zero, zero_add,
        Finset.sum_const_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdot, RCLike.re_eq_complex_re, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re,
      ← pureTargetFidelity_def, pureTargetFidelity_pureStateDensity, ← S.stateFidelity_def]
  · have hu0 : S.vertexState u = 0 := by
      ext e
      have hemp : (S.outgoingDarts u).card = 0 := by rw [S.card_outgoingDarts u]; omega
      simp [vertexState_apply, hemp]
    have hzero_dens : pureStateDensity (liftStateWithVacuum (S.vertexState u)) = 0 := by
      ext (_ | f) (_ | e) <;> simp [hu0]
    have hzero_evol : ∀ k : ℕ,
        noisyWalkEvol (liftUnitaryWithVacuum (S.szegedyWalk α)) (adcKraus lam) k 0 = 0 := fun k ↦ by
      induction k with
      | zero => rw [noisyWalkEvol_zero]
      | succ k ih => simp [noisyWalkEvol_succ, ih, noisyWalkStep_def, krausChannel_def]
    rw [adcStateFidelity_def, adcEvolvedDensity_def, hzero_dens, hzero_evol t]
    simp [pureTargetFidelity_def, stateFidelity_def, hu0]

/-- At any PST arrival time `τ`, `S.adcStateFidelity α lam u v τ = (1 - lam)^τ`. -/
theorem HasPST.adcStateFidelity_eq {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {u v : V} {τ : ℕ} (h : S.HasPST α u v τ) :
    S.adcStateFidelity α lam u v τ = (1 - lam) ^ τ := by
  rw [S.adcStateFidelity_eq hα0 hα1 hlam0 hlam1, h.stateFidelity_eq_one, mul_one]

end AmplitudeDampingGraph

end SignedSimpleGraph

/-! #### Classical `2/3` Benchmark and Hop Horizon under Amplitude Damping -/

/-- Exact threshold `(1 - lam)^τ > 2/3 ↔ τ < ln(2/3) / ln(1 - lam)` for `lam ∈ (0, 1)`. -/
theorem adcHorizon_threshold_iff {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (τ : ℕ) :
    (1 - lam) ^ τ > (2 / 3 : ℝ) ↔ (τ : ℝ) < Real.log (2 / 3) / Real.log (1 - lam) := by
  have h1m_pos : 0 < 1 - lam := by linarith
  have hlog_neg : Real.log (1 - lam) < 0 := Real.log_neg h1m_pos (by linarith)
  rw [gt_iff_lt, ← Real.log_lt_log_iff (by norm_num) (pow_pos h1m_pos τ), Real.log_pow,
    lt_div_iff_of_neg hlog_neg]

theorem abs_log_two_div_three : |Real.log (2 / 3)| = Real.log (3 / 2) := by
  have hneg : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2) := by rw [← Real.log_inv]; norm_num
  rw [hneg, abs_neg, abs_of_pos (Real.log_pos (by norm_num))]

/-- Small-loss upper bound `ln(2/3) / ln(1 - lam) ≤ ln(3/2) / lam` for `lam ∈ (0, 1)`. -/
theorem adcHorizon_le_small_loss {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Real.log (2 / 3) / Real.log (1 - lam) ≤ Real.log (3 / 2) / lam := by
  have h1m_pos : 0 < 1 - lam := by linarith
  have hlog_le : Real.log (1 - lam) ≤ -lam := by
    rw [← Real.log_exp (-lam)]
    exact Real.log_le_log h1m_pos (by linarith [Real.add_one_le_exp (-lam)])
  have hnum : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2) := by rw [← Real.log_inv]; norm_num
  have hrew : Real.log (2 / 3) / Real.log (1 - lam) = Real.log (3 / 2) / (-Real.log (1 - lam)) := by
    rw [hnum]; ring
  rw [hrew]
  exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le hlam0 (by linarith)

private theorem tendsto_mul_div_log_one_sub_zero_right (c : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ x * (c / Real.log (1 - x)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-c)) := by
  have hratio : Filter.Tendsto (fun x : ℝ ↦ x / (-Real.log (1 - x)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hlow : Filter.Tendsto (fun x : ℝ ↦ 1 - x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hc : ContinuousAt (fun x : ℝ ↦ 1 - x) 0 :=
        (continuous_const.sub continuous_id).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x ⟨hx0, hx1⟩
      have h1x : 0 < 1 - x := by linarith
      have hexp : (1 - x)⁻¹ ≤ Real.exp (x / (1 - x)) := by
        have heq : x / (1 - x) + 1 = (1 - x)⁻¹ := by field_simp [h1x.ne']; ring
        linarith [Real.add_one_le_exp (x / (1 - x))]
      have hlog_ub : -Real.log (1 - x) ≤ x / (1 - x) := by
        rw [← Real.log_inv, ← Real.log_exp (x / (1 - x))]
        exact Real.log_le_log (inv_pos.mpr h1x) hexp
      have hlog_lb : x ≤ -Real.log (1 - x) := by
        have hl : Real.log (1 - x) ≤ -x := by
          rw [← Real.log_exp (-x)]
          exact Real.log_le_log h1x (by linarith [Real.add_one_le_exp (-x)])
        linarith
      have hpos : 0 < -Real.log (1 - x) := lt_of_lt_of_le hx0 hlog_lb
      have hdiv := div_le_div_of_nonneg_left hx0.le hpos hlog_ub
      have hsimp : x / (x / (1 - x)) = 1 - x := by field_simp [hx0.ne', h1x.ne']
      linarith
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x ⟨hx0, hx1⟩
      have h1x : 0 < 1 - x := by linarith
      have hlog_lb : x ≤ -Real.log (1 - x) := by
        have hl : Real.log (1 - x) ≤ -x := by
          rw [← Real.log_exp (-x)]
          exact Real.log_le_log h1x (by linarith [Real.add_one_le_exp (-x)])
        linarith
      exact (div_le_one (lt_of_lt_of_le hx0 hlog_lb)).mpr hlog_lb
  have hmul := hratio.mul_const (-c)
  rw [one_mul] at hmul
  exact hmul.congr fun x ↦ by ring

/-- Small-loss asymptotic limit `lim_{lam → 0⁺} lam * (ln(2/3) / ln(1 - lam)) = ln(3/2)`. -/
theorem tendsto_adcHorizon_small_loss :
    Filter.Tendsto (fun lam : ℝ ↦ lam * (Real.log (2 / 3) / Real.log (1 - lam)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (3 / 2))) := by
  have hEq : -Real.log (2 / 3 : ℝ) = Real.log (3 / 2) := by rw [← Real.log_inv]; norm_num
  rw [← hEq]
  exact tendsto_mul_div_log_one_sub_zero_right (Real.log (2 / 3))

/-- Numerical bracket `0.4054 < ln(3/2) < 0.4055`. -/
theorem log_three_div_two_bounds :
    (0.4054 : ℝ) < Real.log (3 / 2) ∧ Real.log (3 / 2) < 0.4055 := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  constructor <;>
    linarith [Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- At waveguide loss `lam = 1/50 = 0.02`, `(1 - 1/50)^τ > 2/3 ↔ τ ≤ 20` hops. -/
theorem adc_benchmark_one_fiftieth (τ : ℕ) :
    (1 - (1 / 50 : ℝ)) ^ τ > (2 / 3 : ℝ) ↔ τ ≤ 20 := by
  have hbase : (1 - (1 / 50 : ℝ)) = 49 / 50 := by norm_num
  rw [hbase, gt_iff_lt]
  constructor
  · intro hlt
    by_contra hgt
    have hle : (49 / 50 : ℝ) ^ τ ≤ (49 / 50 : ℝ) ^ 21 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [show (49 / 50 : ℝ) ^ 21 < 2 / 3 by norm_num]
  · intro hle20
    have hge : (49 / 50 : ℝ) ^ 20 ≤ (49 / 50 : ℝ) ^ τ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle20
    linarith [show (2 / 3 : ℝ) < (49 / 50 : ℝ) ^ 20 by norm_num]

/-- For glued-tree arrival time `τ = 2 * d` at `lam = 1/50`, beating `2/3` is `d ≤ 10`. -/
theorem adc_gluedTree_depth_one_fiftieth (d : ℕ) :
    (1 - (1 / 50 : ℝ)) ^ (2 * d) > (2 / 3 : ℝ) ↔ d ≤ 10 := by
  rw [adc_benchmark_one_fiftieth]; omega

end AmplitudeDamping

/-! ### Section 6.2: Discrete Weyl Operators, Pure Dephasing, and Two-Path Horizon -/

section PhaseDephasing

/-- Discrete Weyl clock-shift unitary `U_{r, s} = Z^r X^s` on `Fin N`. -/
def weylMatrix (N : ℕ) (r s : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun m n ↦
    if m = n + s then
      Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (m.val : ℂ) / (N : ℂ))
    else 0

theorem weylMatrix_def (N : ℕ) (r s : Fin N) :
    weylMatrix N r s =
      Matrix.of fun m n ↦
        if m = n + s then
          Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (m.val : ℂ) / (N : ℂ))
        else 0 := by rfl

@[simp] theorem weylMatrix_apply (N : ℕ) (r s m n : Fin N) :
    weylMatrix N r s m n =
      if m = n + s then
        Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (m.val : ℂ) / (N : ℂ))
      else 0 := by rfl

@[simp] theorem weylMatrix_zero_zero (N : ℕ) [NeZero N] : weylMatrix N 0 0 = 1 := by
  ext m n; simp [Matrix.one_apply]

theorem conjTranspose_mul_weylMatrix (N : ℕ) (r s : Fin N) :
    (weylMatrix N r s)ᴴ * weylMatrix N r s = 1 := by
  ext n₁ n₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hn : n₁ = n₂
  · subst hn
    rw [Finset.sum_eq_single (n₁ + s)
      (fun m _ hm ↦ by simp [Matrix.conjTranspose_apply, hm])
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]
    simp only [Matrix.conjTranspose_apply, weylMatrix_apply, ↓reduceIte]
    set θ : ℝ := 2 * Real.pi * (r.val : ℝ) * ((n₁ + s).val : ℝ) / (N : ℝ)
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * ((n₁ + s).val : ℂ) / (N : ℂ)) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
      congr 1; simp only [θ]; push_cast; ring
    rw [hexp, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  · simp only [hn, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm1 : m = n₁ + s
    · have hm2 : ¬ (m = n₂ + s) := fun h ↦ hn (add_right_cancel (hm1.symm.trans h))
      simp [Matrix.conjTranspose_apply, hm2]
    · simp [Matrix.conjTranspose_apply, hm1]

theorem weylMatrix_mem_unitaryGroup (N : ℕ) (r s : Fin N) :
    weylMatrix N r s ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact conjTranspose_mul_weylMatrix N r s

/-- Mixed-unitary Weyl Kraus family with `E_{0,0} = √(1 - k) I` and
`E_{r,s} = √(k / (N^2 - 1)) U_{r,s}` for `(r, s) ≠ (0, 0)`. -/
def weylNoiseKraus (N : ℕ) [NeZero N] (k : ℝ) (p : Fin N × Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  if p = (0, 0) then (Real.sqrt (1 - k) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  else (Real.sqrt (k / ((N : ℝ) ^ 2 - 1)) : ℂ) • weylMatrix N p.1 p.2

theorem weylNoiseKraus_def (N : ℕ) [NeZero N] (k : ℝ) (p : Fin N × Fin N) :
    weylNoiseKraus N k p =
      if p = (0, 0) then (Real.sqrt (1 - k) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
      else (Real.sqrt (k / ((N : ℝ) ^ 2 - 1)) : ℂ) • weylMatrix N p.1 p.2 := by rfl

/-- Completeness of `weylNoiseKraus N k` for `N ≥ 2` and `k ∈ [0, 1]`. -/
theorem isTracePreservingKraus_weylNoiseKraus {N : ℕ} [NeZero N] (hN : 2 ≤ N) {k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    IsTracePreservingKraus (weylNoiseKraus N k) := by
  rw [isTracePreservingKraus_iff]
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    nlinarith
  have hterm : ∀ p : Fin N × Fin N,
      (weylNoiseKraus N k p)ᴴ * weylNoiseKraus N k p =
        if p = (0, 0) then ((1 - k : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
        else ((k / ((N : ℝ) ^ 2 - 1) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := fun p ↦ by
    rw [weylNoiseKraus_def]
    by_cases hp : p = (0, 0)
    · simp only [hp, ↓reduceIte, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.mul_smul, Matrix.mul_one, smul_smul, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hk1)]
    · simp only [hp, ↓reduceIte, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        conjTranspose_mul_weylMatrix, smul_smul, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg hk0 hN2.le)]
  simp_rw [hterm]
  ext i j
  rw [Matrix.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ ((0, 0) : Fin N × Fin N))]
  simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hcongr : ∀ x ∈ Finset.univ.erase ((0, 0) : Fin N × Fin N),
      (if x = (0, 0) then ((1 - k : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
       else ((k / ((N : ℝ) ^ 2 - 1) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j =
        ((k / ((N : ℝ) ^ 2 - 1) : ℝ) : ℂ) * (if i = j then 1 else 0) := fun x hx ↦ by
    have hne : x ≠ (0, 0) := (Finset.mem_erase.mp hx).1
    simp [hne, Matrix.one_apply]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by nlinarith : 1 ≤ N * N)]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    have hN2c : ((N : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast hN2.ne'
    push_cast
    rw [← sq, mul_div_cancel₀ _ hN2c]
    ring
  · simp [hij]

/-- Pure-clock Weyl Kraus family `E_r = N^{-1/2} U_{r, 0}`. -/
def pureWeylKraus (N : ℕ) [NeZero N] (r : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • weylMatrix N r 0

theorem pureWeylKraus_def (N : ℕ) [NeZero N] (r : Fin N) :
    pureWeylKraus N r = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • weylMatrix N r 0 := by rfl

@[simp] theorem pureWeylKraus_apply (N : ℕ) [NeZero N] (r m n : Fin N) :
    pureWeylKraus N r m n =
      if m = n then
        (((Real.sqrt N)⁻¹ : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (m.val : ℂ) / (N : ℂ))
      else 0 := by
  simp [pureWeylKraus_def]

theorem isTracePreservingKraus_pureWeylKraus (N : ℕ) [NeZero N] :
    IsTracePreservingKraus (pureWeylKraus N) := by
  rw [isTracePreservingKraus_iff]
  have hterm : ∀ r : Fin N,
      (pureWeylKraus N r)ᴴ * pureWeylKraus N r =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := fun r ↦ by
    rw [pureWeylKraus_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      conjTranspose_mul_weylMatrix, smul_smul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
  simp_rw [hterm]
  ext i j
  simp only [Matrix.sum_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Matrix.smul_apply, Matrix.one_apply, nsmul_eq_mul, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    push_cast
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))
  · simp [hij]

/-- Single-step pure dephasing channel damping off-diagonal coherences by `1 - p`. -/
def pureDephasingChannel {ι : Type*} [DecidableEq ι] (p : ℝ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ if i = j then ρ i i else ((1 - p : ℝ) : ℂ) * ρ i j

theorem pureDephasingChannel_def {ι : Type*} [DecidableEq ι] (p : ℝ) (ρ : Matrix ι ι ℂ) :
    pureDephasingChannel p ρ =
      Matrix.of fun i j ↦ if i = j then ρ i i else ((1 - p : ℝ) : ℂ) * ρ i j := by rfl

@[simp] theorem pureDephasingChannel_apply {ι : Type*} [DecidableEq ι] (p : ℝ) (ρ : Matrix ι ι ℂ)
    (i j : ι) :
    pureDephasingChannel p ρ i j = if i = j then ρ i i else ((1 - p : ℝ) : ℂ) * ρ i j := by rfl

/-- Under uniform averaging over pure-clock Weyl Kraus operators `pureWeylKraus N`, off-diagonal
entries vanish and diagonal entries are preserved (`pureDephasingChannel 1`). -/
theorem krausChannel_pureWeylKraus_eq (N : ℕ) [NeZero N] (ρ : Matrix (Fin N) (Fin N) ℂ) :
    krausChannel (pureWeylKraus N) ρ = pureDephasingChannel 1 ρ := by
  have hsq :
      (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt N)⁻¹ : ℝ) : ℂ) =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg N)]
  have hterm : ∀ (r i j : Fin N),
      (pureWeylKraus N r * ρ * (pureWeylKraus N r)ᴴ) i j =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) * ρ i j *
          (Complex.exp (2 * Real.pi * Complex.I * ((i.val : ℂ) - (j.val : ℂ)) / (N : ℂ))) ^
            r.val := fun r i j ↦ by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureWeylKraus_apply]
    rw [Finset.sum_eq_single j
      (fun a _ haj ↦ by simp [Ne.symm haj]) (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
    rw [Finset.sum_eq_single i
      (fun b _ hbi ↦ by simp [Ne.symm hbi]) (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
    simp only [↓reduceIte, Complex.star_def, star_mul', Complex.conj_ofReal,
      ← Complex.exp_conj, map_div₀, map_mul, map_ofNat, Complex.conj_I,
      Complex.conj_natCast]
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (i.val : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * (-Complex.I) * (r.val : ℂ) * (j.val : ℂ) / (N : ℂ)) =
          (Complex.exp
            (2 * Real.pi * Complex.I * ((i.val : ℂ) - (j.val : ℂ)) / (N : ℂ))) ^ r.val := by
      rw [← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1; ring
    calc
      ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (i.val : ℂ) / (N : ℂ)) *
            ρ i j *
            ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * (-Complex.I) * (r.val : ℂ) * (j.val : ℂ) / (N : ℂ))))
        = ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ)) * ρ i j *
            (Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) * (i.val : ℂ) / (N : ℂ)) *
              Complex.exp (2 * Real.pi * (-Complex.I) * (r.val : ℂ) * (j.val : ℂ) / (N : ℂ))) := by
            ring
      _ = (((N : ℝ)⁻¹ : ℝ) : ℂ) * ρ i j *
            (Complex.exp
              (2 * Real.pi * Complex.I * ((i.val : ℂ) - (j.val : ℂ)) / (N : ℂ))) ^ r.val := by
            rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N), hexp]
  ext i j
  rw [krausChannel_def, Matrix.sum_apply, Finset.sum_congr rfl fun r _ ↦ hterm r i j,
    ← Finset.mul_sum, Fin.sum_univ_eq_sum_range, pureDephasingChannel_apply]
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, mul_zero, zero_div, Complex.exp_zero, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, ↓reduceIte]
    push_cast
    rw [mul_assoc, mul_comm (ρ i i), ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_mul]
  · simp only [hij, ↓reduceIte, sub_self, Complex.ofReal_zero, zero_mul]
    set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((i.val : ℂ) - (j.val : ℂ)) / (N : ℂ))
    have hω_pow : ω ^ N = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * ((i.val : ℂ) - (j.val : ℂ)) / (N : ℂ)) =
          (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
        push_cast; field_simp [hNc]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((i.val : ℤ) - (j.val : ℤ))
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((i.val : ℂ) - (j.val : ℂ)) / (N : ℂ) = (k : ℂ) := by
        apply mul_right_cancel₀ hpi
        linear_combination hk
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have heq_c : (i.val : ℂ) - (j.val : ℂ) = (k : ℂ) * (N : ℂ) := (div_eq_iff hNc).mp hdiv
      have heq_z : (i.val : ℤ) - (j.val : ℤ) = k * (N : ℤ) := by
        have hre := congrArg Complex.re heq_c
        simp only [Complex.sub_re, Complex.natCast_re, Complex.mul_re, Complex.intCast_re,
          Complex.intCast_im, Complex.natCast_im, mul_zero, sub_zero] at hre
        exact_mod_cast hre
      have hi := i.isLt
      have hj := j.isLt
      have hlt : |(i.val : ℤ) - (j.val : ℤ)| < (N : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
      have h0 : k = 0 := by
        by_contra hk0
        have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
        have hmul : (N : ℤ) ≤ |k * (N : ℤ)| := by
          rw [abs_mul, abs_of_pos (Nat.cast_pos.mpr (NeZero.pos N) : (0 : ℤ) < (N : ℤ))]
          exact le_mul_of_one_le_left (Nat.cast_nonneg N) hk1
        rw [heq_z] at hlt
        omega
      subst h0
      exact hij (Fin.ext (by omega))
    have hsum : ∑ r ∈ Finset.range N, ω ^ r = 0 := by
      have hmul : (∑ r ∈ Finset.range N, ω ^ r) * (ω - 1) = 0 := by
        rw [geom_sum_mul, hω_pow, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hω_ne)
    rw [hsum, mul_zero]

/-- Kraus family on `Option ι` realizing `pureDephasingChannel p`:
`E_none = √(1 - p) I` and `E_{some k} = √p |k⟩⟨k|`. -/
def pureDephasingKraus {ι : Type*} [DecidableEq ι] (p : ℝ) : Option ι → Matrix ι ι ℂ
  | none => (Real.sqrt (1 - p) : ℂ) • (1 : Matrix ι ι ℂ)
  | some k => Matrix.of fun i j ↦ if i = k ∧ j = k then (Real.sqrt p : ℂ) else 0

@[simp] theorem pureDephasingKraus_none {ι : Type*} [DecidableEq ι] (p : ℝ) :
    pureDephasingKraus (ι := ι) p none = (Real.sqrt (1 - p) : ℂ) • (1 : Matrix ι ι ℂ) := by rfl

@[simp] theorem pureDephasingKraus_some_apply {ι : Type*} [DecidableEq ι] (p : ℝ) (k i j : ι) :
    pureDephasingKraus p (some k) i j = if i = k ∧ j = k then (Real.sqrt p : ℂ) else 0 := by rfl

theorem isTracePreservingKraus_pureDephasingKraus {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsTracePreservingKraus (pureDephasingKraus (ι := ι) p) := by
  rw [isTracePreservingKraus_iff, Fintype.sum_option]
  ext i j
  simp only [pureDephasingKraus_none, Matrix.add_apply, Matrix.sum_apply, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.smul_apply,
    Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, pureDephasingKraus_some_apply,
    smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (sub_nonneg.mpr hp1)]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    have hs : ∑ k : ι, ∑ a : ι,
        (starRingEnd ℂ) (if a = k ∧ i = k then (Real.sqrt p : ℂ) else 0) *
          (if a = k ∧ i = k then (Real.sqrt p : ℂ) else 0) = (p : ℂ) := by
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Ne.symm hk])
            (fun hm ↦ False.elim (hm (by simp))),
        Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha]) (fun hm ↦ False.elim (hm (by simp)))]
      simp [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
    rw [hs]; push_cast; ring
  · simp only [hij, ↓reduceIte, mul_zero, zero_add]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [Ne.symm hij]
    · simp [hik]

/-- For `p ∈ [0, 1]`, `krausChannel (pureDephasingKraus p)` coincides with
`pureDephasingChannel p`. -/
theorem krausChannel_pureDephasingKraus_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : Matrix ι ι ℂ) :
    krausChannel (pureDephasingKraus p) ρ = pureDephasingChannel p ρ := by
  rw [krausChannel_def, Fintype.sum_option]
  have hp_sq : (Real.sqrt p : ℂ) * (starRingEnd ℂ) (Real.sqrt p : ℂ) = (p : ℂ) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  ext i j
  simp only [pureDephasingKraus_none, Matrix.add_apply, Matrix.sum_apply, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, Matrix.smul_apply, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hp1), pureDephasingChannel_apply]
  have hs : ∑ k : ι,
      (pureDephasingKraus p (some k) * ρ * (pureDephasingKraus p (some k))ᴴ) i j =
      if i = j then (p : ℂ) * ρ i i else 0 := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single i
        (fun k _ hk ↦ by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureDephasingKraus_some_apply]
          exact Finset.sum_eq_zero fun a _ ↦ by simp [Ne.symm hk])
        (fun hm ↦ False.elim (hm (by simp)))]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureDephasingKraus_some_apply]
      rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha]) (fun hm ↦ False.elim (hm (by simp))),
        Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb]) (fun hm ↦ False.elim (hm (by simp)))]
      simp only [and_self, ↓reduceIte, Complex.star_def]
      linear_combination (ρ i i : ℂ) * hp_sq
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureDephasingKraus_some_apply]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk
        have hz : ∑ b : ι, (if i = j ∧ b = j then (Real.sqrt p : ℂ) else 0) * ρ b a = 0 := by
          simp [hij]
        rw [hz, zero_mul]
      · simp [hjk]
  rw [hs]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; push_cast; ring
  · simp [hij]

theorem pureDephasingChannel_isDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) :
    (pureDephasingChannel p ρ).IsDensityMatrix := by
  rw [← krausChannel_pureDephasingKraus_eq hp0 hp1]
  exact krausChannel_isDensityMatrix (isTracePreservingKraus_pureDephasingKraus hp0 hp1) hρ

/-- Entrywise `t`-step iterated pure dephasing formula. -/
theorem iterate_pureDephasingChannel_apply {ι : Type*} [DecidableEq ι] (p : ℝ) (t : ℕ)
    (ρ : Matrix ι ι ℂ) (i j : ι) :
    ((pureDephasingChannel p)^[t] ρ) i j =
      if i = j then ρ i i else (((1 - p) ^ t : ℝ) : ℂ) * ρ i j := by
  induction t with
  | zero => by_cases hij : i = j <;> simp [hij]
  | succ t ih =>
    rw [Function.iterate_succ_apply', pureDephasingChannel_apply]
    by_cases hij : i = j
    · subst hij; simp [ih]
    · simp only [hij, ↓reduceIte, ih]; push_cast; ring

/-! #### Two-Mode Interferometer and Non-Branching Counter-Propagating Walks -/

private def twoModeDensity {ι : Type*} [DecidableEq ι] (a b : ι) (c : ℝ) : Matrix ι ι ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
      (Matrix.vecMulVec (Pi.single a (1 : ℂ)) (star (Pi.single a (1 : ℂ))) +
        Matrix.vecMulVec (Pi.single b (1 : ℂ)) (star (Pi.single b (1 : ℂ)))) +
    (((1 / 2) * c : ℝ) : ℂ) •
      (Matrix.vecMulVec (Pi.single a (1 : ℂ)) (star (Pi.single b (1 : ℂ))) +
        Matrix.vecMulVec (Pi.single b (1 : ℂ)) (star (Pi.single a (1 : ℂ))))

private theorem pureStateDensity_twoMode_eq {ι : Type*} [DecidableEq ι] (a b : ι) :
    pureStateDensity ((1 / Real.sqrt 2 : ℝ) • (Pi.single a (1 : ℂ) + Pi.single b (1 : ℂ))) =
      twoModeDensity a b 1 := by
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((1 / Real.sqrt 2 : ℝ) : ℂ) =
      ((1 / 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  ext x y
  set sa : ι → ℂ := Pi.single a 1
  set sb : ι → ℂ := Pi.single b 1
  simp only [pureStateDensity_apply, twoModeDensity, Pi.smul_apply, Pi.add_apply, Pi.star_apply,
    Complex.real_smul, star_mul', star_add, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, mul_one]
  linear_combination
    (sa x * star (sa y) + sb x * star (sb y) + sa x * star (sb y) + sb x * star (sa y)) * hsq

private theorem conj_twoModeDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) {a b a' b' : ι} (c : ℝ)
    (ha : U.mulVec (Pi.single a 1) = Pi.single a' 1)
    (hb : U.mulVec (Pi.single b 1) = Pi.single b' 1) :
    U * twoModeDensity a b c * Uᴴ = twoModeDensity a' b' c := by
  simp only [twoModeDensity, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_vecMulVec_star_conjTranspose, ha, hb]

private theorem pureDephasingChannel_twoModeDensity {ι : Type*} [DecidableEq ι] (p : ℝ)
    {a b : ι} (hab : a ≠ b) (c : ℝ) :
    pureDephasingChannel p (twoModeDensity a b c) = twoModeDensity a b ((1 - p) * c) := by
  ext x y
  simp only [pureDephasingChannel_apply, twoModeDensity, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · by_cases hxb : x = b
      · subst hxb; simp [hab.symm]
      · simp [hxa, hxb]
  · simp only [hxy, ↓reduceIte]
    have hda : (if x = a then (1 : ℂ) else 0) * star (if y = a then (1 : ℂ) else 0) = 0 := by
      by_cases hxa : x = a
      · subst hxa; simp [Ne.symm hxy]
      · simp [hxa]
    have hdb : (if x = b then (1 : ℂ) else 0) * star (if y = b then (1 : ℂ) else 0) = 0 := by
      by_cases hxb : x = b
      · subst hxb; simp [Ne.symm hxy]
      · simp [hxb]
    rw [hda, hdb, add_zero, mul_zero, zero_add]
    push_cast; ring

private theorem pureTargetFidelity_twoModeDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) (c : ℝ) :
    pureTargetFidelity
        ((1 / Real.sqrt 2 : ℝ) • (Pi.single a (1 : ℂ) + Pi.single b (1 : ℂ)))
        (twoModeDensity a b c) =
      1 / 2 + (1 / 2) * c := by
  set ψ : ι → ℂ := (1 / Real.sqrt 2 : ℝ) • (Pi.single a (1 : ℂ) + Pi.single b (1 : ℂ))
  have hval_a : ψ a = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by simp [ψ, hab, Complex.real_smul]
  have hval_b : ψ b = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by simp [ψ, hab.symm, Complex.real_smul]
  have hvec : ∀ u v : ι,
      star ψ ⬝ᵥ (Matrix.vecMulVec (Pi.single u (1 : ℂ)) (star (Pi.single v (1 : ℂ)))).mulVec ψ =
        star (ψ u) * ψ v := fun u v ↦ by
    have hm :
        (Matrix.vecMulVec (Pi.single u (1 : ℂ)) (star (Pi.single v (1 : ℂ)))).mulVec ψ =
          ψ v • Pi.single u (1 : ℂ) := by
      ext x
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single v (fun y _ hyv ↦ by simp [hyv])
        (fun hm ↦ False.elim (hm (by simp)))]
      simp [mul_comm]
    rw [hm, dotProduct_smul, dotProduct_single, mul_one, Pi.star_apply, smul_eq_mul, mul_comm]
  have hsq :
      star ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  rw [pureTargetFidelity_def, twoModeDensity]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    hvec, hval_a, hval_b, hsq]
  have hre :
      ((1 / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) +
        (((1 / 2) * c : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) =
        ((1 / 2 + (1 / 2) * c : ℝ) : ℂ) := by push_cast; ring
  rw [hre, RCLike.re_eq_complex_re, Complex.ofReal_re]

/-- Off-diagonal coherence decay `ρ_{i, j}(τ) = (1/2)(1 - p)^τ` for `ψ = (1/√2)(|i⟩ + |j⟩)`. -/
theorem iterate_pureDephasing_twoMode_offDiag {ι : Type*} [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) (p : ℝ) (τ : ℕ) :
    ((pureDephasingChannel p)^[τ]
        (pureStateDensity
          ((1 / Real.sqrt 2 : ℝ) • (Pi.single i (1 : ℂ) + Pi.single j (1 : ℂ))))) i j =
      (((1 / 2) * (1 - p) ^ τ : ℝ) : ℂ) := by
  rw [iterate_pureDephasingChannel_apply, pureStateDensity_twoMode_eq]
  simp only [hij, ↓reduceIte, twoModeDensity, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply, hij.symm, star_zero, mul_zero,
    add_zero, smul_eq_mul, star_one, mul_one, zero_add]
  push_cast; ring

/-- Target fidelity `1/2 + (1/2)(1 - p)^τ` of `ψ = (1/√2)(|i⟩ + |j⟩)` (`i ≠ j`) after `τ` pure
dephasing steps. -/
theorem pureTargetFidelity_iterate_pureDephasing_twoMode {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (p : ℝ) (τ : ℕ) :
    pureTargetFidelity
        ((1 / Real.sqrt 2 : ℝ) • (Pi.single i (1 : ℂ) + Pi.single j (1 : ℂ)))
        ((pureDephasingChannel p)^[τ]
          (pureStateDensity
            ((1 / Real.sqrt 2 : ℝ) • (Pi.single i (1 : ℂ) + Pi.single j (1 : ℂ))))) =
      1 / 2 + (1 / 2) * (1 - p) ^ τ := by
  have hiter : ∀ k : ℕ,
      (pureDephasingChannel p)^[k] (twoModeDensity i j 1) =
        twoModeDensity i j ((1 - p) ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pureDephasingChannel_twoModeDensity p hij]
      congr 1; ring
  rw [pureStateDensity_twoMode_eq, hiter τ, pureTargetFidelity_twoModeDensity hij]

namespace SignedSimpleGraph

section PhaseDephasingGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (S : SignedSimpleGraph V)
  [DecidableRel S.graph.Adj]

/-- Density matrix at time `t` under interleaved `S.szegedyWalk α` and `pureDephasingKraus p`. -/
def dephasingEvolvedDensity (α p : ℝ) (u : V) (t : ℕ) : Matrix S.graph.Dart S.graph.Dart ℂ :=
  noisyWalkEvol (S.szegedyWalk α) (pureDephasingKraus p) t (pureStateDensity (S.vertexState u))

theorem dephasingEvolvedDensity_def (α p : ℝ) (u : V) (t : ℕ) :
    S.dephasingEvolvedDensity α p u t =
      noisyWalkEvol (S.szegedyWalk α) (pureDephasingKraus p) t
        (pureStateDensity (S.vertexState u)) := by rfl

@[simp] theorem dephasingEvolvedDensity_zero (α p : ℝ) (u : V) :
    S.dephasingEvolvedDensity α p u 0 = pureStateDensity (S.vertexState u) := by
  rw [dephasingEvolvedDensity_def, noisyWalkEvol_zero]

theorem dephasingEvolvedDensity_succ {α p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : V) (t : ℕ) :
    S.dephasingEvolvedDensity α p u (t + 1) =
      pureDephasingChannel p
        (S.szegedyWalk α * S.dephasingEvolvedDensity α p u t * (S.szegedyWalk α)ᴴ) := by
  rw [dephasingEvolvedDensity_def, noisyWalkEvol_succ, noisyWalkStep_def,
    krausChannel_pureDephasingKraus_eq hp0 hp1, ← dephasingEvolvedDensity_def]

/-- Decomposition `|u⟩ = (1/√2)(|e₁⟩ + |e₂⟩)` of `S.vertexState u` at any degree-`2` vertex `u`
with distinct outgoing arcs `e₁ ≠ e₂`. -/
theorem vertexState_eq_twoMode_of_degree_eq_two {u : V} (hdeg : S.graph.degree u = 2)
    {e₁ e₂ : S.graph.Dart} (he₁ : e₁.fst = u) (he₂ : e₂.fst = u) (hne : e₁ ≠ e₂) :
    S.vertexState u =
      (1 / Real.sqrt 2 : ℝ) • (Pi.single e₁ (1 : ℂ) + Pi.single e₂ (1 : ℂ)) := by
  have hsub : ({e₁, e₂} : Finset S.graph.Dart) ⊆ S.outgoingDarts u := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact (S.mem_outgoingDarts_iff).mpr he₁
    · rw [Finset.mem_singleton.mp he']
      exact (S.mem_outgoingDarts_iff).mpr he₂
  have hout : S.outgoingDarts u = {e₁, e₂} :=
    (Finset.eq_of_subset_of_card_le hsub
      (by rw [S.card_outgoingDarts u, hdeg, Finset.card_pair hne])).symm
  ext e
  rw [S.vertexState_apply, S.card_outgoingDarts u, hdeg]
  have hmem : e.fst = u ↔ e = e₁ ∨ e = e₂ := by
    rw [← S.mem_outgoingDarts_iff, hout, Finset.mem_insert, Finset.mem_singleton]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.single_apply, Complex.real_smul, one_div]
  by_cases he : e.fst = u
  · simp only [he, ↓reduceIte]
    rcases hmem.mp he with rfl | rfl
    · simp [hne]
    · simp [hne.symm]
  · have h1 : e ≠ e₁ := fun h ↦ he (h ▸ he₁)
    have h2 : e ≠ e₂ := fun h ↦ he (h ▸ he₂)
    simp [he, h1, h2]

/-- Delivered pure-target state fidelity `F_phase(t; p) = ⟨v | ρ_phase(t) | v⟩` at vertex `v`. -/
def dephasingStateFidelity (α p : ℝ) (u v : V) (t : ℕ) : ℝ :=
  pureTargetFidelity (S.vertexState v) (S.dephasingEvolvedDensity α p u t)

theorem dephasingStateFidelity_def (α p : ℝ) (u v : V) (t : ℕ) :
    S.dephasingStateFidelity α p u v t =
      pureTargetFidelity (S.vertexState v) (S.dephasingEvolvedDensity α p u t) := by rfl

theorem dephasingEvolvedDensity_isDensityMatrix {α p : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {u : V} (hu : 0 < S.graph.degree u) (t : ℕ) :
    (S.dephasingEvolvedDensity α p u t).IsDensityMatrix :=
  noisyWalkEvol_isDensityMatrix (S.szegedyWalk_mem_unitaryGroup hα0 hα1)
    (isTracePreservingKraus_pureDephasingKraus hp0 hp1) t
    (isDensityMatrix_pureStateDensity (S.dotProduct_star_vertexState_self hu))

/-- Exact interleaved pure-dephasing target fidelity `1/2 + (1/2)(1 - p)^τ` for any walk where two
distinct arc trajectories `ePos, eNeg : Fin (τ + 1) → S.graph.Dart` propagate without intermediate
branching from `|u⟩ = (1/√2)(|ePos 0⟩ + |eNeg 0⟩)` to `|v⟩ = (1/√2)(|ePos τ⟩ + |eNeg τ⟩)`. -/
theorem dephasingStateFidelity_twoPath_eq {α p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {u v : V} {τ : ℕ} (ePos eNeg : Fin (τ + 1) → S.graph.Dart)
    (hne : ∀ k : Fin (τ + 1), ePos k ≠ eNeg k)
    (hu : S.vertexState u =
      (1 / Real.sqrt 2 : ℝ) • (Pi.single (ePos 0) (1 : ℂ) + Pi.single (eNeg 0) (1 : ℂ)))
    (hv : S.vertexState v =
      (1 / Real.sqrt 2 : ℝ) •
        (Pi.single (ePos (Fin.last τ)) (1 : ℂ) + Pi.single (eNeg (Fin.last τ)) (1 : ℂ)))
    (hstepPos : ∀ k : Fin τ,
      (S.szegedyWalk α).mulVec (Pi.single (ePos k.castSucc) 1) = Pi.single (ePos k.succ) 1)
    (hstepNeg : ∀ k : Fin τ,
      (S.szegedyWalk α).mulVec (Pi.single (eNeg k.castSucc) 1) = Pi.single (eNeg k.succ) 1) :
    S.dephasingStateFidelity α p u v τ = 1 / 2 + (1 / 2) * (1 - p) ^ τ := by
  have hevol : ∀ (k : ℕ) (hk : k ≤ τ),
      S.dephasingEvolvedDensity α p u k =
        twoModeDensity (ePos ⟨k, Nat.lt_succ_of_le hk⟩) (eNeg ⟨k, Nat.lt_succ_of_le hk⟩)
          ((1 - p) ^ k) := fun k hk ↦ by
    induction k with
    | zero =>
      have h0 : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (τ + 1)) = 0 := rfl
      rw [dephasingEvolvedDensity_def, noisyWalkEvol_zero, hu, h0, pureStateDensity_twoMode_eq,
        pow_zero]
    | succ k ih =>
      have hk_lt : k < τ := Nat.lt_of_succ_le hk
      let fk : Fin τ := ⟨k, hk_lt⟩
      have hcast : (⟨k, Nat.lt_succ_of_le hk_lt.le⟩ : Fin (τ + 1)) = fk.castSucc := rfl
      have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (τ + 1)) = fk.succ := rfl
      rw [S.dephasingEvolvedDensity_succ hp0 hp1, ih hk_lt.le, hcast, hsucc,
        conj_twoModeDensity (S.szegedyWalk α) ((1 - p) ^ k) (hstepPos fk) (hstepNeg fk),
        pureDephasingChannel_twoModeDensity p (hne fk.succ), pow_succ']
  rw [dephasingStateFidelity_def, hevol τ le_rfl, hv]
  have hlast : (⟨τ, Nat.lt_succ_of_le le_rfl⟩ : Fin (τ + 1)) = Fin.last τ := rfl
  rw [hlast]
  exact pureTargetFidelity_twoModeDensity (hne (Fin.last τ)) ((1 - p) ^ τ)

end PhaseDephasingGraph

end SignedSimpleGraph

/-! #### Classical `2/3` Benchmark and `> 2×` Horizon Advantage over Amplitude Damping -/

theorem dephasing_gt_two_thirds_iff_pow_gt_one_third (p : ℝ) (τ : ℕ) :
    1 / 2 + (1 / 2) * (1 - p) ^ τ > (2 / 3 : ℝ) ↔ (1 - p) ^ τ > (1 / 3 : ℝ) := by
  constructor <;> intro h <;> linarith

/-- Exact pure-dephasing hop horizon equivalence for `p ∈ (0, 1)`:
`1/2 + (1/2)(1 - p)^τ > 2/3 ↔ τ < ln(1/3) / ln(1 - p)`. -/
theorem dephasingHorizon_threshold_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (τ : ℕ) :
    1 / 2 + (1 / 2) * (1 - p) ^ τ > (2 / 3 : ℝ) ↔
      (τ : ℝ) < Real.log (1 / 3) / Real.log (1 - p) := by
  rw [dephasing_gt_two_thirds_iff_pow_gt_one_third]
  have h1p_pos : 0 < 1 - p := by linarith
  have hlog_neg : Real.log (1 - p) < 0 := Real.log_neg h1p_pos (by linarith)
  rw [gt_iff_lt, ← Real.log_lt_log_iff (by norm_num) (pow_pos h1p_pos τ), Real.log_pow,
    lt_div_iff_of_neg hlog_neg]

/-- Small-dephasing upper bound `ln(1/3) / ln(1 - p) ≤ ln(3) / p` for `p ∈ (0, 1)`. -/
theorem dephasingHorizon_le_small_noise {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Real.log (1 / 3) / Real.log (1 - p) ≤ Real.log 3 / p := by
  have h1p_pos : 0 < 1 - p := by linarith
  have hlog_le : Real.log (1 - p) ≤ -p := by
    rw [← Real.log_exp (-p)]
    exact Real.log_le_log h1p_pos (by linarith [Real.add_one_le_exp (-p)])
  have hnum : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [← Real.log_inv]; norm_num
  have hrew : Real.log (1 / 3) / Real.log (1 - p) = Real.log 3 / (-Real.log (1 - p)) := by
    rw [hnum]; ring
  rw [hrew]
  exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le hp0 (by linarith)

/-- Small-noise asymptotic limit `lim_{p → 0⁺} p * (ln(1/3) / ln(1 - p)) = ln 3`. -/
theorem tendsto_dephasingHorizon_small_noise :
    Filter.Tendsto (fun p : ℝ ↦ p * (Real.log (1 / 3) / Real.log (1 - p)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 3)) := by
  have hEq : -Real.log (1 / 3 : ℝ) = Real.log 3 := by rw [← Real.log_inv]; norm_num
  rw [← hEq]
  exact tendsto_mul_div_log_one_sub_zero_right (Real.log (1 / 3))

/-- Numerical bracket `1.0986 < ln 3 < 1.0987`. -/
theorem log_three_bounds : (1.0986 : ℝ) < Real.log 3 ∧ Real.log 3 < 1.0987 :=
  ⟨by linarith [Real.log_three_gt_d9], by linarith [Real.log_three_lt_d9]⟩

/-- Strict small-noise coefficient inequality `2 * ln(3/2) < ln 3` (`(3/2)^2 = 9/4 < 3`). -/
theorem two_mul_log_three_div_two_lt_log_three : 2 * Real.log (3 / 2) < Real.log 3 := by
  have hpow : (2 : ℝ) * Real.log (3 / 2) = Real.log ((3 / 2 : ℝ) ^ 2) := by
    simp [Real.log_pow]
  rw [hpow]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- At every equal per-step noise rate `r ∈ (0, 1)`, the pure-dephasing hop horizon strictly
exceeds twice the amplitude-damping hop horizon. -/
theorem two_mul_adcHorizon_lt_dephasingHorizon {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    2 * (Real.log (2 / 3) / Real.log (1 - r)) < Real.log (1 / 3) / Real.log (1 - r) := by
  have hden_pos : 0 < -Real.log (1 - r) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hn1 : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2) := by rw [← Real.log_inv]; norm_num
  have hn2 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [← Real.log_inv]; norm_num
  have h1 : 2 * (Real.log (2 / 3) / Real.log (1 - r)) =
      (2 * Real.log (3 / 2)) / (-Real.log (1 - r)) := by rw [hn1]; ring
  have h2 : Real.log (1 / 3) / Real.log (1 - r) = Real.log 3 / (-Real.log (1 - r)) := by
    rw [hn2]; ring
  rw [h1, h2]
  exact div_lt_div_of_pos_right two_mul_log_three_div_two_lt_log_three hden_pos

/-- At optical phase fluctuation rate `p = 1/50 = 0.02`, `1/2 + (1/2)(1 - 1/50)^τ > 2/3 ↔ τ ≤ 54`
hops (strictly exceeding double the `20`-hop amplitude-damping limit). -/
theorem dephasing_benchmark_one_fiftieth (τ : ℕ) :
    1 / 2 + (1 / 2) * (1 - (1 / 50 : ℝ)) ^ τ > (2 / 3 : ℝ) ↔ τ ≤ 54 := by
  rw [dephasing_gt_two_thirds_iff_pow_gt_one_third]
  have hbase : (1 - (1 / 50 : ℝ)) = 49 / 50 := by norm_num
  rw [hbase, gt_iff_lt]
  constructor
  · intro hlt
    by_contra hgt
    have hle : (49 / 50 : ℝ) ^ τ ≤ (49 / 50 : ℝ) ^ 55 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [show (49 / 50 : ℝ) ^ 55 < 1 / 3 by norm_num]
  · intro hle54
    have hge : (49 / 50 : ℝ) ^ 54 ≤ (49 / 50 : ℝ) ^ τ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle54
    linarith [show (1 / 3 : ℝ) < (49 / 50 : ℝ) ^ 54 by norm_num]

end PhaseDephasing

end Papers.arxiv_2609_39890
