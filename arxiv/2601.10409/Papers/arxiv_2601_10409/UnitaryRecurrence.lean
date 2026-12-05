module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcin Kotowski and Michał Oszmaniec, "Tight bounds on recurrence time in closed quantum systems",
arXiv:2601.10409 (v3), https://arxiv.org/abs/2601.10409. Original paper copyright (c) 2026 Marcin
Kotowski and Michał Oszmaniec, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannel
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2601_10409.MetricRecurrence
public import Papers.arxiv_2601_10409.QuantumSetup

import PaperLib.Analysis.Matrix.SchattenNorm
import PaperLib.InformationTheory.QuantumEntropy.PositiveMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Recurrence Bounds for Diagonal Unitary Quantum Channels

This module formalizes Section II of the Supplemental Material ("Recurrence for dynamics in the
space of unitary channels", `PRL_supplement.tex:38-133`) of Marcin Kotowski and Michał Oszmaniec,
*"Tight bounds on recurrence time in closed quantum systems"* (`arXiv:2601.10409v3`) on canonical
CPTP channels (`QuantumInformation.IsQuantumChannel`) with the Kitaev–Watrous diamond norm
`channelDiamondNorm` (`QuantumInformation.blockLift` + `Matrix.traceNorm`), under standard Lean
axioms:

1. **Canonical CPTP channels and diamond norm**: `QuantumChannelSpace d` (`MetricSpace` via
   `channelDiamondNorm`), `unitaryChannelOfMatrix` (`QuantumInformation.krausConjLinearMap`),
   global-phase invariance, and two-sided unitary composition invariance.
2. **Projective distance and variational diamond-norm identities**: `diagonalUnitaryMatrix`,
   `diagonalUnitaryGroup`, `unitaryPhaseAct`, `unitaryProjDist`,
   `unitaryDiamondDist`, `ancillaUnitaryDiamondDist`, `traceNorm_blockLift_diagonalUnitary_sub_le`,
   exact equality with `channelDiamondNorm`, and two-sided equivalence.
3. **Diagonal channel flow, exit time, packing number, and recurrence**: `diagonalChannelFlow`,
   `diagonalUnitarySubspace`, Lemma S3, `phaseBinMap` and
   Lemma S4, and Theorem S1.

General Hermitian Hamiltonian evolution and general-`H` Theorem S1 live in
`Papers.arxiv_2601_10409.GeneralUnitaryRecurrence`.

## Source correspondence

*  (`PRL_supplement.tex:39-41`): `unitaryProjDist`
*  (`PRL_supplement.tex:43-45`):
  `traceNorm_blockLift_diagonalUnitary_sub_le`,
  `channelDiamondNorm_diagonalUnitary_sub_eq_ancillaUnitaryDiamondDist`,
  `channelDiamondNorm_diagonalUnitary_sub_eq_unitaryDiamondDist`,
  `ancillaUnitaryDiamondDist_eq_unitaryDiamondDist`, `unitaryProjDist_le_channelDiamondNorm`,
  `channelDiamondNorm_le_two_mul_unitaryProjDist`, `unitaryProjDist_le_unitaryDiamondDist`,
  `unitaryDiamondDist_le_two_mul_unitaryProjDist`
*  (`PRL_supplement.tex:65-89`, Lemma S3):
  `hasFiniteExitTime_diagonalChannelFlow`, `exitTime_diagonalChannelFlow_le`,
  `exitTime_diagonalChannelFlow_lt`
*  (`PRL_supplement.tex:93-133`, Lemma S4): `phaseBinMap`,
  `bddAbove_packingCardSet_diagonalUnitarySubspace`,
  `packingNumber_diagonalUnitarySubspace_le_ceil`, `packingNumber_diagonalUnitarySubspace_le`,
  `packingNumber_diagonalUnitarySubspace_lt`
*  (`PRL_supplement.tex:50-61`, Theorem S1): `unitary_recTime_le`,
  `unitary_recTime_lt`, `unitary_recTime_lt_of_eigenvalue_gap`

## Formalization notes

* Canonical CPTP channels and the Kitaev–Watrous diamond norm are formalized using
  `QuantumInformation.IsQuantumChannel`, `QuantumInformation.blockLift`, and `Matrix.traceNorm`
  (`channelDiamondNorm`) because `PaperLib.Analysis.OperatorSpace.Choi` does not currently
  compile against `TauCeti` `v4.36.0`.
-/

public section

namespace Papers.arxiv_2601_10409

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder

private lemma norm_exp_I_ofReal (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
private lemma star_exp_I_ofReal (θ : ℝ) :
    star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [RCLike.star_def, ← Complex.exp_conj]; congr 1; simp
private lemma exp_I_mul_star_exp_I (a b : ℝ) :
    Complex.exp (Complex.I * (a : ℂ)) * star (Complex.exp (Complex.I * (b : ℂ))) =
      Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) := by
  rw [star_exp_I_ofReal, ← Complex.exp_add]; congr 1; push_cast; ring
private lemma norm_exp_I_sub_one (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  let x : ℝ := θ / 2
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) - 1 = Complex.exp (Complex.I * (x : ℂ)) *
      (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-Complex.I * (x : ℂ))) := by
    rw [show (θ : ℂ) = (x : ℂ) + (x : ℂ) by simp [x], mul_add, Complex.exp_add, mul_sub,
      ← Complex.exp_add, ← Complex.exp_add,
      show Complex.I * (x : ℂ) + -Complex.I * (x : ℂ) = 0 by ring, Complex.exp_zero]
  have hp : Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I :=
    by rw [mul_comm, Complex.exp_ofReal_mul_I]
  have hn : Complex.exp (-Complex.I * (x : ℂ)) =
      (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
    rw [show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [h1, norm_mul, norm_exp_I_ofReal, one_mul,
    show Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-Complex.I * (x : ℂ)) =
      (2 * (Real.sin x : ℂ)) * Complex.I by rw [hp, hn]; ring,
    norm_mul, Complex.norm_I, mul_one, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs]
private lemma norm_exp_I_sub_exp_I (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ =
      2 * |Real.sin ((a - b) / 2)| := by
  rw [show Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring,
    norm_mul, norm_exp_I_ofReal, one_mul, norm_exp_I_sub_one]
private lemma norm_exp_I_sub_exp_I_le_abs (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  rw [norm_exp_I_sub_exp_I]
  have hab : 2 * |(a - b) / 2| = |a - b| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  linarith [Real.abs_sin_le_abs (x := (a - b) / 2)]

/-! ### 1. Canonical CPTP Quantum Channel Space and Kitaev–Watrous Diamond Norm -/

section CanonicalChannels

variable {d : ℕ}

private lemma traceNorm_eq_schattenNorm_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) : A.traceNorm = Matrix.schattenNorm 1 A := by
  rw [Matrix.traceNorm_eq_sum_singularValues, Matrix.schattenNorm_one]
private lemma traceNorm_sum_le {ι m n : Type*} [Fintype m] [Fintype n] (s : Finset ι)
    (f : ι → Matrix m n ℂ) : (∑ i ∈ s, f i).traceNorm ≤ ∑ i ∈ s, (f i).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,
      Finset.sum_insert ha]; exact (Matrix.traceNorm_add_le _ _).trans (by gcongr)
private lemma matrix_eq_sum_single {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    X = ∑ a : m, ∑ b : m, X a b • Matrix.single a b (1 : ℂ) := by
  ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha]) (by simp),
    Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb]) (by simp)]; simp
private lemma traceNorm_single_one_le {m : Type*} [Fintype m] [DecidableEq m] (a b : m) :
    (Matrix.single a b (1 : ℂ)).traceNorm ≤ 1 := by
  obtain ⟨B, hB, htr⟩ := Matrix.exists_opNorm_le_one_trace_conjTranspose_mul_eq
    (Matrix.single a b (1 : ℂ))
  have htr_val : (Bᴴ * Matrix.single a b (1 : ℂ)).trace = star (B a b) := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single b (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by
      simp [hx.symm]) (by simp),
      Finset.sum_eq_single a (fun y _ hy ↦ by simp [hy.symm]) (by simp)]; simp
  rw [traceNorm_eq_schattenNorm_one,
    show Matrix.schattenNorm 1 (Matrix.single a b (1 : ℂ)) =
      ‖(Bᴴ * Matrix.single a b (1 : ℂ)).trace‖ by
      rw [htr, RCLike.norm_ofReal, abs_of_nonneg (Matrix.schattenNorm_nonneg 1 _)],
    htr_val, norm_star]
  exact (Matrix.norm_apply_le_l2_opNorm B a b).trans hB
private lemma l2_opNorm_le_one_of_mem_unitaryGroup {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) : ‖U‖ ≤ 1 := by
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self,
      show Uᴴ * U = 1 by simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp hU]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]
private def blockLiftLin (k : Type*) {n₁ n₂ : Type*}
    (Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) :
    Matrix (k × n₁) (k × n₁) ℂ →ₗ[ℂ] Matrix (k × n₂) (k × n₂) ℂ where
  toFun := QuantumInformation.blockLift k Φ
  map_add' X Y := by
    ext p q; rw [QuantumInformation.blockLift_apply,
      show (Matrix.of fun i j ↦ (X + Y) (p.1, i) (q.1, j)) =
        (Matrix.of fun i j ↦ X (p.1, i) (q.1, j)) + (Matrix.of fun i j ↦ Y (p.1, i) (q.1, j)) by
        ext; simp, map_add]
    simp [QuantumInformation.blockLift_apply]
  map_smul' c X := by
    ext p q; rw [QuantumInformation.blockLift_apply,
      show (Matrix.of fun i j ↦ (c • X) (p.1, i) (q.1, j)) =
        c • (Matrix.of fun i j ↦ X (p.1, i) (q.1, j)) by ext; simp, map_smul]
    simp [QuantumInformation.blockLift_apply]
private lemma blockLift_neg_map (k : Type*) {n₁ n₂ : Type*}
    (Φ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) (X : Matrix (k × n₁) (k × n₁) ℂ) :
    QuantumInformation.blockLift k (-Φ) X = -(QuantumInformation.blockLift k Φ X) := by ext; simp
private lemma blockLift_sub_map (k : Type*) {n₁ n₂ : Type*}
    (Φ Ψ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) (X : Matrix (k × n₁) (k × n₁) ℂ) :
    QuantumInformation.blockLift k (Φ - Ψ) X =
      QuantumInformation.blockLift k Φ X - QuantumInformation.blockLift k Ψ X := by ext; simp
private lemma blockLift_krausConjLinearMap {κ n : Type*} [Fintype κ] [DecidableEq κ] [Fintype n]
    (U : Matrix n n ℂ) (M : Matrix (κ × n) (κ × n) ℂ) :
    QuantumInformation.blockLift κ (QuantumInformation.krausConjLinearMap U) M =
      ((1 : Matrix κ κ ℂ) ⊗ₖ U) * M * ((1 : Matrix κ κ ℂ) ⊗ₖ U)ᴴ := by
  ext ⟨a, i₂⟩ ⟨b, j₂⟩
  simp only [QuantumInformation.blockLift_apply, QuantumInformation.krausConjLinearMap_apply,
    Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single b (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by
    simp [hx.symm]) (by simp)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single a (fun x _ hx ↦ Finset.sum_eq_zero fun z _ ↦ by
    simp [hx.symm]) (by simp)]; simp
private lemma one_kronecker_mem_unitaryGroup {κ n : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype n] [DecidableEq n] {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ((1 : Matrix κ κ ℂ) ⊗ₖ U) ∈ Matrix.unitaryGroup (κ × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, mul_one,
    show U * Uᴴ = 1 by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU,
    Matrix.one_kronecker_one]

/-- The space of completely positive, trace-preserving (CPTP) quantum channels on `d × d` complex
matrices (`QuantumInformation.IsQuantumChannel`). -/
@[expose] def QuantumChannelSpace (d : ℕ) : Type :=
  { Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ //
    QuantumInformation.IsQuantumChannel Φ }
/-- Composition of two CPTP channels in `QuantumChannelSpace d`. -/
def QuantumChannelSpace.comp (Ψ Φ : QuantumChannelSpace d) : QuantumChannelSpace d :=
  ⟨Ψ.1.comp Φ.1, Ψ.2.comp Φ.2⟩
theorem QuantumChannelSpace.comp_def (Ψ Φ : QuantumChannelSpace d) :
    QuantumChannelSpace.comp Ψ Φ = ⟨Ψ.1.comp Φ.1, Ψ.2.comp Φ.2⟩ := by rfl
@[simp, grind =] theorem QuantumChannelSpace.comp_coe (Ψ Φ : QuantumChannelSpace d) :
    (QuantumChannelSpace.comp Ψ Φ).1 = Ψ.1.comp Φ.1 := by rfl

/-- The canonical Kitaev–Watrous diamond norm `‖Φ‖_⋄ = sup_{‖X‖₁ ≤ 1} ‖(id_d ⊗ Φ)(X)‖₁` on linear
superoperators `Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ`, defined via
`QuantumInformation.blockLift` and `Matrix.traceNorm`. -/
noncomputable def channelDiamondNorm
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
    X.traceNorm ≤ 1 ∧ r = (QuantumInformation.blockLift (Fin d) Φ X).traceNorm }
theorem channelDiamondNorm_def
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
    channelDiamondNorm Φ = sSup { r : ℝ | ∃ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      X.traceNorm ≤ 1 ∧ r = (QuantumInformation.blockLift (Fin d) Φ X).traceNorm } := by rfl
theorem bddAbove_channelDiamondNorm_set
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
    BddAbove { r : ℝ | ∃ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      X.traceNorm ≤ 1 ∧ r = (QuantumInformation.blockLift (Fin d) Φ X).traceNorm } := by
  refine ⟨∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
    (QuantumInformation.blockLift (Fin d) Φ (Matrix.single p q (1 : ℂ))).traceNorm, ?_⟩
  rintro r ⟨X, hX, rfl⟩; change (blockLiftLin (Fin d) Φ X).traceNorm ≤ _
  conv_lhs => rw [matrix_eq_sum_single X]
  rw [map_sum]; refine (traceNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [map_sum]; refine (traceNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [map_smul, Matrix.traceNorm_smul]
  exact mul_le_of_le_one_left (Matrix.traceNorm_nonneg _)
    ((Matrix.norm_apply_le_l2_opNorm X p q).trans <|
      (Matrix.l2_opNorm_le_schattenNorm (by norm_num) X).trans <|
        (traceNorm_eq_schattenNorm_one X).symm.trans_le hX)
theorem channelDiamondNorm_nonneg (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ channelDiamondNorm Φ := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ Matrix.traceNorm_nonneg _
theorem traceNorm_blockLift_le_channelDiamondNorm
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    {X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hX : X.traceNorm ≤ 1) :
    (QuantumInformation.blockLift (Fin d) Φ X).traceNorm ≤ channelDiamondNorm Φ :=
  le_csSup (bddAbove_channelDiamondNorm_set Φ) ⟨X, hX, rfl⟩
@[simp] theorem channelDiamondNorm_zero :
    channelDiamondNorm (0 : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) = 0 := by
  refine le_antisymm ?_ (channelDiamondNorm_nonneg 0)
  rw [channelDiamondNorm_def]; exact Real.sSup_le (fun _ ⟨_, _, hr⟩ ↦ by simp [hr]) le_rfl
theorem channelDiamondNorm_neg (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
    channelDiamondNorm (-Φ) = channelDiamondNorm Φ := by
  simp only [channelDiamondNorm_def, blockLift_neg_map, Matrix.traceNorm_neg]
theorem channelDiamondNorm_add_le
    (Φ Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
    channelDiamondNorm (Φ + Ψ) ≤ channelDiamondNorm Φ + channelDiamondNorm Ψ := by
  rw [channelDiamondNorm_def]
  refine csSup_le ⟨0, 0, by simp, by
    change 0 = (blockLiftLin (Fin d) (Φ + Ψ) 0).traceNorm; simp⟩ ?_
  rintro r ⟨X, hX, rfl⟩; rw [QuantumInformation.blockLift_add]
  exact (Matrix.traceNorm_add_le _ _).trans (add_le_add
    (traceNorm_blockLift_le_channelDiamondNorm Φ hX)
      (traceNorm_blockLift_le_channelDiamondNorm Ψ hX))
theorem channelDiamondNorm_eq_zero_iff
    {Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ} :
    channelDiamondNorm Φ = 0 ↔ Φ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by rw [h, channelDiamondNorm_zero]⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · ext X i; exact Fin.elim0 i
  · let k₀ : Fin d := ⟨0, hd⟩
    have hsingle : ∀ i j : Fin d, Φ (Matrix.single i j (1 : ℂ)) = 0 := fun i j ↦ by
      let E : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := Matrix.single (k₀, i) (k₀, j) (1 : ℂ)
      have hlift0 : QuantumInformation.blockLift (Fin d) Φ E = 0 :=
        Matrix.traceNorm_eq_zero_iff.mp (le_antisymm
          ((traceNorm_blockLift_le_channelDiamondNorm Φ
            (traceNorm_single_one_le (k₀, i) (k₀, j))).trans_eq h0) (Matrix.traceNorm_nonneg _))
      ext a b
      have hblk : (Matrix.of fun x y : Fin d ↦ E (k₀, x) (k₀, y)) = Matrix.single i j (1 : ℂ) := by
        ext x y; simp [E, Matrix.single_apply]
      simpa [QuantumInformation.blockLift_apply, hblk] using
        congrFun (congrFun hlift0 (k₀, a)) (k₀, b)
    ext X a b; conv_lhs => rw [matrix_eq_sum_single X]
    simp only [map_sum, map_smul, hsingle, smul_zero, Finset.sum_const_zero, LinearMap.zero_apply,
      Matrix.zero_apply]

noncomputable instance instMetricSpaceQuantumChannelSpace (d : ℕ) :
    MetricSpace (QuantumChannelSpace d) where
  dist Φ Ψ := channelDiamondNorm (Φ.1 - Ψ.1)
  dist_self Φ := by simp [channelDiamondNorm_zero]
  dist_comm Φ Ψ := by rw [← neg_sub, channelDiamondNorm_neg]
  dist_triangle Φ Ψ Θ := by
    rw [show Φ.1 - Θ.1 = (Φ.1 - Ψ.1) + (Ψ.1 - Θ.1) by abel]; exact channelDiamondNorm_add_le _ _
  eq_of_dist_eq_zero {Φ Ψ} h :=
    Subtype.ext (sub_eq_zero.mp (channelDiamondNorm_eq_zero_iff.mp h))

/-- The metric distance on `QuantumChannelSpace d` is `channelDiamondNorm (Φ.1 - Ψ.1)`. -/
@[simp, grind =] theorem QuantumChannelSpace.dist_eq (Φ Ψ : QuantumChannelSpace d) :
    dist Φ Ψ = channelDiamondNorm (Φ.1 - Ψ.1) := by rfl

/-- The identity quantum channel `X ↦ X` in `QuantumChannelSpace d`. -/
def idQuantumChannel (d : ℕ) : QuantumChannelSpace d :=
  ⟨LinearMap.id, QuantumInformation.isQuantumChannel_id⟩
theorem idQuantumChannel_def (d : ℕ) :
    idQuantumChannel d = ⟨LinearMap.id, QuantumInformation.isQuantumChannel_id⟩ := by rfl
@[simp, grind =] theorem idQuantumChannel_coe (d : ℕ) :
    (idQuantumChannel d).1 = LinearMap.id := by rfl

private lemma isQuantumChannel_krausConjLinearMap_unitary (U : Matrix.unitaryGroup (Fin d) ℂ) :
    QuantumInformation.IsQuantumChannel
      (QuantumInformation.krausConjLinearMap (U : Matrix (Fin d) (Fin d) ℂ)) := by
  rw [QuantumInformation.isQuantumChannel_iff]
  refine ⟨QuantumInformation.isCPMap_conj _, fun X ↦ ?_⟩
  rw [QuantumInformation.krausConjLinearMap_apply, Matrix.trace_mul_cycle,
    show (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2, one_mul]

/-- The unitary quantum channel `X ↦ U X Uᴴ` for `U : Matrix.unitaryGroup (Fin d) ℂ`. -/
noncomputable def unitaryChannelOfMatrix (U : Matrix.unitaryGroup (Fin d) ℂ) :
    QuantumChannelSpace d :=
  ⟨QuantumInformation.krausConjLinearMap (U : Matrix (Fin d) (Fin d) ℂ),
    isQuantumChannel_krausConjLinearMap_unitary U⟩
@[simp, grind =] theorem unitaryChannelOfMatrix_coe (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (unitaryChannelOfMatrix U).1 =
      QuantumInformation.krausConjLinearMap (U : Matrix (Fin d) (Fin d) ℂ) := by rfl
@[simp] theorem unitaryChannelOfMatrix_one (d : ℕ) :
    unitaryChannelOfMatrix (1 : Matrix.unitaryGroup (Fin d) ℂ) = idQuantumChannel d := by
  apply Subtype.ext; ext X i j
  simp [unitaryChannelOfMatrix_coe, idQuantumChannel_coe,
    QuantumInformation.krausConjLinearMap_apply]
theorem unitaryChannelOfMatrix_mul_coe (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    (unitaryChannelOfMatrix (U * V)).1 =
      (unitaryChannelOfMatrix U).1.comp (unitaryChannelOfMatrix V).1 := by
  ext X i j
  simp [unitaryChannelOfMatrix_coe, QuantumInformation.krausConjLinearMap_apply,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Global-phase invariance of unitary quantum channels: multiplying `U` by `e^{iθ}` gives the
same element of `QuantumChannelSpace d`. -/
theorem unitaryChannelOfMatrix_phase_smul (θ : ℝ) (U : Matrix.unitaryGroup (Fin d) ℂ)
    {V : Matrix.unitaryGroup (Fin d) ℂ} (hV : (V : Matrix (Fin d) (Fin d) ℂ) =
      Complex.exp (Complex.I * (θ : ℂ)) • (U : Matrix (Fin d) (Fin d) ℂ)) :
    unitaryChannelOfMatrix V = unitaryChannelOfMatrix U := by
  apply Subtype.ext; ext X i j
  simp only [unitaryChannelOfMatrix_coe, QuantumInformation.krausConjLinearMap_apply, hV,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_comm (star _), exp_I_mul_star_exp_I, sub_self, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, one_mul]

/-- Left composition with a unitary conjugation channel preserves `channelDiamondNorm`. -/
theorem channelDiamondNorm_comp_unitary_left (U : Matrix.unitaryGroup (Fin d) ℂ)
    (Δ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
    channelDiamondNorm ((QuantumInformation.krausConjLinearMap
      (U : Matrix (Fin d) (Fin d) ℂ)).comp Δ) = channelDiamondNorm Δ := by
  let W : Matrix.unitaryGroup (Fin d × Fin d) ℂ :=
    ⟨(1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ),
      one_kronecker_mem_unitaryGroup U.2⟩
  have htn : ∀ X, (QuantumInformation.blockLift (Fin d)
        ((QuantumInformation.krausConjLinearMap (U : Matrix (Fin d) (Fin d) ℂ)).comp Δ)
        X).traceNorm = (QuantumInformation.blockLift (Fin d) Δ X).traceNorm := fun X ↦ by
    rw [QuantumInformation.blockLift_comp, blockLift_krausConjLinearMap]
    change ((W : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) *
      QuantumInformation.blockLift (Fin d) Δ X *
      (W⁻¹ : Matrix.unitaryGroup (Fin d × Fin d) ℂ)).traceNorm = _
    rw [Matrix.traceNorm_mul_unitary, Matrix.traceNorm_unitary_mul]
  simp only [channelDiamondNorm_def, htn]

/-- Right composition with a unitary conjugation channel preserves `channelDiamondNorm`. -/
theorem channelDiamondNorm_comp_unitary_right (U : Matrix.unitaryGroup (Fin d) ℂ)
    (Δ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
    channelDiamondNorm (Δ.comp (QuantumInformation.krausConjLinearMap
      (U : Matrix (Fin d) (Fin d) ℂ))) = channelDiamondNorm Δ := by
  let W : Matrix.unitaryGroup (Fin d × Fin d) ℂ :=
    ⟨(1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ),
      one_kronecker_mem_unitaryGroup U.2⟩
  let Wm : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := W
  let Wmi : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := (W⁻¹ : Matrix.unitaryGroup _ ℂ)
  have h1 : Wm * Wmi = 1 := by
    simpa [Wm, Wmi, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp W.2
  rw [channelDiamondNorm_def, channelDiamondNorm_def]; congr 1; ext r; constructor
  · rintro ⟨X, hX, rfl⟩
    refine ⟨Wm * X * Wmi, by rwa [Matrix.traceNorm_mul_unitary, Matrix.traceNorm_unitary_mul],
      by rw [QuantumInformation.blockLift_comp, blockLift_krausConjLinearMap]; rfl⟩
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨Wmi * Y * Wm, by rwa [Matrix.traceNorm_mul_unitary, Matrix.traceNorm_unitary_mul], ?_⟩
    rw [QuantumInformation.blockLift_comp, blockLift_krausConjLinearMap]
    have hWX : Wm * (Wmi * Y * Wm) * Wmi = Y := by
      simp only [← Matrix.mul_assoc]; rw [h1, one_mul, Matrix.mul_assoc, h1, mul_one]
    change (QuantumInformation.blockLift (Fin d) Δ Y).traceNorm =
      (QuantumInformation.blockLift (Fin d) Δ (Wm * (Wmi * Y * Wm) * Wmi)).traceNorm
    rw [hWX]

/-- Left composition with a unitary channel preserves distance on `QuantumChannelSpace d`. -/
theorem dist_unitaryChannelOfMatrix_comp_left (U : Matrix.unitaryGroup (Fin d) ℂ)
    (Φ Ψ : QuantumChannelSpace d) :
    dist (QuantumChannelSpace.comp (unitaryChannelOfMatrix U) Φ)
      (QuantumChannelSpace.comp (unitaryChannelOfMatrix U) Ψ) = dist Φ Ψ := by
  simp only [QuantumChannelSpace.dist_eq, QuantumChannelSpace.comp_coe]
  rw [show (unitaryChannelOfMatrix U).1.comp Φ.1 - (unitaryChannelOfMatrix U).1.comp Ψ.1 =
      (unitaryChannelOfMatrix U).1.comp (Φ.1 - Ψ.1) by
      ext X i j; simp [LinearMap.sub_apply, LinearMap.comp_apply, map_sub],
    unitaryChannelOfMatrix_coe, channelDiamondNorm_comp_unitary_left]

/-- Right composition with a unitary channel preserves distance on `QuantumChannelSpace d`. -/
theorem dist_unitaryChannelOfMatrix_comp_right (U : Matrix.unitaryGroup (Fin d) ℂ)
    (Φ Ψ : QuantumChannelSpace d) :
    dist (QuantumChannelSpace.comp Φ (unitaryChannelOfMatrix U))
      (QuantumChannelSpace.comp Ψ (unitaryChannelOfMatrix U)) = dist Φ Ψ := by
  simp only [QuantumChannelSpace.dist_eq, QuantumChannelSpace.comp_coe]
  rw [show Φ.1.comp (unitaryChannelOfMatrix U).1 - Ψ.1.comp (unitaryChannelOfMatrix U).1 =
      (Φ.1 - Ψ.1).comp (unitaryChannelOfMatrix U).1 by
      ext X i j; simp [LinearMap.sub_apply, LinearMap.comp_apply],
    unitaryChannelOfMatrix_coe, channelDiamondNorm_comp_unitary_right]

end CanonicalChannels

/-! ### 2. Diagonal Unitary Group Embeddings -/

section DiagonalUnitaryMatrices

variable {d : ℕ}

/-- Diagonal unitary matrix `diag(e^{i u_1}, …, e^{i u_d})` associated with `u : Fin d → ℝ`. -/
noncomputable def diagonalUnitaryMatrix (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun k ↦ Complex.exp (Complex.I * (u k : ℂ))
theorem diagonalUnitaryMatrix_def (u : Fin d → ℝ) :
    diagonalUnitaryMatrix u = Matrix.diagonal fun k ↦ Complex.exp (Complex.I * (u k : ℂ)) := by rfl
theorem diagonalUnitaryMatrix_zero :
    diagonalUnitaryMatrix (0 : Fin d → ℝ) = (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext i j; simp [diagonalUnitaryMatrix_def, Matrix.diagonal_apply, Matrix.one_apply]
theorem diagonalUnitaryMatrix_add (u v : Fin d → ℝ) :
    diagonalUnitaryMatrix (u + v) = diagonalUnitaryMatrix u * diagonalUnitaryMatrix v := by
  ext i j; simp only [diagonalUnitaryMatrix_def, Matrix.diagonal_mul_diagonal, Pi.add_apply,
    Complex.ofReal_add, mul_add, Complex.exp_add]

theorem diagonalUnitaryMatrix_mem_unitaryGroup (u : Fin d → ℝ) :
    diagonalUnitaryMatrix u ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext i j
  simp only [diagonalUnitaryMatrix_def, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Pi.star_apply, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp [RCLike.star_def, Complex.mul_conj']
  · simp [hij]

/-- Diagonal unitary group element in `Matrix.unitaryGroup (Fin d) ℂ` for `u : Fin d → ℝ`. -/
noncomputable def diagonalUnitaryGroup (u : Fin d → ℝ) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨diagonalUnitaryMatrix u, diagonalUnitaryMatrix_mem_unitaryGroup u⟩
@[simp, grind =] theorem diagonalUnitaryGroup_coe (u : Fin d → ℝ) :
    (diagonalUnitaryGroup u : Matrix (Fin d) (Fin d) ℂ) = diagonalUnitaryMatrix u := by rfl
@[simp] theorem diagonalUnitaryGroup_zero : diagonalUnitaryGroup (0 : Fin d → ℝ) = 1 :=
  Subtype.ext diagonalUnitaryMatrix_zero
theorem diagonalUnitaryGroup_add (u v : Fin d → ℝ) :
    diagonalUnitaryGroup (u + v) = diagonalUnitaryGroup u * diagonalUnitaryGroup v :=
  Subtype.ext (diagonalUnitaryMatrix_add u v)

end DiagonalUnitaryMatrices

/-! ### 3. Diagonal Unitary Actions, Projective Distance, and Pure-State Variational Norm -/

section UnitaryDistances

variable {d : ℕ}

private lemma le_ciSup_fin (f : Fin d → ℝ) (k : Fin d) : f k ≤ ⨆ j : Fin d, f j :=
  le_ciSup (Finite.bddAbove_range f) k
private lemma ciSup_fin_le {f : Fin d → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ k, f k ≤ c) :
    (⨆ k : Fin d, f k) ≤ c := by
  by_cases hne : Nonempty (Fin d)
  · exact ciSup_le hc
  · rw [not_nonempty_iff] at hne; simpa using hc0
private lemma ciSup_fin_nonneg {f : Fin d → ℝ} (hf : ∀ k, 0 ≤ f k) : 0 ≤ ⨆ k : Fin d, f k := by
  by_cases hne : Nonempty (Fin d)
  · rcases hne with ⟨k₀⟩; exact (hf k₀).trans (le_ciSup_fin f k₀)
  · rw [not_nonempty_iff] at hne; simp
private lemma bddAbove_two_mul_pureTraceDist {ι : Type*} {m : ℕ}
    (f g : ι → EuclideanSpace ℂ (Fin m)) :
    BddAbove (Set.range fun x : ι ↦ 2 * pureTraceDist (f x) (g x)) :=
  ⟨2, Set.forall_mem_range.mpr fun x ↦ by linarith [pureTraceDist_le_one (f x) (g x)]⟩
private lemma ciSup_two_mul_pureTraceDist_nonneg {m : ℕ}
    (f g : PureState m → EuclideanSpace ℂ (Fin m)) :
    0 ≤ ⨆ ψ : PureState m, 2 * pureTraceDist (f ψ) (g ψ) := by
  by_cases hne : Nonempty (PureState m)
  · exact le_ciSup_of_le (bddAbove_two_mul_pureTraceDist f g) hne.some
      (mul_nonneg (by positivity) (pureTraceDist_nonneg _ _))
  · rw [not_nonempty_iff] at hne; simp

/-- Action of a diagonal unitary operator `diag(e^{i u_1}, …, e^{i u_d})` with phase vector
`u : Fin d → ℝ` on a state vector `ψ : EuclideanSpace ℂ (Fin d)`. -/
noncomputable def unitaryPhaseAct (u : Fin d → ℝ) (ψ : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun k ↦ Complex.exp (Complex.I * (u k : ℂ)) * ψ k)
theorem unitaryPhaseAct_def (u : Fin d → ℝ) (ψ : EuclideanSpace ℂ (Fin d)) :
    unitaryPhaseAct u ψ =
      WithLp.toLp 2 (fun k ↦ Complex.exp (Complex.I * (u k : ℂ)) * ψ k) := by rfl
@[simp, grind =] theorem unitaryPhaseAct_apply (u : Fin d → ℝ) (ψ : EuclideanSpace ℂ (Fin d))
    (k : Fin d) : unitaryPhaseAct u ψ k = Complex.exp (Complex.I * (u k : ℂ)) * ψ k := by rfl
@[simp] theorem unitaryPhaseAct_zero (ψ : EuclideanSpace ℂ (Fin d)) :
    unitaryPhaseAct (0 : Fin d → ℝ) ψ = ψ := by ext k; simp [unitaryPhaseAct_apply]
theorem unitaryPhaseAct_add (u v : Fin d → ℝ) (ψ : EuclideanSpace ℂ (Fin d)) :
    unitaryPhaseAct (u + v) ψ = unitaryPhaseAct u (unitaryPhaseAct v ψ) := by
  ext k; simp [unitaryPhaseAct_apply, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]
@[simp] theorem inner_unitaryPhaseAct (u : Fin d → ℝ) (ψ φ : EuclideanSpace ℂ (Fin d)) :
    ⟪unitaryPhaseAct u ψ, unitaryPhaseAct u φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  simp only [PiLp.inner_apply, unitaryPhaseAct_apply, RCLike.inner_apply, map_mul,
    ← RCLike.star_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show Complex.exp (Complex.I * (u k : ℂ)) * φ k *
        (star (Complex.exp (Complex.I * (u k : ℂ))) * star (ψ k)) =
      (Complex.exp (Complex.I * (u k : ℂ)) * star (Complex.exp (Complex.I * (u k : ℂ)))) *
        (φ k * star (ψ k)) by ring,
    RCLike.star_def, Complex.mul_conj', norm_exp_I_ofReal, Complex.ofReal_one, one_pow, one_mul]
@[simp] theorem norm_unitaryPhaseAct (u : Fin d → ℝ) (ψ : EuclideanSpace ℂ (Fin d)) :
    ‖unitaryPhaseAct u ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (unitaryPhaseAct u ψ), norm_eq_sqrt_re_inner (𝕜 := ℂ) ψ,
    inner_unitaryPhaseAct]
theorem isPureStateVec_unitaryPhaseAct {u : Fin d → ℝ} {ψ : EuclideanSpace ℂ (Fin d)}
    (hψ : IsPureStateVec ψ) : IsPureStateVec (unitaryPhaseAct u ψ) := by
  simpa [isPureStateVec_iff] using hψ.norm_eq_one

/-- Projective operator-norm distance `D(U, V) = inf_φ sup_k ‖e^{i u_k} - e^{i (v_k + φ)}‖`
between diagonal unitary operators. -/
noncomputable def unitaryProjDist (u v : Fin d → ℝ) : ℝ :=
  ⨅ φ : ℝ, ⨆ k : Fin d,
    ‖Complex.exp (Complex.I * (u k : ℂ)) - Complex.exp (Complex.I * ((v k + φ : ℝ) : ℂ))‖
theorem unitaryProjDist_def (u v : Fin d → ℝ) :
    unitaryProjDist u v = ⨅ φ : ℝ, ⨆ k : Fin d,
      ‖Complex.exp (Complex.I * (u k : ℂ)) -
        Complex.exp (Complex.I * ((v k + φ : ℝ) : ℂ))‖ := by rfl
theorem unitaryProjDist_nonneg (u v : Fin d → ℝ) : 0 ≤ unitaryProjDist u v := by
  rw [unitaryProjDist_def]; exact le_ciInf fun _ ↦ ciSup_fin_nonneg fun _ ↦ norm_nonneg _
theorem unitaryProjDist_le (u v : Fin d → ℝ) (φ : ℝ) :
    unitaryProjDist u v ≤ ⨆ k : Fin d,
      ‖Complex.exp (Complex.I * (u k : ℂ)) - Complex.exp (Complex.I * ((v k + φ : ℝ) : ℂ))‖ :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ ciSup_fin_nonneg fun _ ↦ norm_nonneg _⟩ φ
@[simp] theorem unitaryProjDist_self (u : Fin d → ℝ) : unitaryProjDist u u = 0 :=
  le_antisymm (by simpa using unitaryProjDist_le u u 0) (unitaryProjDist_nonneg u u)

/-- Pure-state variational supremum characterization `sup_{‖ψ‖=1} 2 d_tr(U ψ, V ψ)` of the
canonical diamond norm `channelDiamondNorm` between diagonal unitary channels (proved equal in
`channelDiamondNorm_diagonalUnitary_sub_eq_unitaryDiamondDist`). -/
noncomputable def unitaryDiamondDist (u v : Fin d → ℝ) : ℝ :=
  ⨆ ψ : PureState d, 2 * pureTraceDist (unitaryPhaseAct u ψ.1) (unitaryPhaseAct v ψ.1)
theorem unitaryDiamondDist_def (u v : Fin d → ℝ) :
    unitaryDiamondDist u v =
      ⨆ ψ : PureState d, 2 * pureTraceDist (unitaryPhaseAct u ψ.1) (unitaryPhaseAct v ψ.1) := by rfl
theorem unitaryDiamondDist_nonneg (u v : Fin d → ℝ) : 0 ≤ unitaryDiamondDist u v := by
  rw [unitaryDiamondDist_def]; exact ciSup_two_mul_pureTraceDist_nonneg _ _
theorem unitaryDiamondDist_le (u v : Fin d → ℝ) (ψ : PureState d) :
    2 * pureTraceDist (unitaryPhaseAct u ψ.1) (unitaryPhaseAct v ψ.1) ≤ unitaryDiamondDist u v := by
  rw [unitaryDiamondDist_def]
  exact le_ciSup (bddAbove_two_mul_pureTraceDist
    (fun φ : PureState d ↦ unitaryPhaseAct u φ.1) (fun φ ↦ unitaryPhaseAct v φ.1)) ψ
theorem unitaryDiamondDist_comm (u v : Fin d → ℝ) :
    unitaryDiamondDist u v = unitaryDiamondDist v u := by
  simp only [unitaryDiamondDist_def, pureTraceDist_comm]

private noncomputable def twoSuperposVec (k₀ k : Fin d) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun j ↦ if j = k₀ ∨ j = k then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
private lemma isPureStateVec_twoSuperposVec {k₀ k : Fin d} (hne : k₀ ≠ k) :
    IsPureStateVec (twoSuperposVec k₀ k) := by
  rw [isPureStateVec_iff_sum_norm_sq]
  simp_rw [show ∀ j : Fin d, ‖twoSuperposVec k₀ k j‖ ^ 2 =
      (if j = k₀ then (1 / 2 : ℝ) else 0) + (if j = k then (1 / 2 : ℝ) else 0) from fun j ↦ by
    change ‖(if j = k₀ ∨ j = k then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0)‖ ^ 2 = _
    by_cases hj0 : j = k₀ <;> by_cases hjk : j = k
    · exact False.elim (hne (hj0.symm.trans hjk))
    · simp [hj0, hne]
    · simp [hjk, hne.symm]
    · simp [hj0, hjk], Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num
private noncomputable def twoSuperposPureState {k₀ k : Fin d} (hne : k₀ ≠ k) : PureState d :=
  ⟨twoSuperposVec k₀ k, isPureStateVec_twoSuperposVec hne⟩

private lemma two_mul_pureTraceDist_unitaryPhaseAct_twoSuperpos
    (u v : Fin d → ℝ) {k₀ k : Fin d} (hne : k₀ ≠ k) :
    2 * pureTraceDist (unitaryPhaseAct u (twoSuperposVec k₀ k))
        (unitaryPhaseAct v (twoSuperposVec k₀ k)) =
      ‖Complex.exp (Complex.I * (u k : ℂ)) -
        Complex.exp (Complex.I * ((v k + (u k₀ - v k₀) : ℝ) : ℂ))‖ := by
  let ψ := twoSuperposVec k₀ k
  have hinner : ⟪unitaryPhaseAct u ψ, unitaryPhaseAct v ψ⟫_ℂ =
      ((1 / 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * ((v k₀ - u k₀ : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((v k - u k : ℝ) : ℂ))) := by
    simp only [PiLp.inner_apply, unitaryPhaseAct_apply, RCLike.inner_apply, map_mul,
      ← RCLike.star_def]
    simp_rw [show ∀ j : Fin d, Complex.exp (Complex.I * (v j : ℂ)) * ψ j *
        (star (Complex.exp (Complex.I * (u j : ℂ))) * star (ψ j)) =
        (if j = k₀ then ((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((v k₀ - u k₀ : ℝ) : ℂ))
          else 0) +
        (if j = k then ((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((v k - u k : ℝ) : ℂ))
          else 0) from fun j ↦ by
      have hψ_sq : ψ j * star (ψ j) = if j = k₀ ∨ j = k then ((1 / 2 : ℝ) : ℂ) else 0 := by
        change (if j = k₀ ∨ j = k then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) *
          star (if j = k₀ ∨ j = k then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) = _
        split_ifs
        · rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, show
            (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 by
              rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num), ← one_div]]
        · simp
      rw [show Complex.exp (Complex.I * (v j : ℂ)) * ψ j *
            (star (Complex.exp (Complex.I * (u j : ℂ))) * star (ψ j)) =
          (ψ j * star (ψ j)) * (Complex.exp (Complex.I * (v j : ℂ)) *
            star (Complex.exp (Complex.I * (u j : ℂ)))) by ring, exp_I_mul_star_exp_I, hψ_sq]
      by_cases hj0 : j = k₀ <;> by_cases hjk : j = k
      · exact False.elim (hne (hj0.symm.trans hjk))
      · simp [hj0, hne]
      · simp [hjk, hne.symm]
      · simp [hj0, hjk], Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  let φ₀ : ℝ := u k₀ - v k₀; let θ : ℝ := v k + φ₀ - u k; let z := Complex.exp (Complex.I * (θ : ℂ))
  have hinner_eq : ⟪unitaryPhaseAct u ψ, unitaryPhaseAct v ψ⟫_ℂ =
      ((1 / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ₀ : ℂ)) * (1 + z) := by
    rw [hinner, show Complex.exp (Complex.I * ((v k₀ - u k₀ : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (φ₀ : ℂ)) by congr 1; simp only [φ₀]; push_cast; ring,
      show Complex.exp (Complex.I * ((v k - u k : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (φ₀ : ℂ)) * z by
          dsimp only [z]; rw [← Complex.exp_add]; congr 1; simp only [φ₀, θ]; push_cast; ring]
    ring
  have hfid : pureFidelity (unitaryPhaseAct u ψ) (unitaryPhaseAct v ψ) =
      (1 / 4 : ℝ) * ‖1 + z‖ ^ 2 := by
    rw [pureFidelity_def, hinner_eq, norm_mul, norm_mul,
      show ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 by norm_num,
      show -Complex.I * (φ₀ : ℂ) = Complex.I * ((-φ₀ : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_ofReal, mul_one]; ring
  have hparallelogram : ‖1 + z‖ ^ 2 + ‖1 - z‖ ^ 2 = 4 := by
    have hz : z * star z = 1 := by
      rw [RCLike.star_def, Complex.mul_conj', norm_exp_I_ofReal θ, Complex.ofReal_one, one_pow]
    exact_mod_cast (by rw [← Complex.mul_conj' (1 + z), ← Complex.mul_conj' (1 - z),
      ← RCLike.star_def, star_add, star_sub, star_one]; linear_combination 2 * hz :
      (‖1 + z‖ ^ 2 + ‖1 - z‖ ^ 2 : ℂ) = 4)
  have hdiff_norm : ‖1 - z‖ =
      ‖Complex.exp (Complex.I * (u k : ℂ)) - Complex.exp (Complex.I * ((v k + φ₀ : ℝ) : ℂ))‖ := by
    rw [show Complex.exp (Complex.I * (u k : ℂ)) - Complex.exp (Complex.I * ((v k + φ₀ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (u k : ℂ)) * (1 - z) by
          rw [mul_sub, mul_one]; dsimp only [z]; rw [← Complex.exp_add]
          congr 2; simp only [θ]; push_cast; ring, norm_mul, norm_exp_I_ofReal, one_mul]
  rw [pureTraceDist_def, hfid, show 1 - (1 / 4 : ℝ) * ‖1 + z‖ ^ 2 = (1 / 2 * ‖1 - z‖) ^ 2 by
    linarith, Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg _)), ← hdiff_norm]; ring

/-- Lower comparison bound `unitaryProjDist u v ≤ unitaryDiamondDist u v`. -/
theorem unitaryProjDist_le_unitaryDiamondDist (u v : Fin d → ℝ) :
    unitaryProjDist u v ≤ unitaryDiamondDist u v := by
  by_cases hd : d = 0
  · subst hd
    rw [le_antisymm (by simpa using unitaryProjDist_le u v 0) (unitaryProjDist_nonneg u v)]
    exact unitaryDiamondDist_nonneg u v
  · let k₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩; have : Nonempty (Fin d) := ⟨k₀⟩
    refine (unitaryProjDist_le u v (u k₀ - v k₀)).trans (ciSup_le fun k ↦ ?_)
    by_cases hkk₀ : k = k₀
    · rw [hkk₀, show v k₀ + (u k₀ - v k₀) = u k₀ by ring, sub_self, norm_zero]
      exact unitaryDiamondDist_nonneg u v
    · rw [← two_mul_pureTraceDist_unitaryPhaseAct_twoSuperpos u v (Ne.symm hkk₀)]
      exact unitaryDiamondDist_le u v (twoSuperposPureState (Ne.symm hkk₀))

/-- Upper comparison bound `unitaryDiamondDist u v ≤ 2 * unitaryProjDist u v`. -/
theorem unitaryDiamondDist_le_two_mul_unitaryProjDist (u v : Fin d → ℝ) :
    unitaryDiamondDist u v ≤ 2 * unitaryProjDist u v := by
  by_cases hne : Nonempty (PureState d)
  · have hhalf : unitaryDiamondDist u v / 2 ≤ unitaryProjDist u v := by
      rw [unitaryProjDist_def]; refine le_ciInf fun φ ↦ ?_
      let M : ℝ := ⨆ k : Fin d,
        ‖Complex.exp (Complex.I * (u k : ℂ)) - Complex.exp (Complex.I * ((v k + φ : ℝ) : ℂ))‖
      have hM_nn : 0 ≤ M := ciSup_fin_nonneg fun _ ↦ norm_nonneg _
      have hdiam : unitaryDiamondDist u v ≤ 2 * M := ciSup_le fun ψ ↦ by
        have hsq : ‖unitaryPhaseAct u ψ.1 -
            Complex.exp (Complex.I * (φ : ℂ)) • unitaryPhaseAct v ψ.1‖ ^ 2 ≤ M ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ k : Fin d, ‖(unitaryPhaseAct u ψ.1 -
                Complex.exp (Complex.I * (φ : ℂ)) • unitaryPhaseAct v ψ.1) k‖ ^ 2
              ≤ ∑ k : Fin d, M ^ 2 * ‖ψ.1 k‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ by
                rw [show (unitaryPhaseAct u ψ.1 -
                    Complex.exp (Complex.I * (φ : ℂ)) • unitaryPhaseAct v ψ.1) k =
                    (Complex.exp (Complex.I * (u k : ℂ)) -
                      Complex.exp (Complex.I * ((v k + φ : ℝ) : ℂ))) * ψ.1 k by
                  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, unitaryPhaseAct_apply,
                    Complex.ofReal_add, mul_add, Complex.exp_add]; ring, norm_mul, mul_pow]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
                  (le_ciSup_fin (fun k ↦ ‖Complex.exp (Complex.I * (u k : ℂ)) -
                    Complex.exp (Complex.I * ((v k + φ : ℝ) : ℂ))‖) k) 2) (sq_nonneg _)
            _ = M ^ 2 := by rw [← Finset.mul_sum, isPureStateVec_iff_sum_norm_sq.mp ψ.2, mul_one]
        have h1 := (pureTraceDist_le_projEuclideanDist (isPureStateVec_unitaryPhaseAct (u := u) ψ.2)
            (isPureStateVec_unitaryPhaseAct (u := v) ψ.2)).trans
          (projEuclideanDist_le (unitaryPhaseAct u ψ.1) (unitaryPhaseAct v ψ.1) φ)
        have htr : pureTraceDist (unitaryPhaseAct u ψ.1) (unitaryPhaseAct v ψ.1) ≤ M := by
          nlinarith [norm_nonneg (unitaryPhaseAct u ψ.1 -
            Complex.exp (Complex.I * (φ : ℂ)) • unitaryPhaseAct v ψ.1)]
        linarith
      linarith
    linarith
  · rw [not_nonempty_iff] at hne
    rw [show unitaryDiamondDist u v = 0 by simp [unitaryDiamondDist_def]]
    exact mul_nonneg (by norm_num) (unitaryProjDist_nonneg u v)

end UnitaryDistances

/-! ### 4. Ancilla Stabilization and Exact Variational Equality with Canonical Diamond Norm -/

section AncillaDiamondDistance

variable {d : ℕ}

/-- Bipartite action `(U ⊗ I) |Ψ⟩` of a diagonal unitary operator with phase vector `u : Fin d → ℝ`
on `EuclideanSpace ℂ (Fin (d * d))` via `finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)`. -/
noncomputable def ancillaUnitaryPhaseAct (u : Fin d → ℝ)
    (Ψ : EuclideanSpace ℂ (Fin (d * d))) : EuclideanSpace ℂ (Fin (d * d)) :=
  WithLp.toLp 2 fun K ↦ Complex.exp (Complex.I * (u (finProdFinEquiv.symm K).1 : ℂ)) * Ψ K
theorem ancillaUnitaryPhaseAct_def (u : Fin d → ℝ) (Ψ : EuclideanSpace ℂ (Fin (d * d))) :
    ancillaUnitaryPhaseAct u Ψ = WithLp.toLp 2 fun K ↦
      Complex.exp (Complex.I * (u (finProdFinEquiv.symm K).1 : ℂ)) * Ψ K := by rfl
@[simp, grind =] theorem ancillaUnitaryPhaseAct_apply (u : Fin d → ℝ)
    (Ψ : EuclideanSpace ℂ (Fin (d * d))) (K : Fin (d * d)) :
    ancillaUnitaryPhaseAct u Ψ K =
      Complex.exp (Complex.I * (u (finProdFinEquiv.symm K).1 : ℂ)) * Ψ K := by rfl
theorem isPureStateVec_ancillaUnitaryPhaseAct {u : Fin d → ℝ}
    {Ψ : EuclideanSpace ℂ (Fin (d * d))} (hΨ : IsPureStateVec Ψ) :
    IsPureStateVec (ancillaUnitaryPhaseAct u Ψ) := by
  rw [isPureStateVec_iff_sum_norm_sq]
  simp_rw [ancillaUnitaryPhaseAct_apply, norm_mul, norm_exp_I_ofReal, one_mul]
  exact isPureStateVec_iff_sum_norm_sq.mp hΨ

/-- Ancilla-stabilized pure-state variational supremum characterization
`sup_{‖Ψ‖=1, Ψ ∈ ℂ^d ⊗ ℂ^d} 2 d_tr((U ⊗ I) Ψ, (V ⊗ I) Ψ)` of the canonical diamond norm
`channelDiamondNorm` between diagonal unitary channels (proved equal in
`channelDiamondNorm_diagonalUnitary_sub_eq_ancillaUnitaryDiamondDist`). -/
noncomputable def ancillaUnitaryDiamondDist (u v : Fin d → ℝ) : ℝ :=
  ⨆ Ψ : PureState (d * d),
    2 * pureTraceDist (ancillaUnitaryPhaseAct u Ψ.1) (ancillaUnitaryPhaseAct v Ψ.1)
theorem ancillaUnitaryDiamondDist_def (u v : Fin d → ℝ) :
    ancillaUnitaryDiamondDist u v = ⨆ Ψ : PureState (d * d),
      2 * pureTraceDist (ancillaUnitaryPhaseAct u Ψ.1) (ancillaUnitaryPhaseAct v Ψ.1) := by rfl
theorem ancillaUnitaryDiamondDist_le (u v : Fin d → ℝ) (Ψ : PureState (d * d)) :
    2 * pureTraceDist (ancillaUnitaryPhaseAct u Ψ.1) (ancillaUnitaryPhaseAct v Ψ.1) ≤
      ancillaUnitaryDiamondDist u v := by
  rw [ancillaUnitaryDiamondDist_def]
  exact le_ciSup (bddAbove_two_mul_pureTraceDist
    (fun Φ : PureState (d * d) ↦ ancillaUnitaryPhaseAct u Φ.1)
    (fun Φ ↦ ancillaUnitaryPhaseAct v Φ.1)) Ψ

private def ancillaCoordEquiv (d : ℕ) : Fin d × Fin d ≃ Fin (d * d) :=
  (Equiv.prodComm (Fin d) (Fin d)).trans finProdFinEquiv

private lemma blockLift_diagonalUnitary_pureStateMatrix (u : Fin d → ℝ)
    (Ψ : EuclideanSpace ℂ (Fin (d * d))) :
    QuantumInformation.blockLift (Fin d)
        (QuantumInformation.krausConjLinearMap (diagonalUnitaryMatrix u))
        ((pureStateMatrix Ψ).submatrix (ancillaCoordEquiv d) (ancillaCoordEquiv d)) =
      (pureStateMatrix (ancillaUnitaryPhaseAct u Ψ)).submatrix
        (ancillaCoordEquiv d) (ancillaCoordEquiv d) := by
  ext p q
  simp only [QuantumInformation.blockLift_apply, QuantumInformation.krausConjLinearMap_apply,
    diagonalUnitaryMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.of_apply, Pi.star_apply, Matrix.submatrix_apply,
    pureStateMatrix_apply, ancillaUnitaryPhaseAct_apply, ancillaCoordEquiv, Equiv.trans_apply,
    Equiv.prodComm_apply, Equiv.symm_apply_apply, Prod.fst_swap, star_mul']; ring

private lemma traceNorm_blockLift_diagonalUnitary_sub_pure (u v : Fin d → ℝ)
    {Ψ : EuclideanSpace ℂ (Fin (d * d))} (hΨ : IsPureStateVec Ψ) :
    (QuantumInformation.blockLift (Fin d)
        (QuantumInformation.krausConjLinearMap (diagonalUnitaryMatrix u) -
          QuantumInformation.krausConjLinearMap (diagonalUnitaryMatrix v))
        ((pureStateMatrix Ψ).submatrix (ancillaCoordEquiv d) (ancillaCoordEquiv d))).traceNorm =
      2 * pureTraceDist (ancillaUnitaryPhaseAct u Ψ) (ancillaUnitaryPhaseAct v Ψ) := by
  rw [blockLift_sub_map, blockLift_diagonalUnitary_pureStateMatrix u Ψ,
    blockLift_diagonalUnitary_pureStateMatrix v Ψ,
    show (pureStateMatrix (ancillaUnitaryPhaseAct u Ψ)).submatrix
        (ancillaCoordEquiv d) (ancillaCoordEquiv d) -
      (pureStateMatrix (ancillaUnitaryPhaseAct v Ψ)).submatrix
        (ancillaCoordEquiv d) (ancillaCoordEquiv d) =
      (pureStateMatrix (ancillaUnitaryPhaseAct u Ψ) -
        pureStateMatrix (ancillaUnitaryPhaseAct v Ψ)).submatrix
        (ancillaCoordEquiv d) (ancillaCoordEquiv d) by ext; simp,
    Matrix.traceNorm_submatrix_equiv (ancillaCoordEquiv d) (ancillaCoordEquiv d)]
  linarith [pureTraceDist_eq_half_traceNorm (isPureStateVec_ancillaUnitaryPhaseAct (u := u) hΨ)
    (isPureStateVec_ancillaUnitaryPhaseAct (u := v) hΨ)]

private lemma traceNorm_submatrix_pureStateMatrix {Ψ : EuclideanSpace ℂ (Fin (d * d))}
    (hΨ : IsPureStateVec Ψ) :
    ((pureStateMatrix Ψ).submatrix (ancillaCoordEquiv d) (ancillaCoordEquiv d)).traceNorm = 1 := by
  rw [Matrix.traceNorm_submatrix_equiv (ancillaCoordEquiv d) (ancillaCoordEquiv d)]
  have hpsd : (pureStateMatrix Ψ).PosSemidef := by
    rw [show pureStateMatrix Ψ = Matrix.vecMulVec Ψ.ofLp (star Ψ.ofLp) by
      ext i j; simp [pureStateMatrix_apply, Matrix.vecMulVec_apply]]
    exact Matrix.posSemidef_vecMulVec_self_star Ψ.ofLp
  rw [hpsd.traceNorm_eq_re_trace, hΨ.trace_pureStateMatrix]; simp

private lemma norm_add_real_mul_sq (z d_z : ℂ) (t : ℝ) :
    ‖z + (t : ℂ) * d_z‖ ^ 2 = ‖z‖ ^ 2 + 2 * t * (z * star d_z).re + t ^ 2 * ‖d_z‖ ^ 2 := by
  have hc : ((‖z + (t : ℂ) * d_z‖ ^ 2 : ℝ) : ℂ) =
      ((‖z‖ ^ 2 : ℝ) : ℂ) + (t : ℂ) * (z * star d_z + star (z * star d_z)) +
        ((t ^ 2 * ‖d_z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', Complex.ofReal_pow, ← Complex.mul_conj',
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [← RCLike.star_def, star_add, star_mul', star_star]
    rw [show star (t : ℂ) = (t : ℂ) by simp]; ring
  have hre := congrArg Complex.re hc
  have hadd_star : (z * star d_z + star (z * star d_z)).re = 2 * (z * star d_z).re := by
    simp only [Complex.add_re, RCLike.star_def, Complex.conj_re]; ring
  have ht_mul : ((t : ℂ) * (z * star d_z + star (z * star d_z))).re =
      2 * t * (z * star d_z).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hadd_star]; ring
  simp only [Complex.add_re, Complex.ofReal_re, ht_mul] at hre; exact hre

private lemma exists_center_ball_phase (hd : 0 < d) (u v : Fin d → ℝ) :
    ∃ (z₀ : ℂ) (r : ℝ), 0 ≤ r ∧ 2 * r ≤ unitaryDiamondDist u v ∧
      ∀ k : Fin d, ‖Complex.exp (Complex.I * ((u k - v k : ℝ) : ℂ)) - z₀‖ ≤ r := by
  let w : Fin d → ℂ := fun k ↦ Complex.exp (Complex.I * ((u k - v k : ℝ) : ℂ))
  have hw_norm : ∀ k : Fin d, ‖w k‖ = 1 := fun k ↦ norm_exp_I_ofReal (u k - v k)
  let Δ : Set (Fin d → ℝ) := { p | (∀ k, 0 ≤ p k) ∧ ∑ k : Fin d, p k = 1 }
  have hΔ_ne : Δ.Nonempty := ⟨fun k ↦ if k = ⟨0, hd⟩ then 1 else 0,
    fun k ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed { p : Fin d → ℝ | ∀ k, 0 ≤ p k } := by
      rw [show { p : Fin d → ℝ | ∀ k, 0 ≤ p k } = ⋂ k : Fin d, { p | 0 ≤ p k } by ext; simp]
      exact isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)
    exact h1.inter (isClosed_eq (by fun_prop) continuous_const)
  have hΔ_compact : IsCompact Δ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    hΔ_closed fun p ⟨hp0, hpsum⟩ k _ ↦
      ⟨hp0 k, (Finset.single_le_sum (fun j _ ↦ hp0 j) (Finset.mem_univ k)).trans_eq hpsum⟩
  let f : (Fin d → ℝ) → ℝ := fun p ↦ ‖∑ k : Fin d, (p k : ℂ) * w k‖ ^ 2
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
    hΔ_compact.exists_isMinOn hΔ_ne (show Continuous f by dsimp only [f]; fun_prop).continuousOn
  let z₀ : ℂ := ∑ k : Fin d, (p₀ k : ℂ) * w k
  refine ⟨z₀, Real.sqrt (1 - ‖z₀‖ ^ 2), Real.sqrt_nonneg _, ?_, ?_⟩
  · let ψ₀ : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 fun k ↦ ((Real.sqrt (p₀ k) : ℝ) : ℂ)
    have hψ₀ : IsPureStateVec ψ₀ := by
      rw [isPureStateVec_iff_sum_norm_sq]
      simp_rw [show ∀ k : Fin d, ‖ψ₀ k‖ ^ 2 = p₀ k from fun k ↦ by
        change ‖((Real.sqrt (p₀ k) : ℝ) : ℂ)‖ ^ 2 = p₀ k
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (hp₀_mem.1 k)]]
      exact hp₀_mem.2
    have hinner : ⟪unitaryPhaseAct u ψ₀, unitaryPhaseAct v ψ₀⟫_ℂ = star z₀ := by
      simp only [PiLp.inner_apply, unitaryPhaseAct_apply, RCLike.inner_apply, map_mul,
        z₀, star_sum, star_mul', RCLike.star_def, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hψk : ψ₀ k * (starRingEnd ℂ) (ψ₀ k) = (p₀ k : ℂ) := by
        change ((Real.sqrt (p₀ k) : ℝ) : ℂ) * (starRingEnd ℂ) ((Real.sqrt (p₀ k) : ℝ) : ℂ) = _
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp₀_mem.1 k)]
      have hw_star : (starRingEnd ℂ) (w k) =
          Complex.exp (Complex.I * (v k : ℂ)) *
            (starRingEnd ℂ) (Complex.exp (Complex.I * (u k : ℂ))) := by
        have h : star (w k) =
            Complex.exp (Complex.I * (v k : ℂ)) * star (Complex.exp (Complex.I * (u k : ℂ))) := by
          rw [exp_I_mul_star_exp_I]; dsimp only [w]
          rw [star_exp_I_ofReal]; congr 1; push_cast; ring
        simpa only [RCLike.star_def] using h
      rw [hw_star, ← hψk]; ring
    simpa [pureTraceDist_def, pureFidelity_def, hinner] using unitaryDiamondDist_le u v ⟨ψ₀, hψ₀⟩
  · intro k
    have hre_nonneg : 0 ≤ (z₀ * star (w k - z₀)).re := by
      by_contra hneg; push Not at hneg
      let t : ℝ := min 1 (-(z₀ * star (w k - z₀)).re / (‖w k - z₀‖ ^ 2 + 1))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hneg) (by positivity))
      have ht_le_one : t ≤ 1 := min_le_left _ _
      let pt : Fin d → ℝ := fun j ↦ (1 - t) * p₀ j + t * (if j = k then 1 else 0)
      have hpt_mem : pt ∈ Δ := ⟨fun j ↦ add_nonneg (mul_nonneg (by linarith) (hp₀_mem.1 j))
        (mul_nonneg ht_pos.le (by split_ifs <;> norm_num)), by
          simp only [pt, Finset.sum_add_distrib, ← Finset.mul_sum, hp₀_mem.2, mul_one,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring⟩
      have hsum_pt : (∑ j : Fin d, (pt j : ℂ) * w j) = z₀ + (t : ℂ) * (w k - z₀) := by
        simp only [pt, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Finset.sum_add_distrib,
          mul_assoc, ← Finset.mul_sum]
        rw [show ∑ j : Fin d, (((if j = k then (1 : ℝ) else 0) : ℝ) : ℂ) * w j = w k by
          rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (by simp)]; simp]
        dsimp only [z₀]; push_cast; ring
      have hmin : ‖z₀‖ ^ 2 ≤ ‖z₀ + (t : ℂ) * (w k - z₀)‖ ^ 2 := by
        simpa [f, z₀, hsum_pt] using hp₀_min hpt_mem
      rw [norm_add_real_mul_sq] at hmin
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < ‖w k - z₀‖ ^ 2 + 1)).mp
        (min_le_right 1 (-(z₀ * star (w k - z₀)).re / (‖w k - z₀‖ ^ 2 + 1)))
      nlinarith
    have h1 := norm_add_real_mul_sq z₀ (w k - z₀) 1
    rw [show z₀ + ((1 : ℝ) : ℂ) * (w k - z₀) = w k by simp, hw_norm k] at h1
    exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- Arbitrary-ancilla trace-norm bound for a difference of diagonal unitary channels: for any
finite ancilla index type `κ` and any bipartite matrix `X`,
`‖(id_κ ⊗ (𝐔 - 𝐕))(X)‖₁ ≤ unitaryDiamondDist u v * ‖X‖₁`. -/
theorem traceNorm_blockLift_diagonalUnitary_sub_le {κ : Type*} [Fintype κ]
    (u v : Fin d → ℝ) (X : Matrix (κ × Fin d) (κ × Fin d) ℂ) :
    (QuantumInformation.blockLift κ
        (QuantumInformation.krausConjLinearMap (diagonalUnitaryMatrix u) -
          QuantumInformation.krausConjLinearMap (diagonalUnitaryMatrix v)) X).traceNorm ≤
      unitaryDiamondDist u v * X.traceNorm := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : IsEmpty (κ × Fin 0) := ⟨fun p ↦ Fin.elim0 p.2⟩
    rw [Matrix.traceNorm_isEmpty]
    exact mul_nonneg (unitaryDiamondDist_nonneg u v) (Matrix.traceNorm_nonneg X)
  · obtain ⟨z₀, r, hr_nn, h2r_le, hball⟩ := exists_center_ball_phase hd u v
    let Wu : Matrix (κ × Fin d) (κ × Fin d) ℂ := (1 : Matrix κ κ ℂ) ⊗ₖ diagonalUnitaryMatrix u
    let Wv : Matrix (κ × Fin d) (κ × Fin d) ℂ := (1 : Matrix κ κ ℂ) ⊗ₖ diagonalUnitaryMatrix v
    let W : Matrix (κ × Fin d) (κ × Fin d) ℂ := (1 : Matrix κ κ ℂ) ⊗ₖ diagonalUnitaryMatrix (u - v)
    have hWv_unit := one_kronecker_mem_unitaryGroup (κ :=
      κ) (diagonalUnitaryMatrix_mem_unitaryGroup v)
    have hW_unit := one_kronecker_mem_unitaryGroup (κ :=
      κ) (diagonalUnitaryMatrix_mem_unitaryGroup (u - v))
    have hWu_eq : Wu = Wv * W := by
      dsimp only [Wu, Wv, W]
      rw [← Matrix.mul_kronecker_mul, one_mul, ← diagonalUnitaryMatrix_add]; congr 2; ext k; simp
    have hW_sub_norm : ‖W - z₀ • (1 : Matrix (κ × Fin d) (κ × Fin d) ℂ)‖ ≤ r := by
      rw [show W - z₀ • (1 : Matrix (κ × Fin d) (κ × Fin d) ℂ) =
          Matrix.diagonal fun p : κ × Fin d ↦
            Complex.exp (Complex.I * ((u p.2 - v p.2 : ℝ) : ℂ)) - z₀ by
          ext ⟨a, i⟩ ⟨b, j⟩
          simp only [W, Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
            diagonalUnitaryMatrix_def, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
            Pi.sub_apply, Prod.mk.injEq]
          by_cases hab : a = b <;> by_cases hij : i = j <;> simp [hab, hij],
        Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hr_nn]
      exact fun p ↦ hball p.2
    let M := QuantumInformation.blockLift κ
      (QuantumInformation.krausConjLinearMap (diagonalUnitaryMatrix u) -
        QuantumInformation.krausConjLinearMap (diagonalUnitaryMatrix v)) X
    obtain ⟨B, hB_le, hB_tr⟩ := Matrix.exists_opNorm_le_one_trace_conjTranspose_mul_eq M
    let C : Matrix (κ × Fin d) (κ × Fin d) ℂ := Wuᴴ * B * Wu - Wvᴴ * B * Wv
    have htr_eq : (Bᴴ * M).trace = (Cᴴ * X).trace := by
      rw [show M = Wu * X * Wuᴴ - Wv * X * Wvᴴ by
            dsimp only [M]; rw [blockLift_sub_map, blockLift_krausConjLinearMap,
              blockLift_krausConjLinearMap],
        Matrix.mul_sub, Matrix.trace_sub,
        show Cᴴ = Wuᴴ * Bᴴ * Wu - Wvᴴ * Bᴴ * Wv by
          dsimp only [C]; simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc],
        Matrix.sub_mul, Matrix.trace_sub]
      congr 1 <;> rw [← Matrix.mul_assoc Bᴴ (_ * X), Matrix.trace_mul_comm, Matrix.mul_assoc,
        Matrix.mul_assoc]
    let B' : Matrix (κ × Fin d) (κ × Fin d) ℂ := Wvᴴ * B * Wv
    have hC_comm : C = Wᴴ * (B' * (W - z₀ • 1) - (W - z₀ • 1) * B') := by
      have hWW : Wᴴ * W = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW_unit
      rw [show C = Wᴴ * (B' * W - W * B') by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc Wᴴ W B', hWW, one_mul]
        dsimp only [C, B']; rw [hWu_eq, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]]
      congr 1; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        mul_one, one_mul, sub_sub_sub_cancel_right]
    have hWv_norm : ‖Wv‖ ≤ 1 := l2_opNorm_le_one_of_mem_unitaryGroup hWv_unit
    have hWvH_norm : ‖Wvᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hWv_norm
    have hWH_norm : ‖Wᴴ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]; exact l2_opNorm_le_one_of_mem_unitaryGroup hW_unit
    have hB'_norm : ‖B'‖ ≤ 1 := (norm_mul_le _ _).trans <|
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans <| by
        have : (‖Wvᴴ‖ * ‖B‖) * ‖Wv‖ ≤ (1 * 1) * 1 := by gcongr
        linarith
    have hC_norm : ‖C‖ ≤ 2 * r := by
      rw [hC_comm]
      have h1 : ‖B' * (W - z₀ • 1)‖ ≤ r := (norm_mul_le _ _).trans
        ((mul_le_mul hB'_norm hW_sub_norm (norm_nonneg _) zero_le_one).trans (one_mul r).le)
      have h2 : ‖(W - z₀ • 1) * B'‖ ≤ r := (norm_mul_le _ _).trans
        ((mul_le_mul hW_sub_norm hB'_norm (norm_nonneg _) hr_nn).trans (mul_one r).le)
      exact (norm_mul_le _ _).trans
        ((mul_le_mul hWH_norm (norm_sub_le _ _) (norm_nonneg _) zero_le_one).trans (by linarith))
    calc M.traceNorm = ‖(Cᴴ * X).trace‖ := by
          rw [traceNorm_eq_schattenNorm_one, ← htr_eq, hB_tr, RCLike.norm_ofReal,
            abs_of_nonneg (Matrix.schattenNorm_nonneg 1 M)]
      _ ≤ ‖C‖ * X.traceNorm := by
          rw [traceNorm_eq_schattenNorm_one]
          exact Matrix.norm_trace_conjTranspose_mul_le_opNorm_mul_schattenNorm_one C X
      _ ≤ unitaryDiamondDist u v * X.traceNorm :=
          mul_le_mul_of_nonneg_right (hC_norm.trans h2r_le) (Matrix.traceNorm_nonneg X)

/-- For diagonal unitary channels, ancilla stabilization on pure states does not increase
distinguishability: `ancillaUnitaryDiamondDist u v = unitaryDiamondDist u v`. -/
theorem ancillaUnitaryDiamondDist_eq_unitaryDiamondDist (u v : Fin d → ℝ) :
    ancillaUnitaryDiamondDist u v = unitaryDiamondDist u v := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hEmpty : IsEmpty (PureState 0) := ⟨fun ψ ↦ by
      have h1 := ψ.2.norm_eq_one; rw [Subsingleton.elim ψ.1 0, norm_zero] at h1; linarith⟩
    simp [ancillaUnitaryDiamondDist_def, unitaryDiamondDist_def]
  · let k₀ : Fin d := ⟨0, hd⟩
    have : Nonempty (PureState d) := ⟨⟨EuclideanSpace.single k₀ 1, by simp [isPureStateVec_iff]⟩⟩
    have : Nonempty (PureState (d * d)) :=
      ⟨⟨EuclideanSpace.single (finProdFinEquiv (k₀, k₀)) 1, by simp [isPureStateVec_iff]⟩⟩
    refine le_antisymm (ciSup_le fun Ψ ↦ ?_) (ciSup_le fun ψ ↦ ?_)
    · rw [← traceNorm_blockLift_diagonalUnitary_sub_pure u v Ψ.2]
      simpa [traceNorm_submatrix_pureStateMatrix Ψ.2] using
        traceNorm_blockLift_diagonalUnitary_sub_le u v
          ((pureStateMatrix Ψ.1).submatrix (ancillaCoordEquiv d) (ancillaCoordEquiv d))
    · let Ψ_emb : EuclideanSpace ℂ (Fin (d * d)) := WithLp.toLp 2 fun K ↦
        if (finProdFinEquiv.symm K).2 = k₀ then ψ.1 (finProdFinEquiv.symm K).1 else 0
      have hemb_pure : IsPureStateVec Ψ_emb := by
        rw [isPureStateVec_iff_sum_norm_sq, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        simp_rw [show ∀ k : Fin d,
          (∑ j : Fin d, ‖Ψ_emb (finProdFinEquiv (k, j))‖ ^ 2) = ‖ψ.1 k‖ ^ 2 from fun k ↦ by
            simp_rw [show ∀ j : Fin d, ‖Ψ_emb (finProdFinEquiv (k, j))‖ ^ 2 =
              if j = k₀ then ‖ψ.1 k‖ ^ 2 else 0 from fun j ↦ by
                change ‖(if (finProdFinEquiv.symm (finProdFinEquiv (k, j))).2 = k₀ then
                  ψ.1 (finProdFinEquiv.symm (finProdFinEquiv (k, j))).1 else 0)‖ ^ 2 = _
                simp only [Equiv.symm_apply_apply]; split_ifs <;> simp,
              Finset.sum_ite_eq', Finset.mem_univ, ite_true]]
        exact isPureStateVec_iff_sum_norm_sq.mp ψ.2
      have hinner : ⟪unitaryPhaseAct u ψ.1, unitaryPhaseAct v ψ.1⟫_ℂ =
          ⟪ancillaUnitaryPhaseAct u Ψ_emb, ancillaUnitaryPhaseAct v Ψ_emb⟫_ℂ := by
        simp only [PiLp.inner_apply, ancillaUnitaryPhaseAct_apply, unitaryPhaseAct_apply,
          RCLike.inner_apply, map_mul, ← RCLike.star_def]
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [show ∀ j : Fin d,
          Complex.exp (Complex.I * (v (finProdFinEquiv.symm (finProdFinEquiv (k, j))).1 : ℂ)) *
            Ψ_emb (finProdFinEquiv (k, j)) * (star (Complex.exp (Complex.I *
              (u (finProdFinEquiv.symm (finProdFinEquiv (k, j))).1 : ℂ))) *
              star (Ψ_emb (finProdFinEquiv (k, j)))) =
            if j = k₀ then Complex.exp (Complex.I * (v k : ℂ)) * ψ.1 k *
              (star (Complex.exp (Complex.I * (u k : ℂ))) * star (ψ.1 k)) else 0 from fun j ↦ by
            change _ * (if (finProdFinEquiv.symm (finProdFinEquiv (k, j))).2 = k₀ then _ else 0) *
              (_ * star (if (finProdFinEquiv.symm (finProdFinEquiv (k, j))).2 = k₀ then _ else 0))
              = _
            simp only [Equiv.symm_apply_apply]; split_ifs <;> simp,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [show pureTraceDist (unitaryPhaseAct u ψ.1) (unitaryPhaseAct v ψ.1) =
        pureTraceDist (ancillaUnitaryPhaseAct u Ψ_emb) (ancillaUnitaryPhaseAct v Ψ_emb) by
          simp only [pureTraceDist_def, pureFidelity_def, hinner]]
      exact ancillaUnitaryDiamondDist_le u v ⟨Ψ_emb, hemb_pure⟩

theorem unitaryProjDist_le_ancillaUnitaryDiamondDist (u v : Fin d → ℝ) :
    unitaryProjDist u v ≤ ancillaUnitaryDiamondDist u v := by
  rw [ancillaUnitaryDiamondDist_eq_unitaryDiamondDist]
  exact unitaryProjDist_le_unitaryDiamondDist u v
theorem ancillaUnitaryDiamondDist_le_two_mul_unitaryProjDist (u v : Fin d → ℝ) :
    ancillaUnitaryDiamondDist u v ≤ 2 * unitaryProjDist u v := by
  rw [ancillaUnitaryDiamondDist_eq_unitaryDiamondDist]
  exact unitaryDiamondDist_le_two_mul_unitaryProjDist u v

/-- Exact variational equality between `channelDiamondNorm` of a difference of diagonal unitary
channels and the ancilla-stabilized pure-state supremum `ancillaUnitaryDiamondDist`. -/
theorem channelDiamondNorm_diagonalUnitary_sub_eq_ancillaUnitaryDiamondDist (u v : Fin d → ℝ) :
    channelDiamondNorm (QuantumInformation.krausConjLinearMap (diagonalUnitaryMatrix u) -
        QuantumInformation.krausConjLinearMap (diagonalUnitaryMatrix v)) =
      ancillaUnitaryDiamondDist u v := by
  let Φ := QuantumInformation.krausConjLinearMap (diagonalUnitaryMatrix u) -
    QuantumInformation.krausConjLinearMap (diagonalUnitaryMatrix v)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hΦ : Φ = 0 := by ext X i; exact Fin.elim0 i
    have hEmpty : IsEmpty (PureState (0 * 0)) := ⟨fun ψ ↦ by
      have h1 := ψ.2.norm_eq_one; have h0 : ψ.1 = 0 := by ext i; exact Fin.elim0 i
      rw [h0, norm_zero] at h1; linarith⟩
    simp [Φ, hΦ, channelDiamondNorm_zero, ancillaUnitaryDiamondDist_def]
  · have : Nonempty (PureState (d * d)) :=
      ⟨⟨EuclideanSpace.single (finProdFinEquiv (⟨0, hd⟩, ⟨0, hd⟩)) 1,
        by simp [isPureStateVec_iff]⟩⟩
    refine le_antisymm ?_ (ciSup_le fun Ψ ↦ by
      rw [← traceNorm_blockLift_diagonalUnitary_sub_pure u v Ψ.2]
      exact traceNorm_blockLift_le_channelDiamondNorm Φ
        (traceNorm_submatrix_pureStateMatrix Ψ.2).le)
    rw [channelDiamondNorm_def]
    refine csSup_le ⟨0, 0, by simp, by
      change 0 = (blockLiftLin (Fin d) Φ 0).traceNorm; simp⟩ ?_
    rintro r ⟨X, hX, rfl⟩; rw [ancillaUnitaryDiamondDist_eq_unitaryDiamondDist]
    exact (traceNorm_blockLift_diagonalUnitary_sub_le u v X).trans
      (mul_le_of_le_one_right (unitaryDiamondDist_nonneg u v) hX)

/-- Exact variational equality between `channelDiamondNorm` of a difference of diagonal unitary
channels and the single-system pure-state supremum `unitaryDiamondDist`. -/
theorem channelDiamondNorm_diagonalUnitary_sub_eq_unitaryDiamondDist (u v : Fin d → ℝ) :
    channelDiamondNorm (QuantumInformation.krausConjLinearMap (diagonalUnitaryMatrix u) -
        QuantumInformation.krausConjLinearMap (diagonalUnitaryMatrix v)) =
      unitaryDiamondDist u v := by
  rw [channelDiamondNorm_diagonalUnitary_sub_eq_ancillaUnitaryDiamondDist,
    ancillaUnitaryDiamondDist_eq_unitaryDiamondDist]

/-- Metric distance in `QuantumChannelSpace d` between diagonal unitary channels equals
`unitaryDiamondDist`. -/
theorem dist_unitaryChannelOfMatrix_diagonalUnitaryGroup (u v : Fin d → ℝ) :
    dist (unitaryChannelOfMatrix (diagonalUnitaryGroup u))
        (unitaryChannelOfMatrix (diagonalUnitaryGroup v)) = unitaryDiamondDist u v := by
  rw [QuantumChannelSpace.dist_eq, unitaryChannelOfMatrix_coe, unitaryChannelOfMatrix_coe,
    diagonalUnitaryGroup_coe, diagonalUnitaryGroup_coe,
    channelDiamondNorm_diagonalUnitary_sub_eq_unitaryDiamondDist]
@[simp] theorem unitaryDiamondDist_self (u : Fin d → ℝ) : unitaryDiamondDist u u = 0 := by
  rw [← dist_unitaryChannelOfMatrix_diagonalUnitaryGroup, dist_self]
theorem unitaryDiamondDist_triangle (u v w : Fin d → ℝ) :
    unitaryDiamondDist u w ≤ unitaryDiamondDist u v + unitaryDiamondDist v w := by
  simp only [← dist_unitaryChannelOfMatrix_diagonalUnitaryGroup]; exact dist_triangle _ _ _

/-- Lower comparison bound between projective distance and `channelDiamondNorm`. -/
theorem unitaryProjDist_le_channelDiamondNorm (u v : Fin d → ℝ) :
    unitaryProjDist u v ≤ channelDiamondNorm
      (QuantumInformation.krausConjLinearMap (diagonalUnitaryMatrix u) -
        QuantumInformation.krausConjLinearMap (diagonalUnitaryMatrix v)) := by
  rw [channelDiamondNorm_diagonalUnitary_sub_eq_unitaryDiamondDist]
  exact unitaryProjDist_le_unitaryDiamondDist u v
/-- Upper comparison bound between `channelDiamondNorm` and projective distance. -/
theorem channelDiamondNorm_le_two_mul_unitaryProjDist (u v : Fin d → ℝ) :
    channelDiamondNorm (QuantumInformation.krausConjLinearMap (diagonalUnitaryMatrix u) -
        QuantumInformation.krausConjLinearMap (diagonalUnitaryMatrix v)) ≤
      2 * unitaryProjDist u v := by
  rw [channelDiamondNorm_diagonalUnitary_sub_eq_unitaryDiamondDist]
  exact unitaryDiamondDist_le_two_mul_unitaryProjDist u v

end AncillaDiamondDistance

/-! ### 5. Canonical Diagonal Channel Flow, Exit Time, Packing Number, and Recurrence -/

section UnitaryChannelsAndRecurrence

variable {d : ℕ}

private lemma traceNorm_blockLift_le_of_isQuantumChannel
    {Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hΦ : QuantumInformation.IsQuantumChannel Φ)
    (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (QuantumInformation.blockLift (Fin d) Φ X).traceNorm ≤ X.traceNorm := by
  let Ψ := blockLiftLin (Fin d) Φ
  have hpos : Matrix.IsPositiveLinearMap Ψ := fun A hA ↦
    (QuantumInformation.isCPMap_iff.mp hΦ.isCPMap) d A hA
  have htp : Matrix.IsTracePreservingLinearMap Ψ := fun M ↦ by
    change (QuantumInformation.blockLift (Fin d) Φ M).trace = M.trace
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
      QuantumInformation.blockLift_apply]
    exact Finset.sum_congr rfl fun c _ ↦ hΦ.trace_eq (Matrix.of fun i j ↦ M (c, i) (c, j))
  rw [traceNorm_eq_schattenNorm_one, traceNorm_eq_schattenNorm_one]
  exact hpos.schattenNorm_one_map_le_of_isTracePreserving htp X

/-- Unitary channel time evolution `Φ₀ ↦ 𝐔_t ∘ Φ₀` on `QuantumChannelSpace d` generated by a
diagonal Hamiltonian with eigenvalues `lam : Fin d → ℝ`. -/
noncomputable def diagonalChannelFlow (lam : Fin d → ℝ) (t : ℝ) (Φ₀ : QuantumChannelSpace d) :
    QuantumChannelSpace d :=
  QuantumChannelSpace.comp (unitaryChannelOfMatrix (diagonalUnitaryGroup fun k ↦ lam k * t)) Φ₀
theorem diagonalChannelFlow_def (lam : Fin d → ℝ) (t : ℝ) (Φ₀ : QuantumChannelSpace d) :
    diagonalChannelFlow lam t Φ₀ = QuantumChannelSpace.comp
      (unitaryChannelOfMatrix (diagonalUnitaryGroup fun k ↦ lam k * t)) Φ₀ := by rfl
@[simp, grind =] theorem diagonalChannelFlow_coe (lam : Fin d → ℝ) (t : ℝ)
    (Φ₀ : QuantumChannelSpace d) : (diagonalChannelFlow lam t Φ₀).1 =
      (unitaryChannelOfMatrix (diagonalUnitaryGroup fun k ↦ lam k * t)).1.comp Φ₀.1 := by rfl
@[simp] theorem diagonalChannelFlow_zero (lam : Fin d → ℝ) (Φ₀ : QuantumChannelSpace d) :
    diagonalChannelFlow lam 0 Φ₀ = Φ₀ := by
  apply Subtype.ext
  rw [diagonalChannelFlow_coe, show (fun k : Fin d ↦ lam k * (0 : ℝ)) = 0 by ext k; simp,
    diagonalUnitaryGroup_zero, unitaryChannelOfMatrix_one, idQuantumChannel_coe, LinearMap.id_comp]
theorem diagonalChannelFlow_add (lam : Fin d → ℝ) (s t : ℝ) (Φ₀ : QuantumChannelSpace d) :
    diagonalChannelFlow lam (s + t) Φ₀ =
      diagonalChannelFlow lam s (diagonalChannelFlow lam t Φ₀) := by
  apply Subtype.ext
  rw [diagonalChannelFlow_coe, diagonalChannelFlow_coe, diagonalChannelFlow_coe,
    show (fun k : Fin d ↦ lam k * (s + t)) =
      (fun k : Fin d ↦ lam k * s) + (fun k : Fin d ↦ lam k * t) by ext k; simp [mul_add],
    diagonalUnitaryGroup_add, unitaryChannelOfMatrix_mul_coe, LinearMap.comp_assoc]
@[simp] theorem diagonalChannelFlow_idQuantumChannel (lam : Fin d → ℝ) (t : ℝ) :
    diagonalChannelFlow lam t (idQuantumChannel d) =
      unitaryChannelOfMatrix (diagonalUnitaryGroup fun k ↦ lam k * t) := by
  apply Subtype.ext; rw [diagonalChannelFlow_coe, idQuantumChannel_coe, LinearMap.comp_id]

/-- The invariant torus of diagonal unitary quantum channels inside `QuantumChannelSpace d`. -/
noncomputable def diagonalUnitarySubspace (d : ℕ) : Set (QuantumChannelSpace d) :=
  Set.range fun u : Fin d → ℝ ↦ unitaryChannelOfMatrix (diagonalUnitaryGroup u)
theorem diagonalUnitarySubspace_def (d : ℕ) :
    diagonalUnitarySubspace d =
      Set.range fun u : Fin d → ℝ ↦ unitaryChannelOfMatrix (diagonalUnitaryGroup u) := by rfl
@[simp, grind =] theorem mem_diagonalUnitarySubspace {Φ : QuantumChannelSpace d} :
    Φ ∈ diagonalUnitarySubspace d ↔
      ∃ u : Fin d → ℝ, unitaryChannelOfMatrix (diagonalUnitaryGroup u) = Φ := by rfl
theorem idQuantumChannel_mem_diagonalUnitarySubspace (d : ℕ) :
    idQuantumChannel d ∈ diagonalUnitarySubspace d :=
  ⟨0, by dsimp only; rw [diagonalUnitaryGroup_zero, unitaryChannelOfMatrix_one]⟩
theorem diagonalChannelFlow_mem_diagonalUnitarySubspace (lam : Fin d → ℝ) (t : ℝ)
    {Φ₀ : QuantumChannelSpace d} (hΦ₀ : Φ₀ ∈ diagonalUnitarySubspace d) :
    diagonalChannelFlow lam t Φ₀ ∈ diagonalUnitarySubspace d := by
  rcases hΦ₀ with ⟨u, rfl⟩; refine ⟨(fun k ↦ lam k * t) + u, ?_⟩; apply Subtype.ext; dsimp only
  rw [diagonalUnitaryGroup_add, unitaryChannelOfMatrix_mul_coe, diagonalChannelFlow_coe]

/-- `diagonalChannelFlow lam` is an isometric flow on `QuantumChannelSpace d`. -/
theorem isIsometricFlow_diagonalChannelFlow (lam : Fin d → ℝ) :
    IsIsometricFlow (diagonalChannelFlow lam) where
  map_zero Φ₀ := diagonalChannelFlow_zero lam Φ₀
  map_add s t Φ₀ := diagonalChannelFlow_add lam s t Φ₀
  isometry t Φ Ψ := dist_unitaryChannelOfMatrix_comp_left
    (diagonalUnitaryGroup fun k ↦ lam k * t) Φ Ψ

/-- The map `t ↦ diagonalChannelFlow lam t Φ₀` is continuous on `QuantumChannelSpace d`. -/
theorem continuous_diagonalChannelFlow (lam : Fin d → ℝ) (Φ₀ : QuantumChannelSpace d) :
    Continuous fun t ↦ diagonalChannelFlow lam t Φ₀ := by
  rw [Metric.continuous_iff]; intro t ε hε
  let L : ℝ := ⨆ k : Fin d, |lam k|
  have hL_nn : 0 ≤ L := ciSup_fin_nonneg fun _ ↦ abs_nonneg _
  refine ⟨ε / (2 * (L + 1)), by positivity, fun s hs ↦ ?_⟩; rw [Real.dist_eq] at hs
  have hdist_le : dist (diagonalChannelFlow lam s Φ₀) (diagonalChannelFlow lam t Φ₀) ≤
      2 * L * |s - t| := by
    let Us := unitaryChannelOfMatrix (diagonalUnitaryGroup fun k ↦ lam k * s)
    let Ut := unitaryChannelOfMatrix (diagonalUnitaryGroup fun k ↦ lam k * t)
    have hcomp : dist (diagonalChannelFlow lam s Φ₀) (diagonalChannelFlow lam t Φ₀) ≤
        unitaryDiamondDist (fun k ↦ lam k * s) (fun k ↦ lam k * t) := by
      rw [QuantumChannelSpace.dist_eq,
        show (diagonalChannelFlow lam s Φ₀).1 - (diagonalChannelFlow lam t Φ₀).1 =
          (Us.1 - Ut.1).comp Φ₀.1 by
          ext X i j; simp [diagonalChannelFlow_coe, Us, Ut, LinearMap.sub_apply,
            LinearMap.comp_apply], channelDiamondNorm_def]
      refine csSup_le ⟨0, 0, by simp, by
        change 0 = (blockLiftLin (Fin d) ((Us.1 - Ut.1).comp Φ₀.1) 0).traceNorm; simp⟩ ?_
      rintro r ⟨X, hX, rfl⟩; rw [QuantumInformation.blockLift_comp]
      exact (traceNorm_blockLift_diagonalUnitary_sub_le (fun k ↦ lam k * s)
        (fun k ↦ lam k * t) _).trans (mul_le_of_le_one_right (unitaryDiamondDist_nonneg _ _)
          ((traceNorm_blockLift_le_of_isQuantumChannel Φ₀.2 X).trans hX))
    have hproj : unitaryProjDist (fun k ↦ lam k * s) (fun k ↦ lam k * t) ≤ L * |s - t| := by
      refine (unitaryProjDist_le _ _ 0).trans
        (ciSup_fin_le (mul_nonneg hL_nn (abs_nonneg _)) fun k ↦ ?_)
      rw [add_zero]; refine (norm_exp_I_sub_exp_I_le_abs _ _).trans ?_
      rw [show lam k * s - lam k * t = lam k * (s - t) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (le_ciSup_fin (fun k ↦ |lam k|) k) (abs_nonneg _)
    exact hcomp.trans ((unitaryDiamondDist_le_two_mul_unitaryProjDist _ _).trans (by linarith))
  refine hdist_le.trans_lt ?_
  calc 2 * L * |s - t| ≤ 2 * (L + 1) * |s - t| := by gcongr; linarith
    _ < 2 * (L + 1) * (ε / (2 * (L + 1))) := by gcongr
    _ = ε := by field_simp

private lemma diagonalChannelFlow_exit_witness (lam : Fin d → ℝ) {k_min k_max : Fin d}
    (hgap : lam k_min < lam k_max) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    let t₀ := 2 * Real.arcsin (ε / 2) / (lam k_max - lam k_min)
    0 < t₀ ∧ ε ≤ dist (idQuantumChannel d) (diagonalChannelFlow lam t₀ (idQuantumChannel d)) ∧
      t₀ < Real.pi * ε / (lam k_max - lam k_min) := by
  intro t₀
  have hgap_pos : 0 < lam k_max - lam k_min := sub_pos.mpr hgap
  have hhalf_pos : 0 < ε / 2 := half_pos hε
  have hhalf_le : ε / 2 ≤ 1 := by linarith
  have harcsin_pos : 0 < Real.arcsin (ε / 2) := by
    rw [← Real.arcsin_zero]; exact Real.arcsin_lt_arcsin (by norm_num) hhalf_pos hhalf_le
  have hne : k_min ≠ k_max := fun h ↦ hgap.ne (congrArg lam h)
  have hsin_eq : Real.sin (Real.arcsin (ε / 2)) = ε / 2 := Real.sin_arcsin (by linarith) hhalf_le
  have hdist : ε ≤ dist (idQuantumChannel d) (diagonalChannelFlow lam t₀ (idQuantumChannel d)) := by
    rw [diagonalChannelFlow_idQuantumChannel,
      show idQuantumChannel d = unitaryChannelOfMatrix (diagonalUnitaryGroup (0 : Fin d → ℝ)) by
        rw [diagonalUnitaryGroup_zero, unitaryChannelOfMatrix_one],
      dist_unitaryChannelOfMatrix_diagonalUnitaryGroup, unitaryDiamondDist_comm]
    have hlow := unitaryDiamondDist_le (fun k ↦ lam k * t₀) (0 : Fin d → ℝ)
      (twoSuperposPureState hne)
    have hcalc : 2 * pureTraceDist (unitaryPhaseAct (fun k ↦ lam k * t₀)
        (twoSuperposVec k_min k_max))
        (unitaryPhaseAct (0 : Fin d → ℝ) (twoSuperposVec k_min k_max)) = ε := by
      rw [two_mul_pureTraceDist_unitaryPhaseAct_twoSuperpos _ _ hne]
      simp only [Pi.zero_apply, sub_zero, zero_add]
      rw [norm_exp_I_sub_exp_I, show (lam k_max * t₀ - lam k_min * t₀) / 2 = Real.arcsin (ε / 2)
        by dsimp only [t₀]; field_simp [hgap_pos.ne'], hsin_eq, abs_of_pos hhalf_pos]; ring
    dsimp only [twoSuperposPureState] at hlow; linarith
  have harcsin_jordan : Real.arcsin (ε / 2) ≤ (Real.pi / 2) * (ε / 2) := by
    have hjordan := Real.mul_le_sin harcsin_pos.le (Real.arcsin_le_pi_div_two _)
    rw [hsin_eq] at hjordan
    calc Real.arcsin (ε / 2) = (Real.pi / 2) * (2 / Real.pi * Real.arcsin (ε / 2)) := by
          field_simp [Real.pi_pos.ne']
      _ ≤ (Real.pi / 2) * (ε / 2) := mul_le_mul_of_nonneg_left hjordan (half_pos Real.pi_pos).le
  have hhalf_pi := mul_lt_mul_of_pos_right (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi) hε
  exact ⟨by positivity, hdist, div_lt_div_of_pos_right (by linarith) hgap_pos⟩

/-- Finiteness of the exit time for `diagonalChannelFlow` when `lam k_min < lam k_max` and
`0 < ε ≤ 2`. -/
theorem hasFiniteExitTime_diagonalChannelFlow (lam : Fin d → ℝ) {k_min k_max : Fin d}
    (hgap : lam k_min < lam k_max) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    HasFiniteExitTime (fun t ↦ diagonalChannelFlow lam t (idQuantumChannel d))
      (idQuantumChannel d) ε := by
  rcases diagonalChannelFlow_exit_witness lam hgap hε hε2 with ⟨ht₀_pos, hdist, _⟩
  exact ⟨_, ht₀_pos, hdist⟩
/-- Non-strict exit-time upper bound `exitTime ≤ π * ε / (lam k_max - lam k_min)`. -/
theorem exitTime_diagonalChannelFlow_le (lam : Fin d → ℝ) {k_min k_max : Fin d}
    (hgap : lam k_min < lam k_max) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    exitTime (fun t ↦ diagonalChannelFlow lam t (idQuantumChannel d)) (idQuantumChannel d) ε ≤
      Real.pi * ε / (lam k_max - lam k_min) := by
  rcases diagonalChannelFlow_exit_witness lam hgap hε hε2 with ⟨ht₀_pos, hdist, ht₀_lt⟩
  exact (exitTime_le_of_mem ht₀_pos hdist).trans ht₀_lt.le
/-- Strict exit-time upper bound `exitTime < π * ε / (lam k_max - lam k_min)`. -/
theorem exitTime_diagonalChannelFlow_lt (lam : Fin d → ℝ) {k_min k_max : Fin d}
    (hgap : lam k_min < lam k_max) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    exitTime (fun t ↦ diagonalChannelFlow lam t (idQuantumChannel d)) (idQuantumChannel d) ε <
      Real.pi * ε / (lam k_max - lam k_min) := by
  rcases diagonalChannelFlow_exit_witness lam hgap hε hε2 with ⟨ht₀_pos, hdist, ht₀_lt⟩
  exact (exitTime_le_of_mem ht₀_pos hdist).trans_lt ht₀_lt

/-- Torus discretization map assigning to `u : Fin d → ℝ` the `(d - 1)`-tuple of bins
`⌊m * fract ((u_{j+1} - u_0) / (2π))⌋₊ ∈ Fin m`. -/
noncomputable def phaseBinMap (d m : ℕ) (hm : 0 < m) (u : Fin d → ℝ) : Fin (d - 1) → Fin m :=
  fun j ↦
    have _hj : j.1 < d - 1 := j.2
    let x : ℝ := (u ⟨j.1 + 1, by omega⟩ - u ⟨0, by omega⟩) / (2 * Real.pi)
    ⟨⌊(m : ℝ) * Int.fract x⌋₊, by
      rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg m) (Int.fract_nonneg x))]
      simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) (Nat.cast_pos.mpr hm)⟩

/-- Phase vectors `u, v : Fin d → ℝ` (`0 < d`) in the same `phaseBinMap` cell satisfy
`unitaryProjDist u v < 2 * π / m`. -/
theorem unitaryProjDist_lt_of_phaseBinMap_eq {d m : ℕ} (hm : 0 < m) (hd : 0 < d)
    {u v : Fin d → ℝ} (hbin : phaseBinMap d m hm u = phaseBinMap d m hm v) :
    unitaryProjDist u v < 2 * Real.pi / (m : ℝ) := by
  let k₀ : Fin d := ⟨0, hd⟩
  let φ : ℝ := u k₀ - v k₀
  let f : Fin d → ℝ := fun k ↦
    ‖Complex.exp (Complex.I * (u k : ℂ)) - Complex.exp (Complex.I * ((v k + φ : ℝ) : ℂ))‖
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpoint : ∀ k : Fin d, f k < 2 * Real.pi / (m : ℝ) := fun k ↦ by
    dsimp only [f]
    by_cases hk0 : k.1 = 0
    · rw [(Fin.ext hk0 : k = k₀), show v k₀ + φ = u k₀ by simp [φ], sub_self, norm_zero]
      exact div_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos
    · let j : Fin (d - 1) := ⟨k.1 - 1, by omega⟩
      let pU : ℝ := (u k - u k₀) / (2 * Real.pi)
      let pV : ℝ := (v k - v k₀) / (2 * Real.pi)
      have hfloor_eq : ⌊(m : ℝ) * Int.fract pU⌋₊ = ⌊(m : ℝ) * Int.fract pV⌋₊ := by
        have hj1 : (⟨j.1 + 1, by omega⟩ : Fin d) = k := Fin.ext (by simp [j]; omega)
        simpa [phaseBinMap, hj1, k₀, pU, pV] using congrArg Fin.val (congrFun hbin j)
      have hU_lo := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (Int.fract_nonneg pU))
      have hU_hi := Nat.lt_floor_add_one ((m : ℝ) * Int.fract pU)
      have hV_lo := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (Int.fract_nonneg pV))
      have hV_hi := Nat.lt_floor_add_one ((m : ℝ) * Int.fract pV)
      have hfract_lt : |Int.fract pU - Int.fract pV| < 1 / (m : ℝ) := by
        have hm_lt : |(m : ℝ) * (Int.fract pU - Int.fract pV)| < 1 := by
          rw [mul_sub, abs_sub_lt_iff]; rw [hfloor_eq] at hU_lo hU_hi
          exact ⟨by linarith, by linarith⟩
        rw [abs_mul, abs_of_pos hm_pos] at hm_lt; exact (lt_div_iff₀' hm_pos).mpr hm_lt
      let z : ℤ := ⌊pU⌋ - ⌊pV⌋; let δ : ℝ := Int.fract pU - Int.fract pV
      have hphase_diff : u k - (v k + φ) = 2 * Real.pi * (z : ℝ) + 2 * Real.pi * δ := by
        have hp_diff : pU - pV = (z : ℝ) + δ := by
          have h1 := Int.floor_add_fract pU; have h2 := Int.floor_add_fract pV
          simp only [z, δ, Int.cast_sub]; linarith
        rw [show u k - (v k + φ) = (u k - u k₀) - (v k - v k₀) by simp [φ]; ring,
          show (u k - u k₀) - (v k - v k₀) = 2 * Real.pi * (pU - pV) by
            simp only [pU, pV]; field_simp [Real.pi_pos.ne'], hp_diff]; ring
      have hexp_per : Complex.exp (Complex.I * ((2 * Real.pi * (z : ℝ) : ℝ) : ℂ)) = 1 := by
        rw [show Complex.I * ((2 * Real.pi * (z : ℝ) : ℝ) : ℂ) =
          (z : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
      rw [show Complex.exp (Complex.I * (u k : ℂ)) - Complex.exp (Complex.I * ((v k + φ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((v k + φ : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((u k - (v k + φ) : ℝ) : ℂ)) - 1) by
          rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring,
        norm_mul, norm_exp_I_ofReal, one_mul, hphase_diff, Complex.ofReal_add, mul_add,
        Complex.exp_add, hexp_per, one_mul]
      have hle_abs : ‖Complex.exp (Complex.I * ((2 * Real.pi * δ : ℝ) : ℂ)) - 1‖ ≤
          |2 * Real.pi * δ| := by
        rw [show (1 : ℂ) = Complex.exp (Complex.I * (0 : ℂ)) by simp]
        simpa using norm_exp_I_sub_exp_I_le_abs (2 * Real.pi * δ) 0
      refine hle_abs.trans_lt ?_; rw [abs_mul, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
      simpa [div_eq_mul_inv] using
        mul_lt_mul_of_pos_left hfract_lt (mul_pos (by norm_num) Real.pi_pos)
  have : Nonempty (Fin d) := ⟨k₀⟩
  rcases Finset.exists_max_image Finset.univ f Finset.univ_nonempty with ⟨k_max, _, hk_max⟩
  exact (unitaryProjDist_le u v φ).trans_lt
    ((ciSup_le fun k ↦ hk_max k (Finset.mem_univ k)).trans_lt (hpoint k_max))

private noncomputable def chooseDiagPhase {d : ℕ} (Φ : QuantumChannelSpace d) : Fin d → ℝ :=
  @dite _ (Φ ∈ diagonalUnitarySubspace d) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)
private lemma unitaryChannelOfMatrix_chooseDiagPhase {d : ℕ} {Φ : QuantumChannelSpace d}
    (hΦ : Φ ∈ diagonalUnitarySubspace d) :
    unitaryChannelOfMatrix (diagonalUnitaryGroup (chooseDiagPhase Φ)) = Φ := by
  dsimp only [chooseDiagPhase]; split_ifs; exact Classical.choose_spec hΦ
private lemma diagonalUnitarySubspace_dist_lt_of_phaseBinMap_eq (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    {Φ Ψ : QuantumChannelSpace d}
    (hΦ : Φ ∈ diagonalUnitarySubspace d) (hΨ : Ψ ∈ diagonalUnitarySubspace d)
    (hbin : phaseBinMap d ⌈4 * Real.pi / ε⌉₊ (Nat.ceil_pos.mpr (by positivity))
        (chooseDiagPhase Φ) =
      phaseBinMap d ⌈4 * Real.pi / ε⌉₊ (Nat.ceil_pos.mpr (by positivity))
        (chooseDiagPhase Ψ)) : dist Φ Ψ < ε := by
  let m : ℕ := ⌈4 * Real.pi / ε⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  rw [← unitaryChannelOfMatrix_chooseDiagPhase hΦ, ← unitaryChannelOfMatrix_chooseDiagPhase hΨ,
    dist_unitaryChannelOfMatrix_diagonalUnitaryGroup]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hEmpty : IsEmpty (PureState 0) := ⟨fun ψ ↦ by
      have h1 := ψ.2.norm_eq_one; rw [Subsingleton.elim ψ.1 0, norm_zero] at h1; linarith⟩
    simpa [unitaryDiamondDist_def] using hε
  · have hproj := unitaryProjDist_lt_of_phaseBinMap_eq hm hd hbin
    have h2pi_le : 2 * Real.pi / (m : ℝ) ≤ ε / 2 := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hm) (by norm_num)]
      linarith [(div_le_iff₀ hε).mp (Nat.le_ceil (4 * Real.pi / ε))]
    exact (unitaryDiamondDist_le_two_mul_unitaryProjDist _ _).trans_lt (by linarith)

/-- Boundedness of the packing-cardinality set for `diagonalUnitarySubspace d`. -/
theorem bddAbove_packingCardSet_diagonalUnitarySubspace (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    BddAbove (packingCardSet (diagonalUnitarySubspace d) ε) :=
  bddAbove_packingCardSet_of_partition
    (f := fun Φ : QuantumChannelSpace d ↦
      phaseBinMap d ⌈4 * Real.pi / ε⌉₊ (Nat.ceil_pos.mpr (by positivity)) (chooseDiagPhase Φ))
    fun _ hΦ _ hΨ hbin ↦ diagonalUnitarySubspace_dist_lt_of_phaseBinMap_eq d hε hΦ hΨ hbin

/-- Ceiling packing-number upper bound `packingNumber ≤ ⌈4 * π / ε⌉₊ ^ (d - 1)`. -/
theorem packingNumber_diagonalUnitarySubspace_le_ceil (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    packingNumber (diagonalUnitarySubspace d) ε ≤ ⌈4 * Real.pi / ε⌉₊ ^ (d - 1) := by
  simpa [Fintype.card_fun, Fintype.card_fin] using packingNumber_le_of_partition
    (S := diagonalUnitarySubspace d) (ε := ε) (f := fun Φ : QuantumChannelSpace d ↦
      phaseBinMap d ⌈4 * Real.pi / ε⌉₊ (Nat.ceil_pos.mpr (by positivity)) (chooseDiagPhase Φ))
    fun _ hΦ _ hΨ hbin ↦ diagonalUnitarySubspace_dist_lt_of_phaseBinMap_eq d hε hΦ hΨ hbin

/-- Non-strict packing-number bound `(packingNumber : ℝ) ≤ (4 * π / ε + 1) ^ (d - 1)`. -/
theorem packingNumber_diagonalUnitarySubspace_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (packingNumber (diagonalUnitarySubspace d) ε : ℝ) ≤ (4 * Real.pi / ε + 1) ^ (d - 1) :=
  (by exact_mod_cast packingNumber_diagonalUnitarySubspace_le_ceil d hε :
    (packingNumber (diagonalUnitarySubspace d) ε : ℝ) ≤ (⌈4 * Real.pi / ε⌉₊ : ℝ) ^ (d - 1)).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.ceil_lt_add_one (by positivity)).le (d - 1))

/-- Strict packing-number bound for `2 ≤ d`: `(packingNumber : ℝ) < (4 * π / ε + 1) ^ (d - 1)`. -/
theorem packingNumber_diagonalUnitarySubspace_lt {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    (packingNumber (diagonalUnitarySubspace d) ε : ℝ) < (4 * Real.pi / ε + 1) ^ (d - 1) :=
  (by exact_mod_cast packingNumber_diagonalUnitarySubspace_le_ceil d hε :
    (packingNumber (diagonalUnitarySubspace d) ε : ℝ) ≤ (⌈4 * Real.pi / ε⌉₊ : ℝ) ^ (d - 1)).trans_lt
    (pow_lt_pow_left₀ (Nat.ceil_lt_add_one (by positivity)) (Nat.cast_nonneg _) (by omega))

/-- Non-strict recurrence-time bound for diagonal unitary channel evolution on
`QuantumChannelSpace d`: `recTime ≤ exitTime * (4 * π / ε + 1) ^ (d - 1)`. -/
theorem unitary_recTime_le (lam : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    recTime (fun t ↦ diagonalChannelFlow lam t (idQuantumChannel d)) (idQuantumChannel d) ε ≤
      exitTime (fun t ↦ diagonalChannelFlow lam t (idQuantumChannel d)) (idQuantumChannel d) ε *
        (4 * Real.pi / ε + 1) ^ (d - 1) :=
  (recTime_le_exitTime_mul_packingNumber (isIsometricFlow_diagonalChannelFlow lam)
    (fun t ↦ diagonalChannelFlow_mem_diagonalUnitarySubspace lam t
      (idQuantumChannel_mem_diagonalUnitarySubspace d))
    (continuous_diagonalChannelFlow lam (idQuantumChannel d)) hε
    (bddAbove_packingCardSet_diagonalUnitarySubspace d hε)).trans
    (mul_le_mul_of_nonneg_left (packingNumber_diagonalUnitarySubspace_le d hε)
      (exitTime_nonneg _ _ _))

/-- Strict recurrence-time bound in terms of exit time for diagonal unitary channel evolution on
`QuantumChannelSpace d` when `lam k_min < lam k_max` and `0 < ε ≤ 2`. -/
theorem unitary_recTime_lt (lam : Fin d → ℝ) {k_min k_max : Fin d}
    (hgap : lam k_min < lam k_max) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    recTime (fun t ↦ diagonalChannelFlow lam t (idQuantumChannel d)) (idQuantumChannel d) ε <
      exitTime (fun t ↦ diagonalChannelFlow lam t (idQuantumChannel d)) (idQuantumChannel d) ε *
        (4 * Real.pi / ε + 1) ^ (d - 1) := by
  have hk_ne : k_min.1 ≠ k_max.1 := Fin.val_ne_of_ne fun h ↦ hgap.ne (congrArg lam h)
  have hd : 2 ≤ d := by have := k_min.2; have := k_max.2; omega
  exact (recTime_le_exitTime_mul_packingNumber (isIsometricFlow_diagonalChannelFlow lam)
    (fun t ↦ diagonalChannelFlow_mem_diagonalUnitarySubspace lam t
      (idQuantumChannel_mem_diagonalUnitarySubspace d))
    (continuous_diagonalChannelFlow lam (idQuantumChannel d)) hε
    (bddAbove_packingCardSet_diagonalUnitarySubspace d hε)).trans_lt
    (mul_lt_mul_of_pos_left (packingNumber_diagonalUnitarySubspace_lt hd hε)
      (exitTime_pos (continuous_diagonalChannelFlow lam (idQuantumChannel d))
        (diagonalChannelFlow_zero lam (idQuantumChannel d)) hε
        (hasFiniteExitTime_diagonalChannelFlow lam hgap hε hε2)))

/-- Spectral-gap recurrence-time bound for diagonal unitary channel evolution on
`QuantumChannelSpace d`: `recTime < (π * ε / (lam k_max - lam k_min)) * (4 * π / ε + 1)^(d-1)`. -/
theorem unitary_recTime_lt_of_eigenvalue_gap (lam : Fin d → ℝ) {k_min k_max : Fin d}
    (hgap : lam k_min < lam k_max) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    recTime (fun t ↦ diagonalChannelFlow lam t (idQuantumChannel d)) (idQuantumChannel d) ε <
      (Real.pi * ε / (lam k_max - lam k_min)) * (4 * Real.pi / ε + 1) ^ (d - 1) :=
  (unitary_recTime_lt lam hgap hε hε2).trans_le
    (mul_le_mul_of_nonneg_right (exitTime_diagonalChannelFlow_le lam hgap hε hε2) (by positivity))

end UnitaryChannelsAndRecurrence

end Papers.arxiv_2601_10409

end
