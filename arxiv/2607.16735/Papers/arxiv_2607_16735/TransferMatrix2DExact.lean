module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Papers.arxiv_2607_16735.JordanWignerClifford
public import Papers.arxiv_2607_16735.LatticeHamiltonians

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Exact 2D Ising Transfer Matrix and Quaternion Factorization

Exact transfer matrix $\mathcal{T} = V_2 V_1$ for the periodic 2D Ising model in field $H$,
partition trace $Z = \mathrm{Trace}[\mathcal{T}^n]$, symmetric PSD similarity and eigenvalue bounds
for $\beta J \ge 0$, quaternion/Pauli factorizations of $V_1, V_2$, and counterexamples and
similarity repair for Eqs. (209) and (234) (`arXiv:2607.16735v1`, `manuscript_v6.0.tex`).

## Source correspondence
In `manuscript_v6.0.tex` (`arXiv:2607.16735v1`):
- Section III.A (`lines 123–236`): `transfer2D`, `isingPartition_torusCouplingMatrix_eq_trace_pow`,
  `transfer2DV1`, `transfer2DV2`, `transfer2D_eq_V2_mul_V1`, `transfer2DSym`, `transfer2DMaxEig`,
  `transfer2D_pow_trace_eq_sum_eigenvalues`, `isingPartition_torusCouplingMatrix_log_bounds`,
  `singleTransferM`, `varphi2D`, `omega2D`, `singleTransferMPlus`, `singleTransferMMinus`,
  `transfer2DV1_map_eq_kron_exp`, `transfer2DV2_map_eq_prod_exp`,
  `transfer2DV2_map_eq_prod_pauli`.

## Formalization Notes
- Eqs. (209) and (234) (`lines 209, 234`): the `-` choice of $M_\pm$ fails to commute with
  $V_2$ when $H \ne 0$ and alters eigenvalues/traces; Eq. (234) also reverses $V_2 V_1$ to
  $V_1 V_2 \ne \mathcal{T}$, which remains similar to $V_2 V_1$ with identical power traces.
-/

public section
namespace Papers.arxiv_2607_16735
open ProbabilityTheory QuantumInformation Matrix Complex
open scoped Matrix BigOperators ComplexOrder

private lemma exp4_sq (x : ℝ) : Real.exp (4 * x) = Real.exp (2 * x) ^ 2 := by
  rw [← Real.exp_nat_mul]; congr 1; ring
private lemma list_smul_prod {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (c : ℂ)
    (f : Fin n → Matrix α α ℂ) : (List.ofFn fun k ↦ c • f k).prod = c ^ n • (List.ofFn f).prod := by
  induction n with | zero => simp | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, pow_succ', smul_mul_smul_comm, List.ofFn_succ,
      List.prod_cons]
private lemma map_ofReal_mul {α : Type*} [Fintype α] (A B : Matrix α α ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]
private lemma exp_isingSum {n : ℕ} (β J H : ℝ) (a b : Fin n → ℝ) :
    Real.exp (-β * (-J * ∑ i : Fin n, a i - H / 4 * ∑ i : Fin n, b i)) =
      ∏ i : Fin n, Real.exp ((β * J) * a i) * Real.exp ((β * H / 4) * b i) := by
  rw [show -β * (-J * ∑ i, a i - H / 4 * ∑ i, b i) = (β * J) * ∑ i, a i +
    (β * H / 4) * ∑ i, b i by ring, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Real.exp_sum]; exact Finset.prod_congr rfl fun i _ ↦ Real.exp_add _ _

/-! ### Exact 2D transfer matrix, factorization $T = V_2 V_1$, and spectrum -/
section ExactTransferMatrix

/-- Exact $2^n \times 2^n$ transfer matrix $\mathcal{T}$ of the periodic 2D Ising model. -/
noncomputable def transfer2D (β J H : ℝ) (n : ℕ) [NeZero n] :
    Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  Matrix.of fun σ τ ↦ Real.exp (-β * (ising2DColEnergy J H σ + ising2DRowEnergy J H σ τ))
theorem transfer2D_def (β J H : ℝ) (n : ℕ) [NeZero n] : transfer2D β J H n =
    Matrix.of fun σ τ ↦ Real.exp (-β * (ising2DColEnergy J H σ + ising2DRowEnergy J H σ τ)) := by
  rfl
theorem transfer2D_pos (β J H : ℝ) (n : ℕ) [NeZero n] (σ τ : Fin n → Bool) :
    0 < transfer2D β J H n σ τ := by rw [transfer2D_def]; exact Real.exp_pos _
/-- Product entry formula for `transfer2D`. -/
theorem transfer2D_apply (β J H : ℝ) (n : ℕ) [NeZero n] (σ τ : Fin n → Bool) :
    transfer2D β J H n σ τ = ∏ i : Fin n,
      Real.exp ((β * J) * (isingSpin (σ i) * isingSpin (σ (cyclicSucc n i)))) *
        Real.exp ((β * H / 4) * (isingSpin (σ i) + isingSpin (σ (cyclicSucc n i)))) *
        Real.exp ((β * J) * (isingSpin (σ i) * isingSpin (τ i))) *
        Real.exp ((β * H / 4) * (isingSpin (σ i) + isingSpin (τ i))) := by
  rw [transfer2D_def, Matrix.of_apply, mul_add, Real.exp_add, ising2DColEnergy_def,
    ising2DRowEnergy_def, exp_isingSum, exp_isingSum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by ring
private lemma mat_pow_apply {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ)
    (m : ℕ) : ∀ a b : α, (A ^ (m + 1)) a b = ∑ σ : Fin m → α, ∏ i : Fin (m + 1),
      A (Fin.cons (α := fun _ ↦ α) a σ i) (Fin.snoc (α := fun _ ↦ α) σ b i) := by
  induction m with | zero => intro a b; simp [pow_one, Fin.snoc_zero] | succ m ih =>
    intro a b; rw [pow_succ, Matrix.mul_apply]; simp_rw [ih a _, Finset.sum_mul,
      ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ α)) _ _ fun p ↦ ?_
    dsimp [Fin.snocEquiv]; rw [Fin.prod_univ_castSucc (n := m + 1)]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_) (by simp)
    rw [Fin.snoc_castSucc]; congr 1; exact i.cases rfl fun j ↦ by rw [Fin.cons_succ,
      show j.succ.castSucc = j.castSucc.succ from rfl, Fin.cons_succ, Fin.snoc_castSucc]
/-- Partition function as the trace of the $n$-th power of the exact transfer matrix. -/
theorem isingPartition_torusCouplingMatrix_eq_trace_pow (β J H : ℝ) (n : ℕ) [NeZero n] :
    isingPartition β (torusCouplingMatrix n J) (fun _ ↦ H) = (transfer2D β J H n ^ n).trace := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have htr : (transfer2D β J H (m + 1) ^ (m + 1)).trace =
      ∑ p : (Fin (m + 1) → Bool) × (Fin m → (Fin (m + 1) → Bool)), ∏ i : Fin (m + 1),
        transfer2D β J H (m + 1) (Fin.cons (α := fun _ ↦ _) p.1 p.2 i)
          (Fin.snoc (α := fun _ ↦ _) p.2 p.1 i) := by
    rw [Fintype.sum_prod_type, Matrix.trace]; exact Finset.sum_congr rfl fun a _ ↦ mat_pow_apply ..
  rw [isingPartition_torusCouplingMatrix, htr,
    ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin (m + 1) → Bool))]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [transfer2D_def, Matrix.of_apply, add_comm (ising2DColEnergy J H _)]
  dsimp only [Fin.consEquiv, Equiv.coe_fn_mk]; congr 4
  exact i.lastCases (by rw [show cyclicSucc (m + 1) (Fin.last m) = 0 by ext; simp,
    Fin.snoc_last, Fin.cons_zero]) fun j ↦ by
    rw [show cyclicSucc (m + 1) j.castSucc = j.succ by ext; simp, Fin.snoc_castSucc, Fin.cons_succ]
/-- Inter-row transfer matrix $V_1$. -/
noncomputable def transfer2DV1 (β J H : ℝ) (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  Matrix.of fun σ τ ↦ Real.exp (-β * ising2DRowEnergy J H σ τ)
theorem transfer2DV1_def (β J H : ℝ) (n : ℕ) :
    transfer2DV1 β J H n = Matrix.of fun σ τ ↦ Real.exp (-β * ising2DRowEnergy J H σ τ) := by rfl
theorem transfer2DV1_apply (β J H : ℝ) (n : ℕ) (σ τ : Fin n → Bool) : transfer2DV1 β J H n σ τ =
    ∏ i : Fin n, Real.exp ((β * J) * (isingSpin (σ i) * isingSpin (τ i))) *
      Real.exp ((β * H / 4) * (isingSpin (σ i) + isingSpin (τ i))) := by
  rw [transfer2DV1_def, Matrix.of_apply, ising2DRowEnergy_def, exp_isingSum]
/-- Symmetry of the inter-row transfer matrix $V_1$. -/
theorem transfer2DV1_isSymm (β J H : ℝ) (n : ℕ) : (transfer2DV1 β J H n).IsSymm := by
  ext σ τ
  simp only [Matrix.transpose_apply, transfer2DV1_def, Matrix.of_apply, ising2DRowEnergy_def]
  rw [Finset.sum_congr rfl (fun i _ ↦ mul_comm (isingSpin (τ i)) (isingSpin (σ i))),
    Finset.sum_congr rfl (fun i _ ↦ add_comm (isingSpin (τ i)) (isingSpin (σ i)))]
/-- Diagonal intra-row transfer matrix $V_2$. -/
noncomputable def transfer2DV2 (β J H : ℝ) (n : ℕ) [NeZero n] :
    Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  Matrix.diagonal fun σ ↦ Real.exp (-β * ising2DColEnergy J H σ)
theorem transfer2DV2_def (β J H : ℝ) (n : ℕ) [NeZero n] :
    transfer2DV2 β J H n = Matrix.diagonal fun σ ↦ Real.exp (-β * ising2DColEnergy J H σ) := by rfl
theorem transfer2DV2_apply (β J H : ℝ) (n : ℕ) [NeZero n] (σ τ : Fin n → Bool) :
    transfer2DV2 β J H n σ τ = if σ = τ then ∏ i : Fin n,
      Real.exp ((β * J) * (isingSpin (σ i) * isingSpin (σ (cyclicSucc n i)))) *
        Real.exp ((β * H / 4) * (isingSpin (σ i) + isingSpin (σ (cyclicSucc n i)))) else 0 := by
  rw [transfer2DV2_def, Matrix.diagonal_apply]; split_ifs
  · rw [ising2DColEnergy_def, exp_isingSum]
  · rfl
/-- Exact transfer-matrix factorization $\mathcal{T} = V_2 V_1$. -/
theorem transfer2D_eq_V2_mul_V1 (β J H : ℝ) (n : ℕ) [NeZero n] :
    transfer2D β J H n = transfer2DV2 β J H n * transfer2DV1 β J H n := by
  ext σ τ; rw [transfer2D_def, Matrix.of_apply, transfer2DV2_def, transfer2DV1_def,
    Matrix.diagonal_mul, Matrix.of_apply, mul_add, Real.exp_add]
/-- Symmetric similarity conjugate $D^{1/2} V_1 D^{1/2}$ with $D^{1/2} = V_2(\beta/2)$. -/
noncomputable def transfer2DSym (β J H : ℝ) (n : ℕ) [NeZero n] :
    Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  transfer2DV2 (β / 2) J H n * transfer2DV1 β J H n * transfer2DV2 (β / 2) J H n
theorem transfer2DSym_def (β J H : ℝ) (n : ℕ) [NeZero n] : transfer2DSym β J H n =
    transfer2DV2 (β / 2) J H n * transfer2DV1 β J H n * transfer2DV2 (β / 2) J H n := by rfl
private lemma v2_mul (β₁ β₂ J H : ℝ) (n : ℕ) [NeZero n] :
    transfer2DV2 β₁ J H n * transfer2DV2 β₂ J H n = transfer2DV2 (β₁ + β₂) J H n := by
  rw [transfer2DV2_def, transfer2DV2_def, transfer2DV2_def, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun σ ↦ by rw [← Real.exp_add]; ring_nf)
private lemma v2_zero (J H : ℝ) (n : ℕ) [NeZero n] : transfer2DV2 0 J H n = 1 := by
  rw [transfer2DV2_def, ← Matrix.diagonal_one]; simp
/-- `transfer2DSym β J H n` is real symmetric (`IsHermitian`) for all `β, J, H`. -/
theorem transfer2DSym_isHermitian (β J H : ℝ) (n : ℕ) [NeZero n] :
    (transfer2DSym β J H n).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, transfer2DSym_def, Matrix.transpose_mul,
    Matrix.transpose_mul, transfer2DV2_def, Matrix.diagonal_transpose, ← transfer2DV2_def,
    (transfer2DV1_isSymm β J H n).eq, Matrix.mul_assoc]
theorem transfer2DSym_pos (β J H : ℝ) (n : ℕ) [NeZero n] (σ τ : Fin n → Bool) :
    0 < transfer2DSym β J H n σ τ := by
  rw [transfer2DSym_def, transfer2DV2_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    transfer2DV1_def, Matrix.of_apply]; positivity
/-- Largest eigenvalue $\lambda_{\max}$ of `transfer2DSym`. -/
noncomputable def transfer2DMaxEig (β J H : ℝ) (n : ℕ) [NeZero n] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (transfer2DSym_isHermitian β J H n).eigenvalues
theorem transfer2DMaxEig_def (β J H : ℝ) (n : ℕ) [NeZero n] : transfer2DMaxEig β J H n =
    Finset.univ.sup' Finset.univ_nonempty (transfer2DSym_isHermitian β J H n).eigenvalues := by rfl
/-- Similarity relation between powers of `transfer2D` and `transfer2DSym`. -/
theorem transfer2D_pow_eq_conj_sym (β J H : ℝ) (n : ℕ) [NeZero n] (m : ℕ) :
    transfer2D β J H n ^ m =
      transfer2DV2 (β / 2) J H n * transfer2DSym β J H n ^ m * transfer2DV2 (-β / 2) J H n := by
  have h1 : transfer2DV2 (β / 2) J H n * transfer2DV2 (-β / 2) J H n = 1 := by
    rw [v2_mul, show β / 2 + -β / 2 = 0 by ring, v2_zero]
  have h2 : transfer2DV2 (-β / 2) J H n * transfer2DV2 (β / 2) J H n = 1 := by
    rw [v2_mul, show -β / 2 + β / 2 = 0 by ring, v2_zero]
  have hbase : transfer2D β J H n =
      transfer2DV2 (β / 2) J H n * transfer2DSym β J H n * transfer2DV2 (-β / 2) J H n := by
    rw [transfer2D_eq_V2_mul_V1, transfer2DSym_def, show transfer2DV2 β J H n = transfer2DV2
      (β / 2) J H n * transfer2DV2 (β / 2) J H n by rw [v2_mul, add_halves]]
    simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
  induction m with | zero => simp [h1] | succ k ih =>
    rw [pow_succ, ih, hbase]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (transfer2DV2 (-β / 2) J H n) (transfer2DV2 (β / 2) J H n), h2,
      Matrix.one_mul, ← Matrix.mul_assoc (transfer2DSym β J H n ^ k), ← pow_succ]
/-- Spectral power trace identity `(T ^ m).trace = ∑ k, λ_k ^ m`. -/
theorem transfer2D_pow_trace_eq_sum_eigenvalues (β J H : ℝ) (n : ℕ) [NeZero n] (m : ℕ) :
    (transfer2D β J H n ^ m).trace =
      ∑ k : Fin n → Bool, (transfer2DSym_isHermitian β J H n).eigenvalues k ^ m := by
  have hS := transfer2DSym_isHermitian β J H n
  rw [transfer2D_pow_eq_conj_sym, Matrix.trace_mul_cycle, v2_mul,
    show -β / 2 + β / 2 = 0 by ring, v2_zero, Matrix.one_mul]
  conv_lhs => rw [hS.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  simp [Matrix.diagonal_pow]

end ExactTransferMatrix

/-! ### Quaternion representation of $V_1$ and $V_2$ and Eq. (209)/(234) errata -/
section QuaternionRepresentation

/-- Single-site $2 \times 2$ transfer matrix $M(\phi, \psi)$ in the Pauli $Z$-basis. -/
noncomputable def singleTransferM (φ ψ : ℝ) : Matrix Bool Bool ℂ := Matrix.of fun a b ↦
  if a = b then (Real.exp (φ + bitSpin a * (ψ / 2)) : ℂ) else (Real.exp (-φ) : ℂ)
theorem singleTransferM_def (φ ψ : ℝ) : singleTransferM φ ψ = Matrix.of fun a b ↦
    if a = b then (Real.exp (φ + bitSpin a * (ψ / 2)) : ℂ) else (Real.exp (-φ) : ℂ) := by rfl
/-- Pauli basis decomposition of $M(\phi, \psi)$. -/
theorem singleTransferM_eq_pauli (φ ψ : ℝ) :
    singleTransferM φ ψ = ((Real.cosh (ψ / 2) * Real.exp φ : ℝ) : ℂ) • pauliBoolI +
      ((Real.sinh (ψ / 2) * Real.exp φ : ℝ) : ℂ) • pauliBoolZ +
      ((Real.exp (-φ) : ℝ) : ℂ) • pauliBoolX := by
  ext a b; cases a <;> cases b <;> simp only [singleTransferM_def, Matrix.of_apply, ↓reduceIte,
    Bool.false_eq_true, Bool.true_eq_false, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    pauliBoolI_false_false, pauliBoolI_false_true, pauliBoolI_true_false, pauliBoolI_true_true,
    pauliBoolZ_false_false, pauliBoolZ_false_true, pauliBoolZ_true_false, pauliBoolZ_true_true,
    pauliBoolX_false_false, pauliBoolX_false_true, pauliBoolX_true_false, pauliBoolX_true_true,
    bitSpin_false, bitSpin_true, one_mul, mul_one, mul_zero, add_zero, zero_add, mul_neg,
    neg_one_mul]
  · exact_mod_cast (by rw [← add_mul, Real.cosh_add_sinh, ← Real.exp_add, add_comm])
  · exact_mod_cast (by rw [Real.exp_add, ← Real.cosh_sub_sinh]; ring)
/-- For $\phi \ge 0$, `singleTransferM φ ψ` is positive semidefinite. -/
theorem singleTransferM_posSemidef {φ : ℝ} (hφ : 0 ≤ φ) (ψ : ℝ) :
    (singleTransferM φ ψ).PosSemidef := by
  let R : Matrix Bool Bool ℂ := Matrix.of fun i b ↦
    if i = false then (Real.exp (-φ / 2 + bitSpin b * (ψ / 4)) : ℂ) else 0
  let d : Bool → ℂ := fun b ↦
    (((Real.exp φ - Real.exp (-φ)) * Real.exp (bitSpin b * (ψ / 2)) : ℝ) : ℂ)
  have hdec : singleTransferM φ ψ = Matrix.diagonal d + Rᴴ * R := by
    ext a b; cases a <;> cases b <;> simp only [singleTransferM_def, Matrix.of_apply,
      Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_bool, R, d, bitSpin_false, bitSpin_true, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, one_mul, neg_one_mul, mul_zero, zero_add, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    · exact_mod_cast (by
        rw [sub_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        rw [show -φ / 2 + ψ / 4 + (-φ / 2 + ψ / 4) = -φ + ψ / 2 by ring]; ring)
    · exact_mod_cast (by rw [← Real.exp_add]; congr 1; ring)
    · exact_mod_cast (by rw [← Real.exp_add]; congr 1; ring)
    · exact_mod_cast (by
        rw [sub_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        rw [show -φ / 2 + -(ψ / 4) + (-φ / 2 + -(ψ / 4)) = -φ + -(ψ / 2) by ring]; ring)
  exact hdec ▸ (Matrix.PosSemidef.diagonal fun b ↦ Complex.zero_le_real.mpr <| mul_nonneg
    (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (Real.exp_pos _).le).add
    (Matrix.posSemidef_conjTranspose_mul_self R)
/-- Kronecker product representation of `transfer2DV1 β J H n` over `ℂ`. -/
theorem transfer2DV1_map_eq_kron (β J H : ℝ) (n : ℕ) :
    (transfer2DV1 β J H n).map Complex.ofReal =
      kronSiteMatrix (fun _ : Fin n ↦ singleTransferM (β * J) (-(β * H))) := by
  ext σ τ; simp only [Matrix.map_apply, transfer2DV1_apply, Complex.ofReal_prod,
    kronSiteMatrix_apply, singleTransferM_def, Matrix.of_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [← Real.exp_add]
  cases σ i <;> cases τ i <;> simp [isingSpin_false, isingSpin_true] <;> congr 2 <;> ring
/-- Conjugating `transfer2DV1` by `spinFlipOp n` flips the sign of `H` in `singleTransferM`. -/
theorem spinFlipOp_mul_transfer2DV1_map_mul_spinFlipOp (β J H : ℝ) (n : ℕ) :
    spinFlipOp n * (transfer2DV1 β J H n).map Complex.ofReal * spinFlipOp n =
      kronSiteMatrix (fun _ : Fin n ↦ singleTransferM (β * J) (β * H)) := by
  rw [transfer2DV1_map_eq_kron, spinFlipOp_eq_kronSiteMatrix, kronSiteMatrix_mul,
    kronSiteMatrix_mul]; refine congrArg kronSiteMatrix (funext fun _ ↦ ?_)
  ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, singleTransferM_def] <;> ring_nf
/-- For $0 \le \beta J$, `transfer2DSym β J H n` is positive semidefinite. -/
theorem transfer2DSym_posSemidef {β J : ℝ} (hβJ : 0 ≤ β * J) (H : ℝ) (n : ℕ) [NeZero n] :
    (transfer2DSym β J H n).PosSemidef := by
  have hv1c : ((transfer2DV1 β J H n).map Complex.ofReal).PosSemidef :=
    (transfer2DV1_map_eq_kron β J H n) ▸
      kronSiteMatrix_posSemidef fun _ ↦ singleTransferM_posSemidef hβJ (-(β * H))
  set D := (transfer2DV2 (β / 2) J H n).map Complex.ofReal
  have hDc : Dᴴ = D := by
    ext σ τ; by_cases h : σ = τ <;> simp [D, transfer2DV2_def, h, Ne.symm, -Complex.ofReal_exp]
  have hSc : ((transfer2DSym β J H n).map Complex.ofReal).PosSemidef := by
    rw [transfer2DSym_def, map_ofReal_mul, map_ofReal_mul]
    have hD : Dᴴ * ((transfer2DV1 β J H n).map Complex.ofReal) * D =
        D * (transfer2DV1 β J H n).map Complex.ofReal * D := by rw [hDc]
    exact hD ▸ hv1c.conjTranspose_mul_mul_same D
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (transfer2DSym_isHermitian β J H n)
    fun x ↦ ?_
  simpa [dotProduct, Matrix.mulVec] using
    (Complex.nonneg_iff.mp (hSc.dotProduct_mulVec_nonneg (Complex.ofReal ∘ x))).1
theorem transfer2DMaxEig_pos (β J H : ℝ) (n : ℕ) [NeZero n] : 0 < transfer2DMaxEig β J H n := by
  have htr : 0 < (transfer2D β J H n ^ 1).trace := by
    rw [pow_one, Matrix.trace]
    exact Finset.sum_pos (fun σ _ ↦ transfer2D_pos ..) Finset.univ_nonempty
  rw [transfer2D_pow_trace_eq_sum_eigenvalues β J H n 1] at htr; simp only [pow_one] at htr
  by_contra! hle
  rw [transfer2DMaxEig_def] at hle
  linarith [Finset.sum_nonpos (s := Finset.univ) fun k _ ↦
    le_trans (Finset.le_sup' _ (Finset.mem_univ k)) hle]
/-- Thermodynamic log-partition equivalence bounds for $0 \le \beta J$. -/
theorem isingPartition_torusCouplingMatrix_log_bounds {β J : ℝ} (hβJ : 0 ≤ β * J)
    (H : ℝ) (n : ℕ) [NeZero n] :
    (1 / (n : ℝ)) * Real.log (transfer2DMaxEig β J H n) ≤
        (1 / ((n : ℝ) ^ 2)) *
          Real.log (isingPartition β (torusCouplingMatrix n J) (fun _ ↦ H)) ∧
      (1 / ((n : ℝ) ^ 2)) *
          Real.log (isingPartition β (torusCouplingMatrix n J) (fun _ ↦ H)) ≤
        (1 / (n : ℝ)) * Real.log (transfer2DMaxEig β J H n) + Real.log 2 / (n : ℝ) := by
  have hlam := (transfer2DSym_posSemidef hβJ H n).eigenvalues_nonneg
  have hLp := transfer2DMaxEig_pos β J H n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hZ : isingPartition β (torusCouplingMatrix n J) (fun _ ↦ H) =
      ∑ k : Fin n → Bool, (transfer2DSym_isHermitian β J H n).eigenvalues k ^ n := by
    rw [isingPartition_torusCouplingMatrix_eq_trace_pow, transfer2D_pow_trace_eq_sum_eigenvalues]
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (transfer2DSym_isHermitian β J H n).eigenvalues
  have hlow : transfer2DMaxEig β J H n ^ n ≤
      isingPartition β (torusCouplingMatrix n J) (fun _ ↦ H) := by
    rw [hZ, transfer2DMaxEig_def, hk₀]
    exact Finset.single_le_sum (fun k _ ↦ pow_nonneg (hlam k) n) (Finset.mem_univ k₀)
  have hupp : isingPartition β (torusCouplingMatrix n J) (fun _ ↦ H) ≤
      (2 : ℝ) ^ n * transfer2DMaxEig β J H n ^ n := by
    rw [hZ]; calc ∑ k, (transfer2DSym_isHermitian β J H n).eigenvalues k ^ n
      _ ≤ ∑ _ : Fin n → Bool, transfer2DMaxEig β J H n ^ n := Finset.sum_le_sum fun k _ ↦
          pow_le_pow_left₀ (hlam k)
            (by rw [transfer2DMaxEig_def]; exact Finset.le_sup' _ (Finset.mem_univ k)) n
      _ = (2 : ℝ) ^ n * transfer2DMaxEig β J H n ^ n := by simp [Nat.cast_pow]
  have hl1 := Real.log_le_log (pow_pos hLp n) hlow
  have hl2 := Real.log_le_log (isingPartition_pos _ _ _) hupp
  rw [Real.log_pow] at hl1; rw [Real.log_mul (pow_pos two_pos n).ne' (pow_pos hLp n).ne',
    Real.log_pow, Real.log_pow] at hl2
  exact ⟨(mul_le_mul_of_nonneg_left hl1 (by positivity)).trans_eq' (by field_simp),
    (mul_le_mul_of_nonneg_left hl2 (by positivity)).trans_eq (by field_simp; ring)⟩
/-- Quaternion rotation angle $\varphi(\phi, \psi) = \arctan(\sinh(\psi/2) e^{2\phi})$. -/
noncomputable def varphi2D (φ ψ : ℝ) : ℝ := Real.arctan (Real.sinh (ψ / 2) * Real.exp (2 * φ))
theorem varphi2D_def (φ ψ : ℝ) :
    varphi2D φ ψ = Real.arctan (Real.sinh (ψ / 2) * Real.exp (2 * φ)) := by rfl
theorem tan_varphi2D (φ ψ : ℝ) : Real.tan (varphi2D φ ψ) = Real.sinh (ψ / 2) * Real.exp (2 * φ) :=
  by rw [varphi2D_def]; exact Real.tan_arctan _
theorem cos_varphi2D (φ ψ : ℝ) :
    Real.cos (varphi2D φ ψ) = 1 / √(1 + Real.sinh (ψ / 2) ^ 2 * Real.exp (4 * φ)) := by
  rw [varphi2D_def, Real.cos_arctan, mul_pow, exp4_sq]
theorem sin_varphi2D (φ ψ : ℝ) : Real.sin (varphi2D φ ψ) = (Real.sinh (ψ / 2) * Real.exp (2 * φ)) /
    √(1 + Real.sinh (ψ / 2) ^ 2 * Real.exp (4 * φ)) := by
  rw [varphi2D_def, Real.sin_arctan, mul_pow, exp4_sq]
/-- Exact rotation angle $\omega(\phi, \psi)$ in the rotated quaternion frame. -/
noncomputable def omega2D (φ ψ : ℝ) : ℝ :=
  Real.artanh (1 / (Real.cos (varphi2D φ ψ) * Real.cosh (ψ / 2) * Real.exp (2 * φ)))
theorem omega2D_def (φ ψ : ℝ) : omega2D φ ψ =
    Real.artanh (1 / (Real.cos (varphi2D φ ψ) * Real.cosh (ψ / 2) * Real.exp (2 * φ))) := by rfl
private lemma omega2D_Ioo {φ : ℝ} (hφ : 0 < φ) (ψ : ℝ) :
    1 / (Real.cos (varphi2D φ ψ) * Real.cosh (ψ / 2) * Real.exp (2 * φ)) ∈ Set.Ioo 0 1 := by
  have hc : 0 < Real.cos (varphi2D φ ψ) := by rw [varphi2D_def]; exact Real.cos_arctan_pos _
  have hd : 0 < Real.cos (varphi2D φ ψ) * Real.cosh (ψ / 2) * Real.exp (2 * φ) := by positivity
  have h1 : 1 < Real.cos (varphi2D φ ψ) * Real.cosh (ψ / 2) * Real.exp (2 * φ) := by
    rw [mul_assoc, mul_comm (Real.cos _), ← inv_lt_iff_one_lt_mul₀ hc, cos_varphi2D, one_div,
      inv_inv, Real.sqrt_lt' (by positivity)]
    have hpyth := Real.cosh_sq_sub_sinh_sq (ψ / 2)
    have hexp : 1 < Real.exp (4 * φ) := Real.one_lt_exp_iff.mpr (by linarith)
    calc 1 + Real.sinh (ψ / 2) ^ 2 * Real.exp (4 * φ)
      _ < Real.cosh (ψ / 2) ^ 2 * Real.exp (4 * φ) := by nlinarith [Real.exp_pos (4 * φ)]
      _ = (Real.cosh (ψ / 2) * Real.exp (2 * φ)) ^ 2 := by rw [mul_pow, exp4_sq]
  exact ⟨one_div_pos.mpr hd, (div_lt_one hd).mpr h1⟩
theorem omega2D_pos {φ : ℝ} (hφ : 0 < φ) (ψ : ℝ) : 0 < omega2D φ ψ := by
  rw [omega2D_def]; exact Real.artanh_pos (omega2D_Ioo hφ ψ)
theorem tanh_omega2D {φ : ℝ} (hφ : 0 < φ) (ψ : ℝ) : Real.tanh (omega2D φ ψ) =
    1 / (Real.cos (varphi2D φ ψ) * Real.cosh (ψ / 2) * Real.exp (2 * φ)) := by
  rw [omega2D_def]
  exact Real.tanh_artanh (Set.Ioo_subset_Ioo_left (by norm_num) (omega2D_Ioo hφ ψ))
/-- Positive-branch matrix $M_+(\phi, \psi)$. -/
noncomputable def singleTransferMPlus (φ ψ : ℝ) : Matrix Bool Bool ℂ :=
  ((Real.cosh (ψ / 2) * Real.exp φ : ℝ) : ℂ) • (pauliBoolI +
    ((1 / (Real.cos (varphi2D φ ψ) * Real.cosh (ψ / 2) * Real.exp (2 * φ)) : ℝ) : ℂ) •
      pauliRotX (varphi2D φ ψ))
/-- Negative-branch matrix $M_-(\phi, \psi)$. -/
noncomputable def singleTransferMMinus (φ ψ : ℝ) : Matrix Bool Bool ℂ :=
  ((Real.cosh (ψ / 2) * Real.exp φ : ℝ) : ℂ) • (pauliBoolI -
    ((1 / (Real.cos (varphi2D φ ψ) * Real.cosh (ψ / 2) * Real.exp (2 * φ)) : ℝ) : ℂ) •
      pauliRotX (varphi2D φ ψ))
theorem singleTransferMPlus_def (φ ψ : ℝ) : singleTransferMPlus φ ψ =
    ((Real.cosh (ψ / 2) * Real.exp φ : ℝ) : ℂ) • (pauliBoolI + ((1 / (Real.cos (varphi2D φ ψ) *
      Real.cosh (ψ / 2) * Real.exp (2 * φ)) : ℝ) : ℂ) • pauliRotX (varphi2D φ ψ)) := by rfl
theorem singleTransferMMinus_def (φ ψ : ℝ) : singleTransferMMinus φ ψ =
    ((Real.cosh (ψ / 2) * Real.exp φ : ℝ) : ℂ) • (pauliBoolI - ((1 / (Real.cos (varphi2D φ ψ) *
      Real.cosh (ψ / 2) * Real.exp (2 * φ)) : ℝ) : ℂ) • pauliRotX (varphi2D φ ψ)) := by rfl
/-- Exact equality $M_+(\phi, \psi) = M(\phi, \psi)$. -/
theorem singleTransferMPlus_eq_singleTransferM (φ ψ : ℝ) :
    singleTransferMPlus φ ψ = singleTransferM φ ψ := by
  have hc : Real.cos (varphi2D φ ψ) ≠ 0 := by rw [varphi2D_def]; exact (Real.cos_arctan_pos _).ne'
  have hch := (Real.cosh_pos (ψ / 2)).ne'
  have hX : (Real.cosh (ψ / 2) * Real.exp φ) * ((1 / (Real.cos (varphi2D φ ψ) *
      Real.cosh (ψ / 2) * Real.exp (2 * φ))) * Real.cos (varphi2D φ ψ)) = Real.exp (-φ) := by
    rw [show 2 * φ = φ + φ by ring, Real.exp_add, Real.exp_neg]
    field_simp [hc, hch, (Real.exp_pos φ).ne']
  have hZ : (Real.cosh (ψ / 2) * Real.exp φ) * ((1 / (Real.cos (varphi2D φ ψ) *
      Real.cosh (ψ / 2) * Real.exp (2 * φ))) * Real.sin (varphi2D φ ψ)) =
      Real.sinh (ψ / 2) * Real.exp φ := by
    rw [show Real.sin (varphi2D φ ψ) = Real.tan (varphi2D φ ψ) * Real.cos (varphi2D φ ψ) by
      rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hc], tan_varphi2D]
    field_simp [hc, hch, (Real.exp_pos (2 * φ)).ne']
  rw [singleTransferMPlus_def, singleTransferM_eq_pauli, pauliRotX_def]
  simp only [smul_add, smul_smul, ← Complex.ofReal_mul]; rw [hX, hZ]; abel
/-- Conjugating $M_+$ by Pauli-$Y$ produces $M_-$: $Y M_+ Y = M_-$. -/
theorem pauliBoolY_mul_singleTransferMPlus_mul_pauliBoolY (φ ψ : ℝ) :
    pauliBoolY * singleTransferMPlus φ ψ * pauliBoolY = singleTransferMMinus φ ψ := by
  rw [singleTransferMPlus_def, singleTransferMMinus_def, mul_smul_comm, smul_mul_assoc, mul_add,
    add_mul, mul_pauliBoolI, pauliBoolY_mul_self, mul_smul_comm, smul_mul_assoc,
    pauliBoolY_mul_pauliRotX_mul_pauliBoolY, smul_neg, ← sub_eq_add_neg, ← pauliBoolI_def]
/-- Matrix exponential form of $M_+$ for $0 < \phi$. -/
theorem singleTransferMPlus_eq_exp {φ : ℝ} (hφ : 0 < φ) (ψ : ℝ) :
    singleTransferMPlus φ ψ =
      ((Real.cosh (ψ / 2) * Real.exp φ / Real.cosh (omega2D φ ψ) : ℝ) : ℂ) •
        NormedSpace.exp ((omega2D φ ψ : ℂ) • pauliRotX (varphi2D φ ψ)) := by
  have hch : Real.cosh (omega2D φ ψ) ≠ 0 := (Real.cosh_pos _).ne'
  rw [singleTransferMPlus_def, pauliBoolI_def, ← tanh_omega2D hφ ψ, Real.tanh_eq_sinh_div_cosh,
    matrix_exp_smul_of_sq_eq_one (pauliRotX_mul_self _) (omega2D φ ψ : ℂ),
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  simp only [smul_add, smul_smul, ← Complex.ofReal_mul]; congr 2 <;> congr 1 <;> field_simp [hch]
/-- Quaternion exponential factorization of $V_1$ (`+` branch) for $0 < \beta J$. -/
theorem transfer2DV1_map_eq_kron_exp {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) (n : ℕ) :
    spinFlipOp n * (transfer2DV1 β J H n).map Complex.ofReal * spinFlipOp n =
      (((Real.cosh (β * H / 2) * Real.exp (β * J) / Real.cosh (omega2D (β * J) (β * H))) ^ n :
          ℝ) : ℂ) •
        (List.ofFn fun k : Fin n ↦ NormedSpace.exp ((omega2D (β * J) (β * H) : ℂ) •
          siteOpMatrix (pauliRotX (varphi2D (β * J) (β * H))) k)).prod := by
  rw [spinFlipOp_mul_transfer2DV1_map_mul_spinFlipOp]
  simp_rw [← singleTransferMPlus_eq_singleTransferM, singleTransferMPlus_eq_exp hβJ,
    ← prod_siteOpMatrix_eq_kronSiteMatrix, siteOpMatrix_smul, siteOpMatrix_exp, siteOpMatrix_smul]
  rw [list_smul_prod, Complex.ofReal_pow]
private lemma v2_map (β J H : ℝ) (n : ℕ) [NeZero n] : (transfer2DV2 β J H n).map Complex.ofReal =
    Matrix.diagonal fun σ : Fin n → Bool ↦ (Real.exp (-β * ising2DColEnergy J H σ) : ℂ) := by
  ext σ τ; simp [transfer2DV2_def, Matrix.diagonal_apply]; split_ifs <;> simp
private lemma spinFlipOp_conj_diagonal {n : ℕ} (d : (Fin n → Bool) → ℂ) :
    spinFlipOp n * Matrix.diagonal d * spinFlipOp n = Matrix.diagonal fun σ ↦ d (!σ ·) := by
  ext σ τ; rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal, spinFlipOp_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single (fun i ↦ !σ i)
    (fun y _ hy ↦ ite_eq_right fun h ↦ hy (funext fun k ↦ by simpa using (h k).symm)) (by simp)]
  simp only [Bool.not_not, implies_true, ↓reduceIte, mul_ite, mul_zero, Matrix.diagonal_apply]
  by_cases h : σ = τ
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right fun hall ↦ h (funext fun k ↦ by
      have hk := hall k; cases h1 : σ k <;> cases h2 : τ k <;> simp_all)]
/-- Quaternion exponential factorization of $V_2$. -/
theorem transfer2DV2_map_eq_prod_exp (β J H : ℝ) (n : ℕ) [NeZero n] :
    spinFlipOp n * (transfer2DV2 β J H n).map Complex.ofReal * spinFlipOp n =
      (List.ofFn fun k : Fin n ↦
        NormedSpace.exp (((β * J : ℝ) : ℂ) • (pauliZSite k * pauliZSite (cyclicSucc n k))) *
          NormedSpace.exp (((β * H / 4 : ℝ) : ℂ) •
            (pauliZSite k + pauliZSite (cyclicSucc n k)))).prod := by
  have hZdiag (k : Fin n) :
      pauliZSite k = Matrix.diagonal fun σ : Fin n → Bool ↦ (bitSpin (σ k) : ℂ) := by
    ext σ τ; simp only [pauliZSite_def, siteOpMatrix_apply, Matrix.diagonal_apply]
    by_cases h : σ = τ
    · subst h; simp [pauliBoolZ_apply]
    · by_cases hjk : ∀ j ≠ k, σ j = τ j
      · have hsk : σ k ≠ τ k := fun hs ↦ h (funext fun j ↦
          if hj : j = k then hj ▸ hs else hjk j hj)
        simp [h, pauliBoolZ_apply, hsk]
      · simp [hjk, h]
  have hprod_diag {m : ℕ} (d : Fin m → (Fin n → Bool) → ℂ) :
      (List.ofFn fun k : Fin m ↦ Matrix.diagonal (d k)).prod =
        Matrix.diagonal fun σ ↦ ∏ k : Fin m, d k σ := by
    induction m with | zero => simp | succ r ih =>
      rw [List.ofFn_succ, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]
      exact congrArg Matrix.diagonal (funext fun σ ↦ (Fin.prod_univ_succ fun k ↦ d k σ).symm)
  have hfac (k : Fin n) :
      NormedSpace.exp (((β * J : ℝ) : ℂ) • (pauliZSite k * pauliZSite (cyclicSucc n k))) *
          NormedSpace.exp (((β * H / 4 : ℝ) : ℂ) • (pauliZSite k + pauliZSite (cyclicSucc n k))) =
        Matrix.diagonal fun σ : Fin n → Bool ↦
          (Real.exp ((β * J) * (bitSpin (σ k) * bitSpin (σ (cyclicSucc n k)))) *
            Real.exp ((β * H / 4) * (bitSpin (σ k) + bitSpin (σ (cyclicSucc n k)))) : ℂ) := by
    rw [hZdiag k, hZdiag (cyclicSucc n k), Matrix.diagonal_mul_diagonal, Matrix.diagonal_add,
      ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Matrix.exp_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext σ; simp only [Pi.exp_def, Pi.smul_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_exp]
  simp_rw [hfac, hprod_diag]; rw [v2_map, spinFlipOp_conj_diagonal]; congr 1; ext σ
  rw [ising2DColEnergy_def, exp_isingSum, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun k _ ↦ by
    have hs (b : Bool) : isingSpin (!b) = bitSpin b := by cases b <;> simp
    simp [hs, Complex.ofReal_mul]
private lemma v2_pauli_coeffs (φ ψ : ℝ) :
    (Real.cosh φ * Real.cosh (ψ / 4) ^ 2 + Real.sinh φ * Real.sinh (ψ / 4) ^ 2 =
        (Real.exp (-φ) / 2) * (Real.cosh (ψ / 2) * Real.exp (2 * φ) + 1)) ∧
      (Real.cosh φ * Real.sinh (ψ / 4) ^ 2 + Real.sinh φ * Real.cosh (ψ / 4) ^ 2 =
        (Real.exp (-φ) / 2) * (Real.cosh (ψ / 2) * Real.exp (2 * φ) - 1)) ∧
      ((Real.cosh φ + Real.sinh φ) * (Real.cosh (ψ / 4) * Real.sinh (ψ / 4)) =
        (Real.exp (-φ) / 2) * Real.tan (varphi2D φ ψ)) := by
  have hφ := (Real.exp_pos φ).ne'; have hq := (Real.exp_pos (ψ / 4)).ne'
  refine ⟨?_, ?_, ?_⟩ <;> [skip; skip; rw [tan_varphi2D]] <;>
  · simp_rw [show ψ / 2 = 2 * (ψ / 4) by ring, Real.cosh_eq, Real.sinh_eq, Real.exp_neg,
      show ∀ t, Real.exp (2 * t) = Real.exp t * Real.exp t by intro t; rw [two_mul, Real.exp_add]]
    field_simp [hφ, hq]; ring
/-- Pauli polynomial factorization of $V_2$. -/
theorem transfer2DV2_map_eq_prod_pauli (β J H : ℝ) (n : ℕ) [NeZero n] :
    spinFlipOp n * (transfer2DV2 β J H n).map Complex.ofReal * spinFlipOp n =
      (((Real.exp (-(β * J)) / 2) ^ n : ℝ) : ℂ) •
        (List.ofFn fun k : Fin n ↦
          ((Real.cosh (β * H / 2) * Real.exp (2 * (β * J)) + 1 : ℝ) : ℂ) •
              (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
            ((Real.cosh (β * H / 2) * Real.exp (2 * (β * J)) - 1 : ℝ) : ℂ) •
              (pauliZSite k * pauliZSite (cyclicSucc n k)) +
            (Real.tan (varphi2D (β * J) (β * H)) : ℂ) •
              (pauliZSite k + pauliZSite (cyclicSucc n k))).prod := by
  rw [transfer2DV2_map_eq_prod_exp, Complex.ofReal_pow, ← list_smul_prod]
  congr 1; congr 1; funext k
  set φ := β * J; set ψ := β * H; set Z₁ := pauliZSite k; set Z₂ := pauliZSite (cyclicSucc n k)
  have hB : (Z₁ * Z₂) * (Z₁ * Z₂) = 1 := pauliZSite_mul_pauliZSite_mul_self k (cyclicSucc n k)
  have hBS : (Z₁ * Z₂) * (Z₁ + Z₂) = Z₁ + Z₂ := by
    rw [mul_add, mul_assoc Z₁ Z₂ Z₁, (commute_pauliZSite (cyclicSucc n k) k).eq, ← mul_assoc Z₁ Z₁,
      pauliZSite_mul_self, one_mul, mul_assoc, pauliZSite_mul_self, mul_one, add_comm]
  have h1 : NormedSpace.exp ((φ : ℂ) • (Z₁ * Z₂)) =
      (Real.cosh φ : ℂ) • 1 + (Real.sinh φ : ℂ) • (Z₁ * Z₂) := by
    rw [matrix_exp_smul_of_sq_eq_one hB (φ : ℂ), ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  have h2 : NormedSpace.exp (((ψ / 4 : ℝ) : ℂ) • (Z₁ + Z₂)) =
      ((Real.cosh (ψ / 4) ^ 2 : ℝ) : ℂ) • 1 + ((Real.sinh (ψ / 4) ^ 2 : ℝ) : ℂ) • (Z₁ * Z₂) +
        ((Real.cosh (ψ / 4) * Real.sinh (ψ / 4) : ℝ) : ℂ) • (Z₁ + Z₂) := by
    have he := exp_smul_add_of_sq_eq_one (pauliZSite_mul_self k)
      (pauliZSite_mul_self (cyclicSucc n k)) (commute_pauliZSite k _) ((ψ / 4 : ℝ) : ℂ)
    rwa [← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul] at he
  obtain ⟨hc1, hc2, hc3⟩ := v2_pauli_coeffs φ ψ
  rw [h1, h2, add_mul, mul_add, mul_add, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hB, hBS, smul_smul,
    ← Complex.ofReal_mul]
  rw [show ((Real.cosh (ψ / 4) ^ 2 * Real.cosh φ : ℝ) : ℂ) •
        (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
      ((Real.sinh (ψ / 4) ^ 2 * Real.cosh φ : ℝ) : ℂ) • (Z₁ * Z₂) +
      ((Real.cosh (ψ / 4) * Real.sinh (ψ / 4) * Real.cosh φ : ℝ) : ℂ) • (Z₁ + Z₂) +
      (((Real.cosh (ψ / 4) ^ 2 * Real.sinh φ : ℝ) : ℂ) • (Z₁ * Z₂) +
      ((Real.sinh (ψ / 4) ^ 2 * Real.sinh φ : ℝ) : ℂ) • 1 +
      ((Real.cosh (ψ / 4) * Real.sinh (ψ / 4) * Real.sinh φ : ℝ) : ℂ) • (Z₁ + Z₂)) =
      ((Real.cosh φ * Real.cosh (ψ / 4) ^ 2 + Real.sinh φ * Real.sinh (ψ / 4) ^ 2 : ℝ) : ℂ) • 1 +
      ((Real.cosh φ * Real.sinh (ψ / 4) ^ 2 + Real.sinh φ * Real.cosh (ψ / 4) ^ 2 : ℝ) : ℂ) •
        (Z₁ * Z₂) +
      (((Real.cosh φ + Real.sinh φ) * (Real.cosh (ψ / 4) * Real.sinh (ψ / 4)) : ℝ) : ℂ) •
        (Z₁ + Z₂) by push_cast; module, hc1, hc2, hc3]
  simp only [Complex.ofReal_mul, ← smul_smul]; rw [← smul_add, ← smul_add]
/-- Negative-branch candidate $V_{1,-}$ in the `isingSpin` basis. -/
noncomputable def transfer2DV1Minus (β J H : ℝ) (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  spinFlipOp n * kronSiteMatrix (fun _ : Fin n ↦ singleTransferMMinus (β * J) (β * H)) *
    spinFlipOp n
theorem transfer2DV1Minus_def (β J H : ℝ) (n : ℕ) : transfer2DV1Minus β J H n = spinFlipOp n *
    kronSiteMatrix (fun _ : Fin n ↦ singleTransferMMinus (β * J) (β * H)) * spinFlipOp n := by rfl
private lemma v1Minus_apply (β J H : ℝ) (n : ℕ) (σ τ : Fin n → Bool) :
    transfer2DV1Minus β J H n σ τ = ∏ i : Fin n, if σ i = τ i then
      (Real.exp (β * J + bitSpin (σ i) * (β * H / 2)) : ℂ) else (-Real.exp (-(β * J)) : ℂ) := by
  have hX : pauliBoolX * singleTransferMMinus (β * J) (β * H) * pauliBoolX = Matrix.of fun a b ↦
      if a = b then (Real.exp (β * J + bitSpin a * (β * H / 2)) : ℂ)
      else (-Real.exp (-(β * J)) : ℂ) := by
    rw [← pauliBoolY_mul_singleTransferMPlus_mul_pauliBoolY, singleTransferMPlus_eq_singleTransferM]
    ext a b; cases a <;> cases b <;>
      simp [Matrix.mul_apply, singleTransferM_def, mul_assoc, mul_left_comm] <;> ring_nf <;>
      simp [Complex.I_sq]
  rw [transfer2DV1Minus_def, spinFlipOp_eq_kronSiteMatrix, kronSiteMatrix_mul, kronSiteMatrix_mul,
    kronSiteMatrix_apply]; exact Finset.prod_congr rfl fun i _ ↦ by rw [hX, Matrix.of_apply]
private lemma cyc2 (i : Fin 2) : cyclicSucc 2 i = if i = 0 then 1 else 0 := by fin_cases i <;> rfl
/-- Counterexample showing the `-` branch candidate $V_{1,-} V_2$ differs from $V_2 V_1$. -/
theorem transfer2DV1Minus_mul_transfer2DV2_ne :
    transfer2DV1Minus 1 (1 / 2) (1 / 2) 2 * (transfer2DV2 1 (1 / 2) (1 / 2) 2).map Complex.ofReal ≠
      (transfer2DV2 1 (1 / 2) (1 / 2) 2).map Complex.ofReal *
        (transfer2DV1 1 (1 / 2) (1 / 2) 2).map Complex.ofReal := by
  intro heq; let σ : Fin 2 → Bool := fun _ ↦ false; let τ : Fin 2 → Bool := fun i ↦ decide (i = 1)
  have h := congrArg (fun M : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ ↦ (M σ τ).re) heq
  rw [v2_map, Matrix.mul_diagonal, Matrix.diagonal_mul, v1Minus_apply] at h
  have h1 : (∏ i : Fin 2, if σ i = τ i then (Real.exp (1 * (1 / 2) +
      bitSpin (σ i) * (1 * (1 / 2) / 2)) : ℂ) else (-Real.exp (-(1 * (1 / 2))) : ℂ)) =
      ((-Real.exp (3 / 4) * Real.exp (-1 / 2) : ℝ) : ℂ) := by
    simp only [Fin.prod_univ_two, σ, τ]; norm_num
  have h2 : (transfer2DV1 1 (1 / 2) (1 / 2) 2).map Complex.ofReal σ τ =
      (Real.exp (-1 * ising2DRowEnergy (1 / 2) (1 / 2) σ τ) : ℂ) := by simp [transfer2DV1_def]
  rw [h1, h2, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at h
  linarith [mul_pos (mul_pos (Real.exp_pos (3 / 4)) (Real.exp_pos (-1 / 2)))
    (Real.exp_pos (-1 * ising2DColEnergy (1 / 2) (1 / 2) τ)),
    mul_pos (Real.exp_pos (-1 * ising2DColEnergy (1 / 2) (1 / 2) σ))
      (Real.exp_pos (-1 * ising2DRowEnergy (1 / 2) (1 / 2) σ τ))]
/-- Counterexample showing $\mathrm{Trace}[V_{1,-} V_2] \ne \mathrm{Trace}[\mathcal{T}]$. -/
theorem transfer2DV1Minus_mul_transfer2DV2_trace_ne :
    (transfer2DV1Minus 1 (1 / 2) (1 / 2) 2 *
        (transfer2DV2 1 (1 / 2) (1 / 2) 2).map Complex.ofReal).trace ≠
      ((transfer2D 1 (1 / 2) (1 / 2) 2).map Complex.ofReal).trace := by
  intro heq; have hre := congrArg Complex.re heq
  let e : Bool × Bool ≃ (Fin 2 → Bool) := ⟨fun p ↦ ![p.1, p.2], fun σ ↦ (σ 0, σ 1),
    fun ⟨_, _⟩ ↦ rfl, fun σ ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
  have hsum (f : (Fin 2 → Bool) → ℝ) : ∑ σ, f σ =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; simp [e]; abel
  have hL : (transfer2DV1Minus 1 (1 / 2) (1 / 2) 2 *
      (transfer2DV2 1 (1 / 2) (1 / 2) 2).map Complex.ofReal).trace.re = 2 * Real.exp 2 + 2 := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply, Complex.re_sum, hsum, v2_map,
      Matrix.mul_diagonal, v1Minus_apply, Fin.prod_univ_two, ising2DColEnergy_def, cyc2,
      Fin.sum_univ_two, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, bitSpin_false, bitSpin_true, isingSpin_false, isingSpin_true,
      ← Complex.ofReal_mul, Complex.ofReal_re]; norm_num; simp only [← Real.exp_add]; norm_num; ring
  have hR : ((transfer2D 1 (1 / 2) (1 / 2) 2).map Complex.ofReal).trace.re =
      Real.exp 1 + Real.exp 3 + 2 := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply, Complex.re_sum, hsum, Matrix.map_apply,
      transfer2D_def, Matrix.of_apply, Complex.ofReal_re, ising2DColEnergy_def,
      ising2DRowEnergy_def, cyc2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, isingSpin_false, isingSpin_true]; norm_num; ring
  have hd : Real.exp 1 + Real.exp 3 + 2 - (2 * Real.exp 2 + 2) =
      Real.exp 1 * (Real.exp 1 - 1) ^ 2 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, show (2 : ℝ) = 1 + 1 by norm_num,
      Real.exp_add, Real.exp_add]; ring
  have hpos : 0 < Real.exp 1 * (Real.exp 1 - 1) ^ 2 :=
    mul_pos (Real.exp_pos 1) (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)))
  linarith
/-- Counterexample showing $V_1 V_2 \ne \mathcal{T}$ when $H \ne 0$. -/
theorem transfer2DV1_mul_transfer2DV2_ne_transfer2D :
    (transfer2DV1 1 (1 / 2) (1 / 2) 2).map Complex.ofReal *
        (transfer2DV2 1 (1 / 2) (1 / 2) 2).map Complex.ofReal ≠
      (transfer2D 1 (1 / 2) (1 / 2) 2).map Complex.ofReal := by
  intro heq; let σ : Fin 2 → Bool := fun _ ↦ false; let τ : Fin 2 → Bool := fun _ ↦ true
  have h := congrArg (fun M : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ ↦ (M σ τ).re) heq
  rw [v2_map, Matrix.mul_diagonal] at h
  simp only [Matrix.map_apply, transfer2DV1_def, transfer2D_def, Matrix.of_apply,
    ising2DColEnergy_def, ising2DRowEnergy_def, cyc2, Fin.sum_univ_two, σ, τ, isingSpin_false,
    isingSpin_true, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  norm_num at h; rw [← Real.exp_add] at h; exact absurd (Real.exp_injective h) (by norm_num)
/-- Similarity intertwining identity $V_2 (V_1 V_2) = \mathcal{T} V_2$. -/
theorem transfer2DV2_mul_V1_V2 (β J H : ℝ) (n : ℕ) [NeZero n] :
    transfer2DV2 β J H n * (transfer2DV1 β J H n * transfer2DV2 β J H n) =
      transfer2D β J H n * transfer2DV2 β J H n := by
  rw [transfer2D_eq_V2_mul_V1, Matrix.mul_assoc]
/-- Exact power-trace equivalence $\mathrm{Trace}[(V_1 V_2)^m] = \mathrm{Trace}[\mathcal{T}^m]$. -/
theorem transfer2DV1_mul_V2_pow_trace (β J H : ℝ) (n : ℕ) [NeZero n] (m : ℕ) :
    (((transfer2DV1 β J H n).map Complex.ofReal *
        (transfer2DV2 β J H n).map Complex.ofReal) ^ m).trace =
      (((transfer2D β J H n).map Complex.ofReal) ^ m).trace := by
  have htr : ∀ (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      ((A * B) ^ m).trace = ((B * A) ^ m).trace := fun A B ↦ by
    cases m with | zero => simp | succ k =>
      rw [pow_succ', Matrix.mul_assoc A B, Matrix.trace_mul_comm, Matrix.mul_assoc B,
        ← (SemiconjBy.pow_right (Matrix.mul_assoc A B A).symm k).eq, ← Matrix.mul_assoc,
        ← pow_succ']
  rw [htr, transfer2D_eq_V2_mul_V1, map_ofReal_mul]

end QuaternionRepresentation
end Papers.arxiv_2607_16735
