module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Y. Chitov, "Unwithered Majorana
   fermions in the bulk of a quantum chain", arXiv:2607.29615 (v1),
   https://arxiv.org/abs/2607.29615v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.JordanWignerExt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Quantum XY Chain in a Transverse Field: Spin, Dirac, and Majorana Representations

This module formalizes the quantum spin-$1/2$ $XY$ chain in a transverse magnetic field on the
$N$-qubit Hilbert space $\mathcal{H}_N = \ell^2(\mathrm{Fin}\,N \to \mathrm{Bool}, \mathbb{C})$
(`QubitSpace N`), its exact Jordan–Wigner Dirac and Majorana fermion representations, and its
discrete symmetries:
1. Open and periodic spin-$1/2$ $XY$ chain Hamiltonians (`xySpinHamiltonianOpen` and
   `xySpinHamiltonianPeriodic`) at $J = 1$ with anisotropy $\gamma \in \mathbb{R}$ and transverse
   field $h \in \mathbb{R}$, together with their Hermiticity (`IsSymmetric`).
2. Open-chain Majorana (`xyMajoranaHamiltonianOpen`) and spinless Dirac (`xyDiracHamiltonianOpen`)
   fermion Hamiltonians, their exact operator identities with `xySpinHamiltonianOpen` for all
   $N, \gamma, h$, and the periodic boundary twist decomposition for $N \ge 2$.
3. Global $(x, y)$-inversion parity symmetry $\hat\pi_2 = O_z(N) = \prod_{l=0}^{N-1} Z_l$
   (`xyParityOp`), its Pauli conjugation rules, commutation with both open and periodic $XY$
   Hamiltonians, and fermion-number parity identity $O_z(N) = (-1)^{\hat N_F - N}$ in terms of
   `totalFermionNumberOp`.
4. Antiunitary proper inversion $\hat\pi_3 = \bigl(\prod_{n=0}^{N-1} \sigma_n^y\bigr) K$
   (`properInversionOp`, realized as an $\mathbb{R}$-linear operator via componentwise complex
   conjugation in the computational basis), its Kramers square $\hat\pi_3^2 = (-1)^N \mathrm{id}$,
   Pauli inversion $\hat\pi_3 \sigma_n^\alpha \hat\pi_3 = -(-1)^N \sigma_n^\alpha$, and
   field-reversal covariance $\hat\pi_3 H(\gamma, -h) \hat\pi_3 = (-1)^N H(\gamma, h)$.

## Main declarations

- `Papers.arxiv_2607_29615.xySpinHamiltonianOpen`,
  `Papers.arxiv_2607_29615.xySpinHamiltonianPeriodic`: open and periodic spin-$1/2$ $XY$ chain
  Hamiltonians on `QubitSpace N`.
- `Papers.arxiv_2607_29615.isSymmetric_xySpinHamiltonianOpen`,
  `Papers.arxiv_2607_29615.isSymmetric_xySpinHamiltonianPeriodic`: Hermiticity of the open and
  periodic spin $XY$ Hamiltonians.
- `Papers.arxiv_2607_29615.xyMajoranaHamiltonianOpen`,
  `Papers.arxiv_2607_29615.xyDiracHamiltonianOpen`: open-chain Majorana and Dirac fermion $XY$
  Hamiltonians.
- `Papers.arxiv_2607_29615.xySpinHamiltonianOpen_eq_xyMajoranaHamiltonianOpen`,
  `Papers.arxiv_2607_29615.xyDiracHamiltonianOpen_eq_xyMajoranaHamiltonianOpen`,
  `Papers.arxiv_2607_29615.xySpinHamiltonianPeriodic_eq_xyMajoranaHamiltonianOpen_add_boundary`:
  exact operator equivalences between spin, Majorana, and Dirac $XY$ Hamiltonians and the
  periodic boundary bond decomposition.
- `Papers.arxiv_2607_29615.xySpinHamiltonianGeneralOpen`,
  `Papers.arxiv_2607_29615.xyMajoranaHamiltonianGeneralOpen`,
  `Papers.arxiv_2607_29615.xyDiracHamiltonianGeneralOpen`: inhomogeneous open spin, Majorana,
  and Dirac $XY$ Hamiltonians with parameters $(J, t_n, \gamma, h_n)$ (`\eqref{XYFermi}`) and their
  exact operator equivalences.
- `Papers.arxiv_2607_29615.xyParityOp`, `Papers.arxiv_2607_29615.totalFermionNumberOp`,
  `Papers.arxiv_2607_29615.jordanWignerStringOp_eq_noncommProd_majorana`,
  `Papers.arxiv_2607_29615.xyParityOp_eq_noncommProd_majorana`,
  `Papers.arxiv_2607_29615.pauliXOp_last_comp_zero_eq`,
  `Papers.arxiv_2607_29615.pauliYOp_last_comp_zero_eq`,
  `Papers.arxiv_2607_29615.commutatorOp_xyParityOp_xySpinHamiltonianOpen`,
  `Papers.arxiv_2607_29615.commutatorOp_xyParityOp_xySpinHamiltonianPeriodic`,
  `Papers.arxiv_2607_29615.xyParityOp_ket`, `Papers.arxiv_2607_29615.xyParityOp_ket_exp`:
  global $\mathbb{Z}_2$ parity operator $\hat\pi_2 = O_z(N)$, Majorana product formula,
  periodic boundary twist, commutation with $H$, and $O_z(N) = (-1)^{\hat N_F - N}$.
- `Papers.arxiv_2607_29615.properInversionOp`,
  `Papers.arxiv_2607_29615.properInversionOp_apply_properInversionOp`,
  `Papers.arxiv_2607_29615.properInversionOp_xySpinHamiltonianOpen_neg_field`,
  `Papers.arxiv_2607_29615.properInversionOp_xySpinHamiltonianPeriodic_neg_field`: antiunitary
  proper inversion $\hat\pi_3$, Kramers square, and transverse-field reversal covariance.

## Source correspondence

- Gennady Y. Chitov, "Unwithered Majorana fermions in the bulk of a quantum chain",
  `Bulk-Majorana-DL.tex` (`arXiv:2607.29615v1`):
  - `\label{XYHam}`: `xySpinHamiltonianOpen`, `xySpinHamiltonianPeriodic`,
    `isSymmetric_xySpinHamiltonianOpen`, `isSymmetric_xySpinHamiltonianPeriodic`
  - `\label{XYMaj}`, `\label{JWsigmaY}`:
    `xyMajoranaHamiltonianOpen`, `xySpinHamiltonianOpen_eq_xyMajoranaHamiltonianOpen`,
    `xySpinHamiltonianPeriodic_eq_xyMajoranaHamiltonianOpen_add_boundary`,
    `pauliXOp_last_comp_zero_eq`, `pauliYOp_last_comp_zero_eq`
  - `\label{XYFermi}`: `xyDiracHamiltonianOpen`,
    `xyDiracHamiltonianOpen_eq_xyMajoranaHamiltonianOpen`,
    `xySpinHamiltonianGeneralOpen`, `xyMajoranaHamiltonianGeneralOpen`,
    `xyDiracHamiltonianGeneralOpen`,
    `xySpinHamiltonianGeneralOpen_eq_xyDiracHamiltonianGeneralOpen`
  - `\label{Oz}`, `\label{Pi2Comm}`: `xyParityOp`,
    `jordanWignerStringOp_eq_noncommProd_majorana`, `xyParityOp_eq_noncommProd_majorana`,
    `isSymmetric_xyParityOp`, `xyParityOp_comp_self`,
    `xyParityOp_comp_pauliXOp_comp_xyParityOp`, `xyParityOp_comp_pauliYOp_comp_xyParityOp`,
    `xyParityOp_comp_pauliZOp_comp_xyParityOp`,
    `commutatorOp_xyParityOp_xySpinHamiltonianOpen`,
    `commutatorOp_xyParityOp_xySpinHamiltonianPeriodic`, `totalFermionNumberOp`,
    `totalFermionNumberOp_ket`, `xyParityOp_ket`, `xyParityOp_ket_exp`
  - `\label{Pi3Tr}`: `properInversionOp`, `properInversionOp_apply_properInversionOp`,
    `properInversionOp_comp_properInversionOp`, `properInversionOp_pauliXOp_properInversionOp`,
    `properInversionOp_pauliYOp_properInversionOp`, `properInversionOp_pauliZOp_properInversionOp`,
    `properInversionOp_xySpinHamiltonianOpen_neg_field`,
    `properInversionOp_xySpinHamiltonianPeriodic_neg_field`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_29615

open scoped InnerProductSpace
open QuantumInformation

section PrivateHelpers

private lemma isSymmetric_zero {N : ℕ} : (0 : QubitSpace N →ₗ[ℂ] QubitSpace N).IsSymmetric := by
  intro ψ φ; simp

private lemma isSymmetric_neg {N : ℕ} {T : QubitSpace N →ₗ[ℂ] QubitSpace N}
    (hT : T.IsSymmetric) : (-T).IsSymmetric := by
  intro ψ φ; simp [hT ψ φ]

private lemma isSymmetric_sum_fin {N M : ℕ} (f : Fin M → QubitSpace N →ₗ[ℂ] QubitSpace N)
    (hf : ∀ k, (f k).IsSymmetric) : (∑ k : Fin M, f k).IsSymmetric := by
  intro ψ φ
  simp only [LinearMap.sum_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hf k ψ φ

private lemma isSymmetric_real_smul {N : ℕ} (r : ℝ) {T : QubitSpace N →ₗ[ℂ] QubitSpace N}
    (hT : T.IsSymmetric) : ((r : ℂ) • T).IsSymmetric := by
  intro ψ φ
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hT ψ φ]

private lemma isSymmetric_comp_of_commute {N : ℕ} {A B : QubitSpace N →ₗ[ℂ] QubitSpace N}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hcomm : A ∘ₗ B = B ∘ₗ A) :
    (A ∘ₗ B).IsSymmetric := by
  intro ψ φ
  calc ⟪(A ∘ₗ B) ψ, φ⟫_ℂ = ⟪B ψ, A φ⟫_ℂ := hA (B ψ) φ
    _ = ⟪ψ, (B ∘ₗ A) φ⟫_ℂ := hB ψ (A φ)
    _ = ⟪ψ, (A ∘ₗ B) φ⟫_ℂ := by rw [hcomm]

private lemma dirac_hop_eq_majorana {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    diracCreateOp i ∘ₗ diracAnnihilateOp j + diracCreateOp j ∘ₗ diracAnnihilateOp i =
      (Complex.I / 2) • (majoranaBOp i ∘ₗ majoranaAOp j - majoranaAOp i ∘ₗ majoranaBOp j) := by
  have e1 := fun ψ x ↦ congr_arg (fun φ : QubitSpace N ↦ φ.ofLp x)
    (DFunLike.congr_fun (majoranaAOp_comp_majoranaAOp_of_ne hij.symm) ψ)
  have e2 := fun ψ x ↦ congr_arg (fun φ : QubitSpace N ↦ φ.ofLp x)
    (DFunLike.congr_fun (majoranaBOp_comp_majoranaBOp_of_ne hij.symm) ψ)
  have e3 := fun ψ x ↦ congr_arg (fun φ : QubitSpace N ↦ φ.ofLp x)
    (DFunLike.congr_fun (majoranaBOp_comp_majoranaAOp j i) ψ)
  have e4 := fun ψ x ↦ congr_arg (fun φ : QubitSpace N ↦ φ.ofLp x)
    (DFunLike.congr_fun (majoranaAOp_comp_majoranaBOp j i) ψ)
  ext ψ x
  have h1 := e1 ψ x; have h2 := e2 ψ x; have h3 := e3 ψ x; have h4 := e4 ψ x
  simp only [diracCreateOp_def, diracAnnihilateOp_def, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.neg_apply, map_sub,
    LinearMap.map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
    smul_eq_mul] at h1 h2 h3 h4 ⊢
  ring_nf at h1 h2 h3 h4 ⊢
  rw [Complex.I_sq]
  linear_combination (1 / 4 : ℂ) * h1 + (1 / 4 : ℂ) * h2 +
    (Complex.I / 4) * h3 + (-Complex.I / 4) * h4

private lemma dirac_pair_eq_majorana {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    diracCreateOp i ∘ₗ diracCreateOp j + diracAnnihilateOp j ∘ₗ diracAnnihilateOp i =
      (Complex.I / 2) • (majoranaBOp i ∘ₗ majoranaAOp j + majoranaAOp i ∘ₗ majoranaBOp j) := by
  have e1 := fun ψ x ↦ congr_arg (fun φ : QubitSpace N ↦ φ.ofLp x)
    (DFunLike.congr_fun (majoranaAOp_comp_majoranaAOp_of_ne hij.symm) ψ)
  have e2 := fun ψ x ↦ congr_arg (fun φ : QubitSpace N ↦ φ.ofLp x)
    (DFunLike.congr_fun (majoranaBOp_comp_majoranaBOp_of_ne hij.symm) ψ)
  have e3 := fun ψ x ↦ congr_arg (fun φ : QubitSpace N ↦ φ.ofLp x)
    (DFunLike.congr_fun (majoranaBOp_comp_majoranaAOp j i) ψ)
  have e4 := fun ψ x ↦ congr_arg (fun φ : QubitSpace N ↦ φ.ofLp x)
    (DFunLike.congr_fun (majoranaAOp_comp_majoranaBOp j i) ψ)
  ext ψ x
  have h1 := e1 ψ x; have h2 := e2 ψ x; have h3 := e3 ψ x; have h4 := e4 ψ x
  simp only [diracCreateOp_def, diracAnnihilateOp_def, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.neg_apply, map_add, map_sub,
    LinearMap.map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
    smul_eq_mul] at h1 h2 h3 h4 ⊢
  ring_nf at h1 h2 h3 h4 ⊢
  rw [Complex.I_sq]
  linear_combination (1 / 4 : ℂ) * h1 + (-1 / 4 : ℂ) * h2 +
    (-Complex.I / 4) * h3 + (-Complex.I / 4) * h4

private lemma commute_pauliYOp {N : ℕ} (i j : Fin N) : Commute (pauliYOp i) (pauliYOp j) :=
  sub_eq_zero.mp (commutatorOp_pauliYOp i j)

private lemma pairwise_commute_pauliYOp {N : ℕ} (s : Set (Fin N)) :
    s.Pairwise (Function.onFun Commute (pauliYOp (n := N))) :=
  fun _ _ _ _ _ ↦ commute_pauliYOp _ _

private lemma noncommProd_pauliYOp_insert {N : ℕ} {a : Fin N} {s : Finset (Fin N)} (ha : a ∉ s) :
    (insert a s).noncommProd pauliYOp (pairwise_commute_pauliYOp _) =
      pauliYOp a * s.noncommProd pauliYOp (pairwise_commute_pauliYOp _) :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ ha

private lemma noncommProd_pauliYOp_commute {N : ℕ} (s : Finset (Fin N))
    {T : QubitSpace N →ₗ[ℂ] QubitSpace N} (hT : ∀ a ∈ s, pauliYOp a * T = T * pauliYOp a) :
    s.noncommProd pauliYOp (pairwise_commute_pauliYOp _) * T =
      T * s.noncommProd pauliYOp (pairwise_commute_pauliYOp _) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty, one_mul, mul_one]
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_assoc,
      ih (fun b hb ↦ hT b (Finset.mem_insert_of_mem hb)), ← mul_assoc,
      hT a (Finset.mem_insert_self a s), mul_assoc]

private lemma noncommProd_pauliYOp_mul_self {N : ℕ} (s : Finset (Fin N)) :
    s.noncommProd pauliYOp (pairwise_commute_pauliYOp _) *
      s.noncommProd pauliYOp (pairwise_commute_pauliYOp _) = 1 := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty, mul_one]
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_assoc,
      ← mul_assoc (s.noncommProd _ _) (pauliYOp a)]
    have hcomm : s.noncommProd pauliYOp (pairwise_commute_pauliYOp _) * pauliYOp a =
        pauliYOp a * s.noncommProd pauliYOp (pairwise_commute_pauliYOp _) :=
      noncommProd_pauliYOp_commute s (fun b _ ↦ commute_pauliYOp b a)
    rw [hcomm, mul_assoc, ← mul_assoc (pauliYOp a),
      show pauliYOp a * pauliYOp a = 1 from pauliYOp_comp_self a, one_mul, ih]

private def basisConj {N : ℕ} (ψ : QubitSpace N) : QubitSpace N :=
  WithLp.toLp 2 (fun x ↦ starRingEnd ℂ (ψ.ofLp x))

private lemma basisConj_noncommProd_pauliYOp {N : ℕ} (s : Finset (Fin N)) (ψ : QubitSpace N) :
    basisConj ((s.noncommProd pauliYOp (pairwise_commute_pauliYOp _)) ψ) =
      ((-1 : ℂ) ^ s.card) •
        (s.noncommProd pauliYOp (pairwise_commute_pauliYOp _)) (basisConj ψ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hY :
        basisConj (pauliYOp a ((s.noncommProd pauliYOp (pairwise_commute_pauliYOp _)) ψ)) =
          -pauliYOp a (basisConj ((s.noncommProd pauliYOp (pairwise_commute_pauliYOp _)) ψ)) := by
      ext x; simp [basisConj]
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_apply_eq_comp, mul_apply_eq_comp,
      Finset.card_insert_of_notMem ha, hY,
      ih, LinearMap.map_smul, pow_succ', neg_one_mul, neg_smul]

private lemma noncommProd_pauliYOp_mul_pauliXOp {N : ℕ} (s : Finset (Fin N)) (i : Fin N) :
    s.noncommProd pauliYOp (pairwise_commute_pauliYOp _) * pauliXOp i =
      (if i ∈ s then (-1 : ℂ) else 1) •
        (pauliXOp i * s.noncommProd pauliYOp (pairwise_commute_pauliYOp _)) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty, one_mul, mul_one]; simp
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_assoc, ih, mul_smul_comm, ← mul_assoc]
    by_cases hai : a = i
    · subst hai
      have hYX : pauliYOp a * pauliXOp a = -(pauliXOp a * pauliYOp a) :=
        eq_neg_of_add_eq_zero_right (anticommutatorOp_pauliXOp_pauliYOp_same a)
      simp [ha, hYX, neg_mul, mul_assoc]
    · have hYX : pauliYOp a * pauliXOp i = pauliXOp i * pauliYOp a :=
        (sub_eq_zero.mp (commutatorOp_pauliXOp_pauliYOp_of_ne (Ne.symm hai))).symm
      simp [Finset.mem_insert, Ne.symm hai, hYX, mul_assoc]

private lemma noncommProd_pauliYOp_mul_pauliZOp {N : ℕ} (s : Finset (Fin N)) (i : Fin N) :
    s.noncommProd pauliYOp (pairwise_commute_pauliYOp _) * pauliZOp i =
      (if i ∈ s then (-1 : ℂ) else 1) •
        (pauliZOp i * s.noncommProd pauliYOp (pairwise_commute_pauliYOp _)) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty, one_mul, mul_one]; simp
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_assoc, ih, mul_smul_comm, ← mul_assoc]
    by_cases hai : a = i
    · subst hai
      have hYZ : pauliYOp a * pauliZOp a = -(pauliZOp a * pauliYOp a) :=
        eq_neg_of_add_eq_zero_left (anticommutatorOp_pauliYOp_pauliZOp_same a)
      simp [ha, hYZ, neg_mul, mul_assoc]
    · have hYZ : pauliYOp a * pauliZOp i = pauliZOp i * pauliYOp a :=
        sub_eq_zero.mp (commutatorOp_pauliYOp_pauliZOp_of_ne hai)
      simp [Finset.mem_insert, Ne.symm hai, hYZ, mul_assoc]

private lemma neg_one_pow_mul_self (N : ℕ) : ((-1 : ℂ) ^ N) * ((-1 : ℂ) ^ N) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

end PrivateHelpers

section Hamiltonians

/-- Open-boundary spin-$1/2$ $XY$ chain Hamiltonian in a transverse magnetic field at $J = 1$:
$$H_{\mathrm{open}}(\gamma, h) = -\sum_{n=0}^{N-2} \Bigl(\frac{1+\gamma}{4} X_n X_{n+1} +
\frac{1-\gamma}{4} Y_n Y_{n+1}\Bigr) - \sum_{n=0}^{N-1} \frac{h}{2} Z_n.$$ -/
noncomputable def xySpinHamiltonianOpen {N : ℕ} (γ h : ℝ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (∑ k : Fin (N - 1),
    -(((1 + γ) / 4 : ℂ) • (pauliXOp ⟨k.1, by omega⟩ ∘ₗ pauliXOp ⟨k.1 + 1, by omega⟩) +
      ((1 - γ) / 4 : ℂ) • (pauliYOp ⟨k.1, by omega⟩ ∘ₗ pauliYOp ⟨k.1 + 1, by omega⟩))) -
    ∑ i : Fin N, ((h / 2 : ℂ) • pauliZOp i)

/-- Definitional expansion of `xySpinHamiltonianOpen`. -/
lemma xySpinHamiltonianOpen_def {N : ℕ} (γ h : ℝ) :
    xySpinHamiltonianOpen (N := N) γ h =
      (∑ k : Fin (N - 1),
        -(((1 + γ) / 4 : ℂ) • (pauliXOp ⟨k.1, by omega⟩ ∘ₗ pauliXOp ⟨k.1 + 1, by omega⟩) +
          ((1 - γ) / 4 : ℂ) • (pauliYOp ⟨k.1, by omega⟩ ∘ₗ pauliYOp ⟨k.1 + 1, by omega⟩))) -
        ∑ i : Fin N, ((h / 2 : ℂ) • pauliZOp i) := by
  dsimp only [xySpinHamiltonianOpen]

/-- Periodic-boundary spin-$1/2$ $XY$ chain Hamiltonian in a transverse magnetic field at $J = 1$:
$0$ for $N = 0$, $-\frac{h}{2} Z_0$ for $N = 1$, and the cyclic sum with neighbor
$j = (i + 1) \bmod N$ for $N \ge 2$. -/
noncomputable def xySpinHamiltonianPeriodic {N : ℕ} (γ h : ℝ) :
    QubitSpace N →ₗ[ℂ] QubitSpace N :=
  match N with
  | 0 => 0
  | 1 => -((h / 2 : ℂ) • pauliZOp (0 : Fin 1))
  | N + 2 =>
    ∑ i : Fin (N + 2),
      -(((1 + γ) / 4 : ℂ) •
          (pauliXOp i ∘ₗ pauliXOp ⟨(i.1 + 1) % (N + 2), Nat.mod_lt _ (by omega)⟩) +
        ((1 - γ) / 4 : ℂ) •
          (pauliYOp i ∘ₗ pauliYOp ⟨(i.1 + 1) % (N + 2), Nat.mod_lt _ (by omega)⟩) +
        ((h / 2 : ℂ) • pauliZOp i))

/-- The open-boundary spin-$1/2$ $XY$ Hamiltonian is symmetric (Hermitian) on `QubitSpace N`. -/
theorem isSymmetric_xySpinHamiltonianOpen {N : ℕ} (γ h : ℝ) :
    (xySpinHamiltonianOpen (N := N) γ h).IsSymmetric := by
  rw [xySpinHamiltonianOpen_def]
  refine LinearMap.IsSymmetric.sub (isSymmetric_sum_fin _ fun k ↦ ?_)
    (isSymmetric_sum_fin _ fun i ↦ ?_)
  · refine isSymmetric_neg (LinearMap.IsSymmetric.add ?_ ?_)
    · have hc : (((1 + γ) / 4 : ℂ)) = (((1 + γ) / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [hc]
      exact isSymmetric_real_smul _ (isSymmetric_comp_of_commute (isSymmetric_pauliXOp _)
        (isSymmetric_pauliXOp _) (sub_eq_zero.mp (commutatorOp_pauliXOp _ _)))
    · have hc : (((1 - γ) / 4 : ℂ)) = (((1 - γ) / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [hc]
      exact isSymmetric_real_smul _ (isSymmetric_comp_of_commute (isSymmetric_pauliYOp _)
        (isSymmetric_pauliYOp _) (sub_eq_zero.mp (commutatorOp_pauliYOp _ _)))
  · have hc : ((h / 2 : ℂ)) = ((h / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc]
    exact isSymmetric_real_smul _ (isSymmetric_pauliZOp i)

/-- The periodic-boundary spin-$1/2$ $XY$ Hamiltonian is symmetric (Hermitian) on
`QubitSpace N`. -/
theorem isSymmetric_xySpinHamiltonianPeriodic {N : ℕ} (γ h : ℝ) :
    (xySpinHamiltonianPeriodic (N := N) γ h).IsSymmetric := by
  cases N with
  | zero => exact isSymmetric_zero
  | succ N =>
    cases N with
    | zero =>
      have hc : ((h / 2 : ℂ)) = ((h / 2 : ℝ) : ℂ) := by push_cast; ring
      dsimp only [xySpinHamiltonianPeriodic]
      rw [hc]
      exact isSymmetric_neg (isSymmetric_real_smul _ (isSymmetric_pauliZOp 0))
    | succ N =>
      dsimp only [xySpinHamiltonianPeriodic]
      refine isSymmetric_sum_fin _ fun i ↦ isSymmetric_neg
        (LinearMap.IsSymmetric.add (LinearMap.IsSymmetric.add ?_ ?_) ?_)
      · have hc : (((1 + γ) / 4 : ℂ)) = (((1 + γ) / 4 : ℝ) : ℂ) := by push_cast; ring
        rw [hc]
        exact isSymmetric_real_smul _ (isSymmetric_comp_of_commute (isSymmetric_pauliXOp _)
          (isSymmetric_pauliXOp _) (sub_eq_zero.mp (commutatorOp_pauliXOp _ _)))
      · have hc : (((1 - γ) / 4 : ℂ)) = (((1 - γ) / 4 : ℝ) : ℂ) := by push_cast; ring
        rw [hc]
        exact isSymmetric_real_smul _ (isSymmetric_comp_of_commute (isSymmetric_pauliYOp _)
          (isSymmetric_pauliYOp _) (sub_eq_zero.mp (commutatorOp_pauliYOp _ _)))
      · have hc : ((h / 2 : ℂ)) = ((h / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hc]
        exact isSymmetric_real_smul _ (isSymmetric_pauliZOp i)

/-- Open-boundary Majorana fermion representation of the $XY$ chain Hamiltonian at $J = 1$. -/
noncomputable def xyMajoranaHamiltonianOpen {N : ℕ} (γ h : ℝ) :
    QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (∑ k : Fin (N - 1),
    -(Complex.I / 4) •
      (((1 + γ : ℂ) • (majoranaBOp ⟨k.1, by omega⟩ ∘ₗ majoranaAOp ⟨k.1 + 1, by omega⟩)) -
        ((1 - γ : ℂ) • (majoranaAOp ⟨k.1, by omega⟩ ∘ₗ majoranaBOp ⟨k.1 + 1, by omega⟩)))) -
    ∑ i : Fin N, (Complex.I / 4) • ((2 * h : ℂ) • (majoranaBOp i ∘ₗ majoranaAOp i))

/-- Definitional expansion of `xyMajoranaHamiltonianOpen`. -/
lemma xyMajoranaHamiltonianOpen_def {N : ℕ} (γ h : ℝ) :
    xyMajoranaHamiltonianOpen (N := N) γ h =
      (∑ k : Fin (N - 1),
        -(Complex.I / 4) •
          (((1 + γ : ℂ) • (majoranaBOp ⟨k.1, by omega⟩ ∘ₗ majoranaAOp ⟨k.1 + 1, by omega⟩)) -
            ((1 - γ : ℂ) • (majoranaAOp ⟨k.1, by omega⟩ ∘ₗ majoranaBOp ⟨k.1 + 1, by omega⟩)))) -
        ∑ i : Fin N, (Complex.I / 4) • ((2 * h : ℂ) • (majoranaBOp i ∘ₗ majoranaAOp i)) := by
  dsimp only [xyMajoranaHamiltonianOpen]

/-- Open-boundary spinless Dirac fermion representation of the $XY$ chain Hamiltonian at $J = 1$. -/
noncomputable def xyDiracHamiltonianOpen {N : ℕ} (γ h : ℝ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (∑ k : Fin (N - 1),
    -((1 / 2 : ℂ) •
      ((diracCreateOp ⟨k.1, by omega⟩ ∘ₗ diracAnnihilateOp ⟨k.1 + 1, by omega⟩ +
        diracCreateOp ⟨k.1 + 1, by omega⟩ ∘ₗ diracAnnihilateOp ⟨k.1, by omega⟩) +
        (γ : ℂ) •
          (diracCreateOp ⟨k.1, by omega⟩ ∘ₗ diracCreateOp ⟨k.1 + 1, by omega⟩ +
            diracAnnihilateOp ⟨k.1 + 1, by omega⟩ ∘ₗ diracAnnihilateOp ⟨k.1, by omega⟩)))) -
    ∑ i : Fin N,
      (h : ℂ) • (diracCreateOp i ∘ₗ diracAnnihilateOp i - ((1 / 2 : ℂ) • LinearMap.id))

/-- Definitional expansion of `xyDiracHamiltonianOpen`. -/
lemma xyDiracHamiltonianOpen_def {N : ℕ} (γ h : ℝ) :
    xyDiracHamiltonianOpen (N := N) γ h =
      (∑ k : Fin (N - 1),
        -((1 / 2 : ℂ) •
          ((diracCreateOp ⟨k.1, by omega⟩ ∘ₗ diracAnnihilateOp ⟨k.1 + 1, by omega⟩ +
            diracCreateOp ⟨k.1 + 1, by omega⟩ ∘ₗ diracAnnihilateOp ⟨k.1, by omega⟩) +
            (γ : ℂ) •
              (diracCreateOp ⟨k.1, by omega⟩ ∘ₗ diracCreateOp ⟨k.1 + 1, by omega⟩ +
                diracAnnihilateOp ⟨k.1 + 1, by omega⟩ ∘ₗ diracAnnihilateOp ⟨k.1, by omega⟩)))) -
        ∑ i : Fin N,
          (h : ℂ) • (diracCreateOp i ∘ₗ diracAnnihilateOp i - ((1 / 2 : ℂ) • LinearMap.id)) := by
  dsimp only [xyDiracHamiltonianOpen]

/-- **Exact Spin–Majorana Jordan–Wigner Equivalence**: for all $N, \gamma, h$, the open-chain
spin-$1/2$ $XY$ Hamiltonian equals the open-chain Majorana Hamiltonian. -/
theorem xySpinHamiltonianOpen_eq_xyMajoranaHamiltonianOpen {N : ℕ} (γ h : ℝ) :
    xySpinHamiltonianOpen (N := N) γ h = xyMajoranaHamiltonianOpen (N := N) γ h := by
  rw [xySpinHamiltonianOpen_def, xyMajoranaHamiltonianOpen_def]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pauliXOp_comp_pauliXOp_of_succ rfl, pauliYOp_comp_pauliYOp_of_succ rfl]
    ext ψ x
    simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp i, smul_smul, smul_smul]
    congr 1; ring

/-- **Exact Dirac–Majorana Fermion Equivalence**: for all $N, \gamma, h$, the open-chain
Dirac fermion $XY$ Hamiltonian equals the open-chain Majorana Hamiltonian. -/
theorem xyDiracHamiltonianOpen_eq_xyMajoranaHamiltonianOpen {N : ℕ} (γ h : ℝ) :
    xyDiracHamiltonianOpen (N := N) γ h = xyMajoranaHamiltonianOpen (N := N) γ h := by
  rw [xyDiracHamiltonianOpen_def, xyMajoranaHamiltonianOpen_def]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : (⟨k.1, by omega⟩ : Fin N) ≠ ⟨k.1 + 1, by omega⟩ := fun e ↦ by
      have := congr_arg Fin.val e; dsimp at this; omega
    rw [dirac_hop_eq_majorana hne, dirac_pair_eq_majorana hne]
    ext ψ x
    simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diracCreateOp_comp_diracAnnihilateOp i,
      pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp i]
    ext ψ x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- **Periodic Boundary Decomposition**: for $N = M + 2 \ge 2$, the periodic spin-$1/2$ $XY$
Hamiltonian decomposes as the open Majorana Hamiltonian plus the boundary bond coupling sites
$\mathrm{last} = M + 1$ and $0$. -/
theorem xySpinHamiltonianPeriodic_eq_xyMajoranaHamiltonianOpen_add_boundary
    {M : ℕ} (γ h : ℝ) :
    let last : Fin (M + 2) := Fin.last (M + 1)
    let first : Fin (M + 2) := 0
    xySpinHamiltonianPeriodic (N := M + 2) γ h =
      xyMajoranaHamiltonianOpen (N := M + 2) γ h -
        (((1 + γ) / 4 : ℂ) • (pauliXOp last ∘ₗ pauliXOp first) +
          ((1 - γ) / 4 : ℂ) • (pauliYOp last ∘ₗ pauliYOp first)) := by
  dsimp only [xySpinHamiltonianPeriodic]
  rw [← xySpinHamiltonianOpen_eq_xyMajoranaHamiltonianOpen, xySpinHamiltonianOpen_def]
  have hsum :
      (∑ i : Fin (M + 2),
        -(((1 + γ) / 4 : ℂ) •
            (pauliXOp i ∘ₗ pauliXOp ⟨(i.1 + 1) % (M + 2), Nat.mod_lt _ (by omega)⟩) +
          ((1 - γ) / 4 : ℂ) •
            (pauliYOp i ∘ₗ pauliYOp ⟨(i.1 + 1) % (M + 2), Nat.mod_lt _ (by omega)⟩) +
          ((h / 2 : ℂ) • pauliZOp i))) =
      (∑ i : Fin (M + 2),
        -(((1 + γ) / 4 : ℂ) •
            (pauliXOp i ∘ₗ pauliXOp ⟨(i.1 + 1) % (M + 2), Nat.mod_lt _ (by omega)⟩) +
          ((1 - γ) / 4 : ℂ) •
            (pauliYOp i ∘ₗ pauliYOp ⟨(i.1 + 1) % (M + 2), Nat.mod_lt _ (by omega)⟩))) -
      ∑ i : Fin (M + 2), ((h / 2 : ℂ) • pauliZOp i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; abel
  rw [hsum, Fin.sum_univ_castSucc (f := fun i : Fin (M + 2) ↦
    -(((1 + γ) / 4 : ℂ) •
        (pauliXOp i ∘ₗ pauliXOp ⟨(i.1 + 1) % (M + 2), Nat.mod_lt _ (by omega)⟩) +
      ((1 - γ) / 4 : ℂ) •
        (pauliYOp i ∘ₗ pauliYOp ⟨(i.1 + 1) % (M + 2), Nat.mod_lt _ (by omega)⟩)))]
  have hlast_fin :
      (⟨((Fin.last (M + 1)).1 + 1) % (M + 2), Nat.mod_lt _ (by omega)⟩ : Fin (M + 2)) = 0 := by
    ext; simp
  rw [hlast_fin, ← sub_eq_add_neg, sub_right_comm]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_fin :
      (⟨(k.castSucc.1 + 1) % (M + 2), Nat.mod_lt _ (by omega)⟩ : Fin (M + 2)) =
        ⟨k.1 + 1, by omega⟩ := by
    ext; simp only [Fin.val_castSucc]; exact Nat.mod_eq_of_lt (by omega)
  rw [hk_fin]; rfl

/-- General open-boundary inhomogeneous spin-$1/2$ $XY$ Hamiltonian with coupling $J$, bond
hoppings $t_k$, anisotropy $\gamma$, and site fields $h_i$ (`\eqref{XYFermi}`):
$$H = -\sum_{k=0}^{N-2} \frac{J}{4}\bigl[(t_k + \gamma) X_k X_{k+1} +
(t_k - \gamma) Y_k Y_{k+1}\bigr] - \sum_{i=0}^{N-1} \frac{h_i}{2} Z_i.$$ -/
noncomputable def xySpinHamiltonianGeneralOpen {N : ℕ} (J : ℝ) (t : Fin (N - 1) → ℝ)
    (γ : ℝ) (h : Fin N → ℝ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (∑ k : Fin (N - 1),
    -((J * (t k + γ) / 4 : ℂ) • (pauliXOp ⟨k.1, by omega⟩ ∘ₗ pauliXOp ⟨k.1 + 1, by omega⟩) +
      (J * (t k - γ) / 4 : ℂ) • (pauliYOp ⟨k.1, by omega⟩ ∘ₗ pauliYOp ⟨k.1 + 1, by omega⟩))) -
    ∑ i : Fin N, ((h i / 2 : ℂ) • pauliZOp i)

/-- Definitional expansion of `xySpinHamiltonianGeneralOpen`. -/
lemma xySpinHamiltonianGeneralOpen_def {N : ℕ} (J : ℝ) (t : Fin (N - 1) → ℝ)
    (γ : ℝ) (h : Fin N → ℝ) :
    xySpinHamiltonianGeneralOpen (N := N) J t γ h =
      (∑ k : Fin (N - 1),
        -((J * (t k + γ) / 4 : ℂ) •
            (pauliXOp ⟨k.1, by omega⟩ ∘ₗ pauliXOp ⟨k.1 + 1, by omega⟩) +
          (J * (t k - γ) / 4 : ℂ) •
            (pauliYOp ⟨k.1, by omega⟩ ∘ₗ pauliYOp ⟨k.1 + 1, by omega⟩))) -
        ∑ i : Fin N, ((h i / 2 : ℂ) • pauliZOp i) := by
  dsimp only [xySpinHamiltonianGeneralOpen]

/-- Hermiticity (`IsSymmetric`) of `xySpinHamiltonianGeneralOpen`. -/
theorem isSymmetric_xySpinHamiltonianGeneralOpen {N : ℕ} (J : ℝ) (t : Fin (N - 1) → ℝ)
    (γ : ℝ) (h : Fin N → ℝ) :
    (xySpinHamiltonianGeneralOpen (N := N) J t γ h).IsSymmetric := by
  rw [xySpinHamiltonianGeneralOpen_def]
  refine LinearMap.IsSymmetric.sub (isSymmetric_sum_fin _ fun k ↦ ?_)
    (isSymmetric_sum_fin _ fun i ↦ ?_)
  · refine isSymmetric_neg (LinearMap.IsSymmetric.add ?_ ?_)
    · have hc : (J * (t k + γ) / 4 : ℂ) = ((J * (t k + γ) / 4 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hc]
      exact isSymmetric_real_smul _ (isSymmetric_comp_of_commute (isSymmetric_pauliXOp _)
        (isSymmetric_pauliXOp _) (sub_eq_zero.mp (commutatorOp_pauliXOp _ _)))
    · have hc : (J * (t k - γ) / 4 : ℂ) = ((J * (t k - γ) / 4 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hc]
      exact isSymmetric_real_smul _ (isSymmetric_comp_of_commute (isSymmetric_pauliYOp _)
        (isSymmetric_pauliYOp _) (sub_eq_zero.mp (commutatorOp_pauliYOp _ _)))
  · have hc : (h i / 2 : ℂ) = ((h i / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc]
    exact isSymmetric_real_smul _ (isSymmetric_pauliZOp i)

/-- General inhomogeneous open-chain Majorana Hamiltonian with parameters
$(J, t_k, \gamma, h_i)$. -/
noncomputable def xyMajoranaHamiltonianGeneralOpen {N : ℕ} (J : ℝ) (t : Fin (N - 1) → ℝ)
    (γ : ℝ) (h : Fin N → ℝ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (∑ k : Fin (N - 1),
    -(Complex.I * J / 4) •
      (((t k + γ : ℂ) • (majoranaBOp ⟨k.1, by omega⟩ ∘ₗ majoranaAOp ⟨k.1 + 1, by omega⟩)) -
        ((t k - γ : ℂ) • (majoranaAOp ⟨k.1, by omega⟩ ∘ₗ majoranaBOp ⟨k.1 + 1, by omega⟩)))) -
    ∑ i : Fin N, (Complex.I / 4) • ((2 * h i : ℂ) • (majoranaBOp i ∘ₗ majoranaAOp i))

/-- Definitional expansion of `xyMajoranaHamiltonianGeneralOpen`. -/
lemma xyMajoranaHamiltonianGeneralOpen_def {N : ℕ} (J : ℝ) (t : Fin (N - 1) → ℝ)
    (γ : ℝ) (h : Fin N → ℝ) :
    xyMajoranaHamiltonianGeneralOpen (N := N) J t γ h =
      (∑ k : Fin (N - 1),
        -(Complex.I * J / 4) •
          (((t k + γ : ℂ) • (majoranaBOp ⟨k.1, by omega⟩ ∘ₗ majoranaAOp ⟨k.1 + 1, by omega⟩)) -
            ((t k - γ : ℂ) •
              (majoranaAOp ⟨k.1, by omega⟩ ∘ₗ majoranaBOp ⟨k.1 + 1, by omega⟩)))) -
        ∑ i : Fin N, (Complex.I / 4) • ((2 * h i : ℂ) • (majoranaBOp i ∘ₗ majoranaAOp i)) := by
  dsimp only [xyMajoranaHamiltonianGeneralOpen]

/-- General open-boundary inhomogeneous spinless Dirac fermion Hamiltonian (`\eqref{XYFermi}`):
$$H = -\sum_{k=0}^{N-2} \frac{J}{2}\bigl[t_k (c_k^\dagger c_{k+1} + c_{k+1}^\dagger c_k) +
\gamma (c_k^\dagger c_{k+1}^\dagger + c_{k+1} c_k)\bigr] -
\sum_{i=0}^{N-1} h_i\bigl(c_i^\dagger c_i - \frac{1}{2}\bigr).$$ -/
noncomputable def xyDiracHamiltonianGeneralOpen {N : ℕ} (J : ℝ) (t : Fin (N - 1) → ℝ)
    (γ : ℝ) (h : Fin N → ℝ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (∑ k : Fin (N - 1),
    -((J / 2 : ℂ) •
      ((t k : ℂ) •
          (diracCreateOp ⟨k.1, by omega⟩ ∘ₗ diracAnnihilateOp ⟨k.1 + 1, by omega⟩ +
            diracCreateOp ⟨k.1 + 1, by omega⟩ ∘ₗ diracAnnihilateOp ⟨k.1, by omega⟩) +
        (γ : ℂ) •
          (diracCreateOp ⟨k.1, by omega⟩ ∘ₗ diracCreateOp ⟨k.1 + 1, by omega⟩ +
            diracAnnihilateOp ⟨k.1 + 1, by omega⟩ ∘ₗ diracAnnihilateOp ⟨k.1, by omega⟩)))) -
    ∑ i : Fin N,
      (h i : ℂ) • (diracCreateOp i ∘ₗ diracAnnihilateOp i - ((1 / 2 : ℂ) • LinearMap.id))

/-- Definitional expansion of `xyDiracHamiltonianGeneralOpen`. -/
lemma xyDiracHamiltonianGeneralOpen_def {N : ℕ} (J : ℝ) (t : Fin (N - 1) → ℝ)
    (γ : ℝ) (h : Fin N → ℝ) :
    xyDiracHamiltonianGeneralOpen (N := N) J t γ h =
      (∑ k : Fin (N - 1),
        -((J / 2 : ℂ) •
          ((t k : ℂ) •
              (diracCreateOp ⟨k.1, by omega⟩ ∘ₗ diracAnnihilateOp ⟨k.1 + 1, by omega⟩ +
                diracCreateOp ⟨k.1 + 1, by omega⟩ ∘ₗ diracAnnihilateOp ⟨k.1, by omega⟩) +
            (γ : ℂ) •
              (diracCreateOp ⟨k.1, by omega⟩ ∘ₗ diracCreateOp ⟨k.1 + 1, by omega⟩ +
                diracAnnihilateOp ⟨k.1 + 1, by omega⟩ ∘ₗ diracAnnihilateOp ⟨k.1, by omega⟩)))) -
        ∑ i : Fin N,
          (h i : ℂ) • (diracCreateOp i ∘ₗ diracAnnihilateOp i - ((1 / 2 : ℂ) • LinearMap.id)) := by
  dsimp only [xyDiracHamiltonianGeneralOpen]

/-- **General Open Spin–Majorana Jordan–Wigner Equivalence**:
`xySpinHamiltonianGeneralOpen J t γ h = xyMajoranaHamiltonianGeneralOpen J t γ h`. -/
theorem xySpinHamiltonianGeneralOpen_eq_xyMajoranaHamiltonianGeneralOpen {N : ℕ} (J : ℝ)
    (t : Fin (N - 1) → ℝ) (γ : ℝ) (h : Fin N → ℝ) :
    xySpinHamiltonianGeneralOpen (N := N) J t γ h =
      xyMajoranaHamiltonianGeneralOpen (N := N) J t γ h := by
  rw [xySpinHamiltonianGeneralOpen_def, xyMajoranaHamiltonianGeneralOpen_def]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pauliXOp_comp_pauliXOp_of_succ rfl, pauliYOp_comp_pauliYOp_of_succ rfl]
    ext ψ x
    simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp i, smul_smul, smul_smul]
    congr 1; ring

/-- **General Open Dirac–Majorana Equivalence**:
`xyDiracHamiltonianGeneralOpen J t γ h = xyMajoranaHamiltonianGeneralOpen J t γ h`. -/
theorem xyDiracHamiltonianGeneralOpen_eq_xyMajoranaHamiltonianGeneralOpen {N : ℕ} (J : ℝ)
    (t : Fin (N - 1) → ℝ) (γ : ℝ) (h : Fin N → ℝ) :
    xyDiracHamiltonianGeneralOpen (N := N) J t γ h =
      xyMajoranaHamiltonianGeneralOpen (N := N) J t γ h := by
  rw [xyDiracHamiltonianGeneralOpen_def, xyMajoranaHamiltonianGeneralOpen_def]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : (⟨k.1, by omega⟩ : Fin N) ≠ ⟨k.1 + 1, by omega⟩ := fun e ↦ by
      have := congr_arg Fin.val e; dsimp at this; omega
    rw [dirac_hop_eq_majorana hne, dirac_pair_eq_majorana hne]
    ext ψ x
    simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diracCreateOp_comp_diracAnnihilateOp i,
      pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp i]
    ext ψ x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- **General Open Spin–Dirac Jordan–Wigner Equivalence** (`\eqref{XYFermi}`):
`xySpinHamiltonianGeneralOpen J t γ h = xyDiracHamiltonianGeneralOpen J t γ h`. -/
theorem xySpinHamiltonianGeneralOpen_eq_xyDiracHamiltonianGeneralOpen {N : ℕ} (J : ℝ)
    (t : Fin (N - 1) → ℝ) (γ : ℝ) (h : Fin N → ℝ) :
    xySpinHamiltonianGeneralOpen (N := N) J t γ h =
      xyDiracHamiltonianGeneralOpen (N := N) J t γ h :=
  (xySpinHamiltonianGeneralOpen_eq_xyMajoranaHamiltonianGeneralOpen J t γ h).trans
    (xyDiracHamiltonianGeneralOpen_eq_xyMajoranaHamiltonianGeneralOpen J t γ h).symm

/-- Specialization of `xySpinHamiltonianGeneralOpen` to uniform $J = 1, t_k = 1, h_i = h$. -/
lemma xySpinHamiltonianGeneralOpen_one_const {N : ℕ} (γ h : ℝ) :
    xySpinHamiltonianGeneralOpen (N := N) 1 (fun _ ↦ 1) γ (fun _ ↦ h) =
      xySpinHamiltonianOpen (N := N) γ h := by
  rw [xySpinHamiltonianGeneralOpen_def, xySpinHamiltonianOpen_def]; simp

/-- Specialization of `xyMajoranaHamiltonianGeneralOpen` to uniform $J = 1, t_k = 1, h_i = h$. -/
lemma xyMajoranaHamiltonianGeneralOpen_one_const {N : ℕ} (γ h : ℝ) :
    xyMajoranaHamiltonianGeneralOpen (N := N) 1 (fun _ ↦ 1) γ (fun _ ↦ h) =
      xyMajoranaHamiltonianOpen (N := N) γ h := by
  rw [xyMajoranaHamiltonianGeneralOpen_def, xyMajoranaHamiltonianOpen_def]; simp

/-- Specialization of `xyDiracHamiltonianGeneralOpen` to uniform $J = 1, t_k = 1, h_i = h$. -/
lemma xyDiracHamiltonianGeneralOpen_one_const {N : ℕ} (γ h : ℝ) :
    xyDiracHamiltonianGeneralOpen (N := N) 1 (fun _ ↦ 1) γ (fun _ ↦ h) =
      xyDiracHamiltonianOpen (N := N) γ h := by
  rw [xyDiracHamiltonianGeneralOpen_def, xyDiracHamiltonianOpen_def]; simp

end Hamiltonians

section ParitySymmetry

/-- Global $(x, y)$-inversion parity operator $\hat\pi_2 = O_z(N) = \prod_{l=0}^{N-1} Z_l$ on
`QubitSpace N`. -/
def xyParityOp (N : ℕ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  jordanWignerStringOp N

/-- Definitional expansion of `xyParityOp N`. -/
lemma xyParityOp_def (N : ℕ) :
    xyParityOp N = jordanWignerStringOp N := by
  dsimp only [xyParityOp]

private lemma noncommProd_pauliZOp_eq_jordanWignerStringOp {N : ℕ} (k : ℕ) :
    (Finset.univ.filter fun l : Fin N ↦ l.1 < k).noncommProd pauliZOp
        (pairwise_commute_pauliZOp _) = jordanWignerStringOp (N := N) k := by
  ext ψ x
  have hact : ∀ (S : Finset (Fin N))
      (hcomm : (S : Set (Fin N)).Pairwise (Function.onFun Commute (pauliZOp (n := N)))),
      ((S.noncommProd pauliZOp hcomm) ψ).ofLp x =
        (∏ l ∈ S, (bitSpin (x l) : ℂ)) * ψ.ofLp x := by
    intro S hcomm; classical induction S using Finset.induction_on with
    | empty => simp [Finset.noncommProd_empty]
    | @insert a s has ih =>
      rw [Finset.noncommProd_insert_of_notMem s a pauliZOp hcomm has, mul_apply_eq_comp,
        pauliZOp_apply, ih, Finset.prod_insert has, mul_assoc]
  rw [hact, jordanWignerStringOp_apply]

/-- Majorana bilinear product representation of the Jordan–Wigner string operator (`\eqref{Oz}`):
$$O_z(k) = \prod_{l < k} [i b_l a_l].$$ -/
theorem jordanWignerStringOp_eq_noncommProd_majorana {N : ℕ} (k : ℕ) :
    jordanWignerStringOp (N := N) k =
      (Finset.univ.filter fun l : Fin N ↦ l.1 < k).noncommProd
        (fun l ↦ Complex.I • (majoranaBOp l ∘ₗ majoranaAOp l))
        (pairwise_commute_I_smul_majoranaBOp_comp_majoranaAOp _) := by
  rw [← noncommProd_pauliZOp_eq_jordanWignerStringOp k]
  induction (Finset.univ.filter fun l : Fin N ↦ l.1 < k) using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty, Finset.noncommProd_empty]
  | @insert a s has ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ has,
      Finset.noncommProd_insert_of_notMem _ _ _ _ has,
      pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp a, ih]

/-- Majorana bilinear product representation of global parity (`\eqref{Oz}`):
$$\hat\pi_2 = O_z(N) = \prod_{l=0}^{N-1} [i b_l a_l].$$ -/
theorem xyParityOp_eq_noncommProd_majorana (N : ℕ) :
    xyParityOp N =
      Finset.univ.noncommProd (fun l : Fin N ↦ Complex.I • (majoranaBOp l ∘ₗ majoranaAOp l))
        (pairwise_commute_I_smul_majoranaBOp_comp_majoranaAOp _) := by
  have huniv : Finset.univ.filter (fun l : Fin N ↦ l.1 < N) = Finset.univ := by
    ext l; simp
  rw [xyParityOp_def, jordanWignerStringOp_eq_noncommProd_majorana N, huniv]

/-- Periodic boundary Jordan–Wigner twist for $X_{N-1} X_0$ ($N = M + 2 \ge 2$):
$$X_{N-1} X_0 = -(-1)^N O_z(N)\,(i b_{N-1} a_0).$$ -/
theorem pauliXOp_last_comp_zero_eq {M : ℕ} :
    pauliXOp (Fin.last (M + 1)) ∘ₗ pauliXOp (0 : Fin (M + 2)) =
      -((-1 : ℂ) ^ (M + 2)) •
        (xyParityOp (M + 2) ∘ₗ
          (Complex.I • (majoranaBOp (Fin.last (M + 1)) ∘ₗ majoranaAOp 0))) := by
  let last : Fin (M + 2) := Fin.last (M + 1)
  have hS : xyParityOp (M + 2) = jordanWignerStringOp (M + 1) ∘ₗ pauliZOp last := by
    rw [xyParityOp_def]; exact jordanWignerStringOp_succ (show M + 1 < M + 2 by omega)
  have hZa : pauliZOp last ∘ₗ (Complex.I • majoranaBOp last) = majoranaAOp last := by
    rw [pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp last, LinearMap.smul_comp,
      LinearMap.comp_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    have hanti : majoranaAOp last ∘ₗ majoranaBOp last = -(majoranaBOp last ∘ₗ majoranaAOp last) :=
      eq_neg_of_add_eq_zero_left (anticommutatorOp_majoranaAOp_majoranaBOp last last)
    rw [LinearMap.comp_assoc, hanti, LinearMap.comp_neg, neg_neg, ← LinearMap.comp_assoc,
      majoranaBOp_comp_self, LinearMap.id_comp]
  have hrhs : xyParityOp (M + 2) ∘ₗ
      (Complex.I • (majoranaBOp last ∘ₗ majoranaAOp 0)) =
      jordanWignerStringOp (M + 1) ∘ₗ (majoranaAOp last ∘ₗ majoranaAOp 0) := by
    calc xyParityOp (M + 2) ∘ₗ (Complex.I • (majoranaBOp last ∘ₗ majoranaAOp 0))
        = (jordanWignerStringOp (M + 1) ∘ₗ pauliZOp last) ∘ₗ
            ((Complex.I • majoranaBOp last) ∘ₗ majoranaAOp 0) := by
          rw [hS, LinearMap.smul_comp]
      _ = jordanWignerStringOp (M + 1) ∘ₗ
            ((pauliZOp last ∘ₗ (Complex.I • majoranaBOp last)) ∘ₗ majoranaAOp 0) := by
          simp only [LinearMap.comp_assoc]
      _ = jordanWignerStringOp (M + 1) ∘ₗ (majoranaAOp last ∘ₗ majoranaAOp 0) := by rw [hZa]
  have hX0 : pauliXOp (0 : Fin (M + 2)) = majoranaAOp 0 := by
    rw [pauliXOp_eq_jordanWignerStringOp_comp_majoranaAOp]; simp [jordanWignerStringOp_zero]
  have hXlast : pauliXOp last =
      ((-1 : ℂ) ^ (M + 1)) • (jordanWignerStringOp (M + 1) ∘ₗ majoranaAOp last) := by
    rw [pauliXOp_eq_jordanWignerStringOp_comp_majoranaAOp]; rfl
  rw [hrhs, hXlast, hX0, LinearMap.smul_comp, LinearMap.comp_assoc]
  congr 1; rw [pow_succ _ (M + 1)]; ring

/-- Periodic boundary Jordan–Wigner twist for $Y_{N-1} Y_0$ ($N = M + 2 \ge 2$):
$$Y_{N-1} Y_0 = -(-1)^N O_z(N)\,(-i a_{N-1} b_0).$$ -/
theorem pauliYOp_last_comp_zero_eq {M : ℕ} :
    pauliYOp (Fin.last (M + 1)) ∘ₗ pauliYOp (0 : Fin (M + 2)) =
      -((-1 : ℂ) ^ (M + 2)) •
        (xyParityOp (M + 2) ∘ₗ
          ((-Complex.I) • (majoranaAOp (Fin.last (M + 1)) ∘ₗ majoranaBOp 0))) := by
  let last : Fin (M + 2) := Fin.last (M + 1)
  have hS : xyParityOp (M + 2) = jordanWignerStringOp (M + 1) ∘ₗ pauliZOp last := by
    rw [xyParityOp_def]; exact jordanWignerStringOp_succ (show M + 1 < M + 2 by omega)
  have hZb : pauliZOp last ∘ₗ ((-Complex.I) • majoranaAOp last) = majoranaBOp last := by
    rw [pauliZOp_eq_I_smul_majoranaBOp_comp_majoranaAOp last, LinearMap.smul_comp,
      LinearMap.comp_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul,
      LinearMap.comp_assoc, majoranaAOp_comp_self, LinearMap.comp_id]
  have hrhs : xyParityOp (M + 2) ∘ₗ
      ((-Complex.I) • (majoranaAOp last ∘ₗ majoranaBOp 0)) =
      jordanWignerStringOp (M + 1) ∘ₗ (majoranaBOp last ∘ₗ majoranaBOp 0) := by
    calc xyParityOp (M + 2) ∘ₗ ((-Complex.I) • (majoranaAOp last ∘ₗ majoranaBOp 0))
        = (jordanWignerStringOp (M + 1) ∘ₗ pauliZOp last) ∘ₗ
            (((-Complex.I) • majoranaAOp last) ∘ₗ majoranaBOp 0) := by
          rw [hS, LinearMap.smul_comp]
      _ = jordanWignerStringOp (M + 1) ∘ₗ
            ((pauliZOp last ∘ₗ ((-Complex.I) • majoranaAOp last)) ∘ₗ majoranaBOp 0) := by
          simp only [LinearMap.comp_assoc]
      _ = jordanWignerStringOp (M + 1) ∘ₗ (majoranaBOp last ∘ₗ majoranaBOp 0) := by rw [hZb]
  have hY0 : pauliYOp (0 : Fin (M + 2)) = majoranaBOp 0 := by
    rw [pauliYOp_eq_jordanWignerStringOp_comp_majoranaBOp]; simp [jordanWignerStringOp_zero]
  have hYlast : pauliYOp last =
      ((-1 : ℂ) ^ (M + 1)) • (jordanWignerStringOp (M + 1) ∘ₗ majoranaBOp last) := by
    rw [pauliYOp_eq_jordanWignerStringOp_comp_majoranaBOp]; rfl
  rw [hrhs, hYlast, hY0, LinearMap.smul_comp, LinearMap.comp_assoc]
  congr 1; rw [pow_succ _ (M + 1)]; ring

/-- The global parity operator $\hat\pi_2 = O_z(N)$ is symmetric (Hermitian). -/
theorem isSymmetric_xyParityOp (N : ℕ) : (xyParityOp N).IsSymmetric :=
  isSymmetric_jordanWignerStringOp N

/-- The global parity operator $\hat\pi_2 = O_z(N)$ is an involution:
$\hat\pi_2 \circ \hat\pi_2 = \mathrm{id}$. -/
@[simp]
theorem xyParityOp_comp_self (N : ℕ) :
    xyParityOp N ∘ₗ xyParityOp N = LinearMap.id :=
  jordanWignerStringOp_comp_self N

/-- Conjugating $X_i$ by $\hat\pi_2$ flips its sign: $\hat\pi_2 X_i \hat\pi_2 = -X_i$. -/
@[simp]
theorem xyParityOp_comp_pauliXOp_comp_xyParityOp {N : ℕ} (i : Fin N) :
    xyParityOp N ∘ₗ pauliXOp i ∘ₗ xyParityOp N = -pauliXOp i := by
  rw [xyParityOp_def, ← LinearMap.comp_assoc, jordanWignerStringOp_comp_pauliXOp_of_lt i.2,
    LinearMap.neg_comp, LinearMap.comp_assoc, jordanWignerStringOp_comp_self, LinearMap.comp_id]

/-- Conjugating $Y_i$ by $\hat\pi_2$ flips its sign: $\hat\pi_2 Y_i \hat\pi_2 = -Y_i$. -/
@[simp]
theorem xyParityOp_comp_pauliYOp_comp_xyParityOp {N : ℕ} (i : Fin N) :
    xyParityOp N ∘ₗ pauliYOp i ∘ₗ xyParityOp N = -pauliYOp i := by
  rw [xyParityOp_def, ← LinearMap.comp_assoc, jordanWignerStringOp_comp_pauliYOp_of_lt i.2,
    LinearMap.neg_comp, LinearMap.comp_assoc, jordanWignerStringOp_comp_self, LinearMap.comp_id]

/-- Conjugating $Z_i$ by $\hat\pi_2$ leaves it invariant: $\hat\pi_2 Z_i \hat\pi_2 = Z_i$. -/
@[simp]
theorem xyParityOp_comp_pauliZOp_comp_xyParityOp {N : ℕ} (i : Fin N) :
    xyParityOp N ∘ₗ pauliZOp i ∘ₗ xyParityOp N = pauliZOp i := by
  rw [xyParityOp_def, ← LinearMap.comp_assoc, jordanWignerStringOp_comp_pauliZOp,
    LinearMap.comp_assoc, jordanWignerStringOp_comp_self, LinearMap.comp_id]

private lemma xyParityOp_comm_pauliXOp_comp {N : ℕ} (i j : Fin N) :
    xyParityOp N ∘ₗ (pauliXOp i ∘ₗ pauliXOp j) = (pauliXOp i ∘ₗ pauliXOp j) ∘ₗ xyParityOp N := by
  rw [xyParityOp_def, ← LinearMap.comp_assoc, jordanWignerStringOp_comp_pauliXOp_of_lt i.2,
    LinearMap.neg_comp, LinearMap.comp_assoc, jordanWignerStringOp_comp_pauliXOp_of_lt j.2,
    LinearMap.comp_neg, neg_neg, ← LinearMap.comp_assoc]

private lemma xyParityOp_comm_pauliYOp_comp {N : ℕ} (i j : Fin N) :
    xyParityOp N ∘ₗ (pauliYOp i ∘ₗ pauliYOp j) = (pauliYOp i ∘ₗ pauliYOp j) ∘ₗ xyParityOp N := by
  rw [xyParityOp_def, ← LinearMap.comp_assoc, jordanWignerStringOp_comp_pauliYOp_of_lt i.2,
    LinearMap.neg_comp, LinearMap.comp_assoc, jordanWignerStringOp_comp_pauliYOp_of_lt j.2,
    LinearMap.comp_neg, neg_neg, ← LinearMap.comp_assoc]

/-- **Global $\mathbb{Z}_2$ Parity Conservation (Open Chain)**: $[\hat\pi_2, H_{\mathrm{open}}] = 0$
for all $N, \gamma, h$. -/
theorem commutatorOp_xyParityOp_xySpinHamiltonianOpen {N : ℕ} (γ h : ℝ) :
    commutatorOp (xyParityOp N) (xySpinHamiltonianOpen (N := N) γ h) = 0 := by
  rw [commutatorOp_def, sub_eq_zero, xySpinHamiltonianOpen_def]
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.sum_apply, map_sub, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hX := DFunLike.congr_fun
      (xyParityOp_comm_pauliXOp_comp (⟨k.1, by omega⟩ : Fin N) ⟨k.1 + 1, by omega⟩) ψ
    have hY := DFunLike.congr_fun
      (xyParityOp_comm_pauliYOp_comp (⟨k.1, by omega⟩ : Fin N) ⟨k.1 + 1, by omega⟩) ψ
    simp only [LinearMap.comp_apply] at hX hY
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
      map_neg, map_add, LinearMap.map_smul, hX, hY]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hZ := DFunLike.congr_fun (jordanWignerStringOp_comp_pauliZOp N i) ψ
    simp only [LinearMap.comp_apply] at hZ
    simp only [LinearMap.smul_apply, LinearMap.map_smul, xyParityOp_def, hZ]

/-- **Global $\mathbb{Z}_2$ Parity Conservation (Periodic Chain)**:
$[\hat\pi_2, H_{\mathrm{per}}] = 0$ for all $N, \gamma, h$. -/
theorem commutatorOp_xyParityOp_xySpinHamiltonianPeriodic {N : ℕ} (γ h : ℝ) :
    commutatorOp (xyParityOp N) (xySpinHamiltonianPeriodic (N := N) γ h) = 0 := by
  cases N with
  | zero => simp [xySpinHamiltonianPeriodic]
  | succ N =>
    cases N with
    | zero =>
      dsimp only [xySpinHamiltonianPeriodic]
      rw [commutatorOp_def, sub_eq_zero]
      simp only [LinearMap.comp_neg, LinearMap.neg_comp, LinearMap.comp_smul, LinearMap.smul_comp,
        xyParityOp_def, jordanWignerStringOp_comp_pauliZOp]
    | succ N =>
      dsimp only [xySpinHamiltonianPeriodic]
      rw [commutatorOp_def, sub_eq_zero]
      refine LinearMap.ext fun ψ ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hX := DFunLike.congr_fun (xyParityOp_comm_pauliXOp_comp (N := N + 1 + 1) i
        ⟨(i.1 + 1) % (N + 2), Nat.mod_lt _ (by omega)⟩) ψ
      have hY := DFunLike.congr_fun (xyParityOp_comm_pauliYOp_comp (N := N + 1 + 1) i
        ⟨(i.1 + 1) % (N + 2), Nat.mod_lt _ (by omega)⟩) ψ
      have hZ := DFunLike.congr_fun (jordanWignerStringOp_comp_pauliZOp (N + 1 + 1) i) ψ
      simp only [LinearMap.comp_apply, xyParityOp_def] at hX hY hZ
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
        LinearMap.smul_apply, map_neg, map_add, LinearMap.map_smul, xyParityOp_def, hX, hY, hZ]

/-- Total Dirac fermion number operator $\hat N_F = \sum_{n=0}^{N-1} c_n^\dagger c_n$ on
`QubitSpace N`. -/
noncomputable def totalFermionNumberOp (N : ℕ) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  ∑ i : Fin N, diracCreateOp i ∘ₗ diracAnnihilateOp i

/-- Definitional expansion of `totalFermionNumberOp N`. -/
lemma totalFermionNumberOp_def (N : ℕ) :
    totalFermionNumberOp N = ∑ i : Fin N, diracCreateOp i ∘ₗ diracAnnihilateOp i := by
  dsimp only [totalFermionNumberOp]

/-- Each computational basis ket $|x\rangle$ is an eigenstate of $\hat N_F$ with fermion number
equal to the count of occupied (`false`) sites. -/
theorem totalFermionNumberOp_ket {N : ℕ} (x : Fin N → Bool) :
    totalFermionNumberOp N (ket x) =
      ((Finset.univ.filter (fun i : Fin N ↦ !x i)).card : ℂ) • ket x := by
  rw [totalFermionNumberOp_def, LinearMap.sum_apply, Finset.card_filter, Nat.cast_sum,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diracCreateOp_comp_diracAnnihilateOp i, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, pauliZOp_ket]
  cases hx : x i <;> simp [← two_smul ℂ, smul_smul]

/-- **Fermion-Number Parity Eigenvalue Formula**: on every computational basis state $|x\rangle$,
$$O_z(N)|x\rangle = (-1)^{N_F(x) - N}|x\rangle,$$
where $N_F(x) = \#\{i : \mathrm{Fin}\,N \mid x_i = \mathrm{false}\}$. -/
theorem xyParityOp_ket {N : ℕ} (x : Fin N → Bool) :
    xyParityOp N (ket x) =
      ((-1 : ℂ) ^ ((Finset.univ.filter (fun i : Fin N ↦ !x i)).card - (N : ℤ))) • ket x := by
  rw [xyParityOp_def, jordanWignerStringOp_ket]
  congr 1
  have huniv : Finset.univ.filter (fun i : Fin N ↦ i.1 < N) = Finset.univ := by ext i; simp
  rw [huniv]
  have hprod :
      (∏ i : Fin N, (bitSpin (x i) : ℂ)) =
        (-1 : ℂ) ^ (Finset.univ.filter (fun i : Fin N ↦ x i)).card := by
    rw [(Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun i : Fin N ↦ x i) (f := fun i : Fin N ↦ (bitSpin (x i) : ℂ))).symm]
    have htrue :
        (∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ x i), (bitSpin (x i) : ℂ)) =
          (-1 : ℂ) ^ (Finset.univ.filter (fun i : Fin N ↦ x i)).card := by
      have hconst :
          (∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ x i), (bitSpin (x i) : ℂ)) =
            ∏ _i ∈ Finset.univ.filter (fun i : Fin N ↦ x i), (-1 : ℂ) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      rw [hconst, Finset.prod_const]
    have hfalse :
        (∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬x i), (bitSpin (x i) : ℂ)) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        simp [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2]
    rw [htrue, hfalse, mul_one]
  have hcard :
      (Finset.univ.filter (fun i : Fin N ↦ !x i)).card +
        (Finset.univ.filter (fun i : Fin N ↦ x i)).card = N := by
    have hsdiff :
        Finset.univ.filter (fun i : Fin N ↦ !x i) =
          Finset.univ \ Finset.univ.filter (fun i : Fin N ↦ x i) := by ext i; simp
    rw [hsdiff, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_fin]
  have hzpow :
      ((Finset.univ.filter (fun i : Fin N ↦ !x i)).card : ℤ) - (N : ℤ) =
        -((Finset.univ.filter (fun i : Fin N ↦ x i)).card : ℤ) := by omega
  rw [hprod, hzpow, zpow_neg, zpow_natCast]
  exact (inv_eq_of_mul_eq_one_right (neg_one_pow_mul_self _)).symm

/-- **Exponential Fermion-Number Parity Identity**:
$$O_z(N)|x\rangle = e^{i\pi (N_F(x) - N)} |x\rangle.$$ -/
theorem xyParityOp_ket_exp {N : ℕ} (x : Fin N → Bool) :
    xyParityOp N (ket x) =
      Complex.exp
          (Complex.I * Real.pi *
            ((Finset.univ.filter (fun i : Fin N ↦ !x i)).card - N)) •
        ket x := by
  rw [xyParityOp_ket]
  congr 1
  have hexp :
      Complex.I * Real.pi *
          (((Finset.univ.filter (fun i : Fin N ↦ !x i)).card : ℂ) - (N : ℂ)) =
        ((((Finset.univ.filter (fun i : Fin N ↦ !x i)).card : ℤ) - (N : ℤ) : ℤ) : ℂ) *
          (Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_int_mul, Complex.exp_pi_mul_I]

end ParitySymmetry

section ProperInversion

/-- Antiunitary proper inversion symmetry $\hat\pi_3 = \bigl(\prod_{n=0}^{N-1} \sigma_n^y\bigr) K$
on `QubitSpace N`, realized as an $\mathbb{R}$-linear operator via componentwise complex
conjugation in the computational basis. -/
noncomputable def properInversionOp (N : ℕ) : QubitSpace N →ₗ[ℝ] QubitSpace N :=
  (Finset.univ.noncommProd pauliYOp
    (fun _ _ _ _ _ ↦ sub_eq_zero.mp (commutatorOp_pauliYOp _ _))).restrictScalars ℝ ∘ₗ
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun x ↦ starRingEnd ℂ (ψ.ofLp x))
      map_add' := fun _ _ ↦ by ext x; simp
      map_smul' := fun _ _ ↦ by ext x; simp }

/-- Definitional expansion of `properInversionOp N`. -/
lemma properInversionOp_def (N : ℕ) :
    properInversionOp N =
      (Finset.univ.noncommProd pauliYOp
        (fun _ _ _ _ _ ↦ sub_eq_zero.mp (commutatorOp_pauliYOp _ _))).restrictScalars ℝ ∘ₗ
        { toFun := fun ψ ↦ WithLp.toLp 2 (fun x ↦ starRingEnd ℂ (ψ.ofLp x))
          map_add' := fun _ _ ↦ by ext x; simp
          map_smul' := fun _ _ ↦ by ext x; simp } := by
  dsimp only [properInversionOp]

private lemma properInversionOp_apply_eq (N : ℕ) (ψ : QubitSpace N) :
    properInversionOp N ψ =
      (Finset.univ.noncommProd pauliYOp (pairwise_commute_pauliYOp _))
        (basisConj ψ) := by
  rw [properInversionOp_def]; rfl

private lemma properInversionOp_smul (N : ℕ) (c : ℂ) (ψ : QubitSpace N) :
    properInversionOp N (c • ψ) = (starRingEnd ℂ c) • properInversionOp N ψ := by
  rw [properInversionOp_apply_eq, properInversionOp_apply_eq,
    show basisConj (c • ψ) = (starRingEnd ℂ c) • basisConj ψ by ext x; simp [basisConj],
    LinearMap.map_smul]

/-- **Kramers Square of Proper Inversion**: applying $\hat\pi_3$ twice multiplies every state
by $(-1)^N$: $\hat\pi_3^2 \psi = (-1)^N \psi$. -/
theorem properInversionOp_apply_properInversionOp (N : ℕ) (ψ : QubitSpace N) :
    properInversionOp N (properInversionOp N ψ) = ((-1 : ℂ) ^ N) • ψ := by
  rw [properInversionOp_apply_eq, properInversionOp_apply_eq, basisConj_noncommProd_pauliYOp,
    Finset.card_fin, LinearMap.map_smul,
    show basisConj (basisConj ψ) = ψ by ext x; simp [basisConj]]
  have hcomp :=
    DFunLike.congr_fun (noncommProd_pauliYOp_mul_self (Finset.univ : Finset (Fin N))) ψ
  simp only [mul_apply_eq_comp, one_apply_eq_self] at hcomp
  rw [hcomp]

/-- Operator-level Kramers square:
$(-1)^N (\hat\pi_3 \circ \hat\pi_3) = \mathrm{id}_{\mathbb{R}}$. -/
theorem properInversionOp_comp_properInversionOp (N : ℕ) :
    ((-1 : ℂ) ^ N) • (properInversionOp N ∘ₗ properInversionOp N) =
      LinearMap.id (R := ℝ) := by
  ext ψ
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply,
    properInversionOp_apply_properInversionOp, smul_smul, neg_one_pow_mul_self, one_smul]

private lemma pauliXOp_properInversionOp {N : ℕ} (i : Fin N) (ψ : QubitSpace N) :
    pauliXOp i (properInversionOp N ψ) = -properInversionOp N (pauliXOp i ψ) := by
  rw [properInversionOp_apply_eq, properInversionOp_apply_eq,
    show basisConj (pauliXOp i ψ) = pauliXOp i (basisConj ψ) by ext x; simp [basisConj]]
  have h := DFunLike.congr_fun
    (noncommProd_pauliYOp_mul_pauliXOp (Finset.univ : Finset (Fin N)) i) (basisConj ψ)
  simp only [Finset.mem_univ, ↓reduceIte, neg_one_smul, mul_apply_eq_comp,
    LinearMap.neg_apply] at h
  exact neg_eq_iff_eq_neg.mp h.symm

private lemma pauliYOp_properInversionOp {N : ℕ} (i : Fin N) (ψ : QubitSpace N) :
    pauliYOp i (properInversionOp N ψ) = -properInversionOp N (pauliYOp i ψ) := by
  rw [properInversionOp_apply_eq, properInversionOp_apply_eq,
    show basisConj (pauliYOp i ψ) = -pauliYOp i (basisConj ψ) by ext x; simp [basisConj],
    LinearMap.map_neg, neg_neg]
  have h := DFunLike.congr_fun
    (noncommProd_pauliYOp_commute (Finset.univ : Finset (Fin N))
      (fun b _ ↦ commute_pauliYOp b i)) (basisConj ψ)
  simp only [mul_apply_eq_comp] at h
  exact h.symm

private lemma pauliZOp_properInversionOp {N : ℕ} (i : Fin N) (ψ : QubitSpace N) :
    pauliZOp i (properInversionOp N ψ) = -properInversionOp N (pauliZOp i ψ) := by
  rw [properInversionOp_apply_eq, properInversionOp_apply_eq,
    show basisConj (pauliZOp i ψ) = pauliZOp i (basisConj ψ) by ext x; simp [basisConj]]
  have h := DFunLike.congr_fun
    (noncommProd_pauliYOp_mul_pauliZOp (Finset.univ : Finset (Fin N)) i) (basisConj ψ)
  simp only [Finset.mem_univ, ↓reduceIte, neg_one_smul, mul_apply_eq_comp,
    LinearMap.neg_apply] at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-- Proper inversion $\hat\pi_3$ reverses $X_i$:
$\hat\pi_3 (X_i (\hat\pi_3 \psi)) = -((-1)^N X_i \psi)$. -/
theorem properInversionOp_pauliXOp_properInversionOp {N : ℕ} (i : Fin N) (ψ : QubitSpace N) :
    properInversionOp N (pauliXOp i (properInversionOp N ψ)) =
      -(((-1 : ℂ) ^ N) • pauliXOp i ψ) := by
  rw [pauliXOp_properInversionOp, map_neg, properInversionOp_apply_properInversionOp]

/-- Proper inversion $\hat\pi_3$ reverses $Y_i$:
$\hat\pi_3 (Y_i (\hat\pi_3 \psi)) = -((-1)^N Y_i \psi)$. -/
theorem properInversionOp_pauliYOp_properInversionOp {N : ℕ} (i : Fin N) (ψ : QubitSpace N) :
    properInversionOp N (pauliYOp i (properInversionOp N ψ)) =
      -(((-1 : ℂ) ^ N) • pauliYOp i ψ) := by
  rw [pauliYOp_properInversionOp, map_neg, properInversionOp_apply_properInversionOp]

/-- Proper inversion $\hat\pi_3$ reverses $Z_i$:
$\hat\pi_3 (Z_i (\hat\pi_3 \psi)) = -((-1)^N Z_i \psi)$. -/
theorem properInversionOp_pauliZOp_properInversionOp {N : ℕ} (i : Fin N) (ψ : QubitSpace N) :
    properInversionOp N (pauliZOp i (properInversionOp N ψ)) =
      -(((-1 : ℂ) ^ N) • pauliZOp i ψ) := by
  rw [pauliZOp_properInversionOp, map_neg, properInversionOp_apply_properInversionOp]

private lemma properInversionOp_pauliXOp_comp_properInversionOp {N : ℕ} (i j : Fin N)
    (ψ : QubitSpace N) :
    properInversionOp N ((pauliXOp i ∘ₗ pauliXOp j) (properInversionOp N ψ)) =
      ((-1 : ℂ) ^ N) • ((pauliXOp i ∘ₗ pauliXOp j) ψ) := by
  simp only [LinearMap.comp_apply, pauliXOp_properInversionOp, map_neg, neg_neg,
    properInversionOp_apply_properInversionOp]

private lemma properInversionOp_pauliYOp_comp_properInversionOp {N : ℕ} (i j : Fin N)
    (ψ : QubitSpace N) :
    properInversionOp N ((pauliYOp i ∘ₗ pauliYOp j) (properInversionOp N ψ)) =
      ((-1 : ℂ) ^ N) • ((pauliYOp i ∘ₗ pauliYOp j) ψ) := by
  simp only [LinearMap.comp_apply, pauliYOp_properInversionOp, map_neg, neg_neg,
    properInversionOp_apply_properInversionOp]

/-- **Transverse-Field Reversal Covariance (Open Chain)**:
$\hat\pi_3 H_{\mathrm{open}}(\gamma, -h) \hat\pi_3 \psi =
(-1)^N H_{\mathrm{open}}(\gamma, h) \psi$. -/
theorem properInversionOp_xySpinHamiltonianOpen_neg_field {N : ℕ} (γ h : ℝ)
    (ψ : QubitSpace N) :
    properInversionOp N (xySpinHamiltonianOpen (N := N) γ (-h) (properInversionOp N ψ)) =
      ((-1 : ℂ) ^ N) • xySpinHamiltonianOpen (N := N) γ h ψ := by
  rw [xySpinHamiltonianOpen_def, xySpinHamiltonianOpen_def]
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.neg_apply, LinearMap.add_apply,
    LinearMap.smul_apply, map_sub, map_sum, map_neg, map_add, properInversionOp_smul,
    properInversionOp_pauliXOp_comp_properInversionOp,
    properInversionOp_pauliYOp_comp_properInversionOp,
    properInversionOp_pauliZOp_properInversionOp, smul_sub, smul_add, smul_neg, Finset.smul_sum,
    map_div₀, map_one, map_ofNat, Complex.conj_ofReal]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_comm (((1 + γ) / 4 : ℂ)), smul_comm (((1 - γ) / 4 : ℂ))]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.ofReal_neg, neg_div, neg_smul, neg_neg]
    rw [smul_comm ((h / 2 : ℂ))]

/-- **Transverse-Field Reversal Covariance (Periodic Chain)**:
$\hat\pi_3 H_{\mathrm{per}}(\gamma, -h) \hat\pi_3 \psi =
(-1)^N H_{\mathrm{per}}(\gamma, h) \psi$. -/
theorem properInversionOp_xySpinHamiltonianPeriodic_neg_field {N : ℕ} (γ h : ℝ)
    (ψ : QubitSpace N) :
    properInversionOp N (xySpinHamiltonianPeriodic (N := N) γ (-h) (properInversionOp N ψ)) =
      ((-1 : ℂ) ^ N) • xySpinHamiltonianPeriodic (N := N) γ h ψ := by
  cases N with
  | zero => simp [xySpinHamiltonianPeriodic]
  | succ N =>
    cases N with
    | zero =>
      dsimp only [xySpinHamiltonianPeriodic]
      simp only [LinearMap.neg_apply, LinearMap.smul_apply, properInversionOp_smul,
        properInversionOp_pauliZOp_properInversionOp, smul_neg, map_div₀, map_ofNat,
        Complex.conj_ofReal, Complex.ofReal_neg, neg_div, neg_smul, neg_neg]
      rw [smul_comm ((h / 2 : ℂ))]
    | succ N =>
      dsimp only [xySpinHamiltonianPeriodic]
      simp only [LinearMap.sum_apply, LinearMap.neg_apply, LinearMap.add_apply,
        LinearMap.smul_apply, map_sum, map_neg, map_add, properInversionOp_smul,
        properInversionOp_pauliXOp_comp_properInversionOp,
        properInversionOp_pauliYOp_comp_properInversionOp,
        properInversionOp_pauliZOp_properInversionOp, Finset.smul_sum, smul_neg, smul_add,
        map_div₀, map_add, map_sub, map_one, map_ofNat, Complex.conj_ofReal, Complex.ofReal_neg,
        neg_div, neg_smul, neg_neg]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_comm (((1 + γ) / 4 : ℂ)), smul_comm (((1 - γ) / 4 : ℂ)),
        smul_comm ((h / 2 : ℂ))]

end ProperInversion

end Papers.arxiv_2607_29615
