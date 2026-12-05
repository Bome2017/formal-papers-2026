module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, "Generalized Bell
   polynomial operators arising from generalized normal ordering", arXiv:2606.16647,
   https://arxiv.org/abs/2606.16647. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2606_16647.FockRepresentation
public import Papers.arxiv_2606_16647.QuantumExponential

import PaperLib.Combinatorics.Enumerative.Dobinski

/-!
# Generalized Coherent States, Expectation Calculus, and Case-2 Refutations

This module formalizes coherent states and expectation-value calculus in the Fock representation
of the generalized Heisenberg algebra $\mathrm{GHA}_f$ from `arXiv:2606.16647v1` (Taekyun Kim and
Dae San Kim, *Generalized Bell polynomial operators arising from generalized normal ordering*):

- Coherent eigenstates $a |z\rangle = z |z\rangle$ and normalized coherent states
  (`IsCoherentEigenstate`, `IsNormalizedCoherentState`), the exact adjoint equivalence
  $a |z\rangle = z |z\rangle \iff \langle z | a^\dagger = \overline{z} \langle z |$,
  and the coordinate recurrence and series characterization (`\label{30}`–`\label{35}`), together
  with non-existence at `qHalfCharPerm` for $|z| = 2$.
- Canonical normalized coherent state `ghaCoherentState` scaled by $(e_f^{|z|^2})^{-1/2}$,
  uniqueness up to a unit phase, and recovery of the paper's normalization $e_f^{-|z|^2 / 2}$ for
  every positive linear shift $f(x) = x + c$ ($c > 0$) and the classical oscillator $f(x) = x + 1$.
- Coherent-state normal-ordering expectation formulas via `ghaShiftedStirlingOp`, exact linear
  shift identities for Theorems 3.3, 3.4, 3.5, and `\label{44}` (with the exponential generator
  $f(t, z) = \langle z | e^{t N_f} | z \rangle$ and its Taylor series), and the classical
  reduction `\label{47}`–`\label{48}` tied to `PaperLib.Combinatorics.Enumerative.Dobinski`.
- Standing-hypothesis non-vacuity (`exists_joint_gha_fock_standing_hypotheses_witness`) and
  standard-Lean-axioms Case-2 refutations of Theorems 3.1, 3.3, 3.4, and 3.5 on `qTwoCharPerm`
  ($f(x) = 2x + 1$).

## Main declarations

- `Papers.arxiv_2606_16647.IsCoherentEigenstate`,
  `Papers.arxiv_2606_16647.IsNormalizedCoherentState`,
  `Papers.arxiv_2606_16647.isCoherentEigenstate_iff_forall_inner_ghaCreateOp`,
  `Papers.arxiv_2606_16647.coord_eq_zero_coord_mul_of_isCoherentEigenstate`,
  `Papers.arxiv_2606_16647.norm_sq_eq_norm_zero_sq_mul_quantumOpExp`.
- `Papers.arxiv_2606_16647.ghaUnnormalizedCoherentState`,
  `Papers.arxiv_2606_16647.ghaCoherentState`,
  `Papers.arxiv_2606_16647.isNormalizedCoherentState_ghaCoherentState`,
  `Papers.arxiv_2606_16647.exists_unit_smul_ghaCoherentState_of_isNormalizedCoherentState`,
  `Papers.arxiv_2606_16647.ghaCoherentState_addRight`.
- `Papers.arxiv_2606_16647.inner_ghaNumberOpPow_eq_inv_quantumOpExp_mul_tsum`,
  `Papers.arxiv_2606_16647.inner_ghaNumberOpPow_eq_sum_shiftedStirlingOp`,
  `Papers.arxiv_2606_16647.ghaExpNumberOp`,
  `Papers.arxiv_2606_16647.ghaExpNumberOp_inner_hasSum`,
  `Papers.arxiv_2606_16647.ghaExpNumberOp_inner_addRight`.
- `Papers.arxiv_2606_16647.exists_joint_gha_fock_standing_hypotheses_witness`,
  `Papers.arxiv_2606_16647.theorem_3_1_refuted`,
  `Papers.arxiv_2606_16647.theorem_3_3_refuted`,
  `Papers.arxiv_2606_16647.theorem_3_4_refuted`,
  `Papers.arxiv_2606_16647.theorem_3_5_refuted`.

## Source correspondence

Source file: `TK_Kim_149_Mod.tex` (`arXiv:2606.16647v1`):

- `\label{5}`: `Papers.arxiv_2606_16647.IsCoherentEigenstate`,
  `Papers.arxiv_2606_16647.IsNormalizedCoherentState`,
  `Papers.arxiv_2606_16647.isCoherentEigenstate_iff_forall_inner_ghaCreateOp`,
  `Papers.arxiv_2606_16647.isNormalizedCoherentState_iff_inner_self`.
- `\label{30}`–`\label{35}`:
  `Papers.arxiv_2606_16647.coord_succ_of_isCoherentEigenstate`,
  `Papers.arxiv_2606_16647.coord_eq_zero_coord_mul_of_isCoherentEigenstate`,
  `Papers.arxiv_2606_16647.hasSum_of_isCoherentEigenstate`,
  `Papers.arxiv_2606_16647.summable_of_isCoherentEigenstate_ne_zero`,
  `Papers.arxiv_2606_16647.norm_sq_eq_norm_zero_sq_mul_quantumOpExp`.
- `\label{36}`, Theorem 3.1 (lines 285–298; repaired and refuted):
  `Papers.arxiv_2606_16647.ghaCoherentState`,
  `Papers.arxiv_2606_16647.ghaCoherentState_addRight`,
  `Papers.arxiv_2606_16647.theorem_3_1_refuted`,
  `Papers.arxiv_2606_16647.eq_36_refuted`,
  `Papers.arxiv_2606_16647.not_exists_normalizedCoherentState_qHalfCharPerm_two`.
- `\label{41}`, Theorem 3.3 (lines 328–340; repaired and refuted):
  `Papers.arxiv_2606_16647.inner_ghaNumberOpPow_eq_sum_shiftedStirlingOp`,
  `Papers.arxiv_2606_16647.inner_ghaNumberOpPow_addRight_eq_sum_stirling`,
  `Papers.arxiv_2606_16647.theorem_3_3_refuted`.
- `\label{43}`, Theorem 3.4 (lines 346–352; repaired and refuted):
  `Papers.arxiv_2606_16647.inner_ghaNumberOpPow_addRight_eq_genBellPoly`,
  `Papers.arxiv_2606_16647.theorem_3_4_refuted`.
- `\label{44}` (lines 353–356):
  `Papers.arxiv_2606_16647.ghaExpNumberOp`,
  `Papers.arxiv_2606_16647.ghaExpNumberOp_inner_hasSum`,
  `Papers.arxiv_2606_16647.ghaExpNumberOp_inner_addRight`,
  `Papers.arxiv_2606_16647.ghaExpNumberOp_inner_addRight_one`.
- `\label{45}`, Theorem 3.5 (lines 357–374; repaired and refuted):
  `Papers.arxiv_2606_16647.inner_ghaNumberOpPow_eq_inv_quantumOpExp_mul_tsum`,
  `Papers.arxiv_2606_16647.theorem_3_5_refuted`,
  `Papers.arxiv_2606_16647.theorem_3_5_unit_refuted`.
- `\label{47}`, `\label{48}` (lines 375–382):
  `Papers.arxiv_2606_16647.classical_coherent_touchard_dobinski`,
  `Papers.arxiv_2606_16647.classical_coherent_bell_dobinski`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2606_16647/README.md` for the full
inventory of the Case-2 disproofs (`theorem_3_1_refuted`, `theorem_3_3_refuted`,
`theorem_3_4_refuted`, and `theorem_3_5_refuted`) and omitted strictly dependent Eq. (44)
nonlinear identity.
-/

public section
noncomputable section

open Filter Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap Topology

namespace Papers.arxiv_2606_16647

/-! ### 1. Coherent States, Adjoint Equivalence, and Coordinate Characterization -/

section CoherentEigenstates

/-- A state `ψ : FockSpace` is a generalized coherent eigenstate with parameter `z : ℂ` when
`ψ ∈ D(a)` and `a ψ = z • ψ`. -/
@[expose] def IsCoherentEigenstate (f : Equiv.Perm ℝ) (α₀ : ℝ) (z : ℂ) (ψ : FockSpace) : Prop :=
  ∃ h : ψ ∈ ghaAnnihilDomain f α₀, ghaAnnihilOp f α₀ ⟨ψ, h⟩ = z • ψ

/-- Definitional unfolding of `Papers.arxiv_2606_16647.IsCoherentEigenstate`. -/
theorem isCoherentEigenstate_def (f : Equiv.Perm ℝ) (α₀ : ℝ) (z : ℂ) (ψ : FockSpace) :
    IsCoherentEigenstate f α₀ z ψ =
      ∃ h : ψ ∈ ghaAnnihilDomain f α₀, ghaAnnihilOp f α₀ ⟨ψ, h⟩ = z • ψ :=
  rfl

/-- A normalized generalized coherent state `|z⟩` satisfies `a |z⟩ = z |z⟩` and `‖|z⟩‖ = 1`. -/
@[expose] def IsNormalizedCoherentState (f : Equiv.Perm ℝ) (α₀ : ℝ) (z : ℂ) (ψ : FockSpace) :
    Prop :=
  IsCoherentEigenstate f α₀ z ψ ∧ ‖ψ‖ = 1

/-- Definitional unfolding of `Papers.arxiv_2606_16647.IsNormalizedCoherentState`. -/
theorem isNormalizedCoherentState_def (f : Equiv.Perm ℝ) (α₀ : ℝ) (z : ℂ) (ψ : FockSpace) :
    IsNormalizedCoherentState f α₀ z ψ = (IsCoherentEigenstate f α₀ z ψ ∧ ‖ψ‖ = 1) :=
  rfl

/-- Unit-norm equivalence `‖ψ‖ = 1 ↔ ⟪ψ, ψ⟫_ℂ = 1` on `FockSpace`. -/
theorem norm_eq_one_iff_inner_self_eq_one (ψ : FockSpace) : ‖ψ‖ = 1 ↔ ⟪ψ, ψ⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K]
  constructor
  · intro h; simp [h]
  · intro h
    norm_cast at h
    have hsq : ‖ψ‖ ^ 2 = 1 := Complex.ofReal_eq_one.mp h
    have hnn : 0 ≤ ‖ψ‖ := norm_nonneg ψ
    nlinarith [hsq, sq_nonneg (‖ψ‖ - 1)]

/-- Coherent-state normalization equivalence via `⟪ψ, ψ⟫_ℂ = 1`. -/
theorem isNormalizedCoherentState_iff_inner_self (f : Equiv.Perm ℝ) (α₀ : ℝ) (z : ℂ)
    (ψ : FockSpace) :
    IsNormalizedCoherentState f α₀ z ψ ↔ IsCoherentEigenstate f α₀ z ψ ∧ ⟪ψ, ψ⟫_ℂ = 1 := by
  rw [isNormalizedCoherentState_def, norm_eq_one_iff_inner_self_eq_one]

/-- The zero vector is trivially a coherent eigenstate for every `z : ℂ`. -/
theorem isCoherentEigenstate_zero (f : Equiv.Perm ℝ) (α₀ : ℝ) (z : ℂ) :
    IsCoherentEigenstate f α₀ z 0 :=
  ⟨(ghaAnnihilDomain f α₀).zero_mem, by change ghaAnnihilOp f α₀ 0 = z • 0; simp⟩

/-- Scalar multiples of coherent eigenstates remain coherent eigenstates for the same `z`. -/
theorem isCoherentEigenstate_smul {f : Equiv.Perm ℝ} {α₀ : ℝ} {z : ℂ} {ψ : FockSpace}
    (hψ : IsCoherentEigenstate f α₀ z ψ) (c : ℂ) : IsCoherentEigenstate f α₀ z (c • ψ) := by
  obtain ⟨hmem, heq⟩ := hψ
  refine ⟨(ghaAnnihilDomain f α₀).smul_mem c hmem, ?_⟩
  change ghaAnnihilOp f α₀ (c • ⟨ψ, hmem⟩) = z • (c • ψ)
  rw [LinearPMap.map_smul, heq, smul_comm]

/-- Left adjoint eigenstate relation `⟪ψ, a† φ⟫_ℂ = conj z * ⟪ψ, φ⟫_ℂ` from `a ψ = z ψ`. -/
theorem inner_ghaCreateOp_eq_conj_of_isCoherentEigenstate {f : Equiv.Perm ℝ} {α₀ : ℝ} {z : ℂ}
    {ψ : FockSpace} (hψ : IsCoherentEigenstate f α₀ z ψ) (φ : (ghaCreateOp f α₀).domain) :
    ⟪ψ, ghaCreateOp f α₀ φ⟫_ℂ = starRingEnd ℂ z * ⟪ψ, (φ : FockSpace)⟫_ℂ := by
  obtain ⟨hmem, heq⟩ := hψ
  rw [← inner_ghaAnnihilOp_eq_inner_ghaCreateOp f α₀ ⟨ψ, hmem⟩ φ, heq, inner_smul_left]

/-- Exact Eq. equivalence: `a |z⟩ = z |z⟩` if and only if
`⟪|z⟩, a† φ⟫_ℂ = conj z * ⟪|z⟩, φ⟫_ℂ` for all `φ ∈ D(a†)`. -/
theorem isCoherentEigenstate_iff_forall_inner_ghaCreateOp (f : Equiv.Perm ℝ) (α₀ : ℝ) (z : ℂ)
    (ψ : FockSpace) :
    IsCoherentEigenstate f α₀ z ψ ↔
      ∀ φ : (ghaCreateOp f α₀).domain,
        ⟪ψ, ghaCreateOp f α₀ φ⟫_ℂ = starRingEnd ℂ z * ⟪ψ, (φ : FockSpace)⟫_ℂ := by
  refine ⟨fun hψ ↦ inner_ghaCreateOp_eq_conj_of_isCoherentEigenstate hψ, fun hall ↦ ?_⟩
  have hcoord : ∀ m : ℕ,
      (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) * ψ (m + 1) = z * ψ m := by
    intro m
    have hpair := hall ⟨fockKet m, fockKet_mem_ghaCreateDomain f α₀ m⟩
    rw [ghaCreateOp_fockKet, inner_smul_right, inner_fockKet_right, inner_fockKet_right] at hpair
    simpa only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply] using
      congrArg (starRingEnd ℂ) hpair
  have hmem : ψ ∈ ghaAnnihilDomain f α₀ := by
    rw [mem_ghaAnnihilDomain_iff]
    rw [show (fun m : ℕ ↦ (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) * ψ (m + 1)) =
        ((z • ψ : FockSpace) : ℕ → ℂ) from funext fun m ↦ hcoord m]
    exact lp.memℓp (z • ψ)
  refine ⟨hmem, ?_⟩
  ext m
  rw [ghaAnnihilOp_apply]
  exact hcoord m

/-- Equivalent conjugate-transposed form `⟪a† φ, |z⟩⟫_ℂ = z * ⟪φ, |z⟩⟫_ℂ`. -/
theorem isCoherentEigenstate_iff_forall_inner_ghaCreateOp_left (f : Equiv.Perm ℝ) (α₀ : ℝ) (z : ℂ)
    (ψ : FockSpace) :
    IsCoherentEigenstate f α₀ z ψ ↔
      ∀ φ : (ghaCreateOp f α₀).domain,
        ⟪ghaCreateOp f α₀ φ, ψ⟫_ℂ = z * ⟪(φ : FockSpace), ψ⟫_ℂ := by
  rw [isCoherentEigenstate_iff_forall_inner_ghaCreateOp]
  refine forall_congr' fun φ ↦ ?_
  constructor
  · intro h
    have h' := congrArg (starRingEnd ℂ) h
    simpa only [inner_conj_symm, map_mul, starRingEnd_self_apply] using h'
  · intro h
    have h' := congrArg (starRingEnd ℂ) h
    simpa only [inner_conj_symm, map_mul, starRingEnd_self_apply] using h'

/-- Coordinate step recurrence `\label{31}`–`\label{33}`:
`ψ (m + 1) = z / √[m + 1]_f(α₀) * ψ m` whenever `[m + 1]_f(α₀) > 0`. -/
theorem coord_succ_of_isCoherentEigenstate {f : Equiv.Perm ℝ} {α₀ : ℝ} {z : ℂ} {ψ : FockSpace}
    (hψ : IsCoherentEigenstate f α₀ z ψ) {m : ℕ}
    (hm : 0 < quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) :
    ψ (m + 1) = z / (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) * ψ m := by
  obtain ⟨hmem, heq⟩ := hψ
  have hcoord := congrArg (fun φ : FockSpace ↦ φ m) heq
  rw [ghaAnnihilOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hcoord
  have hsqrt_ne : (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hm).ne'
  rw [div_mul_eq_mul_div, eq_div_iff hsqrt_ne]
  linear_combination hcoord

/-- Closed-form coherent-state coordinates `\label{33}`:
`ψ n = ψ 0 * z ^ n / √([n]_f(α₀)!)` when `[k]_f(α₀) > 0` for all `k ≥ 1`. -/
theorem coord_eq_zero_coord_mul_of_isCoherentEigenstate {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀)
    {z : ℂ} {ψ : FockSpace} (hψ : IsCoherentEigenstate f α₀ z ψ) (n : ℕ) :
    ψ n = ψ 0 * (z ^ n / (Real.sqrt (quantumOpFactorial f α₀ n) : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := coord_succ_of_isCoherentEigenstate hψ (hpos (n + 1) (Nat.succ_pos n))
    have hsqrt_mul :
        (Real.sqrt (quantumOpFactorial f α₀ (n + 1)) : ℂ) =
          (Real.sqrt (quantumOpFactorial f α₀ n) : ℂ) *
            (Real.sqrt (quantumOpFun f ((n + 1 : ℕ) : ℤ) α₀) : ℂ) := by
      rw [quantumOpFactorial_succ,
        Real.sqrt_mul (quantumOpFactorial_pos hpos n).le, Complex.ofReal_mul]
    rw [hstep, ih, hsqrt_mul, pow_succ]
    ring

/-- Number-state expansion `\label{34}` of any coherent eigenstate `ψ`. -/
theorem hasSum_of_isCoherentEigenstate {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀)
    {z : ℂ} {ψ : FockSpace} (hψ : IsCoherentEigenstate f α₀ z ψ) :
    HasSum
      (fun n : ℕ ↦ (ψ 0 * (z ^ n / (Real.sqrt (quantumOpFactorial f α₀ n) : ℂ))) • fockKet n)
      ψ := by
  refine (hasSum_fockKet ψ).congr_fun fun n ↦ ?_
  rw [coord_eq_zero_coord_mul_of_isCoherentEigenstate hpos hψ n]

private lemma norm_coord_sq_of_isCoherentEigenstate {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀)
    {z : ℂ} {ψ : FockSpace} (hψ : IsCoherentEigenstate f α₀ z ψ) (n : ℕ) :
    ‖ψ n‖ ^ 2 = ‖ψ 0‖ ^ 2 * ((‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n) := by
  rw [coord_eq_zero_coord_mul_of_isCoherentEigenstate hpos hψ n, norm_mul, norm_div, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow,
    Real.sq_sqrt (quantumOpFactorial_pos hpos n).le, ← pow_mul, mul_comm n 2, pow_mul]

/-- Any nonzero coherent eigenstate forces `ψ 0 ≠ 0` and global convergence of
`∑' n, |z|^(2n) / [n]_f(α₀)!`. -/
theorem summable_of_isCoherentEigenstate_ne_zero {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀)
    {z : ℂ} {ψ : FockSpace} (hψ : IsCoherentEigenstate f α₀ z ψ) (hne : ψ ≠ 0) :
    ψ 0 ≠ 0 ∧ Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n) := by
  have h0 : ψ 0 ≠ 0 := by
    intro hz
    apply hne
    ext n
    rw [coord_eq_zero_coord_mul_of_isCoherentEigenstate hpos hψ n, hz, zero_mul, lp.coeFn_zero,
      Pi.zero_apply]
  have hℓ2 : Summable (fun n : ℕ ↦ ‖ψ n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp ψ)
  have hmul : Summable (fun n : ℕ ↦ ‖ψ 0‖ ^ 2 * ((‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n)) :=
    hℓ2.congr (norm_coord_sq_of_isCoherentEigenstate hpos hψ)
  have hpos0 : ‖ψ 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  refine ⟨h0, (hmul.mul_left (‖ψ 0‖ ^ 2)⁻¹).congr fun n ↦ ?_⟩
  rw [inv_mul_cancel_left₀ hpos0]

/-- Norm-squared normalization identity `\label{35}`:
`‖ψ‖ ^ 2 = ‖ψ 0‖ ^ 2 * e_f^{|z|^2}` for every coherent eigenstate `ψ`. -/
theorem norm_sq_eq_norm_zero_sq_mul_quantumOpExp {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀)
    {z : ℂ} {ψ : FockSpace} (hψ : IsCoherentEigenstate f α₀ z ψ) :
    ‖ψ‖ ^ 2 = ‖ψ 0‖ ^ 2 * quantumOpExp f α₀ (‖z‖ ^ 2) := by
  have hnorm := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ψ
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
  rw [hnorm, quantumOpExp_def, ← tsum_mul_left]
  exact tsum_congr (norm_coord_sq_of_isCoherentEigenstate hpos hψ)

/-- Vacuum-amplitude magnitude for any normalized coherent state:
`‖ψ 0‖ ^ 2 * e_f^{|z|^2} = 1` and `‖ψ 0‖ = (Real.sqrt (quantumOpExp f α₀ (‖z‖ ^ 2)))⁻¹`. -/
theorem norm_zero_sq_mul_quantumOpExp_eq_one {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀)
    {z : ℂ} {ψ : FockSpace} (hψ : IsNormalizedCoherentState f α₀ z ψ) :
    ‖ψ 0‖ ^ 2 * quantumOpExp f α₀ (‖z‖ ^ 2) = 1 ∧
      ‖ψ 0‖ = (Real.sqrt (quantumOpExp f α₀ (‖z‖ ^ 2)))⁻¹ := by
  have h1 : ‖ψ 0‖ ^ 2 * quantumOpExp f α₀ (‖z‖ ^ 2) = 1 := by
    rw [← norm_sq_eq_norm_zero_sq_mul_quantumOpExp hpos hψ.1, hψ.2, one_pow]
  have hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n) :=
    (summable_of_isCoherentEigenstate_ne_zero hpos hψ.1 fun h ↦ by
      have hn := hψ.2; simp [h] at hn).2
  have hexp_pos : 0 < quantumOpExp f α₀ (‖z‖ ^ 2) :=
    quantumOpExp_pos hpos (sq_nonneg ‖z‖) hsum
  refine ⟨h1, ?_⟩
  have hsq : ‖ψ 0‖ ^ 2 = ((Real.sqrt (quantumOpExp f α₀ (‖z‖ ^ 2)))⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt hexp_pos.le, eq_inv_of_mul_eq_one_left h1]
  have hl : 0 ≤ ‖ψ 0‖ := norm_nonneg _
  have hr : 0 ≤ (Real.sqrt (quantumOpExp f α₀ (‖z‖ ^ 2)))⁻¹ := by positivity
  nlinarith [hsq, sq_nonneg (‖ψ 0‖ - (Real.sqrt (quantumOpExp f α₀ (‖z‖ ^ 2)))⁻¹)]

/-- Divergence obstruction: when `∑ (|z|^2)^n / [n]_f(α₀)!` diverges, every coherent eigenstate
vanishes and no normalized coherent state exists. -/
theorem isCoherentEigenstate_eq_zero_of_not_summable {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) {z : ℂ}
    (hdiv : ¬ Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n))
    {ψ : FockSpace} (hψ : IsCoherentEigenstate f α₀ z ψ) : ψ = 0 := by
  by_contra hne
  exact hdiv (summable_of_isCoherentEigenstate_ne_zero hpos hψ hne).2

/-- Concrete non-existence of normalized coherent states at `|z| = 2` for `qHalfCharPerm`
($f(x) = x / 2 + 1$, $\alpha_0 = 0$). -/
theorem not_exists_normalizedCoherentState_qHalfCharPerm_two :
    ¬ ∃ ψ : FockSpace, IsNormalizedCoherentState qHalfCharPerm 0 2 ψ := by
  rintro ⟨ψ, hψ, hnorm⟩
  have hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun qHalfCharPerm (k : ℤ) 0 :=
    fun _ hk ↦ quantumOpFun_qHalfCharPerm_pos hk
  have hdiv :
      ¬ Summable (fun n : ℕ ↦ (‖(2 : ℂ)‖ ^ 2) ^ n / quantumOpFactorial qHalfCharPerm 0 n) := by
    rw [show (‖(2 : ℂ)‖ ^ 2 : ℝ) = 4 by norm_num]
    exact not_summable_qHalfCharPerm_four
  have hz : ψ = 0 := isCoherentEigenstate_eq_zero_of_not_summable hpos hdiv hψ
  simp [hz] at hnorm

end CoherentEigenstates

/-! ### 2. Canonical Repaired Coherent State Construction, Uniqueness, and Linear Shifts -/

section CoherentStateConstruction

/-- The unnormalized coherent series vector `∑_{n = 0}^∞ (z^n / √[n]_f(α₀)!) |n⟩` in `FockSpace`,
defined whenever `[k]_f(α₀) > 0` for `k ≥ 1` and `∑ |z|^{2n} / [n]_f(α₀)!` is summable. -/
@[expose] def ghaUnnormalizedCoherentState {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n)) : FockSpace :=
  ⟨fun n : ℕ ↦ z ^ n / (Real.sqrt (quantumOpFactorial f α₀ n) : ℂ), by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    refine hsum.congr fun n ↦ ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (quantumOpFactorial_pos hpos n).le, ← pow_mul, mul_comm 2 n, pow_mul]⟩

@[simp, grind =]
theorem ghaUnnormalizedCoherentState_apply {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n)) (n : ℕ) :
    ghaUnnormalizedCoherentState hpos hsum n =
      z ^ n / (Real.sqrt (quantumOpFactorial f α₀ n) : ℂ) :=
  rfl

/-- Number-state series convergence of `ghaUnnormalizedCoherentState`. -/
theorem hasSum_ghaUnnormalizedCoherentState {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n)) :
    HasSum (fun n : ℕ ↦ (z ^ n / (Real.sqrt (quantumOpFactorial f α₀ n) : ℂ)) • fockKet n)
      (ghaUnnormalizedCoherentState hpos hsum) :=
  hasSum_fockKet (ghaUnnormalizedCoherentState hpos hsum)

/-- The canonical normalized generalized coherent state in `FockSpace`,
`|z⟩ = (e_f^{|z|^2})^{-1/2} ∑_{n = 0}^∞ (z^n / √[n]_f(α₀)!) |n⟩`. -/
@[expose] def ghaCoherentState {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n)) : FockSpace :=
  (((Real.sqrt (quantumOpExp f α₀ (‖z‖ ^ 2)))⁻¹ : ℝ) : ℂ) •
    ghaUnnormalizedCoherentState hpos hsum

/-- Definitional unfolding of `Papers.arxiv_2606_16647.ghaCoherentState`. -/
theorem ghaCoherentState_def {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n)) :
    ghaCoherentState hpos hsum =
      (((Real.sqrt (quantumOpExp f α₀ (‖z‖ ^ 2)))⁻¹ : ℝ) : ℂ) •
        ghaUnnormalizedCoherentState hpos hsum :=
  rfl

@[simp, grind =]
theorem ghaCoherentState_apply {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n)) (n : ℕ) :
    ghaCoherentState hpos hsum n =
      (((Real.sqrt (quantumOpExp f α₀ (‖z‖ ^ 2)))⁻¹ : ℝ) : ℂ) *
        (z ^ n / (Real.sqrt (quantumOpFactorial f α₀ n) : ℂ)) :=
  rfl

/-- Vacuum component of `ghaCoherentState`: `|z⟩_0 = (e_f^{|z|^2})^{-1/2}`. -/
theorem ghaCoherentState_zero_coord {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n)) :
    ghaCoherentState hpos hsum 0 = (((Real.sqrt (quantumOpExp f α₀ (‖z‖ ^ 2)))⁻¹ : ℝ) : ℂ) := by
  rw [ghaCoherentState_apply, pow_zero, quantumOpFactorial_zero, Real.sqrt_one, Complex.ofReal_one,
    div_one, mul_one]

/-- Number-state expansion of `ghaCoherentState`. -/
theorem hasSum_ghaCoherentState {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n)) :
    HasSum
      (fun n : ℕ ↦
        ((((Real.sqrt (quantumOpExp f α₀ (‖z‖ ^ 2)))⁻¹ : ℝ) : ℂ) *
          (z ^ n / (Real.sqrt (quantumOpFactorial f α₀ n) : ℂ))) • fockKet n)
      (ghaCoherentState hpos hsum) :=
  hasSum_fockKet (ghaCoherentState hpos hsum)

/-- `ghaUnnormalizedCoherentState` is a coherent eigenstate `a ψ = z ψ`. -/
theorem isCoherentEigenstate_ghaUnnormalizedCoherentState {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n)) :
    IsCoherentEigenstate f α₀ z (ghaUnnormalizedCoherentState hpos hsum) := by
  have hcoord : ∀ m : ℕ,
      (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) *
          ghaUnnormalizedCoherentState hpos hsum (m + 1) =
        z * ghaUnnormalizedCoherentState hpos hsum m := fun m ↦ by
    simp only [ghaUnnormalizedCoherentState_apply]
    have hq_pos : 0 < quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀ := hpos (m + 1) (Nat.succ_pos m)
    have hq_ne : (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hq_pos).ne'
    have hsqrt_mul :
        (Real.sqrt (quantumOpFactorial f α₀ (m + 1)) : ℂ) =
          (Real.sqrt (quantumOpFactorial f α₀ m) : ℂ) *
            (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) := by
      rw [quantumOpFactorial_succ,
        Real.sqrt_mul (quantumOpFactorial_pos hpos m).le, Complex.ofReal_mul]
    rw [hsqrt_mul, pow_succ]
    field_simp [hq_ne]
  have hmem : ghaUnnormalizedCoherentState hpos hsum ∈ ghaAnnihilDomain f α₀ := by
    rw [mem_ghaAnnihilDomain_iff]
    rw [show (fun m : ℕ ↦ (Real.sqrt (quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) : ℂ) *
        ghaUnnormalizedCoherentState hpos hsum (m + 1)) =
        ((z • ghaUnnormalizedCoherentState hpos hsum : FockSpace) : ℕ → ℂ) from
        funext fun m ↦ hcoord m]
    exact lp.memℓp _
  exact ⟨hmem, by ext m; exact hcoord m⟩

/-- Repaired Theorem 3.1: `ghaCoherentState` satisfies `IsNormalizedCoherentState f α₀ z`. -/
theorem isNormalizedCoherentState_ghaCoherentState {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n)) :
    IsNormalizedCoherentState f α₀ z (ghaCoherentState hpos hsum) := by
  have heig : IsCoherentEigenstate f α₀ z (ghaCoherentState hpos hsum) :=
    isCoherentEigenstate_smul (isCoherentEigenstate_ghaUnnormalizedCoherentState hpos hsum) _
  refine ⟨heig, ?_⟩
  have hsq := norm_sq_eq_norm_zero_sq_mul_quantumOpExp hpos heig
  have hexp_pos : 0 < quantumOpExp f α₀ (‖z‖ ^ 2) :=
    quantumOpExp_pos hpos (sq_nonneg ‖z‖) hsum
  rw [ghaCoherentState_zero_coord, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
    Real.sq_sqrt hexp_pos.le, inv_mul_cancel₀ hexp_pos.ne'] at hsq
  have hnn : 0 ≤ ‖ghaCoherentState hpos hsum‖ := norm_nonneg _
  nlinarith [hsq, sq_nonneg (‖ghaCoherentState hpos hsum‖ - 1)]

/-- Every coherent eigenstate is a complex scalar multiple of `ghaCoherentState`. -/
theorem eq_smul_ghaCoherentState_of_isCoherentEigenstate {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) {z : ℂ} {ψ : FockSpace}
    (hψ : IsCoherentEigenstate f α₀ z ψ)
    (hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n)) :
    ψ = (ψ 0 * (Real.sqrt (quantumOpExp f α₀ (‖z‖ ^ 2)) : ℂ)) • ghaCoherentState hpos hsum := by
  have hexp_pos : 0 < quantumOpExp f α₀ (‖z‖ ^ 2) :=
    quantumOpExp_pos hpos (sq_nonneg ‖z‖) hsum
  have hsqrt_ne : (Real.sqrt (quantumOpExp f α₀ (‖z‖ ^ 2)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hexp_pos).ne'
  ext n
  rw [coord_eq_zero_coord_mul_of_isCoherentEigenstate hpos hψ n, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, ghaCoherentState_apply, Complex.ofReal_inv]
  field_simp [hsqrt_ne]

/-- Uniqueness up to a unit phase: every normalized coherent state equals `ω • ghaCoherentState`
for a unique `ω : ℂ` with `‖ω‖ = 1` (and equals `ghaCoherentState` when `ψ 0` is nonnegative
real). -/
theorem exists_unit_smul_ghaCoherentState_of_isNormalizedCoherentState {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) {z : ℂ} {ψ : FockSpace}
    (hψ : IsNormalizedCoherentState f α₀ z ψ) :
    ∃! ω : ℂ, ‖ω‖ = 1 ∧
      ∀ hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n),
        ψ = ω • ghaCoherentState hpos hsum := by
  have hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n) :=
    (summable_of_isCoherentEigenstate_ne_zero hpos hψ.1 fun h ↦ by
      have hn := hψ.2; simp [h] at hn).2
  set ω : ℂ := ψ 0 * (Real.sqrt (quantumOpExp f α₀ (‖z‖ ^ 2)) : ℂ)
  have hexp_pos : 0 < quantumOpExp f α₀ (‖z‖ ^ 2) :=
    quantumOpExp_pos hpos (sq_nonneg ‖z‖) hsum
  have h0_eq := (norm_zero_sq_mul_quantumOpExp_eq_one hpos hψ).2
  have hω_norm : ‖ω‖ = 1 := by
    dsimp [ω]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), h0_eq,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hexp_pos).ne']
  refine ⟨ω, ⟨hω_norm, fun hsum' ↦ ?_⟩, fun ω' ⟨_, hω'⟩ ↦ ?_⟩
  · exact eq_smul_ghaCoherentState_of_isCoherentEigenstate hpos hψ.1 hsum'
  · have hcoord := congrArg (fun φ : FockSpace ↦ φ 0) (hω' hsum)
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ghaCoherentState_zero_coord,
      Complex.ofReal_inv] at hcoord
    dsimp [ω]
    have hsqrt_ne : (Real.sqrt (quantumOpExp f α₀ (‖z‖ ^ 2)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hexp_pos).ne'
    rw [hcoord]
    field_simp [hsqrt_ne]

/-- Exact coherent-state normalization formula of Theorem 3.1 holds verbatim for every positive
linear shift `f = Equiv.addRight c` (`0 < c`). -/
theorem ghaCoherentState_addRight {c : ℝ} (hc : 0 < c) (α₀ : ℝ) (z : ℂ)
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun (Equiv.addRight c) (k : ℤ) α₀ :=
      fun _ hk ↦ by
        rw [quantumOpFun_charShift, zsmul_eq_mul, Int.cast_natCast]
        exact mul_pos (Nat.cast_pos.mpr hk) hc)
    (hsum : Summable (fun n : ℕ ↦
      (‖z‖ ^ 2) ^ n / quantumOpFactorial (Equiv.addRight c) α₀ n) := by
      refine summable_pow_div_quantumOpFactorial_of_tendsto_atTop hpos ?_ (‖z‖ ^ 2)
      simp_rw [quantumOpFun_charShift, zsmul_eq_mul, Int.cast_natCast]
      exact Filter.Tendsto.atTop_mul_const hc tendsto_natCast_atTop_atTop) :
    ghaCoherentState hpos hsum =
      ((quantumOpExp (Equiv.addRight c) α₀ (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) •
        ghaUnnormalizedCoherentState hpos hsum := by
  have hsq : Real.exp ((‖z‖ ^ 2 / c) / 2) ^ 2 = Real.exp (‖z‖ ^ 2 / c) := by
    rw [sq, ← Real.exp_add, add_halves]
  have hnorm :
      (Real.sqrt (quantumOpExp (Equiv.addRight c) α₀ (‖z‖ ^ 2)))⁻¹ =
        quantumOpExp (Equiv.addRight c) α₀ (-(‖z‖ ^ 2 / 2)) := by
    rw [quantumOpExp_addRight, quantumOpExp_addRight, ← hsq,
      Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_neg, neg_div, div_div, div_div, mul_comm c 2]
  rw [ghaCoherentState_def, hnorm]

/-- Classical Heisenberg–Weyl coherent state `|z⟩ = exp(-|z|^2 / 2) ∑ (z^n / √n!) |n⟩` at
`f = Equiv.addRight 1`. -/
theorem hasSum_ghaCoherentState_addRight_one (α₀ : ℝ) (z : ℂ)
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun (Equiv.addRight (1 : ℝ)) (k : ℤ) α₀ :=
      fun k hk ↦ by rw [quantumOpFun_addRight_one, Int.cast_natCast]; exact Nat.cast_pos.mpr hk)
    (hsum : Summable (fun n : ℕ ↦
      (‖z‖ ^ 2) ^ n / quantumOpFactorial (Equiv.addRight (1 : ℝ)) α₀ n) := by
      refine summable_pow_div_quantumOpFactorial_of_tendsto_atTop hpos ?_ (‖z‖ ^ 2)
      simpa using tendsto_natCast_atTop_atTop) :
    HasSum
      (fun n : ℕ ↦
        ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℂ) * (z ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ))) •
          fockKet n)
      (ghaCoherentState hpos hsum) := by
  have hsq : Real.exp (‖z‖ ^ 2 / 2) ^ 2 = Real.exp (‖z‖ ^ 2) := by
    rw [sq, ← Real.exp_add, add_halves]
  have hexp :
      (Real.sqrt (quantumOpExp (Equiv.addRight (1 : ℝ)) α₀ (‖z‖ ^ 2)))⁻¹ =
        Real.exp (-(‖z‖ ^ 2 / 2)) := by
    rw [quantumOpExp_addRight_one, ← hsq, Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_neg]
  refine (hasSum_ghaCoherentState hpos hsum).congr_fun fun n ↦ ?_
  rw [hexp, quantumOpFactorial_addRight_one]

end CoherentStateConstruction

/-! ### 3. Repaired Normal-Ordering Expectations, Exponential Series, and Dobiński Bridges -/

section ExpectationsAndGeneratingSeries

/-- Diagonal inner product formula `⟪ψ, g(H) ψ⟫_ℂ = ∑' m, g(α_m) * ‖ψ m‖^2` on `FockSpace`. -/
theorem inner_ghaDiagOp_self_eq_tsum (f : Equiv.Perm ℝ) (α₀ : ℝ) (g : ℝ → ℂ) {ψ : FockSpace}
    (hψ : ψ ∈ (ghaDiagOp f α₀ g).domain) :
    ⟪ψ, ghaDiagOp f α₀ g ⟨ψ, hψ⟩⟫_ℂ =
      ∑' m : ℕ, g (ghaEigenval f α₀ m) * ((‖ψ m‖ ^ 2 : ℝ) : ℂ) := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  have heval : ((ghaDiagOp f α₀ g ⟨ψ, hψ⟩ : FockSpace) : ℕ → ℂ) m =
      g (ghaEigenval f α₀ m) * ψ m := rfl
  rw [RCLike.inner_apply, heval, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow]

/-- Number-power expectation series `⟪ψ, N_f^n ψ⟫_ℂ = ∑' m, ([m]_f(α₀))^n * ‖ψ m‖^2`. -/
theorem inner_ghaNumberOpPow_self_eq_tsum (f : Equiv.Perm ℝ) (α₀ : ℝ) (n : ℕ) {ψ : FockSpace}
    (hψ : ψ ∈ (ghaNumberOpPow f α₀ n).domain) :
    ⟪ψ, ghaNumberOpPow f α₀ n ⟨ψ, hψ⟩⟫_ℂ =
      ∑' m : ℕ, ((quantumOpFun f (m : ℤ) α₀ ^ n * ‖ψ m‖ ^ 2 : ℝ) : ℂ) := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  have heval : ((ghaNumberOpPow f α₀ n ⟨ψ, hψ⟩ : FockSpace) : ℕ → ℂ) m =
      ((quantumOpFun f (m : ℤ) α₀ ^ n : ℝ) : ℂ) * ψ m := rfl
  rw [RCLike.inner_apply, heval, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul]

/-- Coherent-state moment formula `\label{45}` on `FockSpace`:
`⟪ψ, N_f^n ψ⟫_ℂ = (e_f^{|z|^2})⁻¹ ∑' m, (|z|^2)^m / [m]_f(α₀)! * ([m]_f(α₀))^n`. -/
theorem inner_ghaNumberOpPow_eq_inv_quantumOpExp_mul_tsum {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) {z : ℂ} {ψ : FockSpace}
    (hψ : IsNormalizedCoherentState f α₀ z ψ) {n : ℕ}
    (hN : ψ ∈ (ghaNumberOpPow f α₀ n).domain) :
    ⟪ψ, ghaNumberOpPow f α₀ n ⟨ψ, hN⟩⟫_ℂ =
      (((quantumOpExp f α₀ (‖z‖ ^ 2))⁻¹ *
        ∑' m : ℕ, (‖z‖ ^ 2) ^ m / quantumOpFactorial f α₀ m *
          quantumOpFun f (m : ℤ) α₀ ^ n : ℝ) : ℂ) := by
  have h0_sq : ‖ψ 0‖ ^ 2 = (quantumOpExp f α₀ (‖z‖ ^ 2))⁻¹ :=
    eq_inv_of_mul_eq_one_left (norm_zero_sq_mul_quantumOpExp_eq_one hpos hψ).1
  rw [inner_ghaNumberOpPow_self_eq_tsum f α₀ n hN, ← Complex.ofReal_tsum]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [norm_coord_sq_of_isCoherentEigenstate hpos hψ.1 m, h0_sq]
  ring

/-- Shifted Stirling expectation series on a normalized coherent state. -/
private lemma inner_ghaShiftedStirlingOp_eq_inv_mul_tsum {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) {z : ℂ} {ψ : FockSpace}
    (hψ : IsNormalizedCoherentState f α₀ z ψ) {n l : ℕ}
    (hS : ψ ∈ (ghaShiftedStirlingOp f α₀ n l).domain) :
    ⟪ψ, ghaShiftedStirlingOp f α₀ n l ⟨ψ, hS⟩⟫_ℂ =
      (((quantumOpExp f α₀ (‖z‖ ^ 2))⁻¹ *
        ∑' m : ℕ, (‖z‖ ^ 2) ^ m / quantumOpFactorial f α₀ m *
          genStirlingSecond f n l ((f ^ ((m + l : ℕ) : ℤ)) α₀) : ℝ) : ℂ) := by
  have h0_sq : ‖ψ 0‖ ^ 2 = (quantumOpExp f α₀ (‖z‖ ^ 2))⁻¹ :=
    eq_inv_of_mul_eq_one_left (norm_zero_sq_mul_quantumOpExp_eq_one hpos hψ).1
  change ⟪ψ, ghaDiagOp f α₀
      (fun x ↦ ((genStirlingSecond f n l ((f ^ (l : ℤ)) x) : ℝ) : ℂ)) ⟨ψ, hS⟩⟫_ℂ = _
  rw [inner_ghaDiagOp_self_eq_tsum f α₀ _ hS]
  have hcongr : (fun m : ℕ ↦
      ((genStirlingSecond f n l ((f ^ (l : ℤ)) (ghaEigenval f α₀ m)) : ℝ) : ℂ) *
        ((‖ψ m‖ ^ 2 : ℝ) : ℂ)) =
      fun m : ℕ ↦
        (((quantumOpExp f α₀ (‖z‖ ^ 2))⁻¹ *
          ((‖z‖ ^ 2) ^ m / quantumOpFactorial f α₀ m *
            genStirlingSecond f n l ((f ^ ((m + l : ℕ) : ℤ)) α₀)) : ℝ) : ℂ) := by
    ext m
    rw [← Complex.ofReal_mul, norm_coord_sq_of_isCoherentEigenstate hpos hψ.1 m, h0_sq]
    congr 1
    rw [ghaEigenval_def, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm (l : ℤ) (m : ℤ),
      ← Nat.cast_add]
    ring
  rw [hcongr, ← Complex.ofReal_tsum, ← tsum_mul_left]

private lemma summable_shifted_stirling_of_mem_domain {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) {z : ℂ} {ψ : FockSpace}
    (hψ : IsNormalizedCoherentState f α₀ z ψ) {n l : ℕ}
    (hS : ψ ∈ (ghaShiftedStirlingOp f α₀ n l).domain) :
    Summable (fun m : ℕ ↦ (‖z‖ ^ 2) ^ m / quantumOpFactorial f α₀ m *
      genStirlingSecond f n l ((f ^ ((m + l : ℕ) : ℤ)) α₀)) := by
  have hsum_exp : Summable (fun m : ℕ ↦ (‖z‖ ^ 2) ^ m / quantumOpFactorial f α₀ m) :=
    (summable_of_isCoherentEigenstate_ne_zero hpos hψ.1 fun h ↦ by
      have hn := hψ.2; simp [h] at hn).2
  have hexp_pos : 0 < quantumOpExp f α₀ (‖z‖ ^ 2) :=
    quantumOpExp_pos hpos (sq_nonneg ‖z‖) hsum_exp
  have h0_sq : ‖ψ 0‖ ^ 2 = (quantumOpExp f α₀ (‖z‖ ^ 2))⁻¹ :=
    eq_inv_of_mul_eq_one_left (norm_zero_sq_mul_quantumOpExp_eq_one hpos hψ).1
  rw [ghaShiftedStirlingOp_def, mem_ghaDiagOp_domain_iff_summable] at hS
  have hsq : Summable (fun m : ℕ ↦
      ((‖z‖ ^ 2) ^ m / quantumOpFactorial f α₀ m) *
        (genStirlingSecond f n l ((f ^ ((m + l : ℕ) : ℤ)) α₀)) ^ 2) := by
    refine (hS.mul_left (quantumOpExp f α₀ (‖z‖ ^ 2))).congr fun m ↦ ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [norm_coord_sq_of_isCoherentEigenstate hpos hψ.1 m, h0_sq, ghaEigenval_def,
      ← Equiv.Perm.mul_apply, ← zpow_add, add_comm (l : ℤ) (m : ℤ), ← Nat.cast_add]
    field_simp [hexp_pos.ne']
  refine Summable.of_norm_bounded (hsum_exp.add hsq) fun m ↦ ?_
  set c : ℝ := (‖z‖ ^ 2) ^ m / quantumOpFactorial f α₀ m
  set s : ℝ := genStirlingSecond f n l ((f ^ ((m + l : ℕ) : ℤ)) α₀)
  have hc : 0 ≤ c := div_nonneg (pow_nonneg (sq_nonneg ‖z‖) m) (quantumOpFactorial_pos hpos m).le
  have hs : |s| ≤ 1 + s ^ 2 := by
    cases abs_cases s <;> nlinarith [sq_nonneg (|s| - 1)]
  rw [norm_mul, Real.norm_of_nonneg hc, Real.norm_eq_abs]
  calc c * |s| ≤ c * (1 + s ^ 2) := mul_le_mul_of_nonneg_left hs hc
    _ = c + c * s ^ 2 := by ring

/-- Above the diagonal (`n < l`), `ghaShiftedStirlingOp f α₀ n l` vanishes identically, so every
`ψ : FockSpace` belongs to its domain. -/
theorem mem_ghaShiftedStirlingOp_domain_of_lt (f : Equiv.Perm ℝ) (α₀ : ℝ) {n l : ℕ} (hlt : n < l)
    (ψ : FockSpace) : ψ ∈ (ghaShiftedStirlingOp f α₀ n l).domain := by
  rw [ghaShiftedStirlingOp_def, mem_ghaDiagOp_domain_iff_summable]
  simp [genStirlingSecond_eq_zero_of_lt f hlt, summable_zero]

/-- Repaired Theorems 3.3 and 3.4 on `FockSpace`:
`⟪ψ, N_f^n ψ⟫_ℂ = ∑_{l = 0}^n |z|^{2l} ⟪ψ, {n \brace l}_f(f^l(H)) ψ⟫_ℂ`. -/
theorem inner_ghaNumberOpPow_eq_sum_shiftedStirlingOp {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) {z : ℂ} {ψ : FockSpace}
    (hψ : IsNormalizedCoherentState f α₀ z ψ) {n : ℕ}
    (hN : ψ ∈ (ghaNumberOpPow f α₀ n).domain)
    (hS : ∀ l : ℕ, ψ ∈ (ghaShiftedStirlingOp f α₀ n l).domain) :
    ⟪ψ, ghaNumberOpPow f α₀ n ⟨ψ, hN⟩⟫_ℂ =
      ∑ l ∈ Finset.range (n + 1),
        (((‖z‖ ^ 2) ^ l : ℝ) : ℂ) * ⟪ψ, ghaShiftedStirlingOp f α₀ n l ⟨ψ, hS l⟩⟫_ℂ := by
  have hsum_st : ∀ l ∈ Finset.range (n + 1),
      Summable (fun m : ℕ ↦ (‖z‖ ^ 2) ^ m / quantumOpFactorial f α₀ m *
        genStirlingSecond f n l ((f ^ ((m + l : ℕ) : ℤ)) α₀)) :=
    fun l _ ↦ summable_shifted_stirling_of_mem_domain hpos hψ (hS l)
  rw [inner_ghaNumberOpPow_eq_inv_quantumOpExp_mul_tsum hpos hψ hN,
    inv_quantumOpExp_mul_tsum_pow_div_quantumOpFactorial_mul_pow hpos hsum_st,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [inner_ghaShiftedStirlingOp_eq_inv_mul_tsum hpos hψ (hS l), Complex.ofReal_mul]

/-- When `f = Equiv.addRight c` (`0 < c`), the normalized coherent state `ψ` automatically lies
in `(ghaNumberOpPow f α₀ n).domain` for every `n : ℕ`, and Theorem 3.3 holds verbatim. -/
theorem inner_ghaNumberOpPow_addRight_eq_sum_stirling {c : ℝ} (hc : 0 < c) (α₀ : ℝ) {z : ℂ}
    {ψ : FockSpace} (hψ : IsNormalizedCoherentState (Equiv.addRight c) α₀ z ψ) (n : ℕ) :
    ∃ hN : ψ ∈ (ghaNumberOpPow (Equiv.addRight c) α₀ n).domain,
      ⟪ψ, ghaNumberOpPow (Equiv.addRight c) α₀ n ⟨ψ, hN⟩⟫_ℂ =
        ∑ l ∈ Finset.range (n + 1),
          ((genStirlingSecond (Equiv.addRight c) n l (α₀ + ‖z‖ ^ 2) *
            (‖z‖ ^ 2) ^ l : ℝ) : ℂ) := by
  have hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun (Equiv.addRight c) (k : ℤ) α₀ := fun k hk ↦ by
    rw [quantumOpFun_charShift, zsmul_eq_mul, Int.cast_natCast]
    exact mul_pos (Nat.cast_pos.mpr hk) hc
  have htend : Filter.Tendsto (fun m : ℕ ↦ quantumOpFun (Equiv.addRight c) (m : ℤ) α₀)
      Filter.atTop Filter.atTop := by
    simp_rw [quantumOpFun_charShift, zsmul_eq_mul, Int.cast_natCast]
    exact Filter.Tendsto.atTop_mul_const hc tendsto_natCast_atTop_atTop
  have hratio : ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
      quantumOpFun (Equiv.addRight c) ((m + 1 : ℕ) : ℤ) α₀ ≤
        C * quantumOpFun (Equiv.addRight c) (m : ℤ) α₀ := ⟨2, fun m hm ↦ by
    rw [quantumOpFun_charShift, quantumOpFun_charShift, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    nlinarith⟩
  have hsum_2n : Summable (fun m : ℕ ↦ (‖z‖ ^ 2) ^ m /
      quantumOpFactorial (Equiv.addRight c) α₀ m *
      quantumOpFun (Equiv.addRight c) (m : ℤ) α₀ ^ (2 * n)) :=
    summable_pow_div_quantumOpFactorial_mul_pow_of_tendsto_atTop hpos htend hratio (‖z‖ ^ 2) (2 * n)
  have hN : ψ ∈ (ghaNumberOpPow (Equiv.addRight c) α₀ n).domain := by
    rw [mem_ghaNumberOpPow_domain_iff_summable]
    refine (hsum_2n.mul_left (‖ψ 0‖ ^ 2)).congr fun m ↦ ?_
    rw [norm_coord_sq_of_isCoherentEigenstate hpos hψ.1 m,
      ← pow_mul (quantumOpFun (Equiv.addRight c) (m : ℤ) α₀) n 2, mul_comm n 2]
    ring
  refine ⟨hN, ?_⟩
  rw [inner_ghaNumberOpPow_eq_inv_quantumOpExp_mul_tsum hpos hψ hN,
    ← genBellPoly_addRight_eq_inv_quantumOpExp_mul_tsum hc α₀ (‖z‖ ^ 2) (α₀ + ‖z‖ ^ 2) n,
    genBellPoly_def, Complex.ofReal_sum]

/-- When `f = Equiv.addRight c` (`0 < c`), Theorem 3.4 holds verbatim:
`⟪ψ, N_f^n ψ⟫_ℂ = φ_{n, f}(|z|^2)(α_0 + |z|^2)`. -/
theorem inner_ghaNumberOpPow_addRight_eq_genBellPoly {c : ℝ} (hc : 0 < c) (α₀ : ℝ) {z : ℂ}
    {ψ : FockSpace} (hψ : IsNormalizedCoherentState (Equiv.addRight c) α₀ z ψ) (n : ℕ)
    (hN : ψ ∈ (ghaNumberOpPow (Equiv.addRight c) α₀ n).domain :=
      (inner_ghaNumberOpPow_addRight_eq_sum_stirling hc α₀ hψ n).choose) :
    ⟪ψ, ghaNumberOpPow (Equiv.addRight c) α₀ n ⟨ψ, hN⟩⟫_ℂ =
      ((genBellPoly (Equiv.addRight c) n (‖z‖ ^ 2) (α₀ + ‖z‖ ^ 2) : ℝ) : ℂ) := by
  obtain ⟨hN', heq⟩ := inner_ghaNumberOpPow_addRight_eq_sum_stirling hc α₀ hψ n
  rw [Subsingleton.elim hN hN', heq, genBellPoly_def, Complex.ofReal_sum]

/-- Exponential deformed number operator `e^{t N_f}` on `FockSpace`. -/
@[expose] def ghaExpNumberOp (f : Equiv.Perm ℝ) (α₀ t : ℝ) : FockSpace →ₗ.[ℂ] FockSpace :=
  ghaDiagOp f α₀ (fun h ↦ ((Real.exp (t * (h - α₀)) : ℝ) : ℂ))

/-- `ghaExpNumberOp f α₀ t` is self-adjoint on `FockSpace`. -/
theorem isSelfAdjoint_ghaExpNumberOp (f : Equiv.Perm ℝ) (α₀ t : ℝ) :
    IsSelfAdjoint (ghaExpNumberOp f α₀ t) :=
  isSelfAdjoint_ghaDiagOp_ofReal f α₀ (fun h ↦ Real.exp (t * (h - α₀)))

/-- Every number state `fockKet m` belongs to `(ghaExpNumberOp f α₀ t).domain`. -/
theorem fockKet_mem_ghaExpNumberOp_domain (f : Equiv.Perm ℝ) (α₀ t : ℝ) (m : ℕ) :
    fockKet m ∈ (ghaExpNumberOp f α₀ t).domain :=
  fockKet_mem_ghaDiagOp_domain f α₀ _ m

/-- Eigenvalue action `e^{t N_f} |m⟩ = exp(t [m]_f(α₀)) |m⟩` on `FockSpace`. -/
@[simp, grind =]
theorem ghaExpNumberOp_fockKet (f : Equiv.Perm ℝ) (α₀ t : ℝ) (m : ℕ) :
    ghaExpNumberOp f α₀ t ⟨fockKet m, fockKet_mem_ghaExpNumberOp_domain f α₀ t m⟩ =
      ((Real.exp (t * quantumOpFun f (m : ℤ) α₀) : ℝ) : ℂ) • fockKet m := by
  change ghaDiagOp f α₀ (fun h ↦ ((Real.exp (t * (h - α₀)) : ℝ) : ℂ))
      ⟨fockKet m, fockKet_mem_ghaDiagOp_domain f α₀ _ m⟩ = _
  rw [ghaDiagOp_fockKet, ghaEigenval_sub_zero]

/-- Sound first equality of Eq.: under exponential moment domination
`∑ exp(|t| |[m]_f(α₀)|) ‖ψ_m‖^2 < ∞`,
`∑_{k = 0}^∞ (t^k / k!) ⟪ψ, N_f^k ψ⟫_ℂ = ⟪ψ, e^{t N_f} ψ⟫_ℂ`. -/
theorem ghaExpNumberOp_inner_hasSum (f : Equiv.Perm ℝ) (α₀ t : ℝ) {ψ : FockSpace}
    (hexp : Summable (fun m : ℕ ↦ Real.exp (|t| * |quantumOpFun f (m : ℤ) α₀|) * ‖ψ m‖ ^ 2))
    (hdom : ψ ∈ (ghaExpNumberOp f α₀ t).domain)
    (hpow : ∀ k : ℕ, ψ ∈ (ghaNumberOpPow f α₀ k).domain) :
    HasSum
      (fun k : ℕ ↦ ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) *
        ⟪ψ, ghaNumberOpPow f α₀ k ⟨ψ, hpow k⟩⟫_ℂ)
      ⟪ψ, ghaExpNumberOp f α₀ t ⟨ψ, hdom⟩⟫_ℂ := by
  let g : ℕ → ℕ → ℝ := fun m k ↦
    (t * quantumOpFun f (m : ℤ) α₀) ^ k / (k.factorial : ℝ) * ‖ψ m‖ ^ 2
  have hg_norm : ∀ m k : ℕ,
      ‖g m k‖ = (|t| * |quantumOpFun f (m : ℤ) α₀|) ^ k / (k.factorial : ℝ) * ‖ψ m‖ ^ 2 := by
    intro m k
    simp only [g, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k.factorial : ℝ)),
      abs_of_nonneg (sq_nonneg ‖ψ m‖)]
  have hsig : Summable (fun p : Σ _ : ℕ, ℕ ↦ ‖g p.1 p.2‖) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun m ↦ ?_, ?_⟩
    · simp_rw [hg_norm]
      exact (Real.summable_pow_div_factorial (|t| * |quantumOpFun f (m : ℤ) α₀|)).mul_right
        (‖ψ m‖ ^ 2)
    · refine hexp.congr fun m ↦ ?_
      simp only [hg_norm, tsum_mul_right]
      rw [(NormedSpace.expSeries_div_hasSum_exp (|t| * |quantumOpFun f (m : ℤ) α₀|)).tsum_eq,
        ← Real.exp_eq_exp_ℝ]
  have hprod_norm : Summable (fun p : ℕ × ℕ ↦ ‖Function.uncurry g p‖) :=
    ((Equiv.sigmaEquivProd ℕ ℕ).summable_iff
      (f := fun p : ℕ × ℕ ↦ ‖Function.uncurry g p‖)).mp hsig
  have hg_uncurry : Summable (Function.uncurry g) := Summable.of_norm hprod_norm
  have hswap_norm : Summable (fun p : Σ _ : ℕ, ℕ ↦ ‖g p.2 p.1‖) := by
    have hcomm_prod : Summable (fun p : ℕ × ℕ ↦ ‖g p.2 p.1‖) :=
      ((Equiv.prodComm ℕ ℕ).summable_iff).mpr hprod_norm
    exact ((Equiv.sigmaEquivProd ℕ ℕ).summable_iff).mpr hcomm_prod
  have hcol_norm_sum : Summable (fun k : ℕ ↦ ∑' m : ℕ, ‖g m k‖) :=
    ((summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mp hswap_norm).2
  have hcol_each : ∀ k : ℕ, Summable (fun m : ℕ ↦ ‖g m k‖) :=
    ((summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mp hswap_norm).1
  have hcol_sum : Summable (fun k : ℕ ↦ ∑' m : ℕ, g m k) :=
    Summable.of_norm_bounded hcol_norm_sum fun k ↦
      norm_tsum_le_tsum_norm (hcol_each k)
  have hrow_eq :
      ∀ m : ℕ, (∑' k : ℕ, g m k) = Real.exp (t * quantumOpFun f (m : ℤ) α₀) * ‖ψ m‖ ^ 2 :=
    fun m ↦ by
      simp only [g, tsum_mul_right]
      rw [(NormedSpace.expSeries_div_hasSum_exp (t * quantumOpFun f (m : ℤ) α₀)).tsum_eq,
        ← Real.exp_eq_exp_ℝ]
  have hcol_eq : ∀ k : ℕ,
      (∑' m : ℕ, g m k) =
        t ^ k / (k.factorial : ℝ) * ∑' m : ℕ, quantumOpFun f (m : ℤ) α₀ ^ k * ‖ψ m‖ ^ 2 :=
    fun k ↦ by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      dsimp [g]; rw [mul_pow]; ring
  have hreal_hasSum :
      HasSum
        (fun k : ℕ ↦
          t ^ k / (k.factorial : ℝ) * ∑' m : ℕ, quantumOpFun f (m : ℤ) α₀ ^ k * ‖ψ m‖ ^ 2)
        (∑' m : ℕ, Real.exp (t * quantumOpFun f (m : ℤ) α₀) * ‖ψ m‖ ^ 2) := by
    have hs := hcol_sum.hasSum
    rw [hg_uncurry.tsum_comm] at hs
    have hsum_eq : (∑' m : ℕ, ∑' k : ℕ, g m k) =
        ∑' m : ℕ, Real.exp (t * quantumOpFun f (m : ℤ) α₀) * ‖ψ m‖ ^ 2 :=
      tsum_congr hrow_eq
    rw [hsum_eq] at hs
    exact hs.congr_fun fun k ↦ (hcol_eq k).symm
  have hcomp_hasSum :
      HasSum
        (fun k : ℕ ↦
          ((t ^ k / (k.factorial : ℝ) *
            ∑' m : ℕ, quantumOpFun f (m : ℤ) α₀ ^ k * ‖ψ m‖ ^ 2 : ℝ) : ℂ))
        ((∑' m : ℕ, Real.exp (t * quantumOpFun f (m : ℤ) α₀) * ‖ψ m‖ ^ 2 : ℝ) : ℂ) := by
    simpa using Complex.ofRealCLM.hasSum hreal_hasSum
  have hleft_eq :
      (fun k : ℕ ↦ (((t ^ k / (k.factorial : ℝ) *
          ∑' m : ℕ, quantumOpFun f (m : ℤ) α₀ ^ k * ‖ψ m‖ ^ 2 : ℝ) : ℂ))) =
        fun k : ℕ ↦ ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) *
          ⟪ψ, ghaNumberOpPow f α₀ k ⟨ψ, hpow k⟩⟫_ℂ := by
    ext k
    rw [Complex.ofReal_mul, inner_ghaNumberOpPow_self_eq_tsum f α₀ k (hpow k),
      ← Complex.ofReal_tsum]
  have hright_eq :
      ((∑' m : ℕ, Real.exp (t * quantumOpFun f (m : ℤ) α₀) * ‖ψ m‖ ^ 2 : ℝ) : ℂ) =
        ⟪ψ, ghaExpNumberOp f α₀ t ⟨ψ, hdom⟩⟫_ℂ := by
    change _ = ⟪ψ, ghaDiagOp f α₀ (fun h ↦ ((Real.exp (t * (h - α₀)) : ℝ) : ℂ)) ⟨ψ, hdom⟩⟫_ℂ
    rw [inner_ghaDiagOp_self_eq_tsum f α₀ _ hdom]
    simp_rw [← Complex.ofReal_mul]
    rw [← Complex.ofReal_tsum]
    congr 1
  exact hright_eq ▸ hleft_eq ▸ hcomp_hasSum

/-- Full Eq. for every positive linear shift `f = Equiv.addRight c` (`0 < c`):
for every `t : ℝ`, `z : ℂ`, and normalized coherent state `ψ`,
`⟪ψ, e^{t N_f} ψ⟫_ℂ = exp(|z|^2 / c * (exp(c * t) - 1))` and equals both series in `\label{44}`. -/
theorem ghaExpNumberOp_inner_addRight {c : ℝ} (hc : 0 < c) (α₀ : ℝ) {z : ℂ} {ψ : FockSpace}
    (hψ : IsNormalizedCoherentState (Equiv.addRight c) α₀ z ψ) (t : ℝ) :
    ∃ hdom : ψ ∈ (ghaExpNumberOp (Equiv.addRight c) α₀ t).domain,
      ⟪ψ, ghaExpNumberOp (Equiv.addRight c) α₀ t ⟨ψ, hdom⟩⟫_ℂ =
        ((Real.exp (‖z‖ ^ 2 / c * (Real.exp (c * t) - 1)) : ℝ) : ℂ) ∧
      HasSum
        (fun k : ℕ ↦ ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) *
          ⟪ψ, ghaNumberOpPow (Equiv.addRight c) α₀ k
            ⟨ψ, (inner_ghaNumberOpPow_addRight_eq_sum_stirling hc α₀ hψ k).choose⟩⟫_ℂ)
        ⟪ψ, ghaExpNumberOp (Equiv.addRight c) α₀ t ⟨ψ, hdom⟩⟫_ℂ ∧
      HasSum
        (fun k : ℕ ↦ ((t ^ k / (k.factorial : ℝ) *
          genBellPoly (Equiv.addRight c) k (‖z‖ ^ 2) (α₀ + ‖z‖ ^ 2) : ℝ) : ℂ))
        ⟪ψ, ghaExpNumberOp (Equiv.addRight c) α₀ t ⟨ψ, hdom⟩⟫_ℂ := by
  have hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun (Equiv.addRight c) (k : ℤ) α₀ := fun k hk ↦ by
    rw [quantumOpFun_charShift, zsmul_eq_mul, Int.cast_natCast]
    exact mul_pos (Nat.cast_pos.mpr hk) hc
  have h0_sq : ‖ψ 0‖ ^ 2 = Real.exp (-(‖z‖ ^ 2 / c)) := by
    have h1 := eq_inv_of_mul_eq_one_left (norm_zero_sq_mul_quantumOpExp_eq_one hpos hψ).1
    rwa [quantumOpExp_addRight, ← Real.exp_neg] at h1
  have hnorm_sq : ∀ m : ℕ,
      ‖ψ m‖ ^ 2 =
        Real.exp (-(‖z‖ ^ 2 / c)) * ((‖z‖ ^ 2 / c) ^ m / (m.factorial : ℝ)) := fun m ↦ by
    rw [norm_coord_sq_of_isCoherentEigenstate hpos hψ.1 m, h0_sq, quantumOpFactorial_addRight,
      div_pow, div_mul_eq_div_div]
  have hexp_sum : ∀ u : ℝ,
      Summable (fun m : ℕ ↦ Real.exp (u * quantumOpFun (Equiv.addRight c) (m : ℤ) α₀) * ‖ψ m‖ ^ 2) ∧
      (∑' m : ℕ, Real.exp (u * quantumOpFun (Equiv.addRight c) (m : ℤ) α₀) * ‖ψ m‖ ^ 2) =
        Real.exp (‖z‖ ^ 2 / c * (Real.exp (c * u) - 1)) := by
    intro u
    have hcongr : (fun m : ℕ ↦
        Real.exp (u * quantumOpFun (Equiv.addRight c) (m : ℤ) α₀) * ‖ψ m‖ ^ 2) =
        fun m : ℕ ↦ Real.exp (-(‖z‖ ^ 2 / c)) *
          ((‖z‖ ^ 2 / c * Real.exp (c * u)) ^ m / (m.factorial : ℝ)) := by
      ext m
      rw [hnorm_sq m, quantumOpFun_charShift, zsmul_eq_mul, Int.cast_natCast]
      have hexpm : Real.exp (u * (m * c)) = Real.exp (c * u) ^ m := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexpm, mul_pow]
      ring
    rw [hcongr]
    refine ⟨(Real.summable_pow_div_factorial _).mul_left _, ?_⟩
    rw [tsum_mul_left,
      (NormedSpace.expSeries_div_hasSum_exp (‖z‖ ^ 2 / c * Real.exp (c * u))).tsum_eq,
      ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    congr 1; ring
  have hdom : ψ ∈ (ghaExpNumberOp (Equiv.addRight c) α₀ t).domain := by
    change ψ ∈ (ghaDiagOp (Equiv.addRight c) α₀ _).domain
    rw [mem_ghaDiagOp_domain_iff_summable]
    refine (hexp_sum (2 * t)).1.congr fun m ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul,
      ghaEigenval_sub_zero]
    congr 2; push_cast; ring
  have hexp_abs :
      Summable (fun m : ℕ ↦
        Real.exp (|t| * |quantumOpFun (Equiv.addRight c) (m : ℤ) α₀|) * ‖ψ m‖ ^ 2) := by
    refine (hexp_sum |t|).1.congr fun m ↦ ?_
    rw [quantumOpFun_charShift, zsmul_eq_mul, Int.cast_natCast,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) hc.le)]
  have heval : ⟪ψ, ghaExpNumberOp (Equiv.addRight c) α₀ t ⟨ψ, hdom⟩⟫_ℂ =
      ((Real.exp (‖z‖ ^ 2 / c * (Real.exp (c * t) - 1)) : ℝ) : ℂ) := by
    change ⟪ψ, ghaDiagOp (Equiv.addRight c) α₀ _ ⟨ψ, hdom⟩⟫_ℂ = _
    rw [inner_ghaDiagOp_self_eq_tsum (Equiv.addRight c) α₀ _ hdom]
    simp_rw [← Complex.ofReal_mul]
    rw [← Complex.ofReal_tsum]
    congr 1
    exact ((hexp_sum t).2 ▸ tsum_congr fun m ↦ by rw [ghaEigenval_sub_zero])
  have hhas1 := ghaExpNumberOp_inner_hasSum (Equiv.addRight c) α₀ t hexp_abs hdom
    (fun k ↦ (inner_ghaNumberOpPow_addRight_eq_sum_stirling hc α₀ hψ k).choose)
  have hhas2 : HasSum
      (fun k : ℕ ↦ ((t ^ k / (k.factorial : ℝ) *
        genBellPoly (Equiv.addRight c) k (‖z‖ ^ 2) (α₀ + ‖z‖ ^ 2) : ℝ) : ℂ))
      ⟪ψ, ghaExpNumberOp (Equiv.addRight c) α₀ t ⟨ψ, hdom⟩⟫_ℂ := by
    refine hhas1.congr_fun fun k ↦ ?_
    rw [inner_ghaNumberOpPow_addRight_eq_genBellPoly hc α₀ hψ k, ← Complex.ofReal_mul]
  exact ⟨hdom, heval, hhas1, hhas2⟩

/-- Classical exponential generating function `\label{44}` at `f = Equiv.addRight 1`:
`⟪ψ, e^{t N} ψ⟫_ℂ = exp(|z|^2 * (e^t - 1)) = ∑' k, (t^k / k!) T_k(|z|^2)`. -/
theorem ghaExpNumberOp_inner_addRight_one (α₀ : ℝ) {z : ℂ} {ψ : FockSpace}
    (hψ : IsNormalizedCoherentState (Equiv.addRight (1 : ℝ)) α₀ z ψ) (t : ℝ) :
    ∃ hdom : ψ ∈ (ghaExpNumberOp (Equiv.addRight (1 : ℝ)) α₀ t).domain,
      ⟪ψ, ghaExpNumberOp (Equiv.addRight (1 : ℝ)) α₀ t ⟨ψ, hdom⟩⟫_ℂ =
        ((Real.exp (‖z‖ ^ 2 * (Real.exp t - 1)) : ℝ) : ℂ) ∧
      HasSum
        (fun k : ℕ ↦ ((t ^ k / (k.factorial : ℝ) *
          Combinatorics.touchardBellPoly k (‖z‖ ^ 2) : ℝ) : ℂ))
        ⟪ψ, ghaExpNumberOp (Equiv.addRight (1 : ℝ)) α₀ t ⟨ψ, hdom⟩⟫_ℂ := by
  obtain ⟨hdom, heval, _, hhas2⟩ := ghaExpNumberOp_inner_addRight zero_lt_one α₀ hψ t
  simp only [div_one, one_mul, genBellPoly_addRight_one] at heval hhas2
  exact ⟨hdom, heval, hhas2⟩

/-- Classical Dobiński–coherent-state bridge (`\label{47}`–`\label{48}`) linking `FockSpace`
number-power expectations at `f = Equiv.addRight 1` directly to
`Combinatorics.touchardBellPoly` and `Real.touchardBellPoly_eq_exp_neg_mul_tsum`. -/
theorem classical_coherent_touchard_dobinski (α₀ : ℝ) {z : ℂ} {ψ : FockSpace}
    (hψ : IsNormalizedCoherentState (Equiv.addRight (1 : ℝ)) α₀ z ψ) (k : ℕ)
    (hN : ψ ∈ (ghaNumberOpPow (Equiv.addRight (1 : ℝ)) α₀ k).domain :=
      (inner_ghaNumberOpPow_addRight_eq_sum_stirling zero_lt_one α₀ hψ k).choose) :
    ⟪ψ, ghaNumberOpPow (Equiv.addRight (1 : ℝ)) α₀ k ⟨ψ, hN⟩⟫_ℂ =
      ((Combinatorics.touchardBellPoly k (‖z‖ ^ 2) : ℝ) : ℂ) ∧
    Combinatorics.touchardBellPoly k (‖z‖ ^ 2) =
      Real.exp (-(‖z‖ ^ 2)) *
        ∑' n : ℕ, (‖z‖ ^ 2) ^ n / (n.factorial : ℝ) * (n : ℝ) ^ k :=
  ⟨by rw [inner_ghaNumberOpPow_addRight_eq_genBellPoly zero_lt_one α₀ hψ k hN,
      genBellPoly_addRight_one],
    by
      have h := genBellPoly_addRight_eq_inv_quantumOpExp_mul_tsum zero_lt_one α₀ (‖z‖ ^ 2)
        (α₀ + ‖z‖ ^ 2) k
      rw [genBellPoly_addRight_one, quantumOpExp_addRight_one, ← Real.exp_neg] at h
      simpa [quantumOpFactorial_addRight_one, quantumOpFun_addRight_one] using h⟩

/-- Unit-circle classical Bell-number expectation `\label{48}` at `|z| = 1`:
`⟪ψ, N^k ψ⟫_ℂ = B_k = e^{-1} ∑' n, n^k / n!` via `Real.bell_eq_exp_neg_one_mul_tsum`. -/
theorem classical_coherent_bell_dobinski (α₀ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) {ψ : FockSpace}
    (hψ : IsNormalizedCoherentState (Equiv.addRight (1 : ℝ)) α₀ z ψ) (k : ℕ)
    (hN : ψ ∈ (ghaNumberOpPow (Equiv.addRight (1 : ℝ)) α₀ k).domain :=
      (inner_ghaNumberOpPow_addRight_eq_sum_stirling zero_lt_one α₀ hψ k).choose) :
    ⟪ψ, ghaNumberOpPow (Equiv.addRight (1 : ℝ)) α₀ k ⟨ψ, hN⟩⟫_ℂ = (Nat.bell k : ℂ) ∧
    (Nat.bell k : ℝ) = Real.exp (-1) * ∑' n : ℕ, (n : ℝ) ^ k / (n.factorial : ℝ) := by
  have ⟨h1, h2⟩ := classical_coherent_touchard_dobinski α₀ hψ k hN
  rw [hz, one_pow, PaperLib.Combinatorics.touchardBellPoly_one_right,
    Complex.ofReal_natCast] at h1
  rw [hz, one_pow, PaperLib.Combinatorics.touchardBellPoly_one_right] at h2
  exact ⟨h1, h2.trans (by
    congr 1; exact tsum_congr fun n ↦ by rw [one_pow, one_div, inv_mul_eq_div])⟩

end ExpectationsAndGeneratingSeries

/-! ### 4. Standing-Hypothesis Non-Vacuity and Case-2 Disproofs -/

section NonVacuityAndRefutations

private lemma abs_genStirlingSecond_iter_le {f : Equiv.Perm ℝ} {α₀ : ℝ}
    (hpos : ∀ j : ℕ, 1 ≤ j → 0 < quantumOpFun f (j : ℤ) α₀)
    (hmono : Monotone (fun n : ℕ ↦ quantumOpFun f (n : ℤ) α₀)) :
    ∀ k l s : ℕ, k ≤ s →
      0 ≤ genStirlingSecond f k l ((f ^ (s : ℤ)) α₀) ∧
        genStirlingSecond f k l ((f ^ (s : ℤ)) α₀) ≤
          (2 * (1 + quantumOpFun f (s : ℤ) α₀)) ^ k := by
  have hqs_nonneg : ∀ s : ℕ, 0 ≤ quantumOpFun f (s : ℤ) α₀ := fun s ↦ by
    cases s with | zero => simp | succ s => exact (hpos (s + 1) (Nat.succ_pos s)).le
  have hsec : ∀ r s : ℕ, r ≤ s →
      0 ≤ quantumOpFunSecond f (r : ℤ) ((f ^ (s : ℤ)) α₀) ∧
        quantumOpFunSecond f (r : ℤ) ((f ^ (s : ℤ)) α₀) ≤ quantumOpFun f (s : ℤ) α₀ := by
    intro r s hrs
    have hdiff := (quantumOpFun_sub_quantumOpFun_sub f α₀ (s : ℤ) (r : ℤ)).symm
    rw [(Int.ofNat_sub hrs).symm] at hdiff
    rw [hdiff]
    exact ⟨sub_nonneg.mpr (hmono (Nat.sub_le s r)), sub_le_self _ (hqs_nonneg (s - r))⟩
  intro k
  induction k with
  | zero => intro l s _; cases l <;> simp
  | succ k ih =>
    intro l s hks
    have hbase_nonneg : 0 ≤ 2 * (1 + quantumOpFun f (s : ℤ) α₀) := by linarith [hqs_nonneg s]
    cases l with
    | zero => exact ⟨by simp, by positivity⟩
    | succ l =>
      rcases lt_or_ge k l with hlt | hle
      · rw [genStirlingSecond_eq_zero_of_lt f (Nat.succ_lt_succ hlt)]
        exact ⟨le_rfl, by positivity⟩
      · obtain ⟨h0_l, hle_l⟩ := ih l s (Nat.le_of_succ_le hks)
        obtain ⟨h0_l1, hle_l1⟩ := ih (l + 1) s (Nat.le_of_succ_le hks)
        obtain ⟨hsec0, hsec_le⟩ := hsec (l + 1) s ((Nat.succ_le_succ hle).trans hks)
        rw [genStirlingSecond_succ_succ]
        refine ⟨add_nonneg h0_l (mul_nonneg hsec0 h0_l1), ?_⟩
        set B : ℝ := (2 * (1 + quantumOpFun f (s : ℤ) α₀)) ^ k
        have hB : 0 ≤ B := pow_nonneg hbase_nonneg k
        calc
          genStirlingSecond f k l ((f ^ (s : ℤ)) α₀) +
              quantumOpFunSecond f ((l + 1 : ℕ) : ℤ) ((f ^ (s : ℤ)) α₀) *
                genStirlingSecond f k (l + 1) ((f ^ (s : ℤ)) α₀)
            ≤ B + quantumOpFun f (s : ℤ) α₀ * B :=
              add_le_add hle_l (mul_le_mul hsec_le hle_l1 h0_l1 (hqs_nonneg s))
          _ = (1 + quantumOpFun f (s : ℤ) α₀) * B := by ring
          _ ≤ (2 * (1 + quantumOpFun f (s : ℤ) α₀)) * B := by nlinarith [hqs_nonneg s, hB]
          _ = (2 * (1 + quantumOpFun f (s : ℤ) α₀)) ^ (k + 1) := by rw [pow_succ']

private lemma analyticOnNhd_qTwoCharPerm : AnalyticOnNhd ℝ qTwoCharPerm Set.univ := by
  change AnalyticOnNhd ℝ (fun x : ℝ ↦ (2 : ℝ) * x + 1) Set.univ
  exact (analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const

private lemma summable_shiftedStirlingSq_qTwoCharPerm (x : ℝ) (n l : ℕ) :
    Summable (fun m : ℕ ↦ x ^ m / quantumOpFactorial qTwoCharPerm 0 m *
      genStirlingSecond qTwoCharPerm n l ((qTwoCharPerm ^ ((m + l : ℕ) : ℤ)) 0) ^ 2) := by
  have hpos : ∀ j : ℕ, 1 ≤ j → 0 < quantumOpFun qTwoCharPerm (j : ℤ) 0 :=
    fun _ hj ↦ quantumOpFun_qTwoCharPerm_pos hj
  have hmono : Monotone (fun m : ℕ ↦ quantumOpFun qTwoCharPerm (m : ℤ) 0) :=
    fun a b hab ↦ by
      simp only [quantumOpFun_qTwoCharPerm_zero]
      linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hab]
  have hratio : ∀ m : ℕ, 1 ≤ m →
      quantumOpFun qTwoCharPerm ((m + 1 : ℕ) : ℤ) 0 ≤
        3 * quantumOpFun qTwoCharPerm (m : ℤ) 0 := fun m hm ↦ by
    rw [quantumOpFun_qTwoCharPerm_zero, quantumOpFun_qTwoCharPerm_zero, pow_succ]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
    linarith
  have hiter_ratio : ∀ r m : ℕ, 1 ≤ m →
      quantumOpFun qTwoCharPerm ((m + r : ℕ) : ℤ) 0 ≤
        3 ^ r * quantumOpFun qTwoCharPerm (m : ℤ) 0 := by
    intro r
    induction r with
    | zero => intro m _; simp
    | succ r ih =>
      intro m hm
      calc
        quantumOpFun qTwoCharPerm ((m + (r + 1) : ℕ) : ℤ) 0
          ≤ 3 * quantumOpFun qTwoCharPerm ((m + r : ℕ) : ℤ) 0 := hratio (m + r) (by omega)
        _ ≤ 3 * (3 ^ r * quantumOpFun qTwoCharPerm (m : ℤ) 0) :=
            mul_le_mul_of_nonneg_left (ih m hm) (by norm_num)
        _ = 3 ^ (r + 1) * quantumOpFun qTwoCharPerm (m : ℤ) 0 := by rw [pow_succ']; ring
  rw [← summable_nat_add_iff (n + 1)]
  set K : ℝ := 2 * (1 + (3 : ℝ) ^ l)
  have hdom : Summable (fun m : ℕ ↦ K ^ (2 * n) * (‖x‖ ^ (m + (n + 1)) /
      quantumOpFactorial qTwoCharPerm 0 (m + (n + 1)) *
      quantumOpFun qTwoCharPerm ((m + (n + 1) : ℕ) : ℤ) 0 ^ (2 * n))) :=
    ((summable_nat_add_iff (n + 1)).mpr
      (summable_pow_div_quantumOpFactorial_mul_pow_qTwoCharPerm ‖x‖ (2 * n))).mul_left (K ^ (2 * n))
  refine Summable.of_norm_bounded hdom fun m ↦ ?_
  set i : ℕ := m + (n + 1)
  have hi1 : 1 ≤ i := by omega
  obtain ⟨hst0, hst_le⟩ :=
    abs_genStirlingSecond_iter_le hpos hmono n l (i + l) (by omega)
  have h1_le : 1 ≤ quantumOpFun qTwoCharPerm (i : ℤ) 0 := by
    rw [quantumOpFun_qTwoCharPerm_zero]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ i := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi1
    linarith
  have hbase : 2 * (1 + quantumOpFun qTwoCharPerm ((i + l : ℕ) : ℤ) 0) ≤
      K * quantumOpFun qTwoCharPerm (i : ℤ) 0 := by
    have hk : K * quantumOpFun qTwoCharPerm (i : ℤ) 0 =
        2 * (quantumOpFun qTwoCharPerm (i : ℤ) 0 +
          3 ^ l * quantumOpFun qTwoCharPerm (i : ℤ) 0) := by dsimp [K]; ring
    linarith [hiter_ratio l i hi1]
  have hsq_le : genStirlingSecond qTwoCharPerm n l ((qTwoCharPerm ^ ((i + l : ℕ) : ℤ)) 0) ^ 2 ≤
      K ^ (2 * n) * quantumOpFun qTwoCharPerm (i : ℤ) 0 ^ (2 * n) := by
    have hnn : 0 ≤ 2 * (1 + quantumOpFun qTwoCharPerm ((i + l : ℕ) : ℤ) 0) := by
      linarith [(hpos (i + l) (by omega)).le]
    have hpow1 : genStirlingSecond qTwoCharPerm n l ((qTwoCharPerm ^ ((i + l : ℕ) : ℤ)) 0) ≤
        (K * quantumOpFun qTwoCharPerm (i : ℤ) 0) ^ n :=
      hst_le.trans (pow_le_pow_left₀ hnn hbase n)
    have hpow2 : genStirlingSecond qTwoCharPerm n l ((qTwoCharPerm ^ ((i + l : ℕ) : ℤ)) 0) ^ 2 ≤
        ((K * quantumOpFun qTwoCharPerm (i : ℤ) 0) ^ n) ^ 2 :=
      pow_le_pow_left₀ hst0 hpow1 2
    simpa [mul_pow, ← pow_mul, mul_comm n 2] using hpow2
  rw [norm_mul, norm_div, norm_pow,
    Real.norm_of_nonneg (quantumOpFactorial_pos hpos i).le,
    Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖x‖ ^ i / quantumOpFactorial qTwoCharPerm 0 i *
        genStirlingSecond qTwoCharPerm n l ((qTwoCharPerm ^ ((i + l : ℕ) : ℤ)) 0) ^ 2
      ≤ ‖x‖ ^ i / quantumOpFactorial qTwoCharPerm 0 i *
          (K ^ (2 * n) * quantumOpFun qTwoCharPerm (i : ℤ) 0 ^ (2 * n)) :=
        mul_le_mul_of_nonneg_left hsq_le
          (div_nonneg (pow_nonneg (norm_nonneg x) i) (quantumOpFactorial_pos hpos i).le)
    _ = K ^ (2 * n) * (‖x‖ ^ i / quantumOpFactorial qTwoCharPerm 0 i *
          quantumOpFun qTwoCharPerm (i : ℤ) 0 ^ (2 * n)) := by ring

/-- **Joint standing-hypothesis non-vacuity witness:** exhibits the nonlinear, smooth, entire
real-analytic strictly increasing characteristic permutation `qTwoCharPerm` ($f(x) = 2x + 1$) at
`α₀ = 0` and `z = 1`, together with an explicit normalized coherent state `ψ` in `FockSpace`,
satisfying every §1/§2 standing and domain hypothesis simultaneously. -/
theorem exists_joint_gha_fock_standing_hypotheses_witness :
    let f : Equiv.Perm ℝ := qTwoCharPerm
    let α₀ : ℝ := 0
    let z : ℂ := 1
    ∃ ψ : FockSpace,
      AnalyticOnNhd ℝ f Set.univ ∧
      ContDiff ℝ ⊤ f ∧
      StrictMono f ∧
      f ≠ Equiv.addRight 1 ∧
      (∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) ∧
      Filter.Tendsto (fun n : ℕ ↦ quantumOpFun f (n : ℤ) α₀) Filter.atTop Filter.atTop ∧
      (∀ x : ℝ, Summable (fun n : ℕ ↦ x ^ n / quantumOpFactorial f α₀ n)) ∧
      (∀ x : ℝ, ∀ k : ℕ, Summable (fun n : ℕ ↦
        x ^ n / quantumOpFactorial f α₀ n * quantumOpFun f (n : ℤ) α₀ ^ k)) ∧
      IsSelfAdjoint (ghaHamiltonianOp f α₀) ∧
      IsSelfAdjoint (ghaNumberOp f α₀) ∧
      IsGeneralizedHeisenberg f (coreFuncCalc f α₀) (coreAnnihil f α₀) (coreCreate f α₀) ∧
      (ghaAnnihilOp f α₀)† = ghaCreateOp f α₀ ∧
      (ghaAnnihilOp f α₀).adjointComp = ghaNumberOp f α₀ ∧
      IsNormalizedCoherentState f α₀ z ψ ∧
      (0 ≤ (ψ 0).re ∧ (ψ 0).im = 0) ∧
      (∀ n : ℕ, ψ ∈ (ghaNumberOpPow f α₀ n).domain) ∧
      (∀ n l : ℕ, ψ ∈ (ghaShiftedStirlingOp f α₀ n l).domain) ∧
      (∀ n : ℕ, ∀ x : ℝ, ψ ∈ (ghaBellPolyOp f α₀ n (x : ℂ)).domain) := by
  intro f α₀ z
  have hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀ :=
    fun _ hk ↦ quantumOpFun_qTwoCharPerm_pos hk
  have hnonneg : ∀ m : ℕ, 0 ≤ quantumOpFun f (m : ℤ) α₀ := fun m ↦ by
    cases m with
    | zero => simp
    | succ m => exact (hpos (m + 1) (Nat.succ_pos m)).le
  have hsum1 : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n) :=
    summable_pow_div_quantumOpFactorial_qTwoCharPerm (‖z‖ ^ 2)
  set ψ : FockSpace := ghaCoherentState hpos hsum1
  have hnormψ : IsNormalizedCoherentState f α₀ z ψ :=
    isNormalizedCoherentState_ghaCoherentState hpos hsum1
  have h0_sq : ‖ψ 0‖ ^ 2 = (quantumOpExp f α₀ (‖z‖ ^ 2))⁻¹ :=
    eq_inv_of_mul_eq_one_left (norm_zero_sq_mul_quantumOpExp_eq_one hpos hnormψ).1
  have hpow : ∀ n : ℕ, ψ ∈ (ghaNumberOpPow f α₀ n).domain := fun n ↦ by
    rw [mem_ghaNumberOpPow_domain_iff_summable]
    refine ((summable_pow_div_quantumOpFactorial_mul_pow_qTwoCharPerm (‖z‖ ^ 2) (2 * n)).mul_left
      (‖ψ 0‖ ^ 2)).congr fun m ↦ ?_
    dsimp only [f, α₀]
    rw [norm_coord_sq_of_isCoherentEigenstate hpos hnormψ.1 m,
      ← pow_mul (quantumOpFun qTwoCharPerm (m : ℤ) 0) n 2, mul_comm n 2]
    ring
  have hstir : ∀ n l : ℕ, ψ ∈ (ghaShiftedStirlingOp f α₀ n l).domain := fun n l ↦ by
    rw [ghaShiftedStirlingOp_def, mem_ghaDiagOp_domain_iff_summable]
    refine ((summable_shiftedStirlingSq_qTwoCharPerm (‖z‖ ^ 2) n l).mul_left (‖ψ 0‖ ^ 2)).congr
      fun m ↦ ?_
    dsimp only [f, α₀]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [norm_coord_sq_of_isCoherentEigenstate hpos hnormψ.1 m, ghaEigenval_def,
      ← Equiv.Perm.mul_apply, ← zpow_add, add_comm (l : ℤ) (m : ℤ), ← Nat.cast_add]
    ring
  have hbell : ∀ n : ℕ, ∀ x : ℝ, ψ ∈ (ghaBellPolyOp f α₀ n (x : ℂ)).domain := fun n x ↦ by
    rw [ghaBellPolyOp_ofReal, mem_ghaDiagOp_domain_iff_summable]
    have hst0 : ∀ l : ℕ, Summable (fun m : ℕ ↦
        genStirlingSecond f n l (ghaEigenval f α₀ m) ^ 2 * ‖ψ m‖ ^ 2) := fun l ↦ by
      have hl := hstir n l
      rw [ghaShiftedStirlingOp_def, mem_ghaDiagOp_domain_iff_summable] at hl
      have hdom : Summable (fun m : ℕ ↦
          genStirlingSecond f n l ((f ^ (l : ℤ)) (ghaEigenval f α₀ m)) ^ 2 * ‖ψ m‖ ^ 2) :=
        hl.congr fun m ↦ by simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hmono : Monotone (fun m : ℕ ↦ quantumOpFun f (m : ℤ) α₀) := fun a b hab ↦ by
        simp only [f, α₀, quantumOpFun_qTwoCharPerm_zero]
        linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hab]
      have hst_n := summable_shiftedStirlingSq_qTwoCharPerm (‖z‖ ^ 2) n l
      have hst0' : Summable (fun m : ℕ ↦ (‖z‖ ^ 2) ^ m / quantumOpFactorial f α₀ m *
          genStirlingSecond f n l ((f ^ (m : ℤ)) α₀) ^ 2) := by
        rw [← summable_nat_add_iff (n + 1)]
        have hdom' := (summable_nat_add_iff (n + 1)).mpr
          (summable_pow_div_quantumOpFactorial_mul_pow_qTwoCharPerm (‖z‖ ^ 2) (2 * n))
        refine Summable.of_norm_bounded (hdom'.mul_left (4 ^ (2 * n))) fun m ↦ ?_
        set i : ℕ := m + (n + 1)
        obtain ⟨hst0_, hst_le_⟩ := abs_genStirlingSecond_iter_le hpos hmono n l i (by omega)
        have hi1 : 1 ≤ quantumOpFun f (i : ℤ) α₀ := by
          simp only [f, α₀, quantumOpFun_qTwoCharPerm_zero]
          have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ i := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ i)
          linarith
        have hle_i : genStirlingSecond f n l ((f ^ (i : ℤ)) α₀) ≤
            (4 * quantumOpFun f (i : ℤ) α₀) ^ n :=
          hst_le_.trans (pow_le_pow_left₀ (by positivity) (by linarith) n)
        have hsq_i : genStirlingSecond f n l ((f ^ (i : ℤ)) α₀) ^ 2 ≤
            4 ^ (2 * n) * quantumOpFun f (i : ℤ) α₀ ^ (2 * n) := by
          have := pow_le_pow_left₀ hst0_ hle_i 2
          simpa [mul_pow, ← pow_mul, mul_comm n 2] using this
        simp only [norm_mul, norm_div, norm_pow,
          Real.norm_of_nonneg (quantumOpFactorial_pos hpos i).le,
          Real.norm_of_nonneg (sq_nonneg _)]
        calc (‖z‖ ^ 2) ^ i / quantumOpFactorial f α₀ i *
              genStirlingSecond f n l ((f ^ (i : ℤ)) α₀) ^ 2
            ≤ (‖z‖ ^ 2) ^ i / quantumOpFactorial f α₀ i *
                (4 ^ (2 * n) * quantumOpFun f (i : ℤ) α₀ ^ (2 * n)) :=
              mul_le_mul_of_nonneg_left hsq_i
                (div_nonneg (pow_nonneg (sq_nonneg ‖z‖) i) (quantumOpFactorial_pos hpos i).le)
          _ = 4 ^ (2 * n) * ((‖z‖ ^ 2) ^ i / quantumOpFactorial f α₀ i *
                quantumOpFun f (i : ℤ) α₀ ^ (2 * n)) := by ring
      refine (hst0'.mul_left (‖ψ 0‖ ^ 2)).congr fun m ↦ ?_
      rw [norm_coord_sq_of_isCoherentEigenstate hpos hnormψ.1 m, ghaEigenval_def]
      ring
    have hbd : ∀ m : ℕ,
        ‖((genBellPoly f n x (ghaEigenval f α₀ m) : ℝ) : ℂ)‖ ^ 2 * ‖ψ m‖ ^ 2 ≤
          ((n + 1 : ℝ) * (∑ l ∈ Finset.range (n + 1),
            (genStirlingSecond f n l (ghaEigenval f α₀ m) * x ^ l) ^ 2)) * ‖ψ m‖ ^ 2 := fun m ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, genBellPoly_def]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1))
        (fun _ ↦ (1 : ℝ)) (fun l ↦ genStirlingSecond f n l (ghaEigenval f α₀ m) * x ^ l)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, Nat.cast_add_one] at hcs
      exact mul_le_mul_of_nonneg_right hcs (sq_nonneg _)
    have hrhs : Summable (fun m : ℕ ↦ ((n + 1 : ℝ) * (∑ l ∈ Finset.range (n + 1),
        (genStirlingSecond f n l (ghaEigenval f α₀ m) * x ^ l) ^ 2)) * ‖ψ m‖ ^ 2) := by
      have hterm : ∀ l : ℕ, Summable (fun m : ℕ ↦
          (genStirlingSecond f n l (ghaEigenval f α₀ m) * x ^ l) ^ 2 * ‖ψ m‖ ^ 2) := fun l ↦ by
        refine ((hst0 l).mul_left ((x ^ l) ^ 2)).congr fun m ↦ ?_; ring
      have hsum_fin : Summable (fun m : ℕ ↦ ∑ l ∈ Finset.range (n + 1),
          (genStirlingSecond f n l (ghaEigenval f α₀ m) * x ^ l) ^ 2 * ‖ψ m‖ ^ 2) :=
        summable_sum fun l _ ↦ hterm l
      refine (hsum_fin.mul_left (n + 1 : ℝ)).congr fun m ↦ ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbd hrhs
  refine ⟨ψ, analyticOnNhd_qTwoCharPerm, contDiff_qTwoCharPerm, strictMono_qTwoCharPerm, ?_, hpos,
    tendsto_quantumOpFun_qTwoCharPerm_atTop, summable_pow_div_quantumOpFactorial_qTwoCharPerm,
    summable_pow_div_quantumOpFactorial_mul_pow_qTwoCharPerm, isSelfAdjoint_ghaHamiltonianOp f α₀,
    isSelfAdjoint_ghaNumberOp f α₀, isGeneralizedHeisenberg_fockCore hnonneg,
    ghaAnnihilOp_adjoint f α₀, ghaAnnihilOp_adjointComp_eq_ghaNumberOp hnonneg, hnormψ, ?_, hpow,
    hstir, hbell⟩
  · intro heq
    have h0 := congrArg (fun g : Equiv.Perm ℝ ↦ g 1) heq
    norm_num [f] at h0
  · refine ⟨?_, ?_⟩
    · simp only [ψ, ghaCoherentState_zero_coord, Complex.ofReal_re]
      positivity
    · dsimp only [ψ]
      rw [ghaCoherentState_zero_coord, Complex.ofReal_im]

/-- **Case-2 refutation of Theorem 3.1 (`TK_Kim_149_Mod.tex:293-298`):**
Under all standing §1/§2 hypotheses (entire real-analyticity, smoothness, strict monotonicity,
positive spectrum, global convergence, self-adjointness, Fock `IsGeneralizedHeisenberg`
representation, normalized coherent eigenstate with nonnegative real vacuum amplitude), it is
false that `|z⟩ = e_f^{-|z|^2 / 2} ∑' n, (z^n / √[n]_f(α₀)!) |n⟩`. -/
theorem theorem_3_1_refuted :
    ¬ ∀ (f : Equiv.Perm ℝ) (α₀ : ℝ) (z : ℂ) (ψ : FockSpace),
        AnalyticOnNhd ℝ f Set.univ →
        ContDiff ℝ ⊤ f →
        StrictMono f →
        (hpos : ∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) →
        (∀ x : ℝ, Summable (fun n : ℕ ↦ x ^ n / quantumOpFactorial f α₀ n)) →
        IsSelfAdjoint (ghaHamiltonianOp f α₀) →
        IsGeneralizedHeisenberg f (coreFuncCalc f α₀) (coreAnnihil f α₀) (coreCreate f α₀) →
        (ghaAnnihilOp f α₀)† = ghaCreateOp f α₀ →
        (ghaAnnihilOp f α₀).adjointComp = ghaNumberOp f α₀ →
        IsNormalizedCoherentState f α₀ z ψ →
        (0 ≤ (ψ 0).re ∧ (ψ 0).im = 0) →
        ∀ hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n),
          ψ = ((quantumOpExp f α₀ (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) •
            ghaUnnormalizedCoherentState hpos hsum := by
  intro hall
  obtain ⟨ψ, han, hcd, hsm, _, hpos, _, hsum_all, _, hH, _, hGHA, hadj, hadjComp, hnorm, hphase,
    _, _, _⟩ := exists_joint_gha_fock_standing_hypotheses_witness
  have heq := hall qTwoCharPerm 0 1 ψ han hcd hsm hpos hsum_all hH hGHA hadj hadjComp hnorm hphase
    (hsum_all (‖(1 : ℂ)‖ ^ 2))
  have hnorm_rhs :
      ‖((quantumOpExp qTwoCharPerm 0 (-(‖(1 : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) •
          ghaUnnormalizedCoherentState hpos (hsum_all (‖(1 : ℂ)‖ ^ 2))‖ ^ 2 =
        quantumOpExp qTwoCharPerm 0 (-1 / 2) ^ 2 * quantumOpExp qTwoCharPerm 0 1 := by
    have hunnorm_norm :
        ‖ghaUnnormalizedCoherentState hpos (hsum_all (‖(1 : ℂ)‖ ^ 2))‖ ^ 2 =
          quantumOpExp qTwoCharPerm 0 1 := by
      have hn := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        (ghaUnnormalizedCoherentState hpos (hsum_all (‖(1 : ℂ)‖ ^ 2)))
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
      rw [hn, quantumOpExp_def]
      refine tsum_congr fun n ↦ ?_
      rw [ghaUnnormalizedCoherentState_apply, norm_div, norm_pow, norm_one, one_pow,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, one_pow,
        Real.sq_sqrt (quantumOpFactorial_pos hpos n).le]
    rw [norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, hunnorm_norm]
    norm_num [neg_div]
  have h1 : (1 : ℝ) = ‖ψ‖ ^ 2 := by rw [hnorm.2, one_pow]
  rw [heq, hnorm_rhs] at h1
  linarith [quantumOpExp_qTwoCharPerm_neg_half_sq_mul_one_lt_one]

/-- **Case-2 refutation of Eq. (`\label{36}`, `TK_Kim_149_Mod.tex:285-287`):**
Under all standing §1/§2 hypotheses, `‖ψ 0‖ = e_f^{-|z|^2 / 2}` is false. -/
theorem eq_36_refuted :
    ¬ ∀ (f : Equiv.Perm ℝ) (α₀ : ℝ) (z : ℂ) (ψ : FockSpace),
        AnalyticOnNhd ℝ f Set.univ →
        ContDiff ℝ ⊤ f →
        StrictMono f →
        (∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) →
        (∀ x : ℝ, Summable (fun n : ℕ ↦ x ^ n / quantumOpFactorial f α₀ n)) →
        IsSelfAdjoint (ghaHamiltonianOp f α₀) →
        IsGeneralizedHeisenberg f (coreFuncCalc f α₀) (coreAnnihil f α₀) (coreCreate f α₀) →
        (ghaAnnihilOp f α₀)† = ghaCreateOp f α₀ →
        (ghaAnnihilOp f α₀).adjointComp = ghaNumberOp f α₀ →
        IsNormalizedCoherentState f α₀ z ψ →
        ‖ψ 0‖ = quantumOpExp f α₀ (-(‖z‖ ^ 2 / 2)) := by
  intro hall
  obtain ⟨ψ, han, hcd, hsm, _, hpos, _, hsum_all, _, hH, _, hGHA, hadj, hadjComp, hnorm, _,
    _, _, _⟩ := exists_joint_gha_fock_standing_hypotheses_witness
  have h0 := hall qTwoCharPerm 0 1 ψ han hcd hsm hpos hsum_all hH hGHA hadj hadjComp hnorm
  have hsq := (norm_zero_sq_mul_quantumOpExp_eq_one hpos hnorm).1
  rw [h0] at hsq
  norm_num [neg_div] at hsq
  linarith [quantumOpExp_qTwoCharPerm_neg_half_sq_mul_one_lt_one]

/-- **Case-2 refutation of Theorem 3.3 (`TK_Kim_149_Mod.tex:335-340`):**
Under all standing §1/§2 and coherent-state domain hypotheses,
`⟪ψ, N_f^n ψ⟫_ℂ = ∑_{l = 0}^n {n \brace l}_f(α_0 + |z|^2) |z|^{2l}` is false. -/
theorem theorem_3_3_refuted :
    ¬ ∀ (f : Equiv.Perm ℝ) (α₀ : ℝ) (z : ℂ) (ψ : FockSpace) (n : ℕ),
        AnalyticOnNhd ℝ f Set.univ →
        ContDiff ℝ ⊤ f →
        StrictMono f →
        (∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) →
        (∀ x : ℝ, Summable (fun m : ℕ ↦ x ^ m / quantumOpFactorial f α₀ m)) →
        (∀ x : ℝ, ∀ k : ℕ, Summable (fun m : ℕ ↦
          x ^ m / quantumOpFactorial f α₀ m * quantumOpFun f (m : ℤ) α₀ ^ k)) →
        IsSelfAdjoint (ghaHamiltonianOp f α₀) →
        IsGeneralizedHeisenberg f (coreFuncCalc f α₀) (coreAnnihil f α₀) (coreCreate f α₀) →
        (ghaAnnihilOp f α₀)† = ghaCreateOp f α₀ →
        (ghaAnnihilOp f α₀).adjointComp = ghaNumberOp f α₀ →
        IsNormalizedCoherentState f α₀ z ψ →
        (hN : ψ ∈ (ghaNumberOpPow f α₀ n).domain) →
        ⟪ψ, ghaNumberOpPow f α₀ n ⟨ψ, hN⟩⟫_ℂ =
          ∑ l ∈ Finset.range (n + 1),
            ((genStirlingSecond f n l (α₀ + ‖z‖ ^ 2) * (‖z‖ ^ 2) ^ l : ℝ) : ℂ) := by
  intro hall
  obtain ⟨ψ, han, hcd, hsm, _, hpos, _, hsum_all, hmom_all, hH, _, hGHA, hadj, hadjComp, hnorm, _,
    hpow, _, _⟩ := exists_joint_gha_fock_standing_hypotheses_witness
  have heq := hall qTwoCharPerm 0 1 ψ 2 han hcd hsm hpos hsum_all hmom_all hH hGHA hadj hadjComp
    hnorm (hpow 2)
  have hlhs : ⟪ψ, ghaNumberOpPow qTwoCharPerm 0 2 ⟨ψ, hpow 2⟩⟫_ℂ = (3 : ℂ) := by
    have hnorm1 : ‖(1 : ℂ)‖ ^ 2 = 1 := by norm_num
    rw [inner_ghaNumberOpPow_eq_inv_quantumOpExp_mul_tsum hpos hnorm (hpow 2), hnorm1,
      genBellPoly_qTwoCharPerm_two_one_ne_dobinski_rhs.2.2.1]
    norm_num
  have hrhs :
      (∑ l ∈ Finset.range (2 + 1),
        ((genStirlingSecond qTwoCharPerm 2 l (0 + ‖(1 : ℂ)‖ ^ 2) *
          (‖(1 : ℂ)‖ ^ 2) ^ l : ℝ) : ℂ)) = (2 : ℂ) := by
    rw [← Complex.ofReal_sum]
    change (((genBellPoly qTwoCharPerm 2 (‖(1 : ℂ)‖ ^ 2) (0 + ‖(1 : ℂ)‖ ^ 2) : ℝ) : ℂ)) = 2
    norm_num [genBellPoly_qTwoCharPerm_two_one_ne_dobinski_rhs.1]
  rw [hlhs, hrhs] at heq
  norm_num at heq

/-- **Case-2 refutation of Theorem 3.4 (`TK_Kim_149_Mod.tex:347-352`):**
Under all standing §1/§2 and coherent-state domain hypotheses,
`⟪ψ, N_f^n ψ⟫_ℂ = φ_{n, f}(|z|^2)(α_0 + |z|^2)` is false. -/
theorem theorem_3_4_refuted :
    ¬ ∀ (f : Equiv.Perm ℝ) (α₀ : ℝ) (z : ℂ) (ψ : FockSpace) (n : ℕ),
        AnalyticOnNhd ℝ f Set.univ →
        ContDiff ℝ ⊤ f →
        StrictMono f →
        (∀ k : ℕ, 1 ≤ k → 0 < quantumOpFun f (k : ℤ) α₀) →
        (∀ x : ℝ, Summable (fun m : ℕ ↦ x ^ m / quantumOpFactorial f α₀ m)) →
        (∀ x : ℝ, ∀ k : ℕ, Summable (fun m : ℕ ↦
          x ^ m / quantumOpFactorial f α₀ m * quantumOpFun f (m : ℤ) α₀ ^ k)) →
        IsSelfAdjoint (ghaHamiltonianOp f α₀) →
        IsGeneralizedHeisenberg f (coreFuncCalc f α₀) (coreAnnihil f α₀) (coreCreate f α₀) →
        (ghaAnnihilOp f α₀)† = ghaCreateOp f α₀ →
        (ghaAnnihilOp f α₀).adjointComp = ghaNumberOp f α₀ →
        IsNormalizedCoherentState f α₀ z ψ →
        (hN : ψ ∈ (ghaNumberOpPow f α₀ n).domain) →
        ⟪ψ, ghaNumberOpPow f α₀ n ⟨ψ, hN⟩⟫_ℂ =
          ((genBellPoly f n (‖z‖ ^ 2) (α₀ + ‖z‖ ^ 2) : ℝ) : ℂ) := by
  intro hall
  obtain ⟨ψ, han, hcd, hsm, _, hpos, _, hsum_all, hmom_all, hH, _, hGHA, hadj, hadjComp, hnorm, _,
    hpow, _, _⟩ := exists_joint_gha_fock_standing_hypotheses_witness
  have heq := hall qTwoCharPerm 0 1 ψ 2 han hcd hsm hpos hsum_all hmom_all hH hGHA hadj hadjComp
    hnorm (hpow 2)
  have hlhs : ⟪ψ, ghaNumberOpPow qTwoCharPerm 0 2 ⟨ψ, hpow 2⟩⟫_ℂ = (3 : ℂ) := by
    have hnorm1 : ‖(1 : ℂ)‖ ^ 2 = 1 := by norm_num
    rw [inner_ghaNumberOpPow_eq_inv_quantumOpExp_mul_tsum hpos hnorm (hpow 2), hnorm1,
      genBellPoly_qTwoCharPerm_two_one_ne_dobinski_rhs.2.2.1]
    norm_num
  have hrhs : ((genBellPoly qTwoCharPerm 2 (‖(1 : ℂ)‖ ^ 2) (0 + ‖(1 : ℂ)‖ ^ 2) : ℝ) : ℂ) = 2 := by
    norm_num [genBellPoly_qTwoCharPerm_two_one_ne_dobinski_rhs.1]
  rw [hlhs, hrhs] at heq
  norm_num at heq

/-- **Case-2 refutation of Theorem 3.5 (`TK_Kim_149_Mod.tex:365-374`):**
Under all standing §1/§2 hypotheses (including coherent-state existence and global moment
convergence), `φ_{k, f}(|z|^2)(α_0 + |z|^2) = e_f^{-|z|^2} ∑' n, |z|^{2n} / [n]_f! * ([n]_f)^k`
is false. -/
theorem theorem_3_5_refuted :
    ¬ ∀ (f : Equiv.Perm ℝ) (α₀ : ℝ) (z : ℂ) (k : ℕ),
        AnalyticOnNhd ℝ f Set.univ →
        ContDiff ℝ ⊤ f →
        StrictMono f →
        (∀ j : ℕ, 1 ≤ j → 0 < quantumOpFun f (j : ℤ) α₀) →
        (∀ x : ℝ, Summable (fun m : ℕ ↦ x ^ m / quantumOpFactorial f α₀ m)) →
        (∀ x : ℝ, ∀ m : ℕ, Summable (fun j : ℕ ↦
          x ^ j / quantumOpFactorial f α₀ j * quantumOpFun f (j : ℤ) α₀ ^ m)) →
        IsSelfAdjoint (ghaHamiltonianOp f α₀) →
        IsGeneralizedHeisenberg f (coreFuncCalc f α₀) (coreAnnihil f α₀) (coreCreate f α₀) →
        (ghaAnnihilOp f α₀)† = ghaCreateOp f α₀ →
        (ghaAnnihilOp f α₀).adjointComp = ghaNumberOp f α₀ →
        (∃ ψ : FockSpace,
          IsNormalizedCoherentState f α₀ z ψ ∧
          (∀ m : ℕ, ψ ∈ (ghaNumberOpPow f α₀ m).domain)) →
        genBellPoly f k (‖z‖ ^ 2) (α₀ + ‖z‖ ^ 2) =
          quantumOpExp f α₀ (-(‖z‖ ^ 2)) *
            ∑' n : ℕ, (‖z‖ ^ 2) ^ n / quantumOpFactorial f α₀ n *
              quantumOpFun f (n : ℤ) α₀ ^ k := by
  intro hall
  obtain ⟨ψ, han, hcd, hsm, _, hpos, _, hsum_all, hmom_all, hH, _, hGHA, hadj, hadjComp, hnorm, _,
    hpow, _, _⟩ := exists_joint_gha_fock_standing_hypotheses_witness
  have heq := hall qTwoCharPerm 0 1 2 han hcd hsm hpos hsum_all hmom_all hH hGHA hadj hadjComp
    ⟨ψ, hnorm, hpow⟩
  rw [show (‖(1 : ℂ)‖ ^ 2 : ℝ) = 1 by norm_num, zero_add] at heq
  exact genBellPoly_qTwoCharPerm_two_one_ne_dobinski_rhs.2.2.2.1 heq

/-- **Case-2 refutation of the `|z| = 1` specialization of Theorem 3.5
(`TK_Kim_149_Mod.tex:370-373`):**
`φ_{k, f}(α_0 + 1) = e_f^{-1} ∑' n, ([n]_f(α_0))^k / [n]_f(α_0)!` is false under all standing
§1/§2 hypotheses. -/
theorem theorem_3_5_unit_refuted :
    ¬ ∀ (f : Equiv.Perm ℝ) (α₀ : ℝ) (k : ℕ),
        AnalyticOnNhd ℝ f Set.univ →
        ContDiff ℝ ⊤ f →
        StrictMono f →
        (∀ j : ℕ, 1 ≤ j → 0 < quantumOpFun f (j : ℤ) α₀) →
        (∀ x : ℝ, Summable (fun m : ℕ ↦ x ^ m / quantumOpFactorial f α₀ m)) →
        (∀ x : ℝ, ∀ m : ℕ, Summable (fun j : ℕ ↦
          x ^ j / quantumOpFactorial f α₀ j * quantumOpFun f (j : ℤ) α₀ ^ m)) →
        IsSelfAdjoint (ghaHamiltonianOp f α₀) →
        IsGeneralizedHeisenberg f (coreFuncCalc f α₀) (coreAnnihil f α₀) (coreCreate f α₀) →
        (ghaAnnihilOp f α₀)† = ghaCreateOp f α₀ →
        (ghaAnnihilOp f α₀).adjointComp = ghaNumberOp f α₀ →
        (∃ ψ : FockSpace,
          IsNormalizedCoherentState f α₀ 1 ψ ∧
          (∀ m : ℕ, ψ ∈ (ghaNumberOpPow f α₀ m).domain)) →
        genBellNumber f k (α₀ + 1) =
          quantumOpExp f α₀ (-1) *
            ∑' n : ℕ, (1 : ℝ) / quantumOpFactorial f α₀ n *
              quantumOpFun f (n : ℤ) α₀ ^ k := by
  intro hall
  obtain ⟨ψ, han, hcd, hsm, _, hpos, _, hsum_all, hmom_all, hH, _, hGHA, hadj, hadjComp, hnorm, _,
    hpow, _, _⟩ := exists_joint_gha_fock_standing_hypotheses_witness
  have heq := hall qTwoCharPerm 0 2 han hcd hsm hpos hsum_all hmom_all hH hGHA hadj hadjComp
    ⟨ψ, hnorm, hpow⟩
  simp only [genBellNumber_def, zero_add, one_div] at heq
  have hrhs : (∑' n : ℕ, (quantumOpFactorial qTwoCharPerm 0 n)⁻¹ *
        quantumOpFun qTwoCharPerm (n : ℤ) 0 ^ 2) =
      ∑' n : ℕ, (1 : ℝ) ^ n / quantumOpFactorial qTwoCharPerm 0 n *
        quantumOpFun qTwoCharPerm (n : ℤ) 0 ^ 2 := by
    refine tsum_congr fun n ↦ by rw [one_pow, one_div]
  rw [hrhs] at heq
  exact genBellPoly_qTwoCharPerm_two_one_ne_dobinski_rhs.2.2.2.1 heq

end NonVacuityAndRefutations

end Papers.arxiv_2606_16647
