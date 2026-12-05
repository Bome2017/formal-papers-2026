module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bora Ulu, Mirjam Weilenmann, Nicolas
   Brunner, "Multi-copy and Catalytic Superactivation of Genuine Multipartite Nonlocality",
   arXiv:2609.07380 (v1), https://arxiv.org/abs/2609.07380v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.Instrument
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Papers.arxiv_2609_07380.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Multipartite Quantum Realizations of Bell Behaviours

Quantum-realizable conditional probability distributions `𝒬_K` (`Section 2.1` and `Section 4`,
Eq. `\label{Eq: Born}`) in Bora Ulu, Mirjam Weilenmann, and Nicolas Brunner, *Multi-copy and
Catalytic Superactivation of Genuine Multipartite Nonlocality* (`arXiv:2609.07380v1`):

1. **Quantum behaviours (`quantumBehaviour` and `IsQuantumBehaviour`)**: Multipartite Born rule
   `P(a | x) = Re Tr(ρ · ⨂_i M_i^{x_i, a_i})` on finite-dimensional local Hilbert spaces `d i`
   with density matrix `ρ : CStarMatrix (∀ i, d i) (∀ i, d i) ℂ` (`CStarMatrix.IsDensityMatrix ρ`),
   local POVMs `M i (x i) : QuantumInformation.QuantumObservable (d i) (A i)`, and
   `Matrix.piKronecker`.
2. **Pure-state / pure-POVM Born formula (`quantumBehaviour_pureState_purePOVM`)**:
   Specialization to rank-one states `CStarMatrix.pureState ψ` and rank-one effects
   `CStarMatrix.pureState (φ i x a)`, evaluating to
   `Complex.normSq (∑ u, star (ψ u) * ∏ i, φ i (x i) (a i) (u i))`.
3. **Closure and hierarchy properties (`𝒬_K ⊆ 𝒩𝒮_K`, `ℒ_K ⊆ 𝒬_K`, convexity, bipartition
   products)**: Every quantum behaviour is a valid non-signalling distribution
   (`isQuantumBehaviour_isBehaviour`, `isNonSignalling_of_isQuantumBehaviour`), convex combinations
   of quantum behaviours remain quantum via classical-flag ancilla enlargement
   (`isQuantumBehaviour_convexComb`), every local deterministic and local behaviour is quantum
   (`isQuantumBehaviour_detBehaviour`, `isQuantumBehaviour_of_isLocal`), and tensor products of
   quantum behaviours across bipartitions `α | αᶜ` are quantum
   (`isQuantumBehaviour_bipartitionProd`).

## Main declarations

- `Papers.arxiv_2609_07380.quantumBehaviour`, `Papers.arxiv_2609_07380.IsQuantumBehaviour`,
  `Papers.arxiv_2609_07380.quantumBehaviour_pureState_purePOVM`.
- `Papers.arxiv_2609_07380.isQuantumBehaviour_isBehaviour`,
  `Papers.arxiv_2609_07380.isNonSignalling_of_isQuantumBehaviour`.
- `Papers.arxiv_2609_07380.isQuantumBehaviour_convexComb`,
  `Papers.arxiv_2609_07380.isQuantumBehaviour_detBehaviour`,
  `Papers.arxiv_2609_07380.isQuantumBehaviour_of_isLocal`,
  `Papers.arxiv_2609_07380.isQuantumBehaviour_bipartitionProd`.

## Source correspondence

- `paper__.tex`, Section 2.1 (line 157, `𝒬_K ⊆ 𝒩𝒮_K`) and
  Section 4 (Eq. `\label{Eq: Born}`, lines 267–279).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2609_07380

/-! ### 1. Multipartite Born rule and quantum-realizable behaviours `𝒬_K` -/

section QuantumDef

/-- Product POVM element `⨂_i M_i^{x_i, a_i}` in `CStarMatrix (∀ i, d i) (∀ i, d i) ℂ`. -/
def piPOVMElement {ι : Type*} {X A : ι → Type*} {d : ι → Type*}
    [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (M : ∀ i, X i → QuantumInformation.QuantumObservable (d i) (A i))
    (a : ∀ i, A i) (x : ∀ i, X i) :
    CStarMatrix (∀ i, d i) (∀ i, d i) ℂ :=
  CStarMatrix.ofMatrix
    (Matrix.piKronecker fun i ↦ CStarMatrix.ofMatrix.symm (M i (x i) (a i)))

/-- Entrywise evaluation of `piPOVMElement`. -/
@[simp] theorem piPOVMElement_apply {ι : Type*} {X A : ι → Type*} {d : ι → Type*}
    [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (M : ∀ i, X i → QuantumInformation.QuantumObservable (d i) (A i))
    (a : ∀ i, A i) (x : ∀ i, X i) (u v : ∀ i, d i) :
    piPOVMElement M a x u v = ∏ i, M i (x i) (a i) (u i) (v i) := by
  simp [piPOVMElement, Matrix.piKronecker_apply]

/-- Positivity of `piPOVMElement M a x` in `CStarMatrix (∀ i, d i) (∀ i, d i) ℂ`. -/
theorem piPOVMElement_nonneg {ι : Type*} {X A : ι → Type*} {d : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (M : ∀ i, X i → QuantumInformation.QuantumObservable (d i) (A i))
    (a : ∀ i, A i) (x : ∀ i, X i) :
    0 ≤ piPOVMElement M a x := by
  rw [CStarMatrix.nonneg_iff_posSemidef]
  exact Matrix.PosSemidef.piKronecker fun i ↦
    CStarMatrix.nonneg_iff_posSemidef.mp ((M i (x i)).nonneg (a i))

/-- Completeness of `piPOVMElement M · x`: summing over all joint outcomes `a` yields `1`. -/
theorem sum_piPOVMElement_eq_one {ι : Type*} {X A : ι → Type*} {d : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (M : ∀ i, X i → QuantumInformation.QuantumObservable (d i) (A i))
    (x : ∀ i, X i) :
    ∑ a : ∀ i, A i, piPOVMElement M a x = 1 := by
  ext u v
  rw [CStarMatrix.sum_apply]
  simp_rw [piPOVMElement_apply]
  rw [← Fintype.prod_sum (fun i (b : A i) ↦ M i (x i) b (u i) (v i))]
  have hsite : ∀ i : ι, (∑ b : A i, M i (x i) b (u i) (v i)) =
      (1 : CStarMatrix (d i) (d i) ℂ) (u i) (v i) := by
    intro i
    rw [← CStarMatrix.sum_apply, (M i (x i)).sum_eq_one]
  simp_rw [hsite]
  by_cases huv : u = v
  · subst huv; simp
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp huv
    rw [CStarMatrix.one_apply, ite_eq_right (fun h ↦ absurd h huv)]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Multipartite Born-rule behaviour `P(a | x) = Re Tr(ρ · ⨂_i M_i^{x_i, a_i})`. -/
def quantumBehaviour {ι : Type*} {X A : ι → Type*} {d : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (ρ : CStarMatrix (∀ i, d i) (∀ i, d i) ℂ)
    (M : ∀ i, X i → QuantumInformation.QuantumObservable (d i) (A i)) :
    Behaviour X A :=
  fun a x ↦ (CStarMatrix.trace (ρ * piPOVMElement M a x)).re

/-- Definitional unfolding of `quantumBehaviour`. -/
theorem quantumBehaviour_def {ι : Type*} {X A : ι → Type*} {d : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (ρ : CStarMatrix (∀ i, d i) (∀ i, d i) ℂ)
    (M : ∀ i, X i → QuantumInformation.QuantumObservable (d i) (A i))
    (a : ∀ i, A i) (x : ∀ i, X i) :
    quantumBehaviour ρ M a x = (CStarMatrix.trace (ρ * piPOVMElement M a x)).re := by rfl

/-- Complex Born trace `Tr(ρ · piPOVMElement M a x)` is nonnegative in `ℂ` for any density
matrix `ρ`. -/
theorem trace_mul_piPOVMElement_nonneg {ι : Type*} {X A : ι → Type*} {d : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    {ρ : CStarMatrix (∀ i, d i) (∀ i, d i) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    (M : ∀ i, X i → QuantumInformation.QuantumObservable (d i) (A i))
    (a : ∀ i, A i) (x : ∀ i, X i) :
    0 ≤ CStarMatrix.trace (ρ * piPOVMElement M a x) :=
  CStarMatrix.trace_mul_nonneg hρ.nonneg (piPOVMElement_nonneg M a x)

/-- Every `quantumBehaviour ρ M` with `CStarMatrix.IsDensityMatrix ρ` is a valid behaviour. -/
theorem isBehaviour_quantumBehaviour {ι : Type*} {X A : ι → Type*} {d : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    {ρ : CStarMatrix (∀ i, d i) (∀ i, d i) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    (M : ∀ i, X i → QuantumInformation.QuantumObservable (d i) (A i)) :
    IsBehaviour (quantumBehaviour ρ M) := by
  rw [isBehaviour_iff]
  refine ⟨fun a x ↦ (Complex.nonneg_iff.mp (trace_mul_piPOVMElement_nonneg hρ M a x)).1, fun x ↦ ?_⟩
  have htr : ∑ a : ∀ i, A i, CStarMatrix.trace (ρ * piPOVMElement M a x) = 1 := by
    rw [← CStarMatrix.trace_sum, ← Finset.mul_sum, sum_piPOVMElement_eq_one M x, mul_one,
      hρ.trace_eq_one]
  calc ∑ a, quantumBehaviour ρ M a x
      = (∑ a : ∀ i, A i, CStarMatrix.trace (ρ * piPOVMElement M a x)).re :=
        (Complex.re_sum _ _).symm
    _ = (1 : ℂ).re := congrArg Complex.re htr
    _ = 1 := rfl

/-- A multipartite behaviour `P` admits a *quantum realization* (`IsQuantumBehaviour P`, `P ∈ 𝒬_K`)
if there exist finite local Hilbert space index types `d i`, a multipartite density matrix `ρ`, and
local POVMs `M i (x i)` reproducing `P` via the Born rule. -/
def IsQuantumBehaviour.{u} {ι : Type*} {X A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] (P : Behaviour X A) : Prop :=
  ∃ (d : ι → Type u) (_ : ∀ i, Fintype (d i)) (_ : ∀ i, DecidableEq (d i))
    (ρ : CStarMatrix (∀ i, d i) (∀ i, d i) ℂ)
    (M : ∀ i, X i → QuantumInformation.QuantumObservable (d i) (A i)),
    CStarMatrix.IsDensityMatrix ρ ∧
      ∀ a x, P a x = (CStarMatrix.trace (ρ * CStarMatrix.ofMatrix
        (Matrix.piKronecker fun i ↦ CStarMatrix.ofMatrix.symm (M i (x i) (a i))))).re

/-- Characterization of `IsQuantumBehaviour` in terms of `quantumBehaviour`. -/
theorem isQuantumBehaviour_iff.{u} {ι : Type*} {X A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] (P : Behaviour X A) :
    IsQuantumBehaviour.{u} P ↔
      ∃ (d : ι → Type u) (_ : ∀ i, Fintype (d i)) (_ : ∀ i, DecidableEq (d i))
        (ρ : CStarMatrix (∀ i, d i) (∀ i, d i) ℂ)
        (M : ∀ i, X i → QuantumInformation.QuantumObservable (d i) (A i)),
        CStarMatrix.IsDensityMatrix ρ ∧ P = quantumBehaviour ρ M := by
  constructor
  · rintro ⟨d, hfin, hdec, ρ, M, hρ, hP⟩
    exact ⟨d, hfin, hdec, ρ, M, hρ, funext fun a ↦ funext fun x ↦ hP a x⟩
  · rintro ⟨d, hfin, hdec, ρ, M, hρ, rfl⟩
    exact ⟨d, hfin, hdec, ρ, M, hρ, fun _ _ ↦ rfl⟩

/-- Every quantum behaviour is a valid conditional probability distribution. -/
theorem isQuantumBehaviour_isBehaviour.{u} {ι : Type*} {X A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    {P : Behaviour X A} (hP : IsQuantumBehaviour.{u} P) :
    IsBehaviour P := by
  obtain ⟨d, _, _, ρ, M, hρ, rfl⟩ := (isQuantumBehaviour_iff.{u} P).mp hP
  exact isBehaviour_quantumBehaviour hρ M

end QuantumDef

/-! ### 2. Pure-state and pure-POVM Born formula -/

section PureStatePOVM

/-- Pure-state and rank-one projective POVM Born rule: when `ρ = pureState ψ` and
`M i x a = pureState (φ i x a)`, `quantumBehaviour ρ M a x` equals
`Complex.normSq (∑ u, star (ψ u) * ∏ i, φ i (x i) (a i) (u i))`. -/
theorem quantumBehaviour_pureState_purePOVM {ι : Type*} {X A : ι → Type*} {d : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (ψ : (∀ i, d i) → ℂ) (φ : ∀ i, X i → A i → d i → ℂ)
    (M : ∀ i, X i → QuantumInformation.QuantumObservable (d i) (A i))
    (hM : ∀ i x a, M i x a = CStarMatrix.pureState (φ i x a))
    (a : ∀ i, A i) (x : ∀ i, X i) :
    quantumBehaviour (CStarMatrix.pureState ψ) M a x =
      Complex.normSq (∑ u : ∀ i, d i, star (ψ u) * ∏ i, φ i (x i) (a i) (u i)) := by
  let z : ℂ := ∑ u : ∀ i, d i, star (ψ u) * ∏ i, φ i (x i) (a i) (u i)
  have hstar : star z = ∑ u : ∀ i, d i, ψ u * star (∏ i, φ i (x i) (a i) (u i)) := by
    simp only [z, star_sum, star_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [star_star, mul_comm]
  have htr : CStarMatrix.trace (CStarMatrix.pureState ψ * piPOVMElement M a x) = z * star z := by
    change ∑ u : ∀ i, d i, ∑ v : ∀ i, d i,
      CStarMatrix.pureState ψ u v * piPOVMElement M a x v u = z * star z
    have hterm : ∀ u v : ∀ i, d i,
        CStarMatrix.pureState ψ u v * piPOVMElement M a x v u =
          (star (ψ v) * ∏ i, φ i (x i) (a i) (v i)) *
            (ψ u * star (∏ i, φ i (x i) (a i) (u i))) := by
      intro u v
      rw [CStarMatrix.pureState_apply, piPOVMElement_apply]
      have hprod : (∏ i, M i (x i) (a i) (v i) (u i)) =
          (∏ i, φ i (x i) (a i) (v i)) * star (∏ i, φ i (x i) (a i) (u i)) := by
        simp_rw [hM, CStarMatrix.pureState_apply, Finset.prod_mul_distrib, star_prod]
      rw [hprod]
      ring
    simp_rw [hterm, ← Finset.sum_mul]
    change ∑ u : ∀ i, d i, z * (ψ u * star (∏ i, φ i (x i) (a i) (u i))) = z * star z
    rw [← Finset.mul_sum, hstar]
  have hzz : z * star z = (Complex.normSq z : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  rw [quantumBehaviour_def, htr, hzz, Complex.ofReal_re]

end PureStatePOVM

/-! ### 3. Quantum correlations are non-signalling (`𝒬_K ⊆ 𝒩𝒮_K`) -/

section QuantumNonSignalling

private lemma marginalSum_piPOVMElement {ι : Type*} {X A : ι → Type*} {d : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (M : ∀ i, X i → QuantumInformation.QuantumObservable (d i) (A i))
    (S : Finset ι) (a₀ : ∀ i, A i) (x : ∀ i, X i) :
    (∑ a : ∀ i, A i, if ∀ i ∉ S, a i = a₀ i then piPOVMElement M a x else 0) =
      CStarMatrix.ofMatrix (Matrix.piKronecker fun i ↦
        if i ∈ S then 1 else CStarMatrix.ofMatrix.symm (M i (x i) (a₀ i))) := by
  ext u v
  rw [CStarMatrix.sum_apply]
  have hterm : ∀ a : ∀ i, A i,
      (if ∀ i ∉ S, a i = a₀ i then piPOVMElement M a x else 0) u v =
        ∏ i, (if i ∈ S then M i (x i) (a i) (u i) (v i)
          else if a i = a₀ i then M i (x i) (a i) (u i) (v i) else 0) := by
    intro a
    split_ifs with ha
    · rw [piPOVMElement_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, ha i hi]
    · rw [CStarMatrix.zero_apply]
      have hex : ∃ i, i ∉ S ∧ a i ≠ a₀ i := by
        by_contra hall
        push Not at hall
        exact ha hall
      obtain ⟨i₀, hi₀S, hi₀a⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀S, hi₀a])
  simp_rw [hterm]
  rw [← Fintype.prod_sum fun i (b : A i) ↦
    if i ∈ S then M i (x i) b (u i) (v i)
    else if b = a₀ i then M i (x i) b (u i) (v i) else 0]
  simp only [CStarMatrix.ofMatrix_apply, Matrix.piKronecker_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    rw [← CStarMatrix.sum_apply, (M i (x i)).sum_eq_one]
    rfl
  · simp [hi]

/-- Every quantum-realizable behaviour is non-signalling (`𝒬_K ⊆ 𝒩𝒮_K`, Section 2.1). -/
theorem isNonSignalling_of_isQuantumBehaviour.{u} {ι : Type*} {X A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {P : Behaviour X A} (hP : IsQuantumBehaviour.{u} P) :
    IsNonSignalling P := by
  obtain ⟨d, _, _, ρ, M, hρ, rfl⟩ := (isQuantumBehaviour_iff.{u} P).mp hP
  rw [isNonSignalling_iff]
  refine ⟨isBehaviour_quantumBehaviour hρ M, fun S a₀ x x' hx ↦ ?_⟩
  have hmarg : ∀ y : ∀ i, X i,
      marginalSum S a₀ (quantumBehaviour ρ M) y =
        (CStarMatrix.trace (ρ * CStarMatrix.ofMatrix (Matrix.piKronecker fun i ↦
          if i ∈ S then 1 else CStarMatrix.ofMatrix.symm (M i (y i) (a₀ i))))).re := by
    intro y
    rw [marginalSum_def]
    have hre : ∀ a : ∀ i, A i,
        (if ∀ i ∉ S, a i = a₀ i then quantumBehaviour ρ M a y else 0) =
          (CStarMatrix.trace (ρ *
            if ∀ i ∉ S, a i = a₀ i then piPOVMElement M a y else 0)).re := by
      intro a
      split_ifs with ha
      · exact quantumBehaviour_def ρ M a y
      · simp only [mul_zero, CStarMatrix.trace_zero, Complex.zero_re]
    simp_rw [hre]
    rw [← Complex.re_sum, ← CStarMatrix.trace_sum, ← Finset.mul_sum, marginalSum_piPOVMElement]
  have hfun :
      (fun i ↦ if i ∈ S then (1 : Matrix (d i) (d i) ℂ)
        else CStarMatrix.ofMatrix.symm (M i (x i) (a₀ i))) =
      (fun i ↦ if i ∈ S then (1 : Matrix (d i) (d i) ℂ)
        else CStarMatrix.ofMatrix.symm (M i (x' i) (a₀ i))) := by
    funext i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, hx i hi]
  rw [hmarg x, hmarg x', hfun]

end QuantumNonSignalling

/-! ### 4. Convexity of `𝒬_K`, inclusion `ℒ_K ⊆ 𝒬_K`, and bipartition products -/

section QuantumClosure

private lemma cstar_mul_assoc {p q r s : Type*} [Fintype q] [Fintype r]
    (A : CStarMatrix p q ℂ) (B : CStarMatrix q r ℂ) (C : CStarMatrix r s ℂ) :
    A * B * C = A * (B * C) :=
  CStarMatrix.ofMatrix.injective (Matrix.mul_assoc _ _ _)

private lemma cstar_mul_one {p q : Type*} [Fintype q] [DecidableEq q]
    (A : CStarMatrix p q ℂ) : A * (1 : CStarMatrix q q ℂ) = A :=
  CStarMatrix.ofMatrix.injective (Matrix.mul_one _)

private lemma cstar_trace_mul_comm {p q : Type*} [Fintype p] [Fintype q]
    (A : CStarMatrix p q ℂ) (B : CStarMatrix q p ℂ) :
    CStarMatrix.trace (A * B) = CStarMatrix.trace (B * A) := by
  change ∑ u : p, (A * B) u u = ∑ v : q, (B * A) v v
  simp_rw [CStarMatrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ mul_comm _ _

private def flagSiteIso {ι : Type*} {m : ℕ} (d : Fin m → ι → Type*)
    [∀ l i, DecidableEq (d l i)] (l : Fin m) (i : ι) :
    CStarMatrix (Σ r : Fin m, d r i) (d l i) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun s α ↦ if s = ⟨l, α⟩ then (1 : ℂ) else 0)

private lemma sum_flagSiteIso_mul_conjTranspose {ι : Type*} {m : ℕ} (d : Fin m → ι → Type*)
    [∀ l i, Fintype (d l i)] [∀ l i, DecidableEq (d l i)] (i : ι) :
    ∑ l : Fin m, flagSiteIso d l i * (flagSiteIso d l i).conjTranspose = 1 := by
  ext s t
  rw [CStarMatrix.sum_apply]
  have hterm : ∀ l : Fin m,
      (flagSiteIso d l i * (flagSiteIso d l i).conjTranspose) s t =
        if s = t ∧ s.1 = l then (1 : ℂ) else 0 := by
    intro l
    rw [CStarMatrix.mul_apply]
    rcases s with ⟨s₁, s₂⟩
    by_cases hl : s₁ = l
    · subst hl
      have hsum : (∑ j : d s₁ i,
          flagSiteIso d s₁ i ⟨s₁, s₂⟩ j * (flagSiteIso d s₁ i).conjTranspose j t) =
          flagSiteIso d s₁ i ⟨s₁, s₂⟩ s₂ * (flagSiteIso d s₁ i).conjTranspose s₂ t := by
        refine Finset.sum_eq_single s₂ (fun α _ hα ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
        have hne : (⟨s₁, s₂⟩ : Σ r, d r i) ≠ ⟨s₁, α⟩ :=
          fun heq ↦ hα (eq_of_heq (Sigma.mk.inj_iff.mp heq).2).symm
        simp [flagSiteIso, hne]
      rw [hsum]
      by_cases hst : (⟨s₁, s₂⟩ : Σ r, d r i) = t
      · subst hst; simp [flagSiteIso]
      · have hne : t ≠ ⟨s₁, s₂⟩ := fun heq ↦ hst heq.symm
        simp [flagSiteIso, hst, hne]
    · simp only [hl, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      have hne : (⟨s₁, s₂⟩ : Σ r, d r i) ≠ ⟨l, α⟩ :=
        fun heq ↦ hl (Sigma.mk.inj_iff.mp heq).1
      simp [flagSiteIso, hne]
  simp_rw [hterm]
  by_cases hst : s = t
  · subst hst; simp
  · simp [hst]

private def flagJointIso {ι : Type*} {m : ℕ} (d : Fin m → ι → Type*)
    [Fintype ι] [∀ l i, DecidableEq (d l i)] (l : Fin m) :
    CStarMatrix (∀ i, Σ r : Fin m, d r i) (∀ i, d l i) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun u α ↦
    if u = fun i ↦ ⟨l, α i⟩ then (1 : ℂ) else 0)

private lemma flagJointIso_conjTranspose_mul_self {ι : Type*} {m : ℕ} (d : Fin m → ι → Type*)
    [Fintype ι] [DecidableEq ι] [∀ l i, Fintype (d l i)] [∀ l i, DecidableEq (d l i)]
    (l : Fin m) :
    (flagJointIso d l).conjTranspose * flagJointIso d l = 1 := by
  ext α β
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single (fun i ↦ ⟨l, α i⟩)]
  · by_cases h : α = β
    · subst h; simp [flagJointIso]
    · have hne : (fun i ↦ (⟨l, α i⟩ : Σ r, d r i)) ≠ fun i ↦ ⟨l, β i⟩ := by
        intro heq
        apply h
        funext i
        exact eq_of_heq (Sigma.mk.inj_iff.mp (congrFun heq i)).2
      simp [flagJointIso, h, hne]
  · intro u _ hu; simp [flagJointIso, hu]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Convex combinations of quantum-realizable behaviours remain quantum-realizable. -/
theorem isQuantumBehaviour_convexComb.{u} {ι : Type*} {m : ℕ} {X A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (q : Fin m → ℝ) (P : Fin m → Behaviour X A)
    (hq : ∀ l, 0 ≤ q l) (hsum : ∑ l, q l = 1) (hP : ∀ l, IsQuantumBehaviour.{u} (P l)) :
    IsQuantumBehaviour.{u} (fun a x ↦ ∑ l, q l * P l a x) := by
  choose d hfin hdec ρ M hρ hPeq using hP
  let d' : ι → Type u := fun i ↦ Σ l : Fin m, d l i
  let ρ' : CStarMatrix (∀ i, d' i) (∀ i, d' i) ℂ :=
    ∑ l : Fin m, (q l : ℂ) • (flagJointIso d l * ρ l * (flagJointIso d l).conjTranspose)
  have hρ'_nonneg : 0 ≤ ρ' := by
    refine Finset.sum_nonneg fun l _ ↦ ?_
    have hk : 0 ≤ flagJointIso d l * ρ l * (flagJointIso d l).conjTranspose := by
      have h1 := _root_.map_nonneg
        (CStarMatrix.schrodingerKrausMap fun _ : Unit ↦ flagJointIso d l) (hρ l).nonneg
      simpa using h1
    obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hk
    let s : ℂ := ((Real.sqrt (q l) : ℝ) : ℂ)
    have hstar : star s = s := by rw [Complex.star_def, Complex.conj_ofReal]
    have hs : s * s = (q l : ℂ) := by
      dsimp only [s]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hq l)]
    have hprod : star (s • R) * (s • R) =
        (q l : ℂ) • (flagJointIso d l * ρ l * (flagJointIso d l).conjTranspose) := by
      rw [star_smul, hstar, smul_mul_assoc, mul_smul_comm, smul_smul, hs, ← hR]
    rw [← hprod]
    exact star_mul_self_nonneg _
  have hρ'_tr : CStarMatrix.trace ρ' = 1 := by
    simp only [ρ', CStarMatrix.trace_sum, CStarMatrix.trace_smul, smul_eq_mul]
    have hterm : ∀ l : Fin m,
        CStarMatrix.trace (flagJointIso d l * ρ l * (flagJointIso d l).conjTranspose) = 1 := by
      intro l
      rw [CStarMatrix.trace_mul_cycle, flagJointIso_conjTranspose_mul_self d l, one_mul,
        (hρ l).trace_eq_one]
    simp_rw [hterm, mul_one]
    exact_mod_cast hsum
  let M' : ∀ i, X i → QuantumInformation.QuantumObservable (d' i) (A i) := fun i x ↦
    ⟨fun a ↦ ∑ l : Fin m, flagSiteIso d l i * M l i x a * (flagSiteIso d l i).conjTranspose,
      fun a ↦ Finset.sum_nonneg fun l _ ↦ by
        have h1 := _root_.map_nonneg
          (CStarMatrix.schrodingerKrausMap fun _ : Unit ↦ flagSiteIso d l i) ((M l i x).nonneg a)
        simpa using h1,
      by
        rw [Finset.sum_comm]
        have hsite : ∀ l : Fin m,
            (∑ a : A i, flagSiteIso d l i * M l i x a * (flagSiteIso d l i).conjTranspose) =
              flagSiteIso d l i * (flagSiteIso d l i).conjTranspose := by
          intro l
          let Φ := CStarMatrix.schrodingerKrausLinearMap fun _ : Unit ↦ flagSiteIso d l i
          have hΦ : ∀ X : CStarMatrix (d l i) (d l i) ℂ,
              flagSiteIso d l i * X * (flagSiteIso d l i).conjTranspose = Φ X := by
            intro X; simp [Φ]
          simp_rw [hΦ]
          rw [← map_sum, (M l i x).sum_eq_one]
          simp [Φ, cstar_mul_one]
        simp_rw [hsite]
        exact sum_flagSiteIso_mul_conjTranspose d i⟩
  refine ⟨d', inferInstance, inferInstance, ρ', M',
    (CStarMatrix.isDensityMatrix_iff ρ').mpr ⟨hρ'_nonneg, hρ'_tr⟩, fun a x ↦ ?_⟩
  have hconj : ∀ l : Fin m,
      (flagJointIso d l).conjTranspose * piPOVMElement M' a x * flagJointIso d l =
        piPOVMElement (M l) a x := by
    intro l
    ext α β
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single (fun i ↦ ⟨l, β i⟩)]
    · rw [CStarMatrix.mul_apply, Finset.sum_eq_single (fun i ↦ ⟨l, α i⟩)]
      · simp only [flagJointIso, CStarMatrix.conjTranspose_apply, CStarMatrix.ofMatrix_apply,
          Matrix.of_apply, ↓reduceIte, star_one, one_mul, mul_one, piPOVMElement_apply]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        change (∑ r : Fin m,
            flagSiteIso d r i * M r i (x i) (a i) * (flagSiteIso d r i).conjTranspose)
              ⟨l, α i⟩ ⟨l, β i⟩ = M l i (x i) (a i) (α i) (β i)
        rw [CStarMatrix.sum_apply, Finset.sum_eq_single l]
        · rw [CStarMatrix.mul_apply, Finset.sum_eq_single (β i)]
          · rw [CStarMatrix.mul_apply, Finset.sum_eq_single (α i)]
            · simp [flagSiteIso]
            · intro γ _ hγ
              have hne : (⟨l, α i⟩ : Σ r, d r i) ≠ ⟨l, γ⟩ :=
                fun heq ↦ hγ (eq_of_heq (Sigma.mk.inj_iff.mp heq).2).symm
              simp [flagSiteIso, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro δ _ hδ
            have hne : (⟨l, β i⟩ : Σ r, d r i) ≠ ⟨l, δ⟩ :=
              fun heq ↦ hδ (eq_of_heq (Sigma.mk.inj_iff.mp heq).2).symm
            simp [flagSiteIso, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r _ hr
          rw [CStarMatrix.mul_apply]
          refine Finset.sum_eq_zero fun δ _ ↦ ?_
          have hne : (⟨l, β i⟩ : Σ r, d r i) ≠ ⟨r, δ⟩ :=
            fun heq ↦ hr (Sigma.mk.inj_iff.mp heq).1.symm
          simp [flagSiteIso, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u _ hu; simp [flagJointIso, hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v _ hv; simp [flagJointIso, hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htr_all : CStarMatrix.trace (ρ' * piPOVMElement M' a x) =
      ∑ l : Fin m, (q l : ℂ) * CStarMatrix.trace (ρ l * piPOVMElement (M l) a x) := by
    simp only [ρ', Finset.sum_mul, CStarMatrix.trace_sum, CStarMatrix.smul_mul,
      CStarMatrix.trace_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    rw [cstar_mul_assoc (flagJointIso d l * ρ l),
      CStarMatrix.trace_mul_cycle (flagJointIso d l) (ρ l), hconj l, cstar_trace_mul_comm]
  change _ = (CStarMatrix.trace (ρ' * piPOVMElement M' a x)).re
  rw [htr_all, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [hPeq l a x, piPOVMElement]

/-- Every local deterministic behaviour is quantum-realizable. -/
theorem isQuantumBehaviour_detBehaviour.{u} {ι : Type*} {X A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (f : ∀ i, X i → A i) :
    IsQuantumBehaviour.{u} (detBehaviour f) := by
  let d : ι → Type u := fun _ ↦ PUnit.{u + 1}
  let ρ : CStarMatrix (∀ i, d i) (∀ i, d i) ℂ := 1
  have hρ : CStarMatrix.IsDensityMatrix ρ := by
    rw [CStarMatrix.isDensityMatrix_iff]
    exact ⟨zero_le_one, by simp [ρ, d]⟩
  let M : ∀ i, X i → QuantumInformation.QuantumObservable (d i) (A i) := fun i x ↦
    ⟨fun a ↦ if a = f i x then 1 else 0,
      fun a ↦ by dsimp only; split_ifs <;> simp,
      by simp⟩
  have hM_apply : ∀ i x a, M i x a = if a = f i x then 1 else 0 := fun _ _ _ ↦ rfl
  refine ⟨d, inferInstance, inferInstance, ρ, M, hρ, fun a x ↦ ?_⟩
  rw [detBehaviour_def]
  have hprod : piPOVMElement M a x = if a = fun i ↦ f i (x i) then 1 else 0 := by
    ext u v
    have hu : u = default := Subsingleton.elim u default
    have hv : v = default := Subsingleton.elim v default
    subst hu hv
    rw [piPOVMElement_apply]
    simp_rw [hM_apply]
    by_cases ha : a = fun i ↦ f i (x i)
    · subst ha; simp
    · simp only [ha, ↓reduceIte, CStarMatrix.zero_apply]
      have hex : ∃ i, a i ≠ f i (x i) := by
        by_contra hall
        push Not at hall
        exact ha (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  change _ = (CStarMatrix.trace (ρ * piPOVMElement M a x)).re
  rw [hprod, one_mul]
  split_ifs <;> simp [d]

/-- Every local behaviour is quantum-realizable (`ℒ_K ⊆ 𝒬_K`). -/
theorem isQuantumBehaviour_of_isLocal.{u} {ι : Type*} {X A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {P : Behaviour X A} (hP : IsLocal P) :
    IsQuantumBehaviour.{u} P := by
  obtain ⟨m, q, f, hq, hsum, rfl⟩ := (isLocal_iff P).mp hP
  exact isQuantumBehaviour_convexComb.{u} q (fun l ↦ detBehaviour (f l)) hq hsum
    (fun l ↦ isQuantumBehaviour_detBehaviour.{u} (f l))

/-- Product of two quantum-realizable behaviours across a bipartition `α | αᶜ` is quantum. -/
theorem isQuantumBehaviour_bipartitionProd.{u, v} {K : ℕ} {X A : Fin K → Type*}
    [∀ i, Fintype (A i)] (α : Finset (Fin K))
    {P₁ : Behaviour (fun i : α ↦ X i.1) (fun i : α ↦ A i.1)}
    {P₂ : Behaviour (fun i : {i // i ∉ α} ↦ X i.1) (fun i : {i // i ∉ α} ↦ A i.1)}
    (hP₁ : IsQuantumBehaviour.{u} P₁) (hP₂ : IsQuantumBehaviour.{v} P₂) :
    IsQuantumBehaviour.{max u v} (bipartitionProd α P₁ P₂) := by
  obtain ⟨d₁, hfin₁, hdec₁, ρ₁, M₁, hρ₁, hP₁eq⟩ := hP₁
  obtain ⟨d₂, hfin₂, hdec₂, ρ₂, M₂, hρ₂, hP₂eq⟩ := hP₂
  let d : Fin K → Type (max u v) := fun i ↦
    (Σ s : {_u : Unit // i ∈ α}, ULift.{v, u} (d₁ ⟨i, s.2⟩)) ⊕
      (Σ s : {_u : Unit // i ∉ α}, ULift.{u, v} (d₂ ⟨i, s.2⟩))
  let eD : (∀ i : Fin K, d i) ≃ (∀ i : α, d₁ i) × (∀ i : {i // i ∉ α}, d₂ i) :=
    { toFun := fun u ↦
        (fun i ↦ match u i.1 with
            | .inl s => s.2.down
            | .inr s => absurd i.2 s.1.2,
          fun i ↦ match u i.1 with
            | .inl s => absurd s.1.2 i.2
            | .inr s => s.2.down)
      invFun := fun p i ↦
        if hi : i ∈ α then .inl ⟨⟨(), hi⟩, ULift.up (p.1 ⟨i, hi⟩)⟩
        else .inr ⟨⟨(), hi⟩, ULift.up (p.2 ⟨i, hi⟩)⟩
      left_inv := fun u ↦ by
        ext i
        rcases h : u i with ⟨⟨⟨⟩, hi⟩, s⟩ | ⟨⟨⟨⟩, hi⟩, s⟩ <;> simp [hi, h]
      right_inv := fun p ↦ by
        ext i
        · simp [i.2]
        · simp [i.2] }
  let ρ : CStarMatrix (∀ i, d i) (∀ i, d i) ℂ :=
    CStarMatrix.ofMatrix ((Matrix.kronecker (CStarMatrix.ofMatrix.symm ρ₁)
      (CStarMatrix.ofMatrix.symm ρ₂)).submatrix eD eD)
  have hρ_nonneg : 0 ≤ ρ := by
    rw [CStarMatrix.nonneg_iff_posSemidef]
    exact ((CStarMatrix.nonneg_iff_posSemidef.mp hρ₁.nonneg).kronecker
      (CStarMatrix.nonneg_iff_posSemidef.mp hρ₂.nonneg)).submatrix eD
  have hρ_tr : CStarMatrix.trace ρ = 1 := by
    change ∑ u : ∀ i, d i, ρ₁ (eD u).1 (eD u).1 * ρ₂ (eD u).2 (eD u).2 = 1
    rw [← Equiv.sum_comp eD.symm]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
    have htr1 : ∑ i, ρ₁ i i = 1 := hρ₁.trace_eq_one
    have htr2 : ∑ i, ρ₂ i i = 1 := hρ₂.trace_eq_one
    rw [htr1, htr2, mul_one]
  let M : ∀ i, X i → QuantumInformation.QuantumObservable (d i) (A i) := fun i x ↦
    if hi : i ∈ α then
      ⟨fun a ↦ CStarMatrix.ofMatrix (Matrix.of fun s t ↦ match s, t with
          | .inl s', .inl t' => M₁ ⟨i, hi⟩ x a s'.2.down t'.2.down
          | _, _ => 0),
        fun a ↦ by
          dsimp only
          rw [CStarMatrix.nonneg_iff_posSemidef]
          let f : d i → d₁ ⟨i, hi⟩ := fun s ↦ match s with
            | .inl s' => s'.2.down
            | .inr s' => absurd hi s'.1.2
          have hsub : CStarMatrix.ofMatrix.symm (CStarMatrix.ofMatrix
              (Matrix.of fun s t : d i ↦ match s, t with
                | .inl s', .inl t' => M₁ ⟨i, hi⟩ x a s'.2.down t'.2.down
                | _, _ => 0)) =
              (CStarMatrix.ofMatrix.symm (M₁ ⟨i, hi⟩ x a)).submatrix f f := by
            ext s t
            rcases s with ⟨⟨⟨⟩, _⟩, s'⟩ | ⟨⟨⟨⟩, hni⟩, _⟩
            · rcases t with ⟨⟨⟨⟩, _⟩, t'⟩ | ⟨⟨⟨⟩, hni⟩, _⟩
              · rfl
              · exact absurd hi hni
            · exact absurd hi hni
          rw [hsub]
          exact (CStarMatrix.nonneg_iff_posSemidef.mp ((M₁ ⟨i, hi⟩ x).nonneg a)).submatrix f,
        by
          ext s t
          rw [CStarMatrix.sum_apply, CStarMatrix.one_apply]
          rcases s with ⟨⟨⟨⟩, _⟩, s'⟩ | ⟨⟨⟨⟩, hni⟩, _⟩
          · rcases t with ⟨⟨⟨⟩, _⟩, t'⟩ | ⟨⟨⟨⟩, hni⟩, _⟩
            · have h1 := congrArg (fun Z : CStarMatrix (d₁ ⟨i, hi⟩) (d₁ ⟨i, hi⟩) ℂ ↦
                Z s'.down t'.down) (M₁ ⟨i, hi⟩ x).sum_eq_one
              rw [CStarMatrix.sum_apply, CStarMatrix.one_apply] at h1
              by_cases hst : s'.down = t'.down
              · have heq : s' = t' := ULift.ext hst
                subst heq
                simpa [hst] using h1
              · have hne : (Sum.inl ⟨⟨(), hi⟩, s'⟩ : d i) ≠ Sum.inl ⟨⟨(), hi⟩, t'⟩ := fun h ↦
                  hst (congrArg ULift.down (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2))
                simpa [hst, hne] using h1
            · exact absurd hi hni
          · exact absurd hi hni⟩
    else
      ⟨fun a ↦ CStarMatrix.ofMatrix (Matrix.of fun s t ↦ match s, t with
          | .inr s', .inr t' => M₂ ⟨i, hi⟩ x a s'.2.down t'.2.down
          | _, _ => 0),
        fun a ↦ by
          dsimp only
          rw [CStarMatrix.nonneg_iff_posSemidef]
          let f : d i → d₂ ⟨i, hi⟩ := fun s ↦ match s with
            | .inl s' => absurd s'.1.2 hi
            | .inr s' => s'.2.down
          have hsub : CStarMatrix.ofMatrix.symm (CStarMatrix.ofMatrix
              (Matrix.of fun s t : d i ↦ match s, t with
                | .inr s', .inr t' => M₂ ⟨i, hi⟩ x a s'.2.down t'.2.down
                | _, _ => 0)) =
              (CStarMatrix.ofMatrix.symm (M₂ ⟨i, hi⟩ x a)).submatrix f f := by
            ext s t
            rcases s with ⟨⟨⟨⟩, hs⟩, _⟩ | ⟨⟨⟨⟩, _⟩, s'⟩
            · exact absurd hs hi
            · rcases t with ⟨⟨⟨⟩, ht⟩, _⟩ | ⟨⟨⟨⟩, _⟩, t'⟩
              · exact absurd ht hi
              · rfl
          rw [hsub]
          exact (CStarMatrix.nonneg_iff_posSemidef.mp ((M₂ ⟨i, hi⟩ x).nonneg a)).submatrix f,
        by
          ext s t
          rw [CStarMatrix.sum_apply, CStarMatrix.one_apply]
          rcases s with ⟨⟨⟨⟩, hs⟩, _⟩ | ⟨⟨⟨⟩, _⟩, s'⟩
          · exact absurd hs hi
          · rcases t with ⟨⟨⟨⟩, ht⟩, _⟩ | ⟨⟨⟨⟩, _⟩, t'⟩
            · exact absurd ht hi
            · have h2 := congrArg (fun Z : CStarMatrix (d₂ ⟨i, hi⟩) (d₂ ⟨i, hi⟩) ℂ ↦
                Z s'.down t'.down) (M₂ ⟨i, hi⟩ x).sum_eq_one
              rw [CStarMatrix.sum_apply, CStarMatrix.one_apply] at h2
              by_cases hst : s'.down = t'.down
              · have heq : s' = t' := ULift.ext hst
                subst heq
                simpa [hst] using h2
              · have hne : (Sum.inr ⟨⟨(), hi⟩, s'⟩ : d i) ≠ Sum.inr ⟨⟨(), hi⟩, t'⟩ := fun h ↦
                  hst (congrArg ULift.down (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2))
                simpa [hst, hne] using h2⟩
  refine ⟨d, inferInstance, inferInstance, ρ, M,
    (CStarMatrix.isDensityMatrix_iff ρ).mpr ⟨hρ_nonneg, hρ_tr⟩, fun a x ↦ ?_⟩
  let a₁ : ∀ i : α, A i.1 := fun i ↦ a i.1
  let x₁ : ∀ i : α, X i.1 := fun i ↦ x i.1
  let a₂ : ∀ i : {i // i ∉ α}, A i.1 := fun i ↦ a i.1
  let x₂ : ∀ i : {i // i ∉ α}, X i.1 := fun i ↦ x i.1
  have hE : ∀ u v : ∀ i, d i,
      piPOVMElement M a x u v =
        piPOVMElement M₁ a₁ x₁ (eD u).1 (eD v).1 * piPOVMElement M₂ a₂ x₂ (eD u).2 (eD v).2 := by
    intro u v
    rw [piPOVMElement_apply, piPOVMElement_apply, piPOVMElement_apply]
    have hsplit : (∏ i : Fin K, M i (x i) (a i) (u i) (v i)) =
        (∏ i : α, M i.1 (x i.1) (a i.1) (u i.1) (v i.1)) *
          (∏ i : {i // i ∉ α}, M i.1 (x i.1) (a i.1) (u i.1) (v i.1)) := by
      have h1 := Finset.prod_coe_sort α (fun i ↦ M i (x i) (a i) (u i) (v i))
      have h2 : (∏ i : {i // i ∉ α}, M i.1 (x i.1) (a i.1) (u i.1) (v i.1)) =
          ∏ i ∈ αᶜ, M i (x i) (a i) (u i) (v i) := by
        have hcompl : αᶜ = Finset.univ.filter (fun i ↦ i ∉ α) := by ext i; simp
        rw [hcompl, ← Finset.prod_coe_sort (Finset.univ.filter (fun i ↦ i ∉ α))
          (fun i ↦ M i (x i) (a i) (u i) (v i))]
        refine Fintype.prod_equiv (Equiv.subtypeEquivRight (fun i ↦ by simp)) _ _ (fun _ ↦ rfl)
      rw [h1, h2, Finset.prod_mul_prod_compl]
    rw [hsplit]
    congr 1
    · refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
      rcases hu : u i with ⟨⟨⟨⟩, _⟩, s⟩ | ⟨⟨⟨⟩, hni⟩, _⟩
      · rcases hv : v i with ⟨⟨⟨⟩, _⟩, t⟩ | ⟨⟨⟨⟩, hni⟩, _⟩
        · have hEntry : M i (x i) (a i) (Sum.inl ⟨⟨(), hi⟩, s⟩) (Sum.inl ⟨⟨(), hi⟩, t⟩) =
              M₁ ⟨i, hi⟩ (x₁ ⟨i, hi⟩) (a₁ ⟨i, hi⟩) s.down t.down := by
            have hMi : (M i (x i)).1 = fun b ↦
                CStarMatrix.ofMatrix (Matrix.of fun p q ↦ match p, q with
                  | .inl p', .inl q' => M₁ ⟨i, hi⟩ (x i) b p'.2.down q'.2.down
                  | _, _ => 0) := by
              ext b p q; simp [M, hi]
            exact congrArg (fun Z : CStarMatrix (d i) (d i) ℂ ↦
              Z (Sum.inl ⟨⟨(), hi⟩, s⟩) (Sum.inl ⟨⟨(), hi⟩, t⟩)) (congrFun hMi (a i))
          rw [hEntry]
          simp [eD, hu, hv, a₁, x₁]
        · exact absurd hi hni
      · exact absurd hi hni
    · refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
      rcases hu : u i with ⟨⟨⟨⟩, hi'⟩, _⟩ | ⟨⟨⟨⟩, _⟩, s⟩
      · exact absurd hi' hi
      · rcases hv : v i with ⟨⟨⟨⟩, hi'⟩, _⟩ | ⟨⟨⟨⟩, _⟩, t⟩
        · exact absurd hi' hi
        · have hEntry : M i (x i) (a i) (Sum.inr ⟨⟨(), hi⟩, s⟩) (Sum.inr ⟨⟨(), hi⟩, t⟩) =
              M₂ ⟨i, hi⟩ (x₂ ⟨i, hi⟩) (a₂ ⟨i, hi⟩) s.down t.down := by
            have hMi : (M i (x i)).1 = fun b ↦
                CStarMatrix.ofMatrix (Matrix.of fun p q ↦ match p, q with
                  | .inr p', .inr q' => M₂ ⟨i, hi⟩ (x i) b p'.2.down q'.2.down
                  | _, _ => 0) := by
              ext b p q; simp [M, hi]
            exact congrArg (fun Z : CStarMatrix (d i) (d i) ℂ ↦
              Z (Sum.inr ⟨⟨(), hi⟩, s⟩) (Sum.inr ⟨⟨(), hi⟩, t⟩)) (congrFun hMi (a i))
          rw [hEntry]
          simp [eD, hu, hv, a₂, x₂]
  have htr : CStarMatrix.trace (ρ * piPOVMElement M a x) =
      CStarMatrix.trace (ρ₁ * piPOVMElement M₁ a₁ x₁) *
        CStarMatrix.trace (ρ₂ * piPOVMElement M₂ a₂ x₂) := by
    change ∑ u : ∀ i, d i, ∑ v : ∀ i, d i, ρ u v * piPOVMElement M a x v u = _
    simp_rw [hE]
    have hpull : (∑ u : ∀ i, d i, ∑ v : ∀ i, d i,
        ρ u v * (piPOVMElement M₁ a₁ x₁ (eD v).1 (eD u).1 *
          piPOVMElement M₂ a₂ x₂ (eD v).2 (eD u).2)) =
        ∑ p : (∀ i : α, d₁ i) × (∀ i : {i // i ∉ α}, d₂ i),
          ∑ q : (∀ i : α, d₁ i) × (∀ i : {i // i ∉ α}, d₂ i),
            (ρ₁ p.1 q.1 * piPOVMElement M₁ a₁ x₁ q.1 p.1) *
              (ρ₂ p.2 q.2 * piPOVMElement M₂ a₂ x₂ q.2 p.2) := by
      rw [← Equiv.sum_comp eD.symm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Equiv.sum_comp eD.symm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [ρ, CStarMatrix.ofMatrix_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply]
      change (ρ₁ p.1 q.1 * ρ₂ p.2 q.2) *
          (piPOVMElement M₁ a₁ x₁ q.1 p.1 * piPOVMElement M₂ a₂ x₂ q.2 p.2) = _
      ring
    rw [hpull, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (p₁ : ∀ i : α, d₁ i) (p₂ : ∀ i : {i // i ∉ α}, d₂ i),
        (∑ q₁ : ∀ i : α, d₁ i, ∑ q₂ : ∀ i : {i // i ∉ α}, d₂ i,
          (ρ₁ p₁ q₁ * piPOVMElement M₁ a₁ x₁ q₁ p₁) *
            (ρ₂ p₂ q₂ * piPOVMElement M₂ a₂ x₂ q₂ p₂)) =
        (∑ q₁ : ∀ i : α, d₁ i, ρ₁ p₁ q₁ * piPOVMElement M₁ a₁ x₁ q₁ p₁) *
          (∑ q₂ : ∀ i : {i // i ∉ α}, d₂ i, ρ₂ p₂ q₂ * piPOVMElement M₂ a₂ x₂ q₂ p₂) := by
      intro p₁ p₂
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  have hnn1 := Complex.nonneg_iff.mp (trace_mul_piPOVMElement_nonneg hρ₁ M₁ a₁ x₁)
  have hnn2 := Complex.nonneg_iff.mp (trace_mul_piPOVMElement_nonneg hρ₂ M₂ a₂ x₂)
  rw [bipartitionProd_def, hP₁eq a₁ x₁, hP₂eq a₂ x₂]
  change _ = (CStarMatrix.trace (ρ * piPOVMElement M a x)).re
  rw [htr, Complex.mul_re, ← hnn1.2, ← hnn2.2, mul_zero, sub_zero]
  rfl

end QuantumClosure

end Papers.arxiv_2609_07380
