module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Xu, Vinayak Jagadish, "Convexity and
   non-Markovianity of Weyl Maps", arXiv:2605.23852 (v1), https://arxiv.org/abs/2605.23852.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Weyl Operators, Weyl Dynamical Maps, and GKLS Decay Rates

Formalization of the discrete Weyl operator basis, Weyl dynamical maps, spectral decomposition,
CPTP characterization, time-local GKLS master equation, decay rates, and dynamical Markovianity
regimes from Section II.A–B of Xu and Jagadish, *Convexity and non-Markovianity of Weyl Maps*
(`arXiv:2605.23852v1`).

## Main declarations

- `Papers.arxiv_2605_23852.weylOp`, `Papers.arxiv_2605_23852.weylOp_eq_smul_weylHeisenberg`,
  `Papers.arxiv_2605_23852.weylOp_zero`, `Papers.arxiv_2605_23852.weylOp_mul`,
  `Papers.arxiv_2605_23852.weylOp_mul_comm`, `Papers.arxiv_2605_23852.weylOp_conjTranspose`,
  `Papers.arxiv_2605_23852.weylOp_mem_unitaryGroup`, `Papers.arxiv_2605_23852.trace_weylOp`,
  `Papers.arxiv_2605_23852.trace_conjTranspose_weylOp_mul`,
  `Papers.arxiv_2605_23852.linearIndependent_weylOp`,
  `Papers.arxiv_2605_23852.weylOpBasis`: discrete Weyl operators $U_{kl}$ on
  `Matrix (ZMod d) (ZMod d) ℂ`, their Weyl–Heisenberg commutation and orthogonality relations, and
  the resulting operator basis.
- `Papers.arxiv_2605_23852.weylMap`, `Papers.arxiv_2605_23852.weylEigenvalue`,
  `Papers.arxiv_2605_23852.weylMap_apply_weylOp`, `Papers.arxiv_2605_23852.weylMap_isCPTP`,
  `Papers.arxiv_2605_23852.weylMap_isCompletelyPositive_iff`,
  `Papers.arxiv_2605_23852.weylMap_eq_iff`: Weyl dynamical maps $\mathcal{E}(t)$, eigenvalues
  $\lambda_v(t)$, CPTP characterization via Bell-like states, and injectivity.
- `Papers.arxiv_2605_23852.weylGenerator`,
  `Papers.arxiv_2605_23852.weylGenerator_eq_gklsGenerator`,
  `Papers.arxiv_2605_23852.isQDSGenerator_weylGenerator`,
  `Papers.arxiv_2605_23852.genEigenvalue`, `Papers.arxiv_2605_23852.decayRate`,
  `Papers.arxiv_2605_23852.ofReal_decayRate`,
  `Papers.arxiv_2605_23852.hasDerivAt_weylMap_eq_weylGenerator`: time-local GKLS generator
  $\mathcal{L}(t)$, generator eigenvalues $\mu_v(t)$, real-valuedness of decay rates
  $\gamma_\alpha(t)$, and master equation derivation.
- `Papers.arxiv_2605_23852.IsCPDivisible`, `Papers.arxiv_2605_23852.IsQuantumSemigroup`,
  `Papers.arxiv_2605_23852.IsMarkovianSemigroup`, `Papers.arxiv_2605_23852.IsWeylMarkovian`,
  `Papers.arxiv_2605_23852.IsWeylNonMarkovian`,
  `Papers.arxiv_2605_23852.IsWeylEternallyNonMarkovian`,
  `Papers.arxiv_2605_23852.isCPDivisible_weylMap_iff_isWeylMarkovian`: dynamical regimes and
  characterization of CP-divisibility for $C^1$ normalized invertible Weyl map families.

## Source correspondence

Corresponds to `Final.tex` (`arXiv:2605.23852v1`, Section II.A–B
and Section II.C.3):
- `\label{eq:weyl_def}` and surrounding algebraic displays: `weylOp`, `weylOp_mul`,
  `weylOp_mul_comm`, `weylOp_conjTranspose`, `weylOp_mem_unitaryGroup`, `trace_weylOp`,
  `trace_conjTranspose_weylOp_mul`, `weylOpBasis`.
- `\label{double-indices-map}`,
  `\label{eq:eigenvalue_general}`: `weylMap`, `weylEigenvalue`, `weylMap_apply_weylOp`,
  `weylMap_isCPTP`, `weylMap_isCompletelyPositive_iff`, `weylMap_eq_iff`.
- `\label{eq:GKLS_time_dep}`,
  `\label{eq:gamma_def_appendix}`: `weylGenerator`, `weylGenerator_eq_gklsGenerator`,
  `isQDSGenerator_weylGenerator`, `genEigenvalue`, `decayRate`, `ofReal_decayRate`,
  `hasDerivAt_weylMap_eq_weylGenerator`.
- Section II.B items 1–4: `IsCPDivisible`, `IsQuantumSemigroup`,
  `IsMarkovianSemigroup`, `IsWeylMarkovian`, `IsWeylNonMarkovian`,
  `IsWeylEternallyNonMarkovian`, `isCPDivisible_weylMap_iff_isWeylMarkovian`,
  `IsWeylEternallyNonMarkovian.isWeylNonMarkovian`, `IsWeylNonMarkovian.not_isWeylMarkovian`.

## Formalization Notes

- In `arXiv:2605.23852v1` (Section II.A, display immediately after `\label{eq:weyl_def}`), the
  adjoint of $U_{kl} = \sum_{m=0}^{d-1} \omega^{km} |m\rangle\langle m+l|$ is written as
  $U_{kl}^\dagger = U_{-k,-l}$, omitting the phase factor $\omega^{kl}$. Direct calculation
  gives $U_{kl}^\dagger = \omega^{kl} U_{-k,-l}$ (`weylOp_conjTranspose`), which differs from
  $U_{-k,-l}$ whenever $\omega^{kl} \neq 1$ (e.g., for $d = 2$ and $(k, l) = (1, 1)$). The phase
  cancels in unitary conjugation $U_{kl} \rho U_{kl}^\dagger$ and diagonal inner products
  $\mathrm{Tr}(U_{kl}^\dagger U_{rs})$, so all subsequent formulas in the paper remain unaffected.
-/

@[expose] public section

namespace Papers.arxiv_2605_23852

open Matrix
open scoped ComplexOrder MatrixOrder

/-! ### 1. Discrete Weyl operators and operator basis -/

section WeylOperators

/-- Discrete Weyl operator
$U_u = U_{k,l} = \sum_{a \in \mathbb{Z}_d} \omega^{ka} |a\rangle\langle a+l|$
for $u = (k, l) \in \mathbb{Z}_d \times \mathbb{Z}_d$. -/
noncomputable def weylOp (d : ℕ) (u : ZMod d × ZMod d) :
    Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun a b ↦ if b = a + u.2 then WeylHeisenberg.rootOfUnity (u.1 * a) else 0

/-- Definitional expansion of `weylOp`. -/
theorem weylOp_def (d : ℕ) (u : ZMod d × ZMod d) :
    weylOp d u =
      Matrix.of fun a b ↦ if b = a + u.2 then WeylHeisenberg.rootOfUnity (u.1 * a) else 0 := rfl

/-- Entrywise evaluation of `weylOp d u`. -/
@[simp, grind =]
theorem weylOp_apply (d : ℕ) (u : ZMod d × ZMod d) (a b : ZMod d) :
    weylOp d u a b = if b = a + u.2 then WeylHeisenberg.rootOfUnity (u.1 * a) else 0 := rfl

/-- Relationship between `weylOp d u` and `Matrix.weylHeisenberg (-u.2) u.1` up to a root-of-unity
phase factor. -/
theorem weylOp_eq_smul_weylHeisenberg (d : ℕ) [NeZero d] (u : ZMod d × ZMod d) :
    weylOp d u =
      WeylHeisenberg.rootOfUnity (-u.1 * u.2) • Matrix.weylHeisenberg (-u.2) u.1 := by
  ext a b
  rw [weylOp_apply, Matrix.smul_apply, Matrix.weylHeisenberg_apply, smul_eq_mul]
  split_ifs with h1 h2 h2
  · rw [← WeylHeisenberg.rootOfUnity_add]; congr 1; subst h1; ring
  · exact (h2 (by linear_combination -h1)).elim
  · exact (h1 (by linear_combination -h2)).elim
  · simp

/-- At `(0, 0)`, the discrete Weyl operator equals the identity matrix. -/
@[simp]
theorem weylOp_zero (d : ℕ) : weylOp d 0 = 1 := by
  ext a b
  simp only [weylOp_apply, Prod.fst_zero, Prod.snd_zero, add_zero, zero_mul,
    WeylHeisenberg.rootOfUnity_zero, Matrix.one_apply]
  by_cases h : b = a
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Product law for discrete Weyl operators: $U_u U_v = \omega^{u_2 v_1} U_{u + v}$. -/
theorem weylOp_mul (d : ℕ) [NeZero d] (u v : ZMod d × ZMod d) :
    weylOp d u * weylOp d v =
      WeylHeisenberg.rootOfUnity (u.2 * v.1) • weylOp d (u + v) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.smul_apply, weylOp_apply, smul_eq_mul,
    Finset.sum_eq_single (a + u.2)]
  · simp only [weylOp_apply, ↓reduceIte, Prod.fst_add, Prod.snd_add]
    split_ifs with h1 h2 h2
    · rw [← WeylHeisenberg.rootOfUnity_add, ← WeylHeisenberg.rootOfUnity_add]; congr 1; ring
    · exact (h2 (by linear_combination h1)).elim
    · exact (h1 (by linear_combination h2)).elim
    · simp
  · intro c _ hc; simp [weylOp_apply, hc]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Symplectic commutation relation for discrete Weyl operators:
$U_u U_v = \omega^{u_2 v_1 - u_1 v_2} U_v U_u$. -/
theorem weylOp_mul_comm (d : ℕ) [NeZero d] (u v : ZMod d × ZMod d) :
    weylOp d u * weylOp d v =
      WeylHeisenberg.rootOfUnity (u.2 * v.1 - u.1 * v.2) • (weylOp d v * weylOp d u) := by
  rw [weylOp_mul, weylOp_mul, smul_smul, ← WeylHeisenberg.rootOfUnity_add, add_comm u v]
  congr 2; ring

/-- Conjugate transpose of a discrete Weyl operator:
$U_u^\dagger = \omega^{u_1 u_2} U_{-u}$. -/
theorem weylOp_conjTranspose (d : ℕ) [NeZero d] (u : ZMod d × ZMod d) :
    (weylOp d u)ᴴ = WeylHeisenberg.rootOfUnity (u.1 * u.2) • weylOp d (-u) := by
  ext a b
  rw [Matrix.conjTranspose_apply, Matrix.smul_apply, weylOp_apply, weylOp_apply, smul_eq_mul]
  simp only [Prod.fst_neg, Prod.snd_neg]
  split_ifs with h1 h2 h2
  · rw [WeylHeisenberg.rootOfUnity_star, ← WeylHeisenberg.rootOfUnity_add]
    congr 1; subst h2; ring
  · exact (h2 (by linear_combination -h1)).elim
  · exact (h1 (by linear_combination -h2)).elim
  · simp

/-- Left unitary cancellation $U_u^\dagger U_u = I$. -/
@[simp]
theorem weylOp_conjTranspose_mul_self (d : ℕ) [NeZero d] (u : ZMod d × ZMod d) :
    (weylOp d u)ᴴ * weylOp d u = 1 := by
  rw [weylOp_conjTranspose, smul_mul_assoc, weylOp_mul, smul_smul,
    ← WeylHeisenberg.rootOfUnity_add]
  have h0 : u.1 * u.2 + (-u).2 * u.1 = 0 := by simp [mul_comm]
  rw [h0, WeylHeisenberg.rootOfUnity_zero, neg_add_cancel, weylOp_zero, one_smul]

/-- Right unitary cancellation $U_u U_u^\dagger = I$. -/
@[simp]
theorem weylOp_mul_conjTranspose_self (d : ℕ) [NeZero d] (u : ZMod d × ZMod d) :
    weylOp d u * (weylOp d u)ᴴ = 1 := by
  rw [weylOp_conjTranspose, mul_smul_comm, weylOp_mul, smul_smul,
    ← WeylHeisenberg.rootOfUnity_add]
  have h0 : u.1 * u.2 + u.2 * (-u).1 = 0 := by simp [mul_comm]
  rw [h0, WeylHeisenberg.rootOfUnity_zero, add_neg_cancel, weylOp_zero, one_smul]

/-- Unitary conjugation of one discrete Weyl operator by another:
$U_u U_v U_u^\dagger = \omega^{u_2 v_1 - u_1 v_2} U_v$. -/
theorem weylOp_mul_weylOp_mul_conjTranspose (d : ℕ) [NeZero d] (u v : ZMod d × ZMod d) :
    weylOp d u * weylOp d v * (weylOp d u)ᴴ =
      WeylHeisenberg.rootOfUnity (u.2 * v.1 - u.1 * v.2) • weylOp d v := by
  rw [weylOp_mul_comm d u v, Matrix.smul_mul, Matrix.mul_assoc,
    weylOp_mul_conjTranspose_self, Matrix.mul_one]

/-- Every discrete Weyl operator is a unitary matrix. -/
theorem weylOp_mem_unitaryGroup (d : ℕ) [NeZero d] (u : ZMod d × ZMod d) :
    weylOp d u ∈ Matrix.unitaryGroup (ZMod d) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (weylOp_mul_conjTranspose_self d u)

/-- Matrix trace of a discrete Weyl operator: $\mathrm{Tr}(U_u) = d\,\delta_{u, 0}$. -/
theorem trace_weylOp (d : ℕ) [NeZero d] (u : ZMod d × ZMod d) :
    (weylOp d u).trace = if u = 0 then (d : ℂ) else 0 := by
  rw [weylOp_eq_smul_weylHeisenberg, Matrix.trace_smul, Matrix.trace_weylHeisenberg, smul_eq_mul]
  have hiff : (-u.2 = 0 ∧ u.1 = 0) ↔ u = 0 :=
    ⟨fun ⟨h2, h1⟩ ↦ Prod.ext h1 (neg_eq_zero.mp h2), fun h ↦ by subst h; simp⟩
  by_cases hu : u = 0
  · subst hu; simp
  · have hnot : ¬(-u.2 = 0 ∧ u.1 = 0) := mt hiff.mp hu
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hu h)), mul_zero]

/-- Hilbert–Schmidt trace orthogonality of discrete Weyl operators:
$\mathrm{Tr}(U_u^\dagger U_v) = d\,\delta_{u, v}$. -/
theorem trace_conjTranspose_weylOp_mul (d : ℕ) [NeZero d] (u v : ZMod d × ZMod d) :
    ((weylOp d u)ᴴ * weylOp d v).trace = if u = v then (d : ℂ) else 0 := by
  rw [weylOp_conjTranspose, smul_mul_assoc, weylOp_mul, smul_smul,
    ← WeylHeisenberg.rootOfUnity_add, Matrix.trace_smul, trace_weylOp, smul_eq_mul]
  by_cases huv : u = v
  · subst huv; simp [mul_comm]
  · have hnot : ¬(-u + v = 0) := fun h ↦ huv (neg_add_eq_zero.mp h)
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (huv h)), mul_zero]

/-- Linear independence of the discrete Weyl operators $\{U_u\}_{u \in \mathbb{Z}_d \times
\mathbb{Z}_d}$ over $\mathbb{C}$. -/
theorem linearIndependent_weylOp (d : ℕ) [NeZero d] :
    LinearIndependent ℂ (weylOp d) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc u
  have htr : ((weylOp d u)ᴴ * ∑ v : ZMod d × ZMod d, c v • weylOp d v).trace = 0 := by
    rw [hc, Matrix.mul_zero, Matrix.trace_zero]
  rw [Finset.mul_sum, Matrix.trace_sum] at htr
  simp only [mul_smul_comm, Matrix.trace_smul, trace_conjTranspose_weylOp_mul,
    smul_eq_mul] at htr
  rw [Finset.sum_eq_single u] at htr
  · simp only [↓reduceIte] at htr
    exact (mul_eq_zero.mp htr).resolve_right (Nat.cast_ne_zero.mpr (NeZero.ne d))
  · intro v _ hv; simp [hv.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The discrete Weyl operator family $\{U_u\}_{u \in \mathbb{Z}_d \times \mathbb{Z}_d}$ as a
$\mathbb{C}$-basis of `Matrix (ZMod d) (ZMod d) ℂ`. -/
noncomputable def weylOpBasis (d : ℕ) [NeZero d] :
    Module.Basis (ZMod d × ZMod d) ℂ (Matrix (ZMod d) (ZMod d) ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_weylOp d) <| by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_prod]

/-- Evaluation of `weylOpBasis d` at a phase-space index `u`. -/
@[simp, grind =]
theorem weylOpBasis_apply (d : ℕ) [NeZero d] (u : ZMod d × ZMod d) :
    weylOpBasis d u = weylOp d u := by
  simp [weylOpBasis]

/-- Coordinate expansion formula in `weylOpBasis d`:
$c_u(X) = \frac{1}{d}\mathrm{Tr}(U_u^\dagger X)$. -/
theorem weylOpBasis_repr_apply (d : ℕ) [NeZero d] (X : Matrix (ZMod d) (ZMod d) ℂ)
    (u : ZMod d × ZMod d) :
    (weylOpBasis d).repr X u = ((d : ℂ))⁻¹ * ((weylOp d u)ᴴ * X).trace := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  conv_rhs => rw [← (weylOpBasis d).sum_repr X]
  simp only [weylOpBasis_apply, Finset.mul_sum, Matrix.trace_sum, mul_smul_comm,
    Matrix.trace_smul, trace_conjTranspose_weylOp_mul, smul_eq_mul]
  rw [Finset.sum_eq_single u]
  · simp only [↓reduceIte]
    rw [mul_comm _ (d : ℂ), inv_mul_cancel_left₀ hd]
  · intro v _ hv; simp [hv.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

end WeylOperators

/-! ### 2. Weyl dynamical maps, spectral decomposition, and CPTP characterization -/

section WeylMaps

/-- Weyl dynamical map $\mathcal{E}(\rho) = \sum_{u \in \mathbb{Z}_d \times \mathbb{Z}_d}
p_u\, U_u \rho U_u^\dagger$ associated with real weights
$p : \mathbb{Z}_d \times \mathbb{Z}_d \to \mathbb{R}$. -/
noncomputable def weylMap (d : ℕ) [NeZero d] (p : ZMod d × ZMod d → ℝ) :
    Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ) where
  toFun ρ := ∑ u : ZMod d × ZMod d, (p u : ℂ) • (weylOp d u * ρ * (weylOp d u)ᴴ)
  map_add' ρ₁ ρ₂ := by simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c ρ := by
    simp only [Matrix.mul_smul, smul_mul, RingHom.id_apply, Finset.smul_sum, smul_comm _ c]

/-- Definitional expansion of `weylMap`. -/
theorem weylMap_def (d : ℕ) [NeZero d] (p : ZMod d × ZMod d → ℝ) :
    ⇑(weylMap d p) =
      fun ρ ↦ ∑ u : ZMod d × ZMod d, (p u : ℂ) • (weylOp d u * ρ * (weylOp d u)ᴴ) := rfl

/-- Evaluation of `weylMap d p` on a matrix `ρ`. -/
@[simp, grind =]
theorem weylMap_apply (d : ℕ) [NeZero d] (p : ZMod d × ZMod d → ℝ)
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    weylMap d p ρ = ∑ u : ZMod d × ZMod d, (p u : ℂ) • (weylOp d u * ρ * (weylOp d u)ᴴ) := rfl

/-- Additivity of `weylMap d` in the weight vector. -/
theorem weylMap_add (d : ℕ) [NeZero d] (p q : ZMod d × ZMod d → ℝ) :
    weylMap d (p + q) = weylMap d p + weylMap d q := by
  ext ρ i j
  simp only [weylMap_apply, Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib,
    LinearMap.add_apply, Matrix.add_apply]

/-- Real scalar multiplication of `weylMap d` in the weight vector. -/
theorem weylMap_smul (d : ℕ) [NeZero d] (r : ℝ) (p : ZMod d × ZMod d → ℝ) :
    weylMap d (r • p) = r • weylMap d p := by
  ext ρ i j
  simp only [weylMap_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, ← smul_smul,
    ← Finset.smul_sum, LinearMap.smul_apply, Matrix.smul_apply, Complex.real_smul]

/-- Eigenvalue $\lambda_v = \sum_{u \in \mathbb{Z}_d \times \mathbb{Z}_d}
\omega^{u_2 v_1 - u_1 v_2} p_u$ of `weylMap d p` on `weylOp d v`. -/
noncomputable def weylEigenvalue (d : ℕ) [NeZero d] (p : ZMod d × ZMod d → ℝ)
    (v : ZMod d × ZMod d) : ℂ :=
  ∑ u : ZMod d × ZMod d, WeylHeisenberg.rootOfUnity (u.2 * v.1 - u.1 * v.2) * (p u : ℂ)

/-- Definitional expansion of `weylEigenvalue`. -/
theorem weylEigenvalue_def (d : ℕ) [NeZero d] (p : ZMod d × ZMod d → ℝ) (v : ZMod d × ZMod d) :
    weylEigenvalue d p v =
      ∑ u : ZMod d × ZMod d, WeylHeisenberg.rootOfUnity (u.2 * v.1 - u.1 * v.2) * (p u : ℂ) := rfl

/-- Additivity of `weylEigenvalue d` in the weight vector. -/
theorem weylEigenvalue_add (d : ℕ) [NeZero d] (p q : ZMod d × ZMod d → ℝ)
    (v : ZMod d × ZMod d) :
    weylEigenvalue d (p + q) v = weylEigenvalue d p v + weylEigenvalue d q v := by
  simp only [weylEigenvalue_def, Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]

/-- Real scalar multiplication of `weylEigenvalue d` in the weight vector. -/
theorem weylEigenvalue_smul (d : ℕ) [NeZero d] (r : ℝ) (p : ZMod d × ZMod d → ℝ)
    (v : ZMod d × ZMod d) :
    weylEigenvalue d (r • p) v = (r : ℂ) * weylEigenvalue d p v := by
  simp only [weylEigenvalue_def, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

/-- Action of a Weyl dynamical map on a discrete Weyl operator:
$\mathcal{E}(U_v) = \lambda_v U_v$. -/
theorem weylMap_apply_weylOp (d : ℕ) [NeZero d] (p : ZMod d × ZMod d → ℝ)
    (v : ZMod d × ZMod d) :
    weylMap d p (weylOp d v) = weylEigenvalue d p v • weylOp d v := by
  rw [weylMap_apply, weylEigenvalue_def, Finset.sum_smul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [weylOp_mul_weylOp_mul_conjTranspose, smul_smul, mul_comm]

/-- At $v = (0, 0)$, the Weyl eigenvalue equals the total weight sum $\sum_u p_u$. -/
@[simp]
theorem weylEigenvalue_zero (d : ℕ) [NeZero d] (p : ZMod d × ZMod d → ℝ) :
    weylEigenvalue d p 0 = ∑ u : ZMod d × ZMod d, (p u : ℂ) := by
  simp [weylEigenvalue_def]

/-- For normalized weights $\sum_u p_u = 1$, the identity eigenvalue is $\lambda_0 = 1$. -/
theorem weylEigenvalue_zero_of_sum_eq_one (d : ℕ) [NeZero d] {p : ZMod d × ZMod d → ℝ}
    (hsum : ∑ u, p u = 1) :
    weylEigenvalue d p 0 = 1 := by
  rw [weylEigenvalue_zero, ← Complex.ofReal_sum, hsum, Complex.ofReal_one]

/-- Expanded form $\lambda_v = 1 - \sum_{u \neq 0} p_u + \sum_{u \neq 0} \omega^{u \wedge v} p_u$
for normalized weights $\sum_u p_u = 1$. -/
theorem weylEigenvalue_eq_one_sub_sum_add (d : ℕ) [NeZero d] {p : ZMod d × ZMod d → ℝ}
    (hsum : ∑ u, p u = 1) (v : ZMod d × ZMod d) :
    weylEigenvalue d p v =
      1 - (∑ u ∈ Finset.univ.erase 0, (p u : ℂ)) +
        ∑ u ∈ Finset.univ.erase 0,
          WeylHeisenberg.rootOfUnity (u.2 * v.1 - u.1 * v.2) * (p u : ℂ) := by
  have hsumC : ∑ u : ZMod d × ZMod d, (p u : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one]
  have h1 : (p 0 : ℂ) + ∑ u ∈ Finset.univ.erase 0, (p u : ℂ) = 1 :=
    (Finset.add_sum_erase Finset.univ (fun u ↦ (p u : ℂ))
      (Finset.mem_univ (0 : ZMod d × ZMod d))).trans hsumC
  rw [weylEigenvalue_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod d × ZMod d))]
  simp only [Prod.snd_zero, zero_mul, Prod.fst_zero, sub_self, WeylHeisenberg.rootOfUnity_zero,
    one_mul]
  linear_combination h1

/-- Conjugation symmetry of Weyl eigenvalues: $\lambda_{-v} = \overline{\lambda_v}$. -/
theorem weylEigenvalue_neg (d : ℕ) [NeZero d] (p : ZMod d × ZMod d → ℝ)
    (v : ZMod d × ZMod d) :
    weylEigenvalue d p (-v) = star (weylEigenvalue d p v) := by
  simp only [weylEigenvalue_def, Prod.fst_neg, Prod.snd_neg, star_sum, star_mul',
    RCLike.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← RCLike.star_def, WeylHeisenberg.rootOfUnity_star]
  congr 2; ring

/-- Trace preservation of `weylMap d p` whenever $\sum_u p_u = 1$. -/
theorem weylMap_isTracePreserving (d : ℕ) [NeZero d] {p : ZMod d × ZMod d → ℝ}
    (hsum : ∑ u, p u = 1) :
    Matrix.IsTracePreserving (weylMap d p) := fun ρ ↦ by
  rw [weylMap_apply, Matrix.trace_sum]
  have hterm (u : ZMod d × ZMod d) :
      ((p u : ℂ) • (weylOp d u * ρ * (weylOp d u)ᴴ)).trace = (p u : ℂ) * ρ.trace := by
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle (weylOp d u) ρ (weylOp d u)ᴴ,
      weylOp_conjTranspose_mul_self, Matrix.one_mul]
  simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]

private theorem weylMap_isCompletelyPositive_of_nonneg (d : ℕ) [NeZero d]
    {p : ZMod d × ZMod d → ℝ} (hp : ∀ u, 0 ≤ p u) :
    Matrix.IsCompletelyPositive (weylMap d p) := by
  refine Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose
    (fun u : ZMod d × ZMod d ↦ (Real.sqrt (p u) : ℂ) • weylOp d u) fun ρ ↦ ?_
  rw [weylMap_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hsq : (Real.sqrt (p u) : ℂ) * (Real.sqrt (p u) : ℂ) = (p u : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp u)]
  rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq, Matrix.mul_assoc]

/-- Any Weyl dynamical map with nonnegative normalized weights is CPTP. -/
theorem weylMap_isCPTP (d : ℕ) [NeZero d] {p : ZMod d × ZMod d → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hsum : ∑ u, p u = 1) :
    Matrix.IsCPTP (weylMap d p) :=
  ⟨weylMap_isCompletelyPositive_of_nonneg d hp, weylMap_isTracePreserving d hsum⟩

private noncomputable def weylBellState (d : ℕ) (u : ZMod d × ZMod d) :
    (ZMod d × ZMod d) → ℂ :=
  fun x ↦ weylOp d u x.2 x.1

private def flatChoi (d : ℕ) (Φ : Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ)) :
    Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ :=
  Matrix.of fun (x y : ZMod d × ZMod d) ↦ Φ (Matrix.single x.1 y.1 (1 : ℂ)) x.2 y.2

private def conjEnd {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    Module.End ℂ (Matrix n n ℂ) where
  toFun ρ := A * ρ * Aᴴ
  map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp

private lemma quadForm_flatChoi_conj (d : ℕ) [NeZero d]
    (A : Matrix (ZMod d) (ZMod d) ℂ) (u : ZMod d × ZMod d) :
    (star (weylBellState d u) ⬝ᵥ (flatChoi d (conjEnd A) *ᵥ weylBellState d u)) =
      ((weylOp d u)ᴴ * A).trace * (Aᴴ * weylOp d u).trace := by
  have hentry (i a j b : ZMod d) :
      (A * Matrix.single i j (1 : ℂ) * Aᴴ) a b = A a i * star (A b j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hk
      have h0 : (A * Matrix.single i j (1 : ℂ)) a k = 0 := by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hk]
      simp [h0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have htr1 : ((weylOp d u)ᴴ * A).trace =
      ∑ j : ZMod d, ∑ b : ZMod d, star (weylOp d u b j) * A b j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have htr2 : (Aᴴ * weylOp d u).trace =
      ∑ i : ZMod d, ∑ a : ZMod d, star (A a i) * weylOp d u a i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [dot_mulVec_eq_sum_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [mul_comm, htr2, htr1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Pi.star_apply, weylBellState, flatChoi, conjEnd, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, hentry]
  ring

private lemma quadForm_flatChoi_linear {ι : Type*} (d : ℕ) [NeZero d] (s : Finset ι)
    (c : ι → ℂ) (Φ : ι → Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ))
    (u : ZMod d × ZMod d) :
    star (weylBellState d u) ⬝ᵥ (flatChoi d (∑ i ∈ s, c i • Φ i) *ᵥ weylBellState d u) =
      ∑ i ∈ s, c i * (star (weylBellState d u) ⬝ᵥ (flatChoi d (Φ i) *ᵥ weylBellState d u)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : flatChoi d (0 : Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ)) = 0 := by
      ext x y; simp [flatChoi]
    simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hins : flatChoi d (c a • Φ a + ∑ i ∈ s, c i • Φ i) =
        c a • flatChoi d (Φ a) + flatChoi d (∑ i ∈ s, c i • Φ i) := by ext x y; simp [flatChoi]
    rw [hins, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, ih]

private lemma quadForm_flatChoi_weylMap (d : ℕ) [NeZero d]
    (p : ZMod d × ZMod d → ℝ) (u : ZMod d × ZMod d) :
    star (weylBellState d u) ⬝ᵥ (flatChoi d (weylMap d p) *ᵥ weylBellState d u) =
      (p u : ℂ) * (d : ℂ) ^ 2 := by
  have heq : weylMap d p = ∑ v : ZMod d × ZMod d, (p v : ℂ) • conjEnd (weylOp d v) := by
    ext ρ i j; simp [weylMap_apply, conjEnd, Matrix.sum_apply]
  rw [heq, quadForm_flatChoi_linear]
  simp_rw [quadForm_flatChoi_conj, trace_conjTranspose_weylOp_mul]
  rw [Finset.sum_eq_single u]
  · simp [sq]
  · intro v _ hv; simp [hv.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Complete positivity of a Weyl map is equivalent to nonnegativity of all its weights. -/
theorem weylMap_isCompletelyPositive_iff (d : ℕ) [NeZero d] (p : ZMod d × ZMod d → ℝ) :
    Matrix.IsCompletelyPositive (weylMap d p) ↔ ∀ u, 0 ≤ p u := by
  refine ⟨fun hcp u ↦ ?_, weylMap_isCompletelyPositive_of_nonneg d⟩
  have hpsd : (flatChoi d (weylMap d p)).PosSemidef :=
    (Matrix.isCompletelyPositive_iff_posSemidef (weylMap d p)).mp hcp
  have hnonneg : 0 ≤ (star (weylBellState d u) ⬝ᵥ
      (flatChoi d (weylMap d p) *ᵥ weylBellState d u)).re :=
    hpsd.re_dotProduct_nonneg (weylBellState d u)
  rw [quadForm_flatChoi_weylMap] at hnonneg
  have hre : ((p u : ℂ) * (d : ℂ) ^ 2).re = p u * (d : ℝ) ^ 2 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre] at hnonneg
  exact nonneg_of_mul_nonneg_left hnonneg
    (sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))))

/-- Characterization of CPTP Weyl dynamical maps in terms of their probability weights. -/
theorem weylMap_isCPTP_iff (d : ℕ) [NeZero d] (p : ZMod d × ZMod d → ℝ) :
    Matrix.IsCPTP (weylMap d p) ↔ (∀ u, 0 ≤ p u) ∧ ∑ u, p u = 1 := by
  refine ⟨fun h ↦ ⟨(weylMap_isCompletelyPositive_iff d p).mp h.1, ?_⟩,
    fun ⟨hp, hsum⟩ ↦ weylMap_isCPTP d hp hsum⟩
  have htr := h.2 (1 : Matrix (ZMod d) (ZMod d) ℂ)
  rw [weylMap_apply, Matrix.trace_sum] at htr
  have hterm (u : ZMod d × ZMod d) :
      ((p u : ℂ) • (weylOp d u * 1 * (weylOp d u)ᴴ)).trace = (p u : ℂ) * (d : ℂ) := by
    rw [Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm (weylOp d u) (weylOp d u)ᴴ, weylOp_conjTranspose_mul_self,
      Matrix.trace_one, ZMod.card]
  simp_rw [hterm, ← Finset.sum_mul, Matrix.trace_one, ZMod.card] at htr
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  exact Complex.ofReal_injective
    (by simpa [Complex.ofReal_sum] using mul_right_cancel₀ hd (htr.trans (one_mul _).symm))

/-- Injectivity of the parameterization `p ↦ weylMap d p` of Weyl dynamical maps. -/
theorem weylMap_eq_iff (d : ℕ) [NeZero d] (p q : ZMod d × ZMod d → ℝ) :
    weylMap d p = weylMap d q ↔ p = q := by
  refine ⟨fun h ↦ funext fun u ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hq := congrArg
    (fun Φ ↦ star (weylBellState d u) ⬝ᵥ (flatChoi d Φ *ᵥ weylBellState d u)) h
  rw [quadForm_flatChoi_weylMap, quadForm_flatChoi_weylMap] at hq
  have hd2 : (d : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne d))
  exact Complex.ofReal_injective (mul_right_cancel₀ hd2 hq)

end WeylMaps

/-! ### 3. Time-local GKLS master equation and decay rates -/

section WeylGenerator

/-- Time-local Weyl GKLS generator
$\mathcal{L}(\rho) = \sum_{\alpha \in \mathbb{Z}_d \times \mathbb{Z}_d \setminus \{(0, 0)\}}
\gamma_\alpha (U_\alpha \rho U_\alpha^\dagger - \rho)$. -/
noncomputable def weylGenerator (d : ℕ) [NeZero d] (γ : ZMod d × ZMod d → ℝ) :
    Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ) where
  toFun ρ := ∑ α ∈ Finset.univ.erase 0, (γ α : ℂ) • (weylOp d α * ρ * (weylOp d α)ᴴ - ρ)
  map_add' ρ₁ ρ₂ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by
      simp only [Matrix.mul_add, Matrix.add_mul, smul_sub, smul_add]; abel
  map_smul' c ρ := by
    simp only [Matrix.mul_smul, smul_mul, smul_sub, RingHom.id_apply, Finset.smul_sum,
      smul_comm _ c]

/-- Definitional expansion of `weylGenerator`. -/
theorem weylGenerator_def (d : ℕ) [NeZero d] (γ : ZMod d × ZMod d → ℝ) :
    ⇑(weylGenerator d γ) = fun ρ ↦
      ∑ α ∈ Finset.univ.erase 0, (γ α : ℂ) • (weylOp d α * ρ * (weylOp d α)ᴴ - ρ) := rfl

/-- Evaluation of `weylGenerator d γ` on a matrix `ρ`. -/
@[simp, grind =]
theorem weylGenerator_apply (d : ℕ) [NeZero d] (γ : ZMod d × ZMod d → ℝ)
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    weylGenerator d γ ρ =
      ∑ α ∈ Finset.univ.erase 0, (γ α : ℂ) • (weylOp d α * ρ * (weylOp d α)ᴴ - ρ) := rfl

/-- Extension of the sum in `weylGenerator d γ ρ` to all of `ZMod d × ZMod d` (since the
$\alpha = 0$ summand vanishes). -/
theorem weylGenerator_apply_univ (d : ℕ) [NeZero d] (γ : ZMod d × ZMod d → ℝ)
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    weylGenerator d γ ρ =
      ∑ α : ZMod d × ZMod d, (γ α : ℂ) • (weylOp d α * ρ * (weylOp d α)ᴴ - ρ) := by
  rw [weylGenerator_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod d × ZMod d))]
  simp

/-- Representation of `weylGenerator d γ` as a GKLS generator `Matrix.gklsGenerator 0 L` with
vanishing Hamiltonian and jump operators $L_\alpha = \sqrt{\gamma_\alpha}\,U_\alpha$ for
$\alpha \neq 0$. -/
theorem weylGenerator_eq_gklsGenerator (d : ℕ) [NeZero d] {γ : ZMod d × ZMod d → ℝ}
    (hγ : ∀ α ≠ 0, 0 ≤ γ α) :
    weylGenerator d γ = Matrix.gklsGenerator 0
      (fun α : {α : ZMod d × ZMod d // α ≠ 0} ↦ (Real.sqrt (γ α.1) : ℂ) • weylOp d α.1) := by
  ext ρ i j
  rw [weylGenerator_apply, Matrix.gklsGenerator_apply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, sub_self, smul_zero, zero_add]
  have hsub : (∑ α ∈ Finset.univ.erase (0 : ZMod d × ZMod d),
        (γ α : ℂ) • (weylOp d α * ρ * (weylOp d α)ᴴ - ρ)) =
      ∑ α : {α : ZMod d × ZMod d // α ≠ 0},
        (γ α.1 : ℂ) • (weylOp d α.1 * ρ * (weylOp d α.1)ᴴ - ρ) := by
    rw [← Finset.sum_coe_sort (Finset.univ.erase (0 : ZMod d × ZMod d))]
    exact Fintype.sum_equiv (Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ by simp) _ _ fun _ ↦ rfl
  rw [hsub]
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hsq : (Real.sqrt (γ α.1) : ℂ) * (Real.sqrt (γ α.1) : ℂ) = (γ α.1 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hγ α.1 α.2)]
  have hconj : ((Real.sqrt (γ α.1) : ℂ) • weylOp d α.1) * ρ *
      ((Real.sqrt (γ α.1) : ℂ) • weylOp d α.1)ᴴ =
      (γ α.1 : ℂ) • (weylOp d α.1 * ρ * (weylOp d α.1)ᴴ) := by
    rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq, Matrix.mul_assoc]
  have hself : ((Real.sqrt (γ α.1) : ℂ) • weylOp d α.1)ᴴ *
      ((Real.sqrt (γ α.1) : ℂ) • weylOp d α.1) = (γ α.1 : ℂ) • 1 := by
    rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, smul_mul_assoc,
      mul_smul_comm, smul_smul, hsq, weylOp_conjTranspose_mul_self]
  rw [Matrix.mul_assoc ρ, hconj, hself]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_mul, mul_smul_comm,
    Matrix.one_mul, Matrix.mul_one, smul_eq_mul]
  ring

/-- Whenever $\gamma_\alpha \ge 0$ for all $\alpha \neq 0$, `weylGenerator d γ` generates a
quantum dynamical semigroup. -/
theorem isQDSGenerator_weylGenerator (d : ℕ) [NeZero d] {γ : ZMod d × ZMod d → ℝ}
    (hγ : ∀ α ≠ 0, 0 ≤ γ α) :
    Matrix.IsQDSGenerator (weylGenerator d γ) := by
  rw [weylGenerator_eq_gklsGenerator d hγ]
  exact Matrix.isQDSGenerator_gklsGenerator Matrix.isHermitian_zero _

/-- Action of `weylGenerator d γ` on a discrete Weyl operator $U_v$. -/
theorem weylGenerator_apply_weylOp (d : ℕ) [NeZero d] (γ : ZMod d × ZMod d → ℝ)
    (v : ZMod d × ZMod d) :
    weylGenerator d γ (weylOp d v) =
      (∑ α ∈ Finset.univ.erase 0,
        (γ α : ℂ) * (WeylHeisenberg.rootOfUnity (α.2 * v.1 - α.1 * v.2) - 1)) • weylOp d v := by
  rw [weylGenerator_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [weylOp_mul_weylOp_mul_conjTranspose, smul_sub, smul_smul, mul_sub, mul_one, sub_smul]

/-- Eigenvalue $\mu_v = \dot{\lambda}_v / \lambda_v$ of the time-local generator determined by
weights $p$ and their time derivatives $p'$. -/
noncomputable def genEigenvalue (d : ℕ) [NeZero d] (p p' : ZMod d × ZMod d → ℝ)
    (v : ZMod d × ZMod d) : ℂ :=
  weylEigenvalue d p' v / weylEigenvalue d p v

/-- Definitional expansion of `genEigenvalue`. -/
theorem genEigenvalue_def (d : ℕ) [NeZero d] (p p' : ZMod d × ZMod d → ℝ)
    (v : ZMod d × ZMod d) :
    genEigenvalue d p p' v = weylEigenvalue d p' v / weylEigenvalue d p v := rfl

/-- When $\sum_u p'_u = 0$, the identity generator eigenvalue vanishes: $\mu_0 = 0$. -/
theorem genEigenvalue_zero (d : ℕ) [NeZero d] (p : ZMod d × ZMod d → ℝ)
    {p' : ZMod d × ZMod d → ℝ} (hsum' : ∑ u, p' u = 0) :
    genEigenvalue d p p' 0 = 0 := by
  rw [genEigenvalue_def, weylEigenvalue_zero, ← Complex.ofReal_sum, hsum',
    Complex.ofReal_zero, zero_div]

/-- Conjugation symmetry of generator eigenvalues: $\mu_{-v} = \overline{\mu_v}$. -/
theorem genEigenvalue_neg (d : ℕ) [NeZero d] (p p' : ZMod d × ZMod d → ℝ)
    (v : ZMod d × ZMod d) :
    genEigenvalue d p p' (-v) = star (genEigenvalue d p p' v) := by
  simp only [genEigenvalue_def, weylEigenvalue_neg, RCLike.star_def, map_div₀]

/-- Time-local GKLS decay rate
$\gamma_\alpha = \frac{1}{d^2}\sum_{v \in \mathbb{Z}_d \times \mathbb{Z}_d}
\omega^{-\alpha \wedge v} \mu_v$. -/
noncomputable def decayRate (d : ℕ) [NeZero d] (p p' : ZMod d × ZMod d → ℝ)
    (α : ZMod d × ZMod d) : ℝ :=
  (1 / (d : ℝ) ^ 2) *
    (∑ v : ZMod d × ZMod d,
      WeylHeisenberg.rootOfUnity (-(α.2 * v.1 - α.1 * v.2)) * genEigenvalue d p p' v).re

/-- Definitional expansion of `decayRate`. -/
theorem decayRate_def (d : ℕ) [NeZero d] (p p' : ZMod d × ZMod d → ℝ)
    (α : ZMod d × ZMod d) :
    decayRate d p p' α =
      (1 / (d : ℝ) ^ 2) *
        (∑ v : ZMod d × ZMod d,
          WeylHeisenberg.rootOfUnity (-(α.2 * v.1 - α.1 * v.2)) * genEigenvalue d p p' v).re := rfl

private lemma sum_rootOfUnity_symp (d : ℕ) [NeZero d] (w : ZMod d × ZMod d) :
    ∑ v : ZMod d × ZMod d, WeylHeisenberg.rootOfUnity (w.2 * v.1 - w.1 * v.2) =
      if w = 0 then (d : ℂ) ^ 2 else 0 := by
  have h1d (c : ZMod d) :
      ∑ x : ZMod d, WeylHeisenberg.rootOfUnity (c * x) = if c = 0 then (d : ℂ) else 0 := by
    have htr := Matrix.trace_weylHeisenberg (0 : ZMod d) c
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.weylHeisenberg_apply] using htr
  rw [Fintype.sum_prod_type]
  have hfactor : (∑ v₁ : ZMod d, ∑ v₂ : ZMod d,
        WeylHeisenberg.rootOfUnity (w.2 * v₁ - w.1 * v₂)) =
      (∑ v₁ : ZMod d, WeylHeisenberg.rootOfUnity (w.2 * v₁)) *
        (∑ v₂ : ZMod d, WeylHeisenberg.rootOfUnity ((-w.1) * v₂)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
    rw [← WeylHeisenberg.rootOfUnity_add]; congr 1; ring
  rw [hfactor, h1d, h1d]
  by_cases hw : w = 0
  · subst hw; simp [sq]
  · have hnot : ¬(w.2 = 0 ∧ -w.1 = 0) := fun ⟨h2, h1⟩ ↦
      hw (Prod.ext (neg_eq_zero.mp h1) h2)
    by_cases hw2 : w.2 = 0
    · have hw1 : -w.1 ≠ 0 := fun h1 ↦ hnot ⟨hw2, h1⟩
      simp [hw2, hw1, hw]
    · simp [hw2, hw]

/-- Complex coercion of `decayRate d p p' α`, establishing that the symplectic discrete Fourier
sum $\frac{1}{d^2}\sum_v \omega^{-\alpha \wedge v} \mu_v$ has zero imaginary part. -/
theorem ofReal_decayRate (d : ℕ) [NeZero d] (p p' : ZMod d × ZMod d → ℝ)
    (α : ZMod d × ZMod d) :
    (decayRate d p p' α : ℂ) =
      (1 / (d : ℂ) ^ 2) * ∑ v : ZMod d × ZMod d,
        WeylHeisenberg.rootOfUnity (-(α.2 * v.1 - α.1 * v.2)) * genEigenvalue d p p' v := by
  let S : ℂ := ∑ v : ZMod d × ZMod d,
    WeylHeisenberg.rootOfUnity (-(α.2 * v.1 - α.1 * v.2)) * genEigenvalue d p p' v
  have hstar : star S = S := by
    simp only [S, star_sum, star_mul', WeylHeisenberg.rootOfUnity_star, ← genEigenvalue_neg]
    refine (Fintype.sum_equiv (Equiv.neg (ZMod d × ZMod d)) _ _ fun v ↦ ?_).symm
    simp only [Equiv.neg_apply, Prod.fst_neg, Prod.snd_neg]
    congr 2
    · ring
    · exact (neg_neg v).symm
  have hre : ((S.re : ℝ) : ℂ) = S :=
    Complex.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hstar)
  rw [decayRate_def, Complex.ofReal_mul, hre]
  push_cast
  rfl

private lemma symp_fourier_sum (d : ℕ) [NeZero d] (f : ZMod d × ZMod d → ℂ)
    (v : ZMod d × ZMod d) :
    (∑ α : ZMod d × ZMod d,
      (1 / (d : ℂ) ^ 2) * (∑ w : ZMod d × ZMod d,
        WeylHeisenberg.rootOfUnity (-(α.2 * w.1 - α.1 * w.2)) * f w) *
      WeylHeisenberg.rootOfUnity (α.2 * v.1 - α.1 * v.2)) = f v := by
  have hd2 : (d : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne d))
  have hcomm : (∑ α : ZMod d × ZMod d, ∑ w : ZMod d × ZMod d,
        f w * WeylHeisenberg.rootOfUnity ((w - v).2 * α.1 - (w - v).1 * α.2)) =
      ∑ w : ZMod d × ZMod d, ∑ α : ZMod d × ZMod d,
        f w * WeylHeisenberg.rootOfUnity ((w - v).2 * α.1 - (w - v).1 * α.2) :=
    Finset.sum_comm
  calc (∑ α : ZMod d × ZMod d,
          (1 / (d : ℂ) ^ 2) * (∑ w : ZMod d × ZMod d,
            WeylHeisenberg.rootOfUnity (-(α.2 * w.1 - α.1 * w.2)) * f w) *
          WeylHeisenberg.rootOfUnity (α.2 * v.1 - α.1 * v.2))
      = (1 / (d : ℂ) ^ 2) * ∑ α : ZMod d × ZMod d, ∑ w : ZMod d × ZMod d,
          f w * WeylHeisenberg.rootOfUnity ((w - v).2 * α.1 - (w - v).1 * α.2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hexp : -(α.2 * w.1 - α.1 * w.2) + (α.2 * v.1 - α.1 * v.2) =
            (w - v).2 * α.1 - (w - v).1 * α.2 := by
          simp only [Prod.fst_sub, Prod.snd_sub]; ring
        rw [mul_comm _ (f w), mul_assoc, ← WeylHeisenberg.rootOfUnity_add, hexp]
    _ = (1 / (d : ℂ) ^ 2) * ∑ w : ZMod d × ZMod d, ∑ α : ZMod d × ZMod d,
          f w * WeylHeisenberg.rootOfUnity ((w - v).2 * α.1 - (w - v).1 * α.2) := by
        rw [hcomm]
    _ = (1 / (d : ℂ) ^ 2) * ∑ w : ZMod d × ZMod d, f w *
          ∑ α : ZMod d × ZMod d,
            WeylHeisenberg.rootOfUnity ((w - v).2 * α.1 - (w - v).1 * α.2) := by
        congr 1
        exact Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
    _ = f v := by
        simp_rw [sum_rootOfUnity_symp]
        rw [Finset.sum_eq_single v]
        · simp only [sub_self, ↓reduceIte]
          rw [mul_left_comm, one_div, inv_mul_cancel₀ hd2, mul_one]
        · intro w _ hw; simp [sub_eq_zero, hw]
        · intro h; exact (h (Finset.mem_univ _)).elim

/-- Applying `weylGenerator d (decayRate d p p')` to `weylOp d v` recovers `genEigenvalue d p p' v`
whenever $\sum_u p'_u = 0$. -/
theorem weylGenerator_decayRate_apply_weylOp (d : ℕ) [NeZero d]
    (p : ZMod d × ZMod d → ℝ) {p' : ZMod d × ZMod d → ℝ} (hsum' : ∑ u, p' u = 0)
    (v : ZMod d × ZMod d) :
    weylGenerator d (decayRate d p p') (weylOp d v) =
      genEigenvalue d p p' v • weylOp d v := by
  have hsum_univ : (∑ α ∈ Finset.univ.erase (0 : ZMod d × ZMod d),
        (decayRate d p p' α : ℂ) *
          (WeylHeisenberg.rootOfUnity (α.2 * v.1 - α.1 * v.2) - 1)) =
      ∑ α : ZMod d × ZMod d,
        (decayRate d p p' α : ℂ) *
          (WeylHeisenberg.rootOfUnity (α.2 * v.1 - α.1 * v.2) - 1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod d × ZMod d))]
    simp
  rw [weylGenerator_apply_weylOp, hsum_univ]
  congr 1
  simp_rw [ofReal_decayRate, mul_sub, mul_one, Finset.sum_sub_distrib]
  have h1 := symp_fourier_sum d (genEigenvalue d p p') v
  have h2 := symp_fourier_sum d (genEigenvalue d p p') 0
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, sub_self,
    WeylHeisenberg.rootOfUnity_zero, mul_one] at h2
  rw [h1, h2, genEigenvalue_zero d p hsum', sub_zero]

private lemma hasDerivAt_sum_finset {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) {f : ι → ℝ → F} {f' : ι → F} {t : ℝ}
    (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t :=
  (HasDerivAt.sum (u := s) h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (Finset.sum_apply x s f).symm)

private lemma hasDerivAt_weylEigenvalue (d : ℕ) [NeZero d]
    {p : ℝ → ZMod d × ZMod d → ℝ} {p' : ZMod d × ZMod d → ℝ} {t : ℝ}
    (hp : ∀ u, HasDerivAt (fun s ↦ p s u) (p' u) t) (v : ZMod d × ZMod d) :
    HasDerivAt (fun s ↦ weylEigenvalue d (p s) v) (weylEigenvalue d p' v) t := by
  change HasDerivAt
    (fun s ↦ ∑ u : ZMod d × ZMod d,
      WeylHeisenberg.rootOfUnity (u.2 * v.1 - u.1 * v.2) * (p s u : ℂ))
    (∑ u : ZMod d × ZMod d,
      WeylHeisenberg.rootOfUnity (u.2 * v.1 - u.1 * v.2) * (p' u : ℂ)) t
  refine hasDerivAt_sum_finset Finset.univ fun u _ ↦ ?_
  have hc : HasDerivAt (fun s : ℝ ↦ (p s u : ℂ)) (p' u : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hp u)
  exact hc.const_mul (WeylHeisenberg.rootOfUnity (u.2 * v.1 - u.1 * v.2))

section FrobeniusDeriv
open scoped Matrix.Norms.Frobenius

/-- Time-local master equation $\frac{\mathrm{d}}{\mathrm{d}s}\big|_{s=t}\mathcal{E}(s)(\rho) =
\mathcal{L}(t)(\mathcal{E}(t)(\rho))$ for an invertible differentiable Weyl map family. -/
theorem hasDerivAt_weylMap_eq_weylGenerator (d : ℕ) [NeZero d]
    {p : ℝ → ZMod d × ZMod d → ℝ} {p' : ZMod d × ZMod d → ℝ} {t : ℝ}
    (hp : ∀ u, HasDerivAt (fun s ↦ p s u) (p' u) t)
    (hsum' : ∑ u, p' u = 0)
    (hinv : ∀ v, weylEigenvalue d (p t) v ≠ 0)
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    HasDerivAt (fun s ↦ weylMap d (p s) ρ)
      (weylGenerator d (decayRate d (p t) p') (weylMap d (p t) ρ)) t := by
  let c : ZMod d × ZMod d → ℂ := fun v ↦ (weylOpBasis d).repr ρ v
  have hρ : ρ = ∑ v : ZMod d × ZMod d, c v • weylOp d v := by
    conv_lhs => rw [← (weylOpBasis d).sum_repr ρ]
    simp [c]
  have hfun (s : ℝ) : weylMap d (p s) ρ =
      ∑ v : ZMod d × ZMod d, (c v * weylEigenvalue d (p s) v) • weylOp d v := by
    conv_lhs => rw [hρ]
    simp only [map_sum, map_smul, weylMap_apply_weylOp, smul_smul]
  have hrhs : weylGenerator d (decayRate d (p t) p') (weylMap d (p t) ρ) =
      ∑ v : ZMod d × ZMod d, (c v * weylEigenvalue d p' v) • weylOp d v := by
    conv_lhs => rw [hρ]
    simp only [map_sum, map_smul, weylMap_apply_weylOp,
      weylGenerator_decayRate_apply_weylOp d _ hsum', smul_smul, genEigenvalue_def]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [mul_assoc, mul_comm (weylEigenvalue d (p t) v), div_mul_cancel₀ _ (hinv v)]
  rw [funext hfun, hrhs]
  refine hasDerivAt_sum_finset Finset.univ fun v _ ↦ ?_
  let smulOp : ℂ →L[ℂ] Matrix (ZMod d) (ZMod d) ℂ :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (weylOp d v)
  exact (smulOp.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_weylEigenvalue d hp v).const_mul (c v))

end FrobeniusDeriv

/-- Variant of `hasDerivAt_weylMap_eq_weylGenerator` assuming global normalization
$\sum_u p_u(s) = 1$ for all $s \in \mathbb{R}$. -/
theorem hasDerivAt_weylMap_eq_weylGenerator_of_sum_eq_one (d : ℕ) [NeZero d]
    {p : ℝ → ZMod d × ZMod d → ℝ} {p' : ZMod d × ZMod d → ℝ} {t : ℝ}
    (hp : ∀ u, HasDerivAt (fun s ↦ p s u) (p' u) t)
    (hsum : ∀ s, ∑ u, p s u = 1)
    (hinv : ∀ v, weylEigenvalue d (p t) v ≠ 0)
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    HasDerivAt (fun s ↦ weylMap d (p s) ρ)
      (weylGenerator d (decayRate d (p t) p') (weylMap d (p t) ρ)) t := by
  have hd_sum : HasDerivAt (fun s ↦ ∑ u, p s u) (∑ u, p' u) t :=
    hasDerivAt_sum_finset Finset.univ fun u _ ↦ hp u
  have hd_const : HasDerivAt (fun s ↦ ∑ u, p s u) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hsum)
  exact hasDerivAt_weylMap_eq_weylGenerator d hp (hd_sum.unique hd_const) hinv ρ

end WeylGenerator

/-! ### 4. Dynamical regimes and CP-divisibility equivalence -/

section DynamicalRegimes

/-- A family of superoperators $\{\mathcal{E}(t)\}_{t \ge 0}$ is CP-divisible if for every
$0 \le s \le t$ there exists a CPTP map $\Phi$ with $\mathcal{E}(t) = \Phi \circ \mathcal{E}(s)$. -/
def IsCPDivisible {n : Type*} [Fintype n] (ℰ : ℝ → Module.End ℂ (Matrix n n ℂ)) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    ∃ Φ : Module.End ℂ (Matrix n n ℂ), Matrix.IsCPTP Φ ∧ ℰ t = Φ ∘ₗ ℰ s

/-- Characterization of `IsCPDivisible`. -/
theorem isCPDivisible_iff {n : Type*} [Fintype n] (ℰ : ℝ → Module.End ℂ (Matrix n n ℂ)) :
    IsCPDivisible ℰ ↔ ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      ∃ Φ : Module.End ℂ (Matrix n n ℂ), Matrix.IsCPTP Φ ∧ ℰ t = Φ ∘ₗ ℰ s := Iff.rfl

/-- A family of superoperators $\{\mathcal{E}(t)\}_{t \ge 0}$ forms a one-parameter quantum
semigroup if $\mathcal{E}(0) = \mathrm{id}$ and $\mathcal{E}(s + t) = \mathcal{E}(s)\mathcal{E}(t)$
for all $s, t \ge 0$. -/
def IsQuantumSemigroup {n : Type*} (ℰ : ℝ → Module.End ℂ (Matrix n n ℂ)) : Prop :=
  ℰ 0 = LinearMap.id ∧ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ℰ (s + t) = ℰ s ∘ₗ ℰ t

/-- Characterization of `IsQuantumSemigroup`. -/
theorem isQuantumSemigroup_iff {n : Type*} (ℰ : ℝ → Module.End ℂ (Matrix n n ℂ)) :
    IsQuantumSemigroup ℰ ↔
      ℰ 0 = LinearMap.id ∧ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ℰ (s + t) = ℰ s ∘ₗ ℰ t := Iff.rfl

/-- A family of superoperators $\{\mathcal{E}(t)\}_{t \ge 0}$ is a Markovian semigroup if it is a
one-parameter quantum semigroup of CPTP maps. -/
def IsMarkovianSemigroup {n : Type*} [Fintype n] (ℰ : ℝ → Module.End ℂ (Matrix n n ℂ)) : Prop :=
  IsQuantumSemigroup ℰ ∧ ∀ t : ℝ, 0 ≤ t → Matrix.IsCPTP (ℰ t)

/-- Characterization of `IsMarkovianSemigroup`. -/
theorem isMarkovianSemigroup_iff {n : Type*} [Fintype n] (ℰ : ℝ → Module.End ℂ (Matrix n n ℂ)) :
    IsMarkovianSemigroup ℰ ↔ IsQuantumSemigroup ℰ ∧ ∀ t : ℝ, 0 ≤ t → Matrix.IsCPTP (ℰ t) :=
  Iff.rfl

/-- Every Markovian semigroup is a quantum semigroup. -/
theorem IsMarkovianSemigroup.isQuantumSemigroup {n : Type*} [Fintype n]
    {ℰ : ℝ → Module.End ℂ (Matrix n n ℂ)} (h : IsMarkovianSemigroup ℰ) :
    IsQuantumSemigroup ℰ := h.1

/-- Every Markovian semigroup is CP-divisible. -/
theorem IsMarkovianSemigroup.isCPDivisible {n : Type*} [Fintype n]
    {ℰ : ℝ → Module.End ℂ (Matrix n n ℂ)} (h : IsMarkovianSemigroup ℰ) :
    IsCPDivisible ℰ := fun s t hs hst ↦
  ⟨ℰ (t - s), h.2 (t - s) (sub_nonneg.mpr hst), by
    rw [← h.1.2 (t - s) s (sub_nonneg.mpr hst) hs, sub_add_cancel]⟩

/-- The superoperator exponential $t \mapsto \exp(t\mathcal{L})$ of any QDS generator is a
Markovian semigroup. -/
theorem isMarkovianSemigroup_superopExp {n : Type*} [Fintype n]
    {ℒ : Module.End ℂ (Matrix n n ℂ)} (hℒ : Matrix.IsQDSGenerator ℒ) :
    IsMarkovianSemigroup (fun t ↦ Matrix.superopExp t ℒ) :=
  ⟨⟨Matrix.superopExp_zero ℒ, fun s t _ _ ↦ Matrix.superopExp_add s t ℒ⟩, hℒ⟩

/-- A Weyl dynamical map family with weight trajectories $p(t)$ is Weyl-Markovian if all nonzero
GKLS decay rates $\gamma_\alpha(t)$ are nonnegative for all $t \ge 0$. -/
def IsWeylMarkovian (d : ℕ) [NeZero d] (p : ℝ → ZMod d × ZMod d → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ α : ZMod d × ZMod d, α ≠ 0 →
    0 ≤ decayRate d (p t) (fun u ↦ deriv (fun s ↦ p s u) t) α

/-- Characterization of `IsWeylMarkovian`. -/
theorem isWeylMarkovian_iff (d : ℕ) [NeZero d] (p : ℝ → ZMod d × ZMod d → ℝ) :
    IsWeylMarkovian d p ↔ ∀ t : ℝ, 0 ≤ t → ∀ α : ZMod d × ZMod d, α ≠ 0 →
      0 ≤ decayRate d (p t) (fun u ↦ deriv (fun s ↦ p s u) t) α := Iff.rfl

/-- A Weyl dynamical map family with weight trajectories $p(t)$ is Weyl-non-Markovian if at least
one nonzero decay channel $\alpha \neq 0$ has $\gamma_\alpha(t) < 0$ at some $t > 0$. -/
def IsWeylNonMarkovian (d : ℕ) [NeZero d] (p : ℝ → ZMod d × ZMod d → ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∃ α : ZMod d × ZMod d, α ≠ 0 ∧
    decayRate d (p t) (fun u ↦ deriv (fun s ↦ p s u) t) α < 0

/-- Characterization of `IsWeylNonMarkovian`. -/
theorem isWeylNonMarkovian_iff (d : ℕ) [NeZero d] (p : ℝ → ZMod d × ZMod d → ℝ) :
    IsWeylNonMarkovian d p ↔ ∃ t : ℝ, 0 < t ∧ ∃ α : ZMod d × ZMod d, α ≠ 0 ∧
      decayRate d (p t) (fun u ↦ deriv (fun s ↦ p s u) t) α < 0 := Iff.rfl

/-- A Weyl dynamical map family with weight trajectories $p(t)$ is Weyl-eternally-non-Markovian
if some nonzero decay channel $\alpha \neq 0$ satisfies $\gamma_\alpha(0) = 0$ and
$\gamma_\alpha(t) < 0$ for all $t > 0$. -/
def IsWeylEternallyNonMarkovian (d : ℕ) [NeZero d] (p : ℝ → ZMod d × ZMod d → ℝ) : Prop :=
  ∃ α : ZMod d × ZMod d, α ≠ 0 ∧
    decayRate d (p 0) (fun u ↦ deriv (fun s ↦ p s u) 0) α = 0 ∧
    ∀ t : ℝ, 0 < t → decayRate d (p t) (fun u ↦ deriv (fun s ↦ p s u) t) α < 0

/-- Characterization of `IsWeylEternallyNonMarkovian`. -/
theorem isWeylEternallyNonMarkovian_iff (d : ℕ) [NeZero d] (p : ℝ → ZMod d × ZMod d → ℝ) :
    IsWeylEternallyNonMarkovian d p ↔ ∃ α : ZMod d × ZMod d, α ≠ 0 ∧
      decayRate d (p 0) (fun u ↦ deriv (fun s ↦ p s u) 0) α = 0 ∧
      ∀ t : ℝ, 0 < t → decayRate d (p t) (fun u ↦ deriv (fun s ↦ p s u) t) α < 0 := Iff.rfl

/-- Characterization of `IsWeylMarkovian` using explicit derivatives `p'`. -/
theorem isWeylMarkovian_iff_of_hasDerivAt (d : ℕ) [NeZero d]
    {p p' : ℝ → ZMod d × ZMod d → ℝ}
    (hp : ∀ t : ℝ, 0 ≤ t → ∀ u, HasDerivAt (fun s ↦ p s u) (p' t u) t) :
    IsWeylMarkovian d p ↔
      ∀ t : ℝ, 0 ≤ t → ∀ α : ZMod d × ZMod d, α ≠ 0 → 0 ≤ decayRate d (p t) (p' t) α := by
  have heq (t : ℝ) (ht : 0 ≤ t) : (fun u ↦ deriv (fun s ↦ p s u) t) = p' t :=
    funext fun u ↦ (hp t ht u).deriv
  exact ⟨fun h t ht α hα ↦ heq t ht ▸ h t ht α hα,
    fun h t ht α hα ↦ (heq t ht).symm ▸ h t ht α hα⟩

/-- Characterization of `IsWeylNonMarkovian` using explicit derivatives `p'`. -/
theorem isWeylNonMarkovian_iff_of_hasDerivAt (d : ℕ) [NeZero d]
    {p p' : ℝ → ZMod d × ZMod d → ℝ}
    (hp : ∀ t : ℝ, 0 < t → ∀ u, HasDerivAt (fun s ↦ p s u) (p' t u) t) :
    IsWeylNonMarkovian d p ↔
      ∃ t : ℝ, 0 < t ∧ ∃ α : ZMod d × ZMod d, α ≠ 0 ∧ decayRate d (p t) (p' t) α < 0 := by
  have heq (t : ℝ) (ht : 0 < t) : (fun u ↦ deriv (fun s ↦ p s u) t) = p' t :=
    funext fun u ↦ (hp t ht u).deriv
  exact ⟨fun ⟨t, ht, α, hα, hneg⟩ ↦ ⟨t, ht, α, hα, heq t ht ▸ hneg⟩,
    fun ⟨t, ht, α, hα, hneg⟩ ↦ ⟨t, ht, α, hα, (heq t ht).symm ▸ hneg⟩⟩

/-- Characterization of `IsWeylEternallyNonMarkovian` using explicit derivatives `p'`. -/
theorem isWeylEternallyNonMarkovian_iff_of_hasDerivAt (d : ℕ) [NeZero d]
    {p p' : ℝ → ZMod d × ZMod d → ℝ}
    (hp : ∀ t : ℝ, 0 ≤ t → ∀ u, HasDerivAt (fun s ↦ p s u) (p' t u) t) :
    IsWeylEternallyNonMarkovian d p ↔
      ∃ α : ZMod d × ZMod d, α ≠ 0 ∧ decayRate d (p 0) (p' 0) α = 0 ∧
        ∀ t : ℝ, 0 < t → decayRate d (p t) (p' t) α < 0 := by
  have heq (t : ℝ) (ht : 0 ≤ t) : (fun u ↦ deriv (fun s ↦ p s u) t) = p' t :=
    funext fun u ↦ (hp t ht u).deriv
  exact ⟨fun ⟨α, hα, h0, hneg⟩ ↦ ⟨α, hα, heq 0 le_rfl ▸ h0, fun t ht ↦ heq t ht.le ▸ hneg t ht⟩,
    fun ⟨α, hα, h0, hneg⟩ ↦ ⟨α, hα, (heq 0 le_rfl).symm ▸ h0,
      fun t ht ↦ (heq t ht.le).symm ▸ hneg t ht⟩⟩

/-- Eternal non-Markovianity implies non-Markovianity. -/
theorem IsWeylEternallyNonMarkovian.isWeylNonMarkovian {d : ℕ} [NeZero d]
    {p : ℝ → ZMod d × ZMod d → ℝ} (h : IsWeylEternallyNonMarkovian d p) :
    IsWeylNonMarkovian d p := by
  obtain ⟨α, hα, _, hneg⟩ := h
  exact ⟨1, zero_lt_one, α, hα, hneg 1 zero_lt_one⟩

/-- Non-Markovianity implies the negation of Markovianity. -/
theorem IsWeylNonMarkovian.not_isWeylMarkovian {d : ℕ} [NeZero d]
    {p : ℝ → ZMod d × ZMod d → ℝ} (h : IsWeylNonMarkovian d p) :
    ¬ IsWeylMarkovian d p := by
  obtain ⟨t, ht, α, hα, hneg⟩ := h
  intro hm
  linarith [hm t ht.le α hα]

private lemma tendsto_sum_finset {α β M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset α) {f : α → β → M} {g : α → M} {l : Filter β}
    (h : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun b ↦ ∑ i ∈ s, f i b) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_inv_nat_add_one_nhdsWithin :
    Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) Filter.atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop),
     Filter.Eventually.of_forall fun _ ↦
       Set.mem_compl_singleton_iff.mpr (inv_ne_zero (by positivity))⟩

private lemma eq_zero_of_hasDerivAt_zero_of_eq_on_nonneg {f : ℝ → ℝ} {f' : ℝ}
    (hd : HasDerivAt f f' 0) (hconst : ∀ t : ℝ, 0 ≤ t → f t = f 0) : f' = 0 := by
  refine tendsto_nhds_unique (hd.tendsto_slope_zero.comp tendsto_inv_nat_add_one_nhdsWithin)
    (tendsto_const_nhds.congr fun m ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [zero_add, hconst (((m : ℝ) + 1)⁻¹) (by positivity), sub_self, smul_zero]

private lemma sum_deriv_eq_zero_of_sum_eq_one_nonneg (d : ℕ) [NeZero d]
    {p : ℝ → ZMod d × ZMod d → ℝ}
    (hdiff : ∀ u, Differentiable ℝ (fun t ↦ p t u))
    (hsum : ∀ t : ℝ, 0 ≤ t → ∑ u, p t u = 1) {s : ℝ} (hs : 0 ≤ s) :
    ∑ u, deriv (fun r ↦ p r u) s = 0 := by
  have hd_u (u : ZMod d × ZMod d) :
      HasDerivAt (fun x : ℝ ↦ p (s + x) u) (deriv (fun r ↦ p r u) s) 0 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ p y u) (deriv (fun r ↦ p r u) s) (s + 0) := by
      rw [add_zero]; exact ((hdiff u) s).hasDerivAt
    convert h1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add s) using 1
    · ext x; simp
    · simp
  have hd_sum : HasDerivAt (fun x : ℝ ↦ ∑ u, p (s + x) u) (∑ u, deriv (fun r ↦ p r u) s) 0 :=
    hasDerivAt_sum_finset Finset.univ fun u _ ↦ hd_u u
  refine eq_zero_of_hasDerivAt_zero_of_eq_on_nonneg hd_sum fun x hx ↦ ?_
  rw [add_zero, hsum (s + x) (add_nonneg hs hx), hsum s hs]

private lemma quadForm_flatChoi_id (d : ℕ) [NeZero d] {u : ZMod d × ZMod d} (hu : u ≠ 0) :
    star (weylBellState d u) ⬝ᵥ (flatChoi d LinearMap.id *ᵥ weylBellState d u) = 0 := by
  have hid : (LinearMap.id : Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ)) = conjEnd 1 := by
    ext ρ i j; simp [conjEnd]
  rw [hid, quadForm_flatChoi_conj, Matrix.conjTranspose_one, Matrix.one_mul, trace_weylOp]
  simp [hu]

private lemma quadForm_flatChoi_weylGenerator (d : ℕ) [NeZero d]
    (γ : ZMod d × ZMod d → ℝ) {u : ZMod d × ZMod d} (hu : u ≠ 0) :
    star (weylBellState d u) ⬝ᵥ (flatChoi d (weylGenerator d γ) *ᵥ weylBellState d u) =
      (γ u : ℂ) * (d : ℂ) ^ 2 := by
  have heq : weylGenerator d γ = ∑ α ∈ Finset.univ.erase (0 : ZMod d × ZMod d),
      (γ α : ℂ) • (conjEnd (weylOp d α) - LinearMap.id) := by
    ext ρ i j; simp [weylGenerator_apply, conjEnd, Matrix.sum_apply]
  have hsub (α : ZMod d × ZMod d) :
      star (weylBellState d u) ⬝ᵥ
        (flatChoi d (conjEnd (weylOp d α) - LinearMap.id) *ᵥ weylBellState d u) =
      (star (weylBellState d u) ⬝ᵥ
        (flatChoi d (conjEnd (weylOp d α)) *ᵥ weylBellState d u)) -
      (star (weylBellState d u) ⬝ᵥ (flatChoi d LinearMap.id *ᵥ weylBellState d u)) := by
    have hm : flatChoi d (conjEnd (weylOp d α) - LinearMap.id) =
        flatChoi d (conjEnd (weylOp d α)) - flatChoi d LinearMap.id := by ext x y; simp [flatChoi]
    rw [hm, Matrix.sub_mulVec, dotProduct_sub]
  rw [heq, quadForm_flatChoi_linear]
  simp_rw [hsub, quadForm_flatChoi_conj, quadForm_flatChoi_id d hu, sub_zero,
    trace_conjTranspose_weylOp_mul]
  rw [Finset.sum_eq_single u]
  · simp [sq]
  · intro α _ hα; simp [hα.symm]
  · intro h; exact (h (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩)).elim

private lemma flatChoi_smul_sub (d : ℕ) (r : ℝ)
    (Φ Ψ : Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ)) :
    flatChoi d (r • (Φ - Ψ)) = (r : ℂ) • (flatChoi d Φ - flatChoi d Ψ) := by
  ext x y; simp [flatChoi, Complex.real_smul]

private lemma quadForm_flatChoi_tendsto (d : ℕ) [NeZero d] (u : ZMod d × ZMod d)
    {Φs : ℕ → Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ)}
    {Φ : Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ)}
    (htend : ∀ ρ : Matrix (ZMod d) (ZMod d) ℂ,
      Filter.Tendsto (fun m ↦ Φs m ρ) Filter.atTop (nhds (Φ ρ))) :
    Filter.Tendsto
      (fun m ↦ (star (weylBellState d u) ⬝ᵥ
        (flatChoi d (Φs m) *ᵥ weylBellState d u)).re)
      Filter.atTop
      (nhds (star (weylBellState d u) ⬝ᵥ
        (flatChoi d Φ *ᵥ weylBellState d u)).re) := by
  have hexpr (Ψ : Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ)) :
      (star (weylBellState d u) ⬝ᵥ (flatChoi d Ψ *ᵥ weylBellState d u)).re =
        ∑ x : ZMod d × ZMod d, ∑ y : ZMod d × ZMod d,
          (star (weylBellState d u y) * Ψ (Matrix.single y.1 x.1 (1 : ℂ)) y.2 x.2 *
            weylBellState d u x).re := by
    simp only [dot_mulVec_eq_sum_sum, flatChoi, Matrix.of_apply, Complex.re_sum, Pi.star_apply]
  simp_rw [hexpr]
  refine tendsto_sum_finset Finset.univ fun x _ ↦
    tendsto_sum_finset Finset.univ fun y _ ↦ ?_
  have hentry : Filter.Tendsto (fun m ↦ Φs m (Matrix.single y.1 x.1 (1 : ℂ)) y.2 x.2) Filter.atTop
      (nhds (Φ (Matrix.single y.1 x.1 (1 : ℂ)) y.2 x.2)) :=
    ((continuous_id.matrix_elem y.2 x.2).tendsto _).comp (htend (Matrix.single y.1 x.1 (1 : ℂ)))
  exact Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds.mul hentry).mul tendsto_const_nhds)

private noncomputable def weylInvEnd (d : ℕ) [NeZero d] (p : ZMod d × ZMod d → ℝ) :
    Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ) :=
  (weylOpBasis d).constr ℂ fun v ↦ (weylEigenvalue d p v)⁻¹ • weylOp d v

private lemma weylMap_comp_weylInvEnd (d : ℕ) [NeZero d] {p : ZMod d × ZMod d → ℝ}
    (hinv : ∀ v, weylEigenvalue d p v ≠ 0) :
    (weylMap d p).comp (weylInvEnd d p) = LinearMap.id := by
  apply (weylOpBasis d).ext
  intro v
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  dsimp only [weylInvEnd]
  rw [Module.Basis.constr_basis, map_smul, weylOpBasis_apply, weylMap_apply_weylOp,
    smul_smul, inv_mul_cancel₀ (hinv v), one_smul]

private lemma weylInvEnd_isTracePreserving (d : ℕ) [NeZero d] {p : ZMod d × ZMod d → ℝ}
    (hsum : ∑ u, p u = 1) :
    Matrix.IsTracePreserving (weylInvEnd d p) := fun ρ ↦ by
  have hρ : ρ = ∑ v : ZMod d × ZMod d, (weylOpBasis d).repr ρ v • weylOp d v := by
    conv_lhs => rw [← (weylOpBasis d).sum_repr ρ]
    simp
  conv_lhs => rw [hρ]
  conv_rhs => rw [hρ]
  simp only [map_sum, map_smul, weylInvEnd, ← weylOpBasis_apply, Module.Basis.constr_basis,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v = 0
  · subst hv; rw [weylEigenvalue_zero_of_sum_eq_one d hsum]; simp
  · simp [trace_weylOp, hv]

private lemma riemannSum_tendsto_intervalIntegral {s t : ℝ} (hst : s < t) {f : ℝ → ℂ}
    (hcont : ContinuousOn f (Set.Icc s t)) :
    Filter.Tendsto
      (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
        (((t - s) / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          f (s + (k : ℝ) * ((t - s) / ((m + 1 : ℕ) : ℝ))))
      Filter.atTop
      (nhds (∫ u in s..t, f u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hts : 0 < t - s := sub_pos.mpr hst
  let ε' : ℝ := ε / (2 * (t - s))
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) ε' hε'
  obtain ⟨M, hM⟩ := exists_nat_gt ((t - s) / δ)
  refine ⟨M, fun m hm ↦ ?_⟩
  let h : ℝ := (t - s) / ((m + 1 : ℕ) : ℝ)
  have hN_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hh_pos : 0 < h := div_pos hts hN_pos
  have hh_lt : h < δ := by
    have hMN : (M : ℝ) < ((m + 1 : ℕ) : ℝ) := by
      have : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      push_cast; linarith
    exact (div_lt_iff₀ hN_pos).mpr
      (by linarith [(div_lt_iff₀ hδ).mp (hM.trans hMN), mul_comm ((m + 1 : ℕ) : ℝ) δ])
  let a : ℕ → ℝ := fun k ↦ s + (k : ℝ) * h
  have ha_mem (k : ℕ) (hk : k ≤ m + 1) : a k ∈ Set.Icc s t := by
    refine ⟨by dsimp [a]; nlinarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
    dsimp [a, h]
    have hdiv : (k : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
    calc s + (k : ℝ) * ((t - s) / ((m + 1 : ℕ) : ℝ))
        = s + ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) * (t - s) := by ring
      _ ≤ s + 1 * (t - s) := by nlinarith
      _ = t := by ring
  have ha_sub (k : ℕ) : a (k + 1) - a k = h := by dsimp [a]; push_cast; ring
  have ha0 : a 0 = s := by simp [a]
  have haN : a (m + 1) = t := by dsimp [a, h]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring
  have hint_sub (k : ℕ) (hk : k < m + 1) :
      IntervalIntegrable f MeasureTheory.volume (a k) (a (k + 1)) := by
    refine (hcont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le (by linarith [ha_sub k])]
    exact Set.Icc_subset_Icc (ha_mem k hk.le).1 (ha_mem (k + 1) (Nat.succ_le_of_lt hk)).2
  have hsplit : (∫ u in s..t, f u) =
      ∑ k ∈ Finset.range (m + 1), ∫ u in a k..a (k + 1), f u := by
    rw [← ha0, ← haN]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ hint_sub k hk).symm
  have hterm_le (k : ℕ) (hk : k < m + 1) :
      ‖(h : ℂ) * f (a k) - ∫ u in a k..a (k + 1), f u‖ ≤ ε' * h := by
    have hconst_int : (h : ℂ) * f (a k) = ∫ u in a k..a (k + 1), f (a k) := by
      rw [intervalIntegral.integral_const, ha_sub k, Complex.real_smul]
    rw [hconst_int, ← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub k hk)]
    have hbound : ∀ u ∈ Set.uIcc (a k) (a (k + 1)), ‖f (a k) - f u‖ ≤ ε' := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith [ha_sub k])] at hu
      have hdist : dist (a k) u < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.1), neg_sub]; linarith [hu.2, ha_sub k]
      rw [← dist_eq_norm]
      exact (hδ_prop (a k) (ha_mem k hk.le) u
        ⟨(ha_mem k hk.le).1.trans hu.1, hu.2.trans (ha_mem (k + 1) (Nat.succ_le_of_lt hk)).2⟩
        hdist).le
    calc ‖∫ u in a k..a (k + 1), (f (a k) - f u)‖
        ≤ ε' * |a (k + 1) - a k| :=
          intervalIntegral.norm_integral_le_of_norm_le_const
            fun u hu ↦ hbound u (Set.uIoc_subset_uIcc hu)
      _ = ε' * h := by rw [ha_sub k, abs_of_pos hh_pos]
  rw [dist_eq_norm, hsplit, ← Finset.sum_sub_distrib]
  calc ‖∑ k ∈ Finset.range (m + 1), ((h : ℂ) * f (a k) - ∫ u in a k..a (k + 1), f u)‖
      ≤ ∑ k ∈ Finset.range (m + 1), ‖(h : ℂ) * f (a k) - ∫ u in a k..a (k + 1), f u‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (m + 1), ε' * h :=
        Finset.sum_le_sum fun k hk ↦ hterm_le k (Finset.mem_range.mp hk)
    _ = ((m + 1 : ℕ) : ℝ) * (ε' * h) := by simp
    _ = ε' * (t - s) := by dsimp [h]; rw [mul_left_comm, mul_div_cancel₀ _ hN_pos.ne']
    _ = ε / 2 := by dsimp [ε']; field_simp [hts.ne']
    _ < ε := half_lt_self hε

private lemma continuous_weylEigenvalue_of_contDiff (d : ℕ) [NeZero d]
    {p : ℝ → ZMod d × ZMod d → ℝ} (hc1 : ∀ u, ContDiff ℝ 1 (fun t ↦ p t u))
    (v : ZMod d × ZMod d) :
    Continuous (fun r ↦ weylEigenvalue d (p r) v) := by
  simp only [weylEigenvalue_def]
  have h1 : ∀ u : ZMod d × ZMod d, Continuous (fun r ↦ (p r u : ℂ)) :=
    fun u ↦ Complex.continuous_ofReal.comp (hc1 u).continuous
  fun_prop

private lemma continuousOn_genEigenvalue (d : ℕ) [NeZero d]
    {p : ℝ → ZMod d × ZMod d → ℝ} (hc1 : ∀ u, ContDiff ℝ 1 (fun t ↦ p t u))
    (v : ZMod d × ZMod d) :
    ContinuousOn (fun r ↦ genEigenvalue d (p r) (fun w ↦ deriv (fun x ↦ p x w) r) v)
      {r : ℝ | weylEigenvalue d (p r) v ≠ 0} := by
  have h2 : Continuous (fun r ↦ weylEigenvalue d (fun w ↦ deriv (fun x ↦ p x w) r) v) := by
    simp only [weylEigenvalue_def]
    have h1 : ∀ u : ZMod d × ZMod d,
        Continuous (fun r ↦ (Complex.ofReal (deriv (fun t ↦ p t u) r))) :=
      fun u ↦ Complex.continuous_ofReal.comp (hc1 u).continuous_deriv_one
    fun_prop
  exact h2.continuousOn.div (continuous_weylEigenvalue_of_contDiff d hc1 v).continuousOn
    fun _ hx ↦ hx

private lemma exp_intervalIntegral_genEigenvalue (d : ℕ) [NeZero d]
    {p : ℝ → ZMod d × ZMod d → ℝ}
    (hc1 : ∀ u, ContDiff ℝ 1 (fun t ↦ p t u))
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ v, weylEigenvalue d (p t) v ≠ 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (v : ZMod d × ZMod d) :
    Complex.exp (∫ u in s..t,
      genEigenvalue d (p u) (fun w ↦ deriv (fun r ↦ p r w) u) v) =
      weylEigenvalue d (p t) v / weylEigenvalue d (p s) v := by
  let p' : ℝ → ZMod d × ZMod d → ℝ := fun r w ↦ deriv (fun x ↦ p x w) r
  let μ : ℝ → ℂ := fun r ↦ genEigenvalue d (p r) (p' r) v
  let F : ℝ → ℂ := fun r ↦ ∫ u in s..r, μ u
  let U : Set ℝ := {r : ℝ | weylEigenvalue d (p r) v ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage (continuous_weylEigenvalue_of_contDiff d hc1 v)
  have hIcc_sub : Set.Icc s t ⊆ U := fun r hr ↦ hinv r (hs.trans hr.1) v
  have hμ_contOn : ContinuousOn μ U := continuousOn_genEigenvalue d hc1 v
  have hF_deriv {r : ℝ} (hr : r ∈ Set.Icc s t) : HasDerivAt F (μ r) r := by
    have hint : IntervalIntegrable μ MeasureTheory.volume s r := by
      refine (hμ_contOn.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hr.1]
      exact (Set.Icc_subset_Icc_right hr.2).trans hIcc_sub
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hμ_contOn.stronglyMeasurableAtFilter hU_open r (hIcc_sub hr))
      (hμ_contOn.continuousAt (hU_open.mem_nhds (hIcc_sub hr)))
  let g : ℝ → ℂ := fun r ↦ weylEigenvalue d (p r) v * Complex.exp (-F r)
  have hg_deriv {r : ℝ} (hr : r ∈ Set.Icc s t) : HasDerivAt g 0 r := by
    have hd_eig : HasDerivAt (fun x ↦ weylEigenvalue d (p x) v) (weylEigenvalue d (p' r) v) r :=
      hasDerivAt_weylEigenvalue d (fun u ↦ ((hc1 u).differentiable_one r).hasDerivAt) v
    have hprod : HasDerivAt g
        (weylEigenvalue d (p' r) v * Complex.exp (-F r) +
          weylEigenvalue d (p r) v * (Complex.exp (-F r) * (-μ r))) r :=
      hd_eig.mul (hF_deriv hr).neg.cexp
    have hzero : weylEigenvalue d (p' r) v * Complex.exp (-F r) +
        weylEigenvalue d (p r) v * (Complex.exp (-F r) * (-μ r)) = 0 := by
      have hcancel := mul_div_cancel₀ (weylEigenvalue d (p' r) v) (hinv r (hs.trans hr.1) v)
      dsimp [μ, genEigenvalue]
      calc weylEigenvalue d (p' r) v * Complex.exp (-F r) +
            weylEigenvalue d (p r) v *
              (Complex.exp (-F r) * (-(weylEigenvalue d (p' r) v / weylEigenvalue d (p r) v)))
          = (weylEigenvalue d (p' r) v -
              weylEigenvalue d (p r) v *
                (weylEigenvalue d (p' r) v / weylEigenvalue d (p r) v)) * Complex.exp (-F r) := by
              ring
        _ = 0 := by rw [hcancel, sub_self, zero_mul]
    rwa [hzero] at hprod
  have hgt_eq : g t = g s := by
    have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun r hr ↦ (hg_deriv hr).hasDerivWithinAt) (fun _ _ ↦ by simp)
      (convex_Icc s t) (Set.left_mem_Icc.mpr hst.le) (Set.right_mem_Icc.mpr hst.le)
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
    exact hnorm
  have hgs : g s = weylEigenvalue d (p s) v := by
    have hFs : F s = 0 := intervalIntegral.integral_same
    dsimp [g]; rw [hFs, neg_zero, Complex.exp_zero, mul_one]
  rw [hgs] at hgt_eq
  have hexp_ne : Complex.exp (-F t) ≠ 0 := Complex.exp_ne_zero _
  have hdiv : weylEigenvalue d (p t) v / weylEigenvalue d (p s) v = (Complex.exp (-F t))⁻¹ := by
    rw [div_eq_iff (hinv s hs v), ← hgt_eq]
    calc weylEigenvalue d (p t) v
        = weylEigenvalue d (p t) v * (Complex.exp (-F t) * (Complex.exp (-F t))⁻¹) := by
          rw [mul_inv_cancel₀ hexp_ne, mul_one]
      _ = (Complex.exp (-F t))⁻¹ * g t := by dsimp [g]; ring
  rw [hdiv, Complex.exp_neg, inv_inv]

private noncomputable def riemannStepOp (d : ℕ) [NeZero d]
    (p : ℝ → ZMod d × ZMod d → ℝ) (s t : ℝ) (m : ℕ) :
    ℕ → Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ)
  | 0 => LinearMap.id
  | k + 1 =>
    let h : ℝ := (t - s) / ((m + 1 : ℕ) : ℝ)
    let tk : ℝ := s + (k : ℝ) * h
    let pk' : ZMod d × ZMod d → ℝ := fun u ↦ deriv (fun r ↦ p r u) tk
    (Matrix.superopExp h (weylGenerator d (decayRate d (p tk) pk'))).comp
      (riemannStepOp d p s t m k)

private lemma riemannStepOp_isCompletelyPositive (d : ℕ) [NeZero d]
    {p : ℝ → ZMod d × ZMod d → ℝ} (hmark : IsWeylMarkovian d p)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (m : ℕ) :
    ∀ k : ℕ, Matrix.IsCompletelyPositive (riemannStepOp d p s t m k)
  | 0 => Matrix.isCompletelyPositive_id
  | k + 1 => by
    have : 0 < t - s := sub_pos.mpr hst
    have hh : 0 ≤ (t - s) / ((m + 1 : ℕ) : ℝ) := by positivity
    have htk : 0 ≤ s + (k : ℝ) * ((t - s) / ((m + 1 : ℕ) : ℝ)) := by positivity
    exact (isQDSGenerator_weylGenerator d (hmark _ htk) _ hh).1.comp
      (riemannStepOp_isCompletelyPositive d hmark hs hst m k)

private lemma riemannStepOp_apply_weylOp (d : ℕ) [NeZero d]
    {p : ℝ → ZMod d × ZMod d → ℝ}
    (hdiff : ∀ u, Differentiable ℝ (fun r ↦ p r u))
    (hsum : ∀ r : ℝ, 0 ≤ r → ∑ u, p r u = 1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (m : ℕ) (v : ZMod d × ZMod d) :
    ∀ k : ℕ, riemannStepOp d p s t m k (weylOp d v) =
      Complex.exp (∑ j ∈ Finset.range k,
        (((t - s) / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          genEigenvalue d (p (s + (j : ℝ) * ((t - s) / ((m + 1 : ℕ) : ℝ))))
            (fun u ↦ deriv (fun r ↦ p r u)
              (s + (j : ℝ) * ((t - s) / ((m + 1 : ℕ) : ℝ)))) v) • weylOp d v
  | 0 => by simp [riemannStepOp]
  | k + 1 => by
    have htk : 0 ≤ s + (k : ℝ) * ((t - s) / ((m + 1 : ℕ) : ℝ)) := by
      have : 0 < t - s := sub_pos.mpr hst
      positivity
    have hsum' := sum_deriv_eq_zero_of_sum_eq_one_nonneg d hdiff hsum htk
    have heig := weylGenerator_decayRate_apply_weylOp d
      (p (s + (k : ℝ) * ((t - s) / ((m + 1 : ℕ) : ℝ)))) hsum' v
    have hexp := Matrix.superopExp_apply_of_eq_smul heig ((t - s) / ((m + 1 : ℕ) : ℝ))
    simp only [riemannStepOp, LinearMap.comp_apply,
      riemannStepOp_apply_weylOp d hdiff hsum hs hst m v k,
      map_smul, hexp, smul_smul, ← Complex.exp_add, Finset.sum_range_succ]

section FrobeniusEquiv
open scoped Matrix.Norms.Frobenius

/-- **CP-divisibility equivalence**: for a $C^1$, normalized, invertible Weyl dynamical map
family $\{\mathcal{E}(t)\}_{t \ge 0}$, CP-divisibility is equivalent to nonnegativity of all
nonzero GKLS decay rates $\gamma_\alpha(t) \ge 0$ for all $t \ge 0$. -/
theorem isCPDivisible_weylMap_iff_isWeylMarkovian (d : ℕ) [NeZero d]
    {p : ℝ → ZMod d × ZMod d → ℝ}
    (hc1 : ∀ u, ContDiff ℝ 1 (fun t ↦ p t u))
    (hsum : ∀ t : ℝ, 0 ≤ t → ∑ u, p t u = 1)
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ v, weylEigenvalue d (p t) v ≠ 0) :
    IsCPDivisible (fun t ↦ weylMap d (p t)) ↔ IsWeylMarkovian d p := by
  have hdiff : ∀ u, Differentiable ℝ (fun t ↦ p t u) := fun u ↦ (hc1 u).differentiable_one
  refine ⟨fun hdiv s hs α hα ↦ ?_, fun hmark s t hs hst ↦ ?_⟩
  · -- Necessity: right-derivative at t = s via Bell-like states
    let p' : ℝ → ZMod d × ZMod d → ℝ := fun r u ↦ deriv (fun x ↦ p x u) r
    have hΨs_inv := weylMap_comp_weylInvEnd d (hinv s hs)
    let hseq : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
    have hh_pos (m : ℕ) : 0 < hseq m := by dsimp [hseq]; positivity
    have hΦ_ex (m : ℕ) : ∃ Φ : Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ),
        Matrix.IsCPTP Φ ∧ weylMap d (p (s + hseq m)) = Φ ∘ₗ weylMap d (p s) :=
      hdiv s (s + hseq m) hs (le_add_of_nonneg_right (hh_pos m).le)
    choose Φ hΦ_cptp hΦ_eq using hΦ_ex
    have hΦ_repr (m : ℕ) : Φ m = (weylMap d (p (s + hseq m))).comp (weylInvEnd d (p s)) := by
      rw [hΦ_eq m, LinearMap.comp_assoc, hΨs_inv, LinearMap.comp_id]
    have hsum'_s : ∑ u, p' s u = 0 := sum_deriv_eq_zero_of_sum_eq_one_nonneg d hdiff hsum hs
    let ℒs := weylGenerator d (decayRate d (p s) (p' s))
    let Dm : ℕ → Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ) :=
      fun m ↦ (hseq m)⁻¹ • (Φ m - LinearMap.id)
    have htend_op (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
        Filter.Tendsto (fun m ↦ Dm m ρ) Filter.atTop (nhds (ℒs ρ)) := by
      have hd := hasDerivAt_weylMap_eq_weylGenerator d
        (fun u ↦ ((hc1 u).differentiable_one s).hasDerivAt) hsum'_s (hinv s hs)
        (weylInvEnd d (p s) ρ)
      have hΨs_ρ : weylMap d (p s) (weylInvEnd d (p s) ρ) = ρ :=
        DFunLike.congr_fun hΨs_inv ρ
      rw [hΨs_ρ] at hd
      refine (hd.tendsto_slope_zero.comp tendsto_inv_nat_add_one_nhdsWithin).congr fun m ↦ ?_
      change (hseq m)⁻¹ •
          ((weylMap d (p (s + hseq m))) (weylInvEnd d (p s) ρ) -
            (weylMap d (p s)) (weylInvEnd d (p s) ρ)) =
        ((hseq m)⁻¹ • (Φ m - LinearMap.id) :
          Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ)) ρ
      rw [hΦ_repr m]
      simp [hΨs_ρ]
    have hqf_nonneg (m : ℕ) :
        0 ≤ (star (weylBellState d α) ⬝ᵥ (flatChoi d (Dm m) *ᵥ weylBellState d α)).re := by
      have hlin : star (weylBellState d α) ⬝ᵥ (flatChoi d (Dm m) *ᵥ weylBellState d α) =
          (((hseq m)⁻¹ : ℝ) : ℂ) * ((star (weylBellState d α) ⬝ᵥ
              (flatChoi d (Φ m) *ᵥ weylBellState d α)) -
            (star (weylBellState d α) ⬝ᵥ
              (flatChoi d LinearMap.id *ᵥ weylBellState d α))) := by
        dsimp only [Dm]
        rw [flatChoi_smul_sub, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul,
          dotProduct_sub, smul_eq_mul]
      rw [hlin, quadForm_flatChoi_id d hα, sub_zero,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hpsd : (flatChoi d (Φ m)).PosSemidef :=
        (Matrix.isCompletelyPositive_iff_posSemidef (Φ m)).mp (hΦ_cptp m).1
      exact mul_nonneg (inv_nonneg.mpr (hh_pos m).le) (hpsd.re_dotProduct_nonneg _)
    have hlim_nonneg : 0 ≤ (star (weylBellState d α) ⬝ᵥ
        (flatChoi d ℒs *ᵥ weylBellState d α)).re :=
      ge_of_tendsto (quadForm_flatChoi_tendsto d α htend_op)
        (Filter.Eventually.of_forall hqf_nonneg)
    rw [quadForm_flatChoi_weylGenerator d (decayRate d (p s) (p' s)) hα] at hlim_nonneg
    have hre : ((decayRate d (p s) (p' s) α : ℂ) * (d : ℂ) ^ 2).re =
        decayRate d (p s) (p' s) α * (d : ℝ) ^ 2 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre] at hlim_nonneg
    exact nonneg_of_mul_nonneg_left hlim_nonneg
      (sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))))
  · -- Sufficiency: Riemann-sum exponential product + closure of CP cone
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact ⟨LinearMap.id, Matrix.isCPTP_id, rfl⟩
    let Φ : Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ) :=
      (weylMap d (p t)).comp (weylInvEnd d (p s))
    have hΦ_eq : weylMap d (p t) = Φ ∘ₗ weylMap d (p s) := by
      apply (weylOpBasis d).ext
      intro v
      dsimp only [Φ, weylInvEnd]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, weylOpBasis_apply, weylMap_apply_weylOp,
        weylMap_apply_weylOp, map_smul, ← weylOpBasis_apply d v, Module.Basis.constr_basis,
        smul_smul, mul_inv_cancel₀ (hinv s hs v), one_smul, weylMap_apply_weylOp,
        weylOpBasis_apply]
    have hΦ_tp : Matrix.IsTracePreserving Φ :=
      (weylMap_isTracePreserving d (hsum t (hs.trans hlt.le))).comp
        (weylInvEnd_isTracePreserving d (hsum s hs))
    have hΦ_cp : Matrix.IsCompletelyPositive Φ := by
      let Pm : ℕ → Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ) :=
        fun m ↦ riemannStepOp d p s t m (m + 1)
      have htend_v (v : ZMod d × ZMod d) :
          Filter.Tendsto (fun m ↦ Pm m (weylOp d v)) Filter.atTop (nhds (Φ (weylOp d v))) := by
        have hμ_contOn :
            ContinuousOn (fun r ↦ genEigenvalue d (p r) (fun w ↦ deriv (fun x ↦ p x w) r) v)
              (Set.Icc s t) :=
          (continuousOn_genEigenvalue d hc1 v).mono fun r hr ↦ hinv r (hs.trans hr.1) v
        have hexp_tend := (Complex.continuous_exp.tendsto _).comp
          (riemannSum_tendsto_intervalIntegral hlt hμ_contOn)
        rw [exp_intervalIntegral_genEigenvalue d hc1 hinv hs hlt v] at hexp_tend
        have hΦv : Φ (weylOp d v) =
            (weylEigenvalue d (p t) v / weylEigenvalue d (p s) v) • weylOp d v := by
          dsimp only [Φ, weylInvEnd]
          rw [LinearMap.comp_apply, ← weylOpBasis_apply d v, Module.Basis.constr_basis,
            weylOpBasis_apply, map_smul, weylMap_apply_weylOp, smul_smul, div_eq_mul_inv, mul_comm]
        rw [hΦv]
        let smulOp : ℂ →L[ℂ] Matrix (ZMod d) (ZMod d) ℂ :=
          (ContinuousLinearMap.id ℂ ℂ).smulRight (weylOp d v)
        refine ((smulOp.continuous.tendsto _).comp hexp_tend).congr fun m ↦ ?_
        exact (riemannStepOp_apply_weylOp d hdiff hsum hs hlt m v (m + 1)).symm
      have htend_ρ (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
          Filter.Tendsto (fun m ↦ Pm m ρ) Filter.atTop (nhds (Φ ρ)) := by
        have hρ : ρ = ∑ v : ZMod d × ZMod d, (weylOpBasis d).repr ρ v • weylOp d v := by
          conv_lhs => rw [← (weylOpBasis d).sum_repr ρ]; simp
        have hPm_eq : (fun m ↦ Pm m ρ) =
            fun m ↦ ∑ v : ZMod d × ZMod d, (weylOpBasis d).repr ρ v • Pm m (weylOp d v) :=
          funext fun m ↦ by conv_lhs => rw [hρ]; simp only [map_sum, map_smul]
        rw [hPm_eq]
        conv_rhs => rw [hρ]; simp only [map_sum, map_smul]
        exact tendsto_sum_finset Finset.univ fun v _ ↦ tendsto_const_nhds.smul (htend_v v)
      exact Matrix.isCompletelyPositive_of_tendsto
        (Filter.Eventually.of_forall fun m ↦
          riemannStepOp_isCompletelyPositive d hmark hs hlt m (m + 1)) htend_ρ
    exact ⟨Φ, ⟨hΦ_cp, hΦ_tp⟩, hΦ_eq⟩

end FrobeniusEquiv

end DynamicalRegimes

end Papers.arxiv_2605_23852
