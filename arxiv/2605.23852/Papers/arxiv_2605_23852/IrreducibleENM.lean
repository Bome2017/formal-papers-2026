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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2605_23852.PhaseSpaceSubgroups
public import Papers.arxiv_2605_23852.Semigroups
public import Papers.arxiv_2605_23852.WeylMaps

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Irreducible Eternal Non-Markovianity and Convex Mixing of Weyl Dephasing Maps

Formalization of Weyl dephasing maps $\mathcal{E}_u^p(t)$, the convex decomposition of isotropic
Weyl dynamical maps into Weyl dephasing maps, the cyclic root-of-unity generating-function
identity, cyclic subgroup order $\ell = d / \gcd(i, j, d)$ and exact GKLS decay rates on cyclic
phase-space subgroups, irreducible eternal non-Markovianity for odd $\ell \ge 3$ and even
$\ell \ge 4$ ($0 < r \le 1/2$), Markovianity and absence of eternal non-Markovianity for
$\ell = 2$ ($0 < r \le 1/2$), and construction of Markovian semigroups by mixing eternally
non-Markovian or non-eternally-non-Markovian Weyl dephasing maps.

## Main declarations

- `Papers.arxiv_2605_23852.dephasingWeights`,
  `Papers.arxiv_2605_23852.dephasingWeightsDeriv`,
  `Papers.arxiv_2605_23852.dephasingWeylMap`,
  `Papers.arxiv_2605_23852.dephasingWeylMap_apply`,
  `Papers.arxiv_2605_23852.dephasingWeylMap_isCPTP`,
  `Papers.arxiv_2605_23852.weylEigenvalue_dephasingWeights`,
  `Papers.arxiv_2605_23852.isoWeylMap_eq_avg_dephasingWeylMap`:
  Weyl dephasing dynamical maps, CPTP and spectral properties, and convex decomposition of
  isotropic Weyl maps.
- `Papers.arxiv_2605_23852.generating_function_poly`,
  `Papers.arxiv_2605_23852.generating_function_inv`:
  cyclic root-of-unity generating-function polynomial and rational identities.
- `Papers.arxiv_2605_23852.phaseGcd`, `Papers.arxiv_2605_23852.cyclicOrder`,
  `Papers.arxiv_2605_23852.card_zmultiples_eq_cyclicOrder`,
  `Papers.arxiv_2605_23852.two_le_cyclicOrder`,
  `Papers.arxiv_2605_23852.decayRate_dephasingWeights_of_not_mem`,
  `Papers.arxiv_2605_23852.decayRate_dephasingWeights_zsmul`:
  cyclic subgroup order $\ell = d / \gcd(i, j, d)$ and exact GKLS decay rates on and off
  $\langle u \rangle$.
- `Papers.arxiv_2605_23852.expRiseParam`,
  `Papers.arxiv_2605_23852.lem_ENM_Weyl_dephasing_repaired`,
  `Papers.arxiv_2605_23852.isWeylMarkovian_of_cyclicOrder_eq_two`,
  `Papers.arxiv_2605_23852.not_ENM_of_cyclicOrder_eq_two`,
  `Papers.arxiv_2605_23852.theorem1_odd_part`,
  `Papers.arxiv_2605_23852.theorem1_even_part`:
  repaired irreducible eternal non-Markovianity characterization, $\ell = 2$ Markovianity, and
  convex-combination semigroup dichotomy.

## Source correspondence

Corresponds to `Final.tex` (`arXiv:2605.23852v1`, Section IV.A
and Appendix E):
- Eq. `\eqref{double_Weyl_dephasing_maps}`, Eq. `\eqref{three-types-convex-combiantion}`, and
  the eigenvalue/generator displays in Section IV.A: `dephasingWeights`, `dephasingWeightsDeriv`,
  `dephasingWeylMap`, `dephasingWeylMap_apply`, `dephasingWeylMap_isCPTP`,
  `weylEigenvalue_dephasingWeights`, `isoWeylMap_eq_avg_dephasingWeylMap`.
- `\label{Generating_function_Identity}` (Eq. `\eqref{eq:identity}`): `generating_function_poly`,
  `generating_function_inv`.
- Cyclic order and decay-rate formulas in Appendix E (`\label{sec:AppendixC}`, Eqs.
  `\eqref{eq:gamma_partitioned_appendix}`–`\eqref{eq:general_gamma}`): `phaseGcd`, `cyclicOrder`,
  `card_zmultiples_eq_cyclicOrder`, `two_le_cyclicOrder`, `decayRate_dephasingWeights_of_not_mem`,
  `decayRate_dephasingWeights_zsmul`.
- `\label{lem: ENM_Weyl_dephasing}` and `\label{Thm:1}`: `expRiseParam`,
  `lem_ENM_Weyl_dephasing_repaired`, `isWeylMarkovian_of_cyclicOrder_eq_two`,
  `not_ENM_of_cyclicOrder_eq_two`, `theorem1_odd_part`, `theorem1_even_part`.

## Formalization Notes

- In `arXiv:2605.23852v1` (Section IV.A, and Appendix E), it is stated that for $p(t) = r(1 -
  e^{-ct})$ with $r \in (0, 1]$
  and $c > 0$, the Weyl dephasing map $\mathcal{E}_u^p(t)$ is eternally non-Markovian whenever
  either $\ell \ge 3$ is odd or $\ell \ge 2$ is even with $0 < r \le 1/2$. When $\ell = 2$,
  however, $\langle u \rangle = \{0, u\}$ has only $y = 1$ in $\{1, \dots, \ell - 1\}$, so the
  single nonzero decay rate is $\gamma_u(t) = \dot{p}(t)/(1 - 2p(t)) > 0$ for all $t \ge 0$
  (`isWeylMarkovian_of_cyclicOrder_eq_two`), and the dynamics is Weyl-Markovian rather than
  eternally non-Markovian (`not_ENM_of_cyclicOrder_eq_two`). In addition, in Appendix E
  (case 2(i)) for even $\ell \ge 4$ and $0 < r \le 1/2$, the negative decay rate occurs at even
  indices $y \in \{2, 4, \dots, \ell - 2\}$ (such as $y = 2$, where $(-p(t))^{y-1} = -p(t) < 0$),
  whereas at the odd index $y = \ell - 1$ the rate is positive. Restricting the even case to
  $\ell \ge 4$ (`lem_ENM_Weyl_dephasing_repaired`) yields the sharp statement, while the even-order
  part of `\label{Thm:1}` (`theorem1_even_part`) holds for all even $\ell \ge 2$ since
  $r = (|G| - 1)/|G| > 1/2$ for $|G| \ge 3$.
-/

@[expose] public section

namespace Papers.arxiv_2605_23852

open Matrix

/-! ### 1. Weyl dephasing maps and convex decomposition of isotropic Weyl maps -/

section DephasingMaps

/-- Weight vector on `PhaseSpace d` for the Weyl dephasing map $\mathcal{E}_u^p$ supported on
$\{0, u\}$ with mixing parameter `p`. -/
noncomputable def dephasingWeights (d : ℕ) (u : PhaseSpace d) (p : ℝ) : PhaseSpace d → ℝ := by
  classical
  exact fun v ↦ (if v = 0 then 1 - p else 0) + (if v = u then p else 0)

/-- Definitional expansion of `dephasingWeights`. -/
theorem dephasingWeights_def (d : ℕ) (u : PhaseSpace d) (p : ℝ) :
    dephasingWeights d u p =
      (by classical
        exact fun v ↦ (if v = 0 then 1 - p else 0) + (if v = u then p else 0)) := rfl

/-- Pointwise evaluation of `dephasingWeights d u p`. -/
theorem dephasingWeights_apply (d : ℕ) (u : PhaseSpace d) (p : ℝ) (v : PhaseSpace d)
    [Decidable (v = 0)] [Decidable (v = u)] :
    dephasingWeights d u p v = (if v = 0 then 1 - p else 0) + (if v = u then p else 0) := by
  rw [dephasingWeights_def]
  dsimp only
  split_ifs <;> rfl

/-- Total weight sum of `dephasingWeights d u p` equals `1`. -/
theorem sum_dephasingWeights (d : ℕ) [NeZero d] (u : PhaseSpace d) (p : ℝ) :
    ∑ v : PhaseSpace d, dephasingWeights d u p v = 1 := by
  classical
  simp only [dephasingWeights_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

/-- Time-derivative weight vector on `PhaseSpace d` associated with `dephasingWeights d u (p t)`. -/
noncomputable def dephasingWeightsDeriv (d : ℕ) (u : PhaseSpace d) (p' : ℝ) :
    PhaseSpace d → ℝ := by
  classical
  exact fun v ↦ (if v = 0 then -p' else 0) + (if v = u then p' else 0)

/-- Definitional expansion of `dephasingWeightsDeriv`. -/
theorem dephasingWeightsDeriv_def (d : ℕ) (u : PhaseSpace d) (p' : ℝ) :
    dephasingWeightsDeriv d u p' =
      (by classical
        exact fun v ↦ (if v = 0 then -p' else 0) + (if v = u then p' else 0)) := rfl

/-- Pointwise evaluation of `dephasingWeightsDeriv d u p'`. -/
theorem dephasingWeightsDeriv_apply (d : ℕ) (u : PhaseSpace d) (p' : ℝ) (v : PhaseSpace d)
    [Decidable (v = 0)] [Decidable (v = u)] :
    dephasingWeightsDeriv d u p' v = (if v = 0 then -p' else 0) + (if v = u then p' else 0) := by
  rw [dephasingWeightsDeriv_def]
  dsimp only
  split_ifs <;> rfl

/-- Componentwise differentiability of `dephasingWeights d u (p s)` with derivative
`dephasingWeightsDeriv d u p'`. -/
theorem hasDerivAt_dephasingWeights (d : ℕ) (u : PhaseSpace d)
    {p : ℝ → ℝ} {p' t : ℝ} (hp : HasDerivAt p p' t) (v : PhaseSpace d) :
    HasDerivAt (fun s ↦ dephasingWeights d u (p s) v) (dephasingWeightsDeriv d u p' v) t := by
  classical
  have hfun : (fun s ↦ dephasingWeights d u (p s) v) =
      fun s ↦ (if v = 0 then 1 - p s else 0) + (if v = u then p s else 0) :=
    funext fun s ↦ dephasingWeights_apply d u (p s) v
  rw [hfun, dephasingWeightsDeriv_apply]
  have hd1 : HasDerivAt (fun s ↦ if v = 0 then 1 - p s else 0) (if v = 0 then -p' else 0) t := by
    by_cases hv0 : v = 0
    · simp only [hv0, ite_true]
      convert (hasDerivAt_const t (1 : ℝ)).sub hp using 1
      ring
    · simp only [hv0, ite_false]
      exact hasDerivAt_const t 0
  have hd2 : HasDerivAt (fun s ↦ if v = u then p s else 0) (if v = u then p' else 0) t := by
    by_cases hvu : v = u
    · simp only [hvu, ite_true]
      exact hp
    · simp only [hvu, ite_false]
      exact hasDerivAt_const t 0
  exact hd1.add hd2

/-- Total sum of `dephasingWeightsDeriv d u p'` equals `0`. -/
theorem sum_dephasingWeightsDeriv (d : ℕ) [NeZero d] (u : PhaseSpace d) (p' : ℝ) :
    ∑ v : PhaseSpace d, dephasingWeightsDeriv d u p' v = 0 := by
  classical
  simp only [dephasingWeightsDeriv_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

/-- Time-dependent Weyl dephasing map
$\mathcal{E}_u^p(t)(\rho) = (1 - p(t))\rho + p(t) U_u \rho U_u^\dagger$. -/
noncomputable def dephasingWeylMap (d : ℕ) [NeZero d] (u : PhaseSpace d)
    (p : ℝ → ℝ) (t : ℝ) : Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ) :=
  weylMap d (dephasingWeights d u (p t))

/-- Definitional expansion of `dephasingWeylMap`. -/
theorem dephasingWeylMap_def (d : ℕ) [NeZero d] (u : PhaseSpace d) (p : ℝ → ℝ) (t : ℝ) :
    dephasingWeylMap d u p t = weylMap d (dephasingWeights d u (p t)) := rfl

/-- Explicit Kraus-like evaluation of `dephasingWeylMap d u p t` on an operator `ρ`. -/
@[simp, grind =]
theorem dephasingWeylMap_apply (d : ℕ) [NeZero d] (u : PhaseSpace d) (p : ℝ → ℝ) (t : ℝ)
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    dephasingWeylMap d u p t ρ =
      (1 - (p t : ℂ)) • ρ + (p t : ℂ) • (weylOp d u * ρ * (weylOp d u)ᴴ) := by
  classical
  rw [dephasingWeylMap_def, weylMap_apply]
  have hterm : ∀ v : PhaseSpace d,
      ((dephasingWeights d u (p t) v : ℝ) : ℂ) • (weylOp d v * ρ * (weylOp d v)ᴴ) =
        (if v = 0 then (1 - (p t : ℂ)) • (weylOp d v * ρ * (weylOp d v)ᴴ) else 0) +
          (if v = u then (p t : ℂ) • (weylOp d v * ρ * (weylOp d v)ᴴ) else 0) := by
    intro v
    rw [dephasingWeights_apply, Complex.ofReal_add, add_smul]
    congr 1 <;> (split_ifs <;> simp)
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    weylOp_zero, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]

/-- Complete positivity and trace preservation of `dephasingWeylMap d u p t` when
`0 ≤ p t ≤ 1`. -/
theorem dephasingWeylMap_isCPTP (d : ℕ) [NeZero d] (u : PhaseSpace d)
    {p : ℝ → ℝ} {t : ℝ} (hp0 : 0 ≤ p t) (hp1 : p t ≤ 1) :
    Matrix.IsCPTP (dephasingWeylMap d u p t) := by
  classical
  refine weylMap_isCPTP d (fun v ↦ ?_) (sum_dephasingWeights d u (p t))
  rw [dephasingWeights_apply]
  refine add_nonneg ?_ ?_
  · split_ifs
    · exact sub_nonneg.mpr hp1
    · exact le_rfl
  · split_ifs
    · exact hp0
    · exact le_rfl

/-- Spectral formula $\lambda_v = 1 - (1 - \omega^{u \wedge v}) r$ for `dephasingWeights d u r`. -/
theorem weylEigenvalue_dephasingWeights (d : ℕ) [NeZero d] (u : PhaseSpace d) (r : ℝ)
    (v : PhaseSpace d) :
    weylEigenvalue d (dephasingWeights d u r) v =
      1 - (1 - WeylHeisenberg.rootOfUnity (sympInner u v)) * (r : ℂ) := by
  classical
  rw [weylEigenvalue_eq_sum_sympInner]
  have hterm : ∀ w : PhaseSpace d,
      WeylHeisenberg.rootOfUnity (sympInner w v) * (dephasingWeights d u r w : ℂ) =
        (if w = 0 then (1 - (r : ℂ)) else 0) +
          (if w = u then WeylHeisenberg.rootOfUnity (sympInner u v) * (r : ℂ) else 0) := by
    intro w
    rw [dephasingWeights_apply, Complex.ofReal_add, mul_add]
    congr 1
    · split_ifs with hw0
      · subst hw0
        simp [sympInner_zero_left]
      · simp
    · split_ifs with hwu
      · subst hwu
        rfl
      · simp
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Generator eigenvalue numerator $\dot{\lambda}_v = (\omega^{u \wedge v} - 1) r'$ for
`dephasingWeightsDeriv d u r'`. -/
theorem weylEigenvalue_dephasingWeightsDeriv (d : ℕ) [NeZero d] (u : PhaseSpace d) (r' : ℝ)
    (v : PhaseSpace d) :
    weylEigenvalue d (dephasingWeightsDeriv d u r') v =
      (WeylHeisenberg.rootOfUnity (sympInner u v) - 1) * (r' : ℂ) := by
  classical
  rw [weylEigenvalue_eq_sum_sympInner]
  have hterm : ∀ w : PhaseSpace d,
      WeylHeisenberg.rootOfUnity (sympInner w v) * (dephasingWeightsDeriv d u r' w : ℂ) =
        (if w = 0 then -(r' : ℂ) else 0) +
          (if w = u then WeylHeisenberg.rootOfUnity (sympInner u v) * (r' : ℂ) else 0) := by
    intro w
    rw [dephasingWeightsDeriv_apply, Complex.ofReal_add, mul_add]
    congr 1
    · split_ifs with hw0
      · subst hw0
        simp [sympInner_zero_left]
      · simp
    · split_ifs with hwu
      · subst hwu
        rfl
      · simp
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Generator eigenvalue $\mu_v = \frac{r'(\omega^{u \wedge v} - 1)}{1 - r + r\omega^{u \wedge v}}$
for `dephasingWeights d u r` and `dephasingWeightsDeriv d u r'`. -/
theorem genEigenvalue_dephasingWeights (d : ℕ) [NeZero d] (u : PhaseSpace d) (r r' : ℝ)
    (v : PhaseSpace d) :
    genEigenvalue d (dephasingWeights d u r) (dephasingWeightsDeriv d u r') v =
      (r' : ℂ) * (WeylHeisenberg.rootOfUnity (sympInner u v) - 1) /
        (1 - (r : ℂ) + (r : ℂ) * WeylHeisenberg.rootOfUnity (sympInner u v)) := by
  rw [genEigenvalue_def, weylEigenvalue_dephasingWeightsDeriv, weylEigenvalue_dephasingWeights]
  congr 1 <;> ring

/-- Convex decomposition of an isotropic Weyl dynamical map into Weyl dephasing maps:
$\mathcal{E}_{\mathrm{iso}}(t) = \frac{1}{|G| - 1}
\sum_{u \in G \setminus \{0\}} \mathcal{E}_u^p(t)$. -/
theorem isoWeylMap_eq_avg_dephasingWeylMap (d : ℕ) [NeZero d]
    {G : AddSubgroup (PhaseSpace d)} (hG : 2 ≤ Nat.card G) (p : ℝ → ℝ) (t : ℝ) :
    isoWeylMap d G p t =
      (1 / ((Nat.card G : ℝ) - 1)) •
        ∑ u ∈ subgroupNonzeroFinset G, dephasingWeylMap d u p t := by
  have hsub_ne : (Nat.card G : ℂ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (Nat.card G : ℝ) := by exact_mod_cast hG
    have hr : (Nat.card G : ℝ) - 1 ≠ 0 := by linarith
    exact_mod_cast hr
  have hcard : ((subgroupNonzeroFinset G).card : ℂ) = (Nat.card G : ℂ) - 1 := by
    rw [card_subgroupNonzeroFinset, Nat.cast_sub (by omega), Nat.cast_one]
  refine LinearMap.ext fun ρ ↦ Matrix.ext fun i j ↦ ?_
  rw [isoWeylMap_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  simp_rw [dephasingWeylMap_apply, Finset.sum_add_distrib, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ, hcard, ← Finset.smul_sum]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← Complex.real_smul]
  have h1 : ((1 / ((Nat.card G : ℝ) - 1) : ℝ) : ℂ) * ((Nat.card G : ℂ) - 1) = 1 := by
    push_cast
    exact one_div_mul_cancel hsub_ne
  have h2 : ((1 / ((Nat.card G : ℝ) - 1) : ℝ) : ℂ) * (p t : ℂ) =
      (p t : ℂ) / ((Nat.card G : ℂ) - 1) := by
    push_cast
    ring
  calc (1 - (p t : ℂ)) * ρ i j +
        ((p t : ℂ) / ((Nat.card G : ℂ) - 1)) *
          (∑ u ∈ subgroupNonzeroFinset G, weylOp d u * ρ * (weylOp d u)ᴴ) i j
      = (((1 / ((Nat.card G : ℝ) - 1) : ℝ) : ℂ) * ((Nat.card G : ℂ) - 1)) *
          ((1 - (p t : ℂ)) * ρ i j) +
        (((1 / ((Nat.card G : ℝ) - 1) : ℝ) : ℂ) * (p t : ℂ)) *
          (∑ u ∈ subgroupNonzeroFinset G, weylOp d u * ρ * (weylOp d u)ᴴ) i j := by
        rw [h1, one_mul, h2]
    _ = ((1 / ((Nat.card G : ℝ) - 1) : ℝ) : ℂ) *
          (((Nat.card G : ℂ) - 1) * ((1 - (p t : ℂ)) * ρ i j) +
            (p t : ℂ) * (∑ u ∈ subgroupNonzeroFinset G, weylOp d u * ρ * (weylOp d u)ᴴ) i j) := by
        ring

end DephasingMaps

/-! ### 2. Generating-function identity for roots of unity -/

section GeneratingFunction

/-- Polynomial telescoping identity for an $n$-th root of unity $z$ ($z^n = 1$, $n \ge 1$):
$(A + B z)\sum_{m=0}^{n-1} (-B)^m A^{n - 1 - m} z^m = A^n - (-B)^n$. -/
theorem generating_function_poly {n : ℕ} (hn : 1 ≤ n) (A B z : ℂ) (hz : z ^ n = 1) :
    (A + B * z) * ∑ m ∈ Finset.range n, (-B) ^ m * A ^ (n - 1 - m) * z ^ m =
      A ^ n - (-B) ^ n := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ k =>
    let f : ℕ → ℂ := fun m ↦ (-B) ^ m * A ^ (k + 1 - m) * z ^ m
    have htele : ∑ m ∈ Finset.range (k + 1), (f m - f (m + 1)) = f 0 - f (k + 1) :=
      Finset.sum_range_sub' f (k + 1)
    have hterm : ∀ m ∈ Finset.range (k + 1),
        (A + B * z) * ((-B) ^ m * A ^ (k - m) * z ^ m) = f m - f (m + 1) := by
      intro m hm
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hexp : k + 1 - m = (k - m) + 1 := by omega
      dsimp only [f]
      rw [hexp, Nat.add_sub_add_right, pow_succ, pow_succ, pow_succ]
      ring
    simp only [Nat.add_sub_cancel]
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, htele]
    dsimp only [f]
    simp only [pow_zero, Nat.sub_zero, one_mul, mul_one, Nat.sub_self, hz]

/-- Rational generating-function identity for an $n$-th root of unity $z$ ($z^n = 1$, $n \ge 1$):
$\frac{1}{A + B z} = \frac{\sum_{m=0}^{n-1} (-B)^m A^{n - 1 - m} z^m}{A^n - (-B)^n}$
whenever $A + B z \neq 0$ and $A^n - (-B)^n \neq 0$. -/
theorem generating_function_inv {n : ℕ} (hn : 1 ≤ n) (A B z : ℂ) (hz : z ^ n = 1)
    (hAB : A + B * z ≠ 0) (hden : A ^ n - (-B) ^ n ≠ 0) :
    1 / (A + B * z) =
      (∑ m ∈ Finset.range n, (-B) ^ m * A ^ (n - 1 - m) * z ^ m) / (A ^ n - (-B) ^ n) := by
  rw [div_eq_div_iff hAB hden, one_mul, mul_comm, generating_function_poly hn A B z hz]

end GeneratingFunction

/-! ### 3. Cyclic subgroup order and exact GKLS decay rates -/

section CyclicOrderAndRates

/-- Greatest common divisor $s = \gcd(i, j, d)$ associated with $u = (i, j) \in \mathbb{Z}_d \times
\mathbb{Z}_d$. -/
def phaseGcd (d : ℕ) (u : PhaseSpace d) : ℕ :=
  Nat.gcd (Nat.gcd u.1.val u.2.val) d

/-- Definitional expansion of `phaseGcd`. -/
theorem phaseGcd_def (d : ℕ) (u : PhaseSpace d) :
    phaseGcd d u = Nat.gcd (Nat.gcd u.1.val u.2.val) d := rfl

/-- Cyclic subgroup order $\ell = d / \gcd(i, j, d)$ generated by $u = (i, j) \in \mathbb{Z}_d
\times \mathbb{Z}_d$. -/
def cyclicOrder (d : ℕ) (u : PhaseSpace d) : ℕ :=
  d / phaseGcd d u

/-- Definitional expansion of `cyclicOrder`. -/
theorem cyclicOrder_def (d : ℕ) (u : PhaseSpace d) :
    cyclicOrder d u = d / phaseGcd d u := rfl

private lemma phaseGcd_pos {d : ℕ} [NeZero d] (u : PhaseSpace d) :
    0 < phaseGcd d u :=
  Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne d))

private lemma phaseGcd_dvd_left {d : ℕ} (u : PhaseSpace d) :
    phaseGcd d u ∣ u.1.val :=
  Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)

private lemma phaseGcd_dvd_right {d : ℕ} (u : PhaseSpace d) :
    phaseGcd d u ∣ u.2.val :=
  Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

private lemma phaseGcd_dvd_dim {d : ℕ} (u : PhaseSpace d) :
    phaseGcd d u ∣ d :=
  Nat.gcd_dvd_right _ _

private lemma phaseGcd_mul_cyclicOrder {d : ℕ} (u : PhaseSpace d) :
    phaseGcd d u * cyclicOrder d u = d :=
  Nat.mul_div_cancel' (phaseGcd_dvd_dim u)

private lemma cyclicOrder_pos {d : ℕ} [NeZero d] (u : PhaseSpace d) :
    0 < cyclicOrder d u := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  exact Nat.div_pos (Nat.le_of_dvd hd (phaseGcd_dvd_dim u)) (phaseGcd_pos u)

private lemma two_le_cyclicOrder_of_ne_zero {d : ℕ} [NeZero d] {u : PhaseSpace d} (hu : u ≠ 0) :
    2 ≤ cyclicOrder d u := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hs_pos : 0 < phaseGcd d u := phaseGcd_pos u
  have hs_lt : phaseGcd d u < d := by
    by_cases h1 : u.1 = 0
    · have h2 : u.2 ≠ 0 := fun h2 ↦ hu (Prod.ext h1 h2)
      have h2_ne : u.2.val ≠ 0 :=
        fun hv ↦ h2 (by rw [← ZMod.natCast_zmod_val u.2, hv, Nat.cast_zero])
      have h2_pos : 0 < u.2.val := Nat.pos_of_ne_zero h2_ne
      exact lt_of_le_of_lt (Nat.le_of_dvd h2_pos (phaseGcd_dvd_right u)) (ZMod.val_lt u.2)
    · have h1_ne : u.1.val ≠ 0 :=
        fun hv ↦ h1 (by rw [← ZMod.natCast_zmod_val u.1, hv, Nat.cast_zero])
      have h1_pos : 0 < u.1.val := Nat.pos_of_ne_zero h1_ne
      exact lt_of_le_of_lt (Nat.le_of_dvd h1_pos (phaseGcd_dvd_left u)) (ZMod.val_lt u.1)
  have hprod : phaseGcd d u * cyclicOrder d u = d := phaseGcd_mul_cyclicOrder u
  by_contra hlt
  have hle : cyclicOrder d u ≤ 1 := by omega
  have hmul : phaseGcd d u * cyclicOrder d u ≤ phaseGcd d u * 1 :=
    Nat.mul_le_mul_left _ hle
  omega

/-- For any nonzero $u \in \mathbb{Z}_d \times \mathbb{Z}_d$ in dimension $d \ge 2$, the cyclic
subgroup order satisfies $\ell = d / \gcd(i, j, d) \ge 2$. -/
theorem two_le_cyclicOrder {d : ℕ} [NeZero d] (hd : 2 ≤ d) {u : PhaseSpace d} (hu : u ≠ 0) :
    2 ≤ cyclicOrder d u := by
  by_cases hs1 : phaseGcd d u = 1
  · rw [cyclicOrder_def, hs1, Nat.div_one]
    exact hd
  · exact two_le_cyclicOrder_of_ne_zero hu

private lemma nsmul_zmod_eq_zero_iff {d : ℕ} [NeZero d] (x : ZMod d) (k : ℕ) :
    k • x = 0 ↔ d ∣ k * x.val := by
  have heq : k • x = ((k * x.val : ℕ) : ZMod d) := by
    rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [heq, ZMod.natCast_eq_zero_iff]

private lemma nsmul_eq_zero_iff_cyclicOrder_dvd {d : ℕ} [NeZero d] (u : PhaseSpace d) (k : ℕ) :
    k • u = 0 ↔ cyclicOrder d u ∣ k := by
  have hprod : k • u = 0 ↔ k • u.1 = 0 ∧ k • u.2 = 0 := by
    rw [Prod.ext_iff]
    rfl
  rw [hprod, nsmul_zmod_eq_zero_iff, nsmul_zmod_eq_zero_iff, ← Nat.dvd_gcd_iff,
    Nat.gcd_mul_left]
  let g : ℕ := Nat.gcd u.1.val u.2.val
  let s : ℕ := phaseGcd d u
  have hs_pos : 0 < s := phaseGcd_pos u
  have hd_eq : d = cyclicOrder d u * s := by
    rw [mul_comm]
    exact (phaseGcd_mul_cyclicOrder u).symm
  have hg_eq : g = (g / s) * s := (Nat.div_mul_cancel (Nat.gcd_dvd_left g d)).symm
  have hcop : Nat.Coprime (g / s) (cyclicOrder d u) :=
    Nat.coprime_div_gcd_div_gcd hs_pos
  have hmul_eq : k * g = (k * (g / s)) * s := by
    conv_lhs => rw [hg_eq]
    ring
  have hdvd_iff : d ∣ k * g ↔ (cyclicOrder d u * s) ∣ ((k * (g / s)) * s) := by
    rw [← hd_eq, ← hmul_eq]
  change d ∣ k * g ↔ cyclicOrder d u ∣ k
  rw [hdvd_iff, Nat.mul_dvd_mul_iff_right hs_pos]
  exact ⟨hcop.symm.dvd_of_dvd_mul_right, fun h ↦ dvd_mul_of_dvd_left h _⟩

private noncomputable def zmultiplesEquivFin {d : ℕ} [NeZero d] (u : PhaseSpace d) :
    Fin (cyclicOrder d u) ≃ AddSubgroup.zmultiples u :=
  Equiv.ofBijective
    (fun k ↦ ⟨k.1 • u, nsmul_mem (AddSubgroup.mem_zmultiples u) k.1⟩)
    (by
      have hinj_le : ∀ {a b : Fin (cyclicOrder d u)}, a.1 ≤ b.1 → a.1 • u = b.1 • u → a = b := by
        intro a b hab heq
        have hsub0 : (b.1 - a.1) • u = 0 := by
          have hadd : (b.1 - a.1) • u + a.1 • u = a.1 • u := by
            rw [← add_nsmul, Nat.sub_add_cancel hab, heq]
          exact add_right_cancel (hadd.trans (zero_add _).symm)
        have hdvd : cyclicOrder d u ∣ (b.1 - a.1) :=
          (nsmul_eq_zero_iff_cyclicOrder_dvd u (b.1 - a.1)).mp hsub0
        have hlt : b.1 - a.1 < cyclicOrder d u := by omega
        have hzero : b.1 - a.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact Fin.ext (by omega)
      refine ⟨fun a b heq ↦ ?_, ?_⟩
      · have hval : a.1 • u = b.1 • u := congrArg Subtype.val heq
        rcases le_total a.1 b.1 with hab | hba
        · exact hinj_le hab hval
        · exact (hinj_le hba hval.symm).symm
      · rintro ⟨x, hx⟩
        rw [AddSubgroup.mem_zmultiples_iff] at hx
        obtain ⟨z, rfl⟩ := hx
        let ℓ : ℕ := cyclicOrder d u
        have hℓ_pos : 0 < ℓ := cyclicOrder_pos u
        have hℓZ_pos : (0 : ℤ) < (ℓ : ℤ) := Nat.cast_pos.mpr hℓ_pos
        let r : ℕ := (z % (ℓ : ℤ)).toNat
        have hr_nonneg : 0 ≤ z % (ℓ : ℤ) := Int.emod_nonneg z hℓZ_pos.ne'
        have hr_cast : (r : ℤ) = z % (ℓ : ℤ) := Int.toNat_of_nonneg hr_nonneg
        have hr_lt : r < ℓ := by
          have hltZ : (r : ℤ) < (ℓ : ℤ) := hr_cast ▸ Int.emod_lt_of_pos z hℓZ_pos
          exact Nat.cast_lt.mp hltZ
        have hℓ_zero : (ℓ : ℤ) • u = 0 := by
          have hnat : ℓ • u = 0 := (nsmul_eq_zero_iff_cyclicOrder_dvd u ℓ).mpr dvd_rfl
          simpa using hnat
        refine ⟨⟨r, hr_lt⟩, Subtype.ext ?_⟩
        change r • u = z • u
        have hz_eq : z = (z / (ℓ : ℤ)) * (ℓ : ℤ) + (r : ℤ) := by
          rw [hr_cast, Int.emod_def]
          ring
        rw [hz_eq, add_zsmul, mul_zsmul, hℓ_zero, zsmul_zero, zero_add]
        simp)

private lemma exists_nat_lt_cyclicOrder_nsmul_eq {d : ℕ} [NeZero d] (u : PhaseSpace d)
    {α : PhaseSpace d} (hα : α ∈ AddSubgroup.zmultiples u) :
    ∃ y < cyclicOrder d u, y • u = α := by
  refine ⟨((zmultiplesEquivFin u).symm ⟨α, hα⟩).1, ((zmultiplesEquivFin u).symm ⟨α, hα⟩).2, ?_⟩
  exact congrArg Subtype.val ((zmultiplesEquivFin u).apply_symm_apply ⟨α, hα⟩)

/-- The cardinality of the cyclic subgroup $\langle u \rangle \le \mathbb{Z}_d \times \mathbb{Z}_d$
equals $\ell = d / \gcd(i, j, d)$. -/
theorem card_zmultiples_eq_cyclicOrder {d : ℕ} [NeZero d] (u : PhaseSpace d) :
    Nat.card (AddSubgroup.zmultiples u) = cyclicOrder d u := by
  rw [← Nat.card_congr (zmultiplesEquivFin u), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Vanishing of GKLS decay rates outside the cyclic subgroup $\langle u \rangle$:
$\gamma_\alpha = 0$ for $\alpha \notin \langle u \rangle$. -/
theorem decayRate_dephasingWeights_of_not_mem (d : ℕ) [NeZero d] (u : PhaseSpace d)
    (r r' : ℝ) {α : PhaseSpace d} (hα : α ∉ AddSubgroup.zmultiples u) :
    decayRate d (dephasingWeights d u r) (dephasingWeightsDeriv d u r') α = 0 := by
  have hnot_dual : α ∉ sympDual (sympDual (AddSubgroup.zmultiples u)) := by
    rwa [sympDual_sympDual]
  rw [mem_sympDual] at hnot_dual
  push Not at hnot_dual
  obtain ⟨η, hη_dual, hη_ne⟩ := hnot_dual
  have hαη_ne : -sympInner α η ≠ 0 := by
    intro h0
    apply hη_ne
    rw [sympInner_skew, neg_neg] at h0
    exact h0
  have huη : sympInner u η = 0 := mem_sympDual.mp hη_dual u (AddSubgroup.mem_zmultiples u)
  apply Complex.ofReal_injective
  rw [ofReal_decayRate_sympInner, Complex.ofReal_zero]
  suffices hsum : (∑ v : PhaseSpace d,
        WeylHeisenberg.rootOfUnity (-sympInner α v) *
          genEigenvalue d (dephasingWeights d u r) (dephasingWeightsDeriv d u r') v) = 0 by
    rw [hsum, mul_zero]
  let S : ℂ := ∑ v : PhaseSpace d,
    WeylHeisenberg.rootOfUnity (-sympInner α v) *
      genEigenvalue d (dephasingWeights d u r) (dephasingWeightsDeriv d u r') v
  have hshift : WeylHeisenberg.rootOfUnity (-sympInner α η) * S = S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    have hterm : ∀ v : PhaseSpace d,
        WeylHeisenberg.rootOfUnity (-sympInner α η) *
          (WeylHeisenberg.rootOfUnity (-sympInner α v) *
            genEigenvalue d (dephasingWeights d u r) (dephasingWeightsDeriv d u r') v) =
        WeylHeisenberg.rootOfUnity (-sympInner α (v + η)) *
          genEigenvalue d (dephasingWeights d u r) (dephasingWeightsDeriv d u r') (v + η) := by
      intro v
      have hgen_inv :
          genEigenvalue d (dephasingWeights d u r) (dephasingWeightsDeriv d u r') (v + η) =
            genEigenvalue d (dephasingWeights d u r) (dephasingWeightsDeriv d u r') v := by
        simp only [genEigenvalue_dephasingWeights, sympInner_add_right, huη, add_zero]
      rw [hgen_inv, ← mul_assoc, ← WeylHeisenberg.rootOfUnity_add]
      congr 2
      rw [sympInner_add_right]
      ring
    simp_rw [hterm]
    exact Fintype.sum_equiv (Equiv.addRight η) _ _ (fun _ ↦ rfl)
  have hmul : (WeylHeisenberg.rootOfUnity (-sympInner α η) - 1) * S = 0 := by
    linear_combination hshift
  have hw_ne : WeylHeisenberg.rootOfUnity (-sympInner α η) - 1 ≠ 0 :=
    sub_ne_zero.mpr (mt (WeylHeisenberg.rootOfUnity_eq_one_iff (-sympInner α η)).mp hαη_ne)
  exact (mul_eq_zero.mp hmul).resolve_left hw_ne

/-- At mixing parameter $r = 0$, every decay rate with $\alpha \neq 0$ and $\alpha \neq u$
vanishes: $\gamma_\alpha = 0$. -/
theorem decayRate_dephasingWeights_at_zero (d : ℕ) [NeZero d] (u : PhaseSpace d) (r' : ℝ)
    {α : PhaseSpace d} (hα0 : α ≠ 0) (hαu : α ≠ u) :
    decayRate d (dephasingWeights d u 0) (dephasingWeightsDeriv d u r') α = 0 := by
  apply Complex.ofReal_injective
  rw [ofReal_decayRate_sympInner, Complex.ofReal_zero]
  suffices hsum : (∑ v : PhaseSpace d,
        WeylHeisenberg.rootOfUnity (-sympInner α v) *
          genEigenvalue d (dephasingWeights d u 0) (dephasingWeightsDeriv d u r') v) = 0 by
    rw [hsum, mul_zero]
  have hterm : ∀ v : PhaseSpace d,
      WeylHeisenberg.rootOfUnity (-sympInner α v) *
        genEigenvalue d (dephasingWeights d u 0) (dephasingWeightsDeriv d u r') v =
      (r' : ℂ) * (WeylHeisenberg.rootOfUnity (sympInner (u - α) v) -
        WeylHeisenberg.rootOfUnity (sympInner (-α) v)) := by
    intro v
    rw [genEigenvalue_dephasingWeights]
    simp only [Complex.ofReal_zero, sub_zero, zero_mul, add_zero, div_one]
    have h1 : WeylHeisenberg.rootOfUnity (-sympInner α v) *
        WeylHeisenberg.rootOfUnity (sympInner u v) =
        WeylHeisenberg.rootOfUnity (sympInner (u - α) v) := by
      rw [← WeylHeisenberg.rootOfUnity_add, sympInner_sub_left]
      congr 1
      ring
    have h2 : WeylHeisenberg.rootOfUnity (-sympInner α v) =
        WeylHeisenberg.rootOfUnity (sympInner (-α) v) := by
      rw [sympInner_neg_left]
    calc WeylHeisenberg.rootOfUnity (-sympInner α v) *
          ((r' : ℂ) * (WeylHeisenberg.rootOfUnity (sympInner u v) - 1))
        = (r' : ℂ) * (WeylHeisenberg.rootOfUnity (-sympInner α v) *
            WeylHeisenberg.rootOfUnity (sympInner u v) -
            WeylHeisenberg.rootOfUnity (-sympInner α v)) := by ring
      _ = (r' : ℂ) * (WeylHeisenberg.rootOfUnity (sympInner (u - α) v) -
            WeylHeisenberg.rootOfUnity (sympInner (-α) v)) := by rw [h1, h2]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_rootOfUnity_sympInner_univ]
  have hua : u - α ≠ 0 := sub_ne_zero.mpr hαu.symm
  have hna : -α ≠ 0 := neg_ne_zero.mpr hα0
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hua h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hna h))]
  ring

/-- At mixing parameter $r = 0$ with $u \neq 0$, the generator channel decay rate equals
$\gamma_u = r'$. -/
theorem decayRate_dephasingWeights_at_zero_self (d : ℕ) [NeZero d] {u : PhaseSpace d}
    (hu : u ≠ 0) (r' : ℝ) :
    decayRate d (dephasingWeights d u 0) (dephasingWeightsDeriv d u r') u = r' := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  apply Complex.ofReal_injective
  rw [ofReal_decayRate_sympInner]
  have hterm : ∀ v : PhaseSpace d,
      WeylHeisenberg.rootOfUnity (-sympInner u v) *
        genEigenvalue d (dephasingWeights d u 0) (dephasingWeightsDeriv d u r') v =
      (r' : ℂ) * (1 - WeylHeisenberg.rootOfUnity (sympInner (-u) v)) := by
    intro v
    rw [genEigenvalue_dephasingWeights]
    simp only [Complex.ofReal_zero, sub_zero, zero_mul, add_zero, div_one]
    have h1 : WeylHeisenberg.rootOfUnity (-sympInner u v) *
        WeylHeisenberg.rootOfUnity (sympInner u v) = 1 := by
      rw [← WeylHeisenberg.rootOfUnity_add, neg_add_cancel, WeylHeisenberg.rootOfUnity_zero]
    have h2 : WeylHeisenberg.rootOfUnity (-sympInner u v) =
        WeylHeisenberg.rootOfUnity (sympInner (-u) v) := by
      rw [sympInner_neg_left]
    calc WeylHeisenberg.rootOfUnity (-sympInner u v) *
          ((r' : ℂ) * (WeylHeisenberg.rootOfUnity (sympInner u v) - 1))
        = (r' : ℂ) * (WeylHeisenberg.rootOfUnity (-sympInner u v) *
            WeylHeisenberg.rootOfUnity (sympInner u v) -
            WeylHeisenberg.rootOfUnity (-sympInner u v)) := by ring
      _ = (r' : ℂ) * (1 - WeylHeisenberg.rootOfUnity (sympInner (-u) v)) := by rw [h1, h2]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, ZMod.card, nsmul_eq_mul, mul_one, sum_rootOfUnity_sympInner_univ]
  have hnu : -u ≠ 0 := neg_ne_zero.mpr hu
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnu h)), sub_zero]
  have hcast : ((d * d : ℕ) : ℂ) = (d : ℂ) ^ 2 := by
    push_cast
    ring
  rw [hcast]
  field_simp [hd]

private lemma exists_sympInner_eq_phaseGcd {d : ℕ} [NeZero d] (u : PhaseSpace d) :
    ∃ v₀ : PhaseSpace d, sympInner u v₀ = (phaseGcd d u : ZMod d) := by
  let s : ℕ := phaseGcd d u
  let ℓ : ℕ := cyclicOrder d u
  let g : ℕ := Nat.gcd u.1.val u.2.val
  let a : ℕ := u.1.val / s
  let b : ℕ := u.2.val / s
  have hs_pos : 0 < s := phaseGcd_pos u
  have ha_mul : a * s = u.1.val := Nat.div_mul_cancel (phaseGcd_dvd_left u)
  have hb_mul : b * s = u.2.val := Nat.div_mul_cancel (phaseGcd_dvd_right u)
  have hg_eq : g = Nat.gcd a b * s := by
    dsimp only [g]
    conv_lhs => rw [← ha_mul, ← hb_mul]
    exact Nat.gcd_mul_right a s b
  have hgs : g / s = Nat.gcd a b := by
    rw [hg_eq, Nat.mul_div_cancel _ hs_pos]
  have hcop : Nat.Coprime (Nat.gcd a b) ℓ := by
    rw [← hgs]
    exact Nat.coprime_div_gcd_div_gcd hs_pos
  have hbez1 : ((Nat.gcd a b : ℕ) : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b :=
    Nat.gcd_eq_gcd_ab a b
  have hbez2 : (1 : ℤ) =
      ((Nat.gcd a b : ℕ) : ℤ) * Nat.gcdA (Nat.gcd a b) ℓ +
        (ℓ : ℤ) * Nat.gcdB (Nat.gcd a b) ℓ := by
    have h := Nat.gcd_eq_gcd_ab (Nat.gcd a b) ℓ
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  let X : ℤ := Nat.gcdA a b * Nat.gcdA (Nat.gcd a b) ℓ
  let Y : ℤ := Nat.gcdB a b * Nat.gcdA (Nat.gcd a b) ℓ
  let Z : ℤ := Nat.gcdB (Nat.gcd a b) ℓ
  have hcomb1 : (a : ℤ) * X + (b : ℤ) * Y + (ℓ : ℤ) * Z = 1 := by
    dsimp only [X, Y, Z]
    linear_combination -hbez2 - Nat.gcdA (Nat.gcd a b) ℓ * hbez1
  have hsa : (s : ℤ) * (a : ℤ) = (u.1.val : ℤ) := by
    exact_mod_cast (mul_comm s a ▸ ha_mul)
  have hsb : (s : ℤ) * (b : ℤ) = (u.2.val : ℤ) := by
    exact_mod_cast (mul_comm s b ▸ hb_mul)
  have hsℓ : (s : ℤ) * (ℓ : ℤ) = (d : ℤ) := by
    exact_mod_cast phaseGcd_mul_cyclicOrder u
  have hcomb_s : (u.1.val : ℤ) * X + (u.2.val : ℤ) * Y = (s : ℤ) - (d : ℤ) * Z := by
    calc (u.1.val : ℤ) * X + (u.2.val : ℤ) * Y
        = ((s : ℤ) * (a : ℤ)) * X + ((s : ℤ) * (b : ℤ)) * Y := by rw [hsa, hsb]
      _ = (s : ℤ) * ((a : ℤ) * X + (b : ℤ) * Y + (ℓ : ℤ) * Z) - ((s : ℤ) * (ℓ : ℤ)) * Z := by
          ring
      _ = (s : ℤ) * 1 - (d : ℤ) * Z := by rw [hcomb1, hsℓ]
      _ = (s : ℤ) - (d : ℤ) * Z := by ring
  refine ⟨((Y : ZMod d), ((-X) : ZMod d)), ?_⟩
  rw [sympInner_def]
  have hu1 : u.1 = ((u.1.val : ℤ) : ZMod d) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hu2 : u.2 = ((u.2.val : ℤ) : ZMod d) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  calc u.2 * (Y : ZMod d) - u.1 * ((-X) : ZMod d)
      = ((u.2.val : ℤ) : ZMod d) * (Y : ZMod d) -
          ((u.1.val : ℤ) : ZMod d) * ((-X) : ZMod d) := by rw [← hu1, ← hu2]
    _ = (((u.1.val : ℤ) * X + (u.2.val : ℤ) * Y : ℤ) : ZMod d) := by
        push_cast
        ring
    _ = (((s : ℤ) - (d : ℤ) * Z : ℤ) : ZMod d) := by rw [hcomb_s]
    _ = (s : ZMod d) := by
        push_cast
        simp

private noncomputable def phaseSpaceDecompEquiv {d : ℕ} [NeZero d] (u : PhaseSpace d)
    (v₀ : PhaseSpace d) (hv₀ : sympInner u v₀ = (phaseGcd d u : ZMod d)) :
    Fin (cyclicOrder d u) × sympDual (AddSubgroup.zmultiples u) ≃ PhaseSpace d := by
  classical
  let _ := Fintype.ofFinite (sympDual (AddSubgroup.zmultiples u))
  let s : ℕ := phaseGcd d u
  let ℓ : ℕ := cyclicOrder d u
  have hs_pos : 0 < s := phaseGcd_pos u
  have hsℓ : s * ℓ = d := phaseGcd_mul_cyclicOrder u
  let φ : Fin ℓ × sympDual (AddSubgroup.zmultiples u) → PhaseSpace d :=
    fun p ↦ p.1.1 • v₀ + p.2.1
  have hsymp : ∀ p : Fin ℓ × sympDual (AddSubgroup.zmultiples u),
      sympInner u (φ p) = ((p.1.1 * s : ℕ) : ZMod d) := by
    rintro ⟨x, η⟩
    dsimp only [φ]
    rw [sympInner_add_right, sympInner_nsmul_right, hv₀,
      mem_sympDual.mp η.2 u (AddSubgroup.mem_zmultiples u), add_zero, nsmul_eq_mul, Nat.cast_mul]
  have hinj : Function.Injective φ := by
    rintro ⟨x₁, η₁⟩ ⟨x₂, η₂⟩ heq
    have hs_eq : ((x₁.1 * s : ℕ) : ZMod d) = ((x₂.1 * s : ℕ) : ZMod d) := by
      rw [← hsymp (x₁, η₁), ← hsymp (x₂, η₂), heq]
    have hx1_lt : x₁.1 * s < d := by
      calc x₁.1 * s < ℓ * s := Nat.mul_lt_mul_of_pos_right x₁.2 hs_pos
        _ = d := by rw [mul_comm, hsℓ]
    have hx2_lt : x₂.1 * s < d := by
      calc x₂.1 * s < ℓ * s := Nat.mul_lt_mul_of_pos_right x₂.2 hs_pos
        _ = d := by rw [mul_comm, hsℓ]
    have hval := congrArg ZMod.val hs_eq
    rw [ZMod.val_natCast_of_lt hx1_lt, ZMod.val_natCast_of_lt hx2_lt] at hval
    have hx_eq : x₁ = x₂ := Fin.ext (Nat.eq_of_mul_eq_mul_right hs_pos hval)
    subst hx_eq
    have hη_eq : η₁.1 = η₂.1 := add_left_cancel heq
    exact Prod.ext rfl (Subtype.ext hη_eq)
  have hcard : Fintype.card (Fin ℓ × sympDual (AddSubgroup.zmultiples u)) =
      Fintype.card (PhaseSpace d) := by
    dsimp only [ℓ]
    rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      ← card_zmultiples_eq_cyclicOrder u, card_mul_card_sympDual (AddSubgroup.zmultiples u),
      Fintype.card_prod, ZMod.card, sq]
  exact Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩)

private lemma rootOfUnity_nsmul {N : ℕ} [NeZero N] (y : ℕ) (a : ZMod N) :
    WeylHeisenberg.rootOfUnity (y • a) = (WeylHeisenberg.rootOfUnity a) ^ y := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [succ_nsmul, WeylHeisenberg.rootOfUnity_add, ih, pow_succ]

private noncomputable def primRoot (ℓ : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (ℓ : ℂ))

private lemma primRoot_pow {ℓ : ℕ} (hℓ : 0 < ℓ) : primRoot ℓ ^ ℓ = 1 := by
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  dsimp only [primRoot]
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hℓC, Complex.exp_two_pi_mul_I]

private lemma norm_primRoot (ℓ : ℕ) : ‖primRoot ℓ‖ = 1 := by
  dsimp only [primRoot]
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I / (ℓ : ℂ)).re = 0 := by
    have heq : 2 * (Real.pi : ℂ) * Complex.I / (ℓ : ℂ) =
        ((2 * Real.pi / (ℓ : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [heq]
    simp
  rw [hre, Real.exp_zero]

private lemma sum_primRoot_pow {ℓ : ℕ} (hℓ : 0 < ℓ) (k : ℕ) :
    ∑ x : Fin ℓ, (primRoot ℓ ^ k) ^ x.1 = if ℓ ∣ k then (ℓ : ℂ) else 0 := by
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  by_cases hdvd : ℓ ∣ k
  · obtain ⟨q, rfl⟩ := hdvd
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨q, rfl⟩))]
    have h1 : primRoot ℓ ^ (ℓ * q) = 1 := by
      rw [pow_mul, primRoot_pow hℓ, one_pow]
    simp [h1]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hdvd h))]
    have hw_ne : primRoot ℓ ^ k ≠ 1 := by
      intro h1
      dsimp only [primRoot] at h1
      rw [← Complex.exp_nat_mul] at h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk_eq : (k : ℂ) = (m : ℂ) * (ℓ : ℂ) := mul_left_cancel₀ hpi <| by
        calc (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ)
            = ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (ℓ : ℂ))) * (ℓ : ℂ) := by
              field_simp [hℓC]
          _ = ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (ℓ : ℂ) := by rw [hm]
          _ = (2 * (Real.pi : ℂ) * Complex.I) * ((m : ℂ) * (ℓ : ℂ)) := by ring
      have hkZ : (k : ℤ) = m * (ℓ : ℤ) := by exact_mod_cast hk_eq
      exact hdvd (Int.ofNat_dvd.mp ⟨m, hkZ.trans (mul_comm _ _)⟩)
    have hgeom : (primRoot ℓ ^ k - 1) * ∑ x ∈ Finset.range ℓ, (primRoot ℓ ^ k) ^ x =
        (primRoot ℓ ^ k) ^ ℓ - 1 := by
      rw [mul_comm]
      exact geom_sum_mul (primRoot ℓ ^ k) ℓ
    have hpowℓ : (primRoot ℓ ^ k) ^ ℓ = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, primRoot_pow hℓ, one_pow]
    rw [hpowℓ, sub_self] at hgeom
    rw [Fin.sum_univ_eq_sum_range]
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw_ne)

private lemma one_sub_add_mul_primRoot_ne_zero {ℓ : ℕ} (hℓ : 0 < ℓ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hden : (1 - r) ^ ℓ - (-r) ^ ℓ ≠ 0) (x : ℕ) :
    (1 - (r : ℂ)) + (r : ℂ) * primRoot ℓ ^ x ≠ 0 := by
  intro h0
  have hnorm_z : ‖primRoot ℓ ^ x‖ = 1 := by
    rw [norm_pow, norm_primRoot, one_pow]
  have heq : (r : ℂ) * primRoot ℓ ^ x = ((r - 1 : ℝ) : ℂ) := by
    push_cast
    linear_combination h0
  have hnorm_eq : ‖(r : ℂ) * primRoot ℓ ^ x‖ = ‖((r - 1 : ℝ) : ℂ)‖ := congrArg norm heq
  rw [norm_mul, hnorm_z, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr0, abs_of_neg (sub_neg.mpr hr1)] at hnorm_eq
  have hr_half : r = 1 / 2 := by linarith
  subst hr_half
  have hz_neg1 : primRoot ℓ ^ x = -1 := by
    push_cast at h0
    linear_combination 2 * h0
  have hpow_neg1 : (-1 : ℝ) ^ ℓ = 1 := by
    apply Complex.ofReal_injective
    have hc : (-1 : ℂ) ^ ℓ = 1 := by
      rw [← hz_neg1, ← pow_mul, mul_comm, pow_mul, primRoot_pow hℓ, one_pow]
    simpa using hc
  apply hden
  have hhalf_eq : (1 - (1 / 2 : ℝ)) ^ ℓ - (-(1 / 2 : ℝ)) ^ ℓ =
      (1 / 2 : ℝ) ^ ℓ * (1 - (-1 : ℝ) ^ ℓ) := by
    have hneg_half : -(1 / 2 : ℝ) = (-1 : ℝ) * (1 / 2 : ℝ) := by ring
    rw [hneg_half, mul_pow]
    ring
  rw [hhalf_eq, hpow_neg1, sub_self, mul_zero]

/-- Exact GKLS decay-rate formula on cyclic phase-space subgroups:
for $u \neq 0$, $1 \le y < \ell = d / \gcd(i, j, d)$, and $0 < r < 1$ with
$(1 - r)^\ell - (-r)^\ell \neq 0$,
$\gamma_{y \cdot u} = \frac{r' (-r)^{y - 1} (1 - r)^{\ell - 1 - y}}{(1 - r)^\ell - (-r)^\ell}$. -/
theorem decayRate_dephasingWeights_zsmul (d : ℕ) [NeZero d] {u : PhaseSpace d} (hu : u ≠ 0)
    (r r' : ℝ) {y : ℕ} (hy1 : 1 ≤ y) (hy2 : y < cyclicOrder d u)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hden : (1 - r) ^ cyclicOrder d u - (-r) ^ cyclicOrder d u ≠ 0) :
    decayRate d (dephasingWeights d u r) (dephasingWeightsDeriv d u r') (y • u) =
      r' * (-r) ^ (y - 1) * (1 - r) ^ (cyclicOrder d u - 1 - y) /
        ((1 - r) ^ cyclicOrder d u - (-r) ^ cyclicOrder d u) := by
  classical
  let _ := Fintype.ofFinite (sympDual (AddSubgroup.zmultiples u))
  let s : ℕ := phaseGcd d u
  let ℓ : ℕ := cyclicOrder d u
  have hℓ2 : 2 ≤ ℓ := two_le_cyclicOrder_of_ne_zero hu
  have hℓ_pos : 0 < ℓ := by omega
  have hℓ1 : 1 ≤ ℓ := by omega
  have hs_pos : 0 < s := phaseGcd_pos u
  have hsℓ : s * ℓ = d := phaseGcd_mul_cyclicOrder u
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ_pos.ne'
  obtain ⟨v₀, hv₀⟩ := exists_sympInner_eq_phaseGcd u
  let e := phaseSpaceDecompEquiv u v₀ hv₀
  have hsymp_e : ∀ (x : Fin ℓ) (η : sympDual (AddSubgroup.zmultiples u)),
      sympInner u (e (x, η)) = ((x.1 * s : ℕ) : ZMod d) := by
    intro x η
    change sympInner u (x.1 • v₀ + η.1) = ((x.1 * s : ℕ) : ZMod d)
    rw [sympInner_add_right, sympInner_nsmul_right, hv₀,
      mem_sympDual.mp η.2 u (AddSubgroup.mem_zmultiples u), add_zero, nsmul_eq_mul, Nat.cast_mul]
  have hroot_e : ∀ (x : Fin ℓ) (η : sympDual (AddSubgroup.zmultiples u)),
      WeylHeisenberg.rootOfUnity (sympInner u (e (x, η))) = primRoot ℓ ^ x.1 := by
    intro x η
    rw [hsymp_e x η, WeylHeisenberg.rootOfUnity_def]
    have hxs_lt : x.1 * s < d := by
      calc x.1 * s < ℓ * s := Nat.mul_lt_mul_of_pos_right x.2 hs_pos
        _ = d := by rw [mul_comm, hsℓ]
    rw [ZMod.val_natCast_of_lt hxs_lt]
    dsimp only [primRoot]
    rw [← Complex.exp_nat_mul]
    congr 1
    have hd_cast : (d : ℂ) = (s : ℂ) * (ℓ : ℂ) := by exact_mod_cast hsℓ.symm
    rw [hd_cast]
    push_cast
    field_simp [hsC, hℓC]
  have hroot_neg_e : ∀ (x : Fin ℓ) (η : sympDual (AddSubgroup.zmultiples u)),
      WeylHeisenberg.rootOfUnity (-sympInner (y • u) (e (x, η))) =
        (primRoot ℓ ^ x.1) ^ (ℓ - y) := by
    intro x η
    rw [sympInner_nsmul_left, WeylHeisenberg.rootOfUnity_neg, rootOfUnity_nsmul, hroot_e x η]
    symm
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← pow_add, Nat.add_sub_cancel' hy2.le, ← pow_mul, mul_comm, pow_mul,
      primRoot_pow hℓ_pos, one_pow]
  let A : ℂ := 1 - (r : ℂ)
  let B : ℂ := (r : ℂ)
  let D : ℂ := A ^ ℓ - (-B) ^ ℓ
  have hD_ne : D ≠ 0 := by
    dsimp only [D, A, B]
    exact_mod_cast hden
  have hdual_card : (1 / (d : ℂ) ^ 2) * (Fintype.card (sympDual (AddSubgroup.zmultiples u)) : ℂ) =
      1 / (ℓ : ℂ) := by
    have hprod_card : ℓ * Fintype.card (sympDual (AddSubgroup.zmultiples u)) = d ^ 2 := by
      dsimp only [ℓ]
      rw [← Nat.card_eq_fintype_card, ← card_zmultiples_eq_cyclicOrder u]
      exact card_mul_card_sympDual (AddSubgroup.zmultiples u)
    have hprodC : (ℓ : ℂ) * (Fintype.card (sympDual (AddSubgroup.zmultiples u)) : ℂ) =
        (d : ℂ) ^ 2 := by
      exact_mod_cast hprod_card
    field_simp [hdC, hℓC]
    linear_combination hprodC
  apply Complex.ofReal_injective
  rw [ofReal_decayRate_sympInner]
  have hreindex : (∑ v : PhaseSpace d,
        WeylHeisenberg.rootOfUnity (-sympInner (y • u) v) *
          genEigenvalue d (dephasingWeights d u r) (dephasingWeightsDeriv d u r') v) =
      (Fintype.card (sympDual (AddSubgroup.zmultiples u)) : ℂ) *
        ∑ x : Fin ℓ, (primRoot ℓ ^ x.1) ^ (ℓ - y) *
          ((r' : ℂ) * (primRoot ℓ ^ x.1 - 1) / (A + B * primRoot ℓ ^ x.1)) := by
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hinner : ∀ x : Fin ℓ,
        (∑ η : sympDual (AddSubgroup.zmultiples u),
          WeylHeisenberg.rootOfUnity (-sympInner (y • u) (e (x, η))) *
            genEigenvalue d (dephasingWeights d u r) (dephasingWeightsDeriv d u r') (e (x, η))) =
        (Fintype.card (sympDual (AddSubgroup.zmultiples u)) : ℂ) *
          ((primRoot ℓ ^ x.1) ^ (ℓ - y) *
            ((r' : ℂ) * (primRoot ℓ ^ x.1 - 1) / (A + B * primRoot ℓ ^ x.1))) := by
      intro x
      have hconst : ∀ η : sympDual (AddSubgroup.zmultiples u),
          WeylHeisenberg.rootOfUnity (-sympInner (y • u) (e (x, η))) *
            genEigenvalue d (dephasingWeights d u r) (dephasingWeightsDeriv d u r') (e (x, η)) =
          (primRoot ℓ ^ x.1) ^ (ℓ - y) *
            ((r' : ℂ) * (primRoot ℓ ^ x.1 - 1) / (A + B * primRoot ℓ ^ x.1)) := by
        intro η
        rw [hroot_neg_e x η, genEigenvalue_dephasingWeights, hroot_e x η]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
    rfl
  rw [hreindex, ← mul_assoc, hdual_card]
  have hgf_sum : (∑ x : Fin ℓ, (primRoot ℓ ^ x.1) ^ (ℓ - y) *
        ((r' : ℂ) * (primRoot ℓ ^ x.1 - 1) / (A + B * primRoot ℓ ^ x.1))) =
      ((r' : ℂ) / D) *
        ∑ m ∈ Finset.range ℓ, (-B) ^ m * A ^ (ℓ - 1 - m) *
          ((∑ x : Fin ℓ, (primRoot ℓ ^ (ℓ - y + m + 1)) ^ x.1) -
            (∑ x : Fin ℓ, (primRoot ℓ ^ (ℓ - y + m)) ^ x.1)) := by
    have hterm_x : ∀ x : Fin ℓ,
        (primRoot ℓ ^ x.1) ^ (ℓ - y) *
          ((r' : ℂ) * (primRoot ℓ ^ x.1 - 1) / (A + B * primRoot ℓ ^ x.1)) =
        ((r' : ℂ) / D) *
          ∑ m ∈ Finset.range ℓ, (-B) ^ m * A ^ (ℓ - 1 - m) *
            ((primRoot ℓ ^ (ℓ - y + m + 1)) ^ x.1 - (primRoot ℓ ^ (ℓ - y + m)) ^ x.1) := by
      intro x
      have hzℓ : (primRoot ℓ ^ x.1) ^ ℓ = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, primRoot_pow hℓ_pos, one_pow]
      have hAB_ne : A + B * primRoot ℓ ^ x.1 ≠ 0 :=
        one_sub_add_mul_primRoot_ne_zero hℓ_pos hr0 hr1 hden x.1
      have hinv := generating_function_inv hℓ1 A B (primRoot ℓ ^ x.1) hzℓ hAB_ne hD_ne
      calc (primRoot ℓ ^ x.1) ^ (ℓ - y) *
            ((r' : ℂ) * (primRoot ℓ ^ x.1 - 1) / (A + B * primRoot ℓ ^ x.1))
          = ((r' : ℂ) * ((primRoot ℓ ^ x.1) ^ (ℓ - y) * (primRoot ℓ ^ x.1 - 1))) *
              (1 / (A + B * primRoot ℓ ^ x.1)) := by ring
        _ = ((r' : ℂ) / D) *
              (((primRoot ℓ ^ x.1) ^ (ℓ - y) * (primRoot ℓ ^ x.1 - 1)) *
                ∑ m ∈ Finset.range ℓ, (-B) ^ m * A ^ (ℓ - 1 - m) * (primRoot ℓ ^ x.1) ^ m) := by
              rw [hinv]
              ring
        _ = ((r' : ℂ) / D) *
              ∑ m ∈ Finset.range ℓ, (-B) ^ m * A ^ (ℓ - 1 - m) *
                ((primRoot ℓ ^ (ℓ - y + m + 1)) ^ x.1 - (primRoot ℓ ^ (ℓ - y + m)) ^ x.1) := by
              rw [Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              have hp1 : (primRoot ℓ ^ x.1) ^ (ℓ - y) * primRoot ℓ ^ x.1 * (primRoot ℓ ^ x.1) ^ m =
                  (primRoot ℓ ^ (ℓ - y + m + 1)) ^ x.1 := by
                rw [← pow_succ, ← pow_add, show ℓ - y + 1 + m = ℓ - y + m + 1 by omega,
                  ← pow_mul, mul_comm x.1 (ℓ - y + m + 1), pow_mul]
              have hp2 : (primRoot ℓ ^ x.1) ^ (ℓ - y) * 1 * (primRoot ℓ ^ x.1) ^ m =
                  (primRoot ℓ ^ (ℓ - y + m)) ^ x.1 := by
                rw [mul_one, ← pow_add, ← pow_mul, mul_comm x.1 (ℓ - y + m), pow_mul]
              calc ((primRoot ℓ ^ x.1) ^ (ℓ - y) * (primRoot ℓ ^ x.1 - 1)) *
                    ((-B) ^ m * A ^ (ℓ - 1 - m) * (primRoot ℓ ^ x.1) ^ m)
                  = (-B) ^ m * A ^ (ℓ - 1 - m) *
                      ((primRoot ℓ ^ x.1) ^ (ℓ - y) * primRoot ℓ ^ x.1 * (primRoot ℓ ^ x.1) ^ m -
                        (primRoot ℓ ^ x.1) ^ (ℓ - y) * 1 * (primRoot ℓ ^ x.1) ^ m) := by ring
                _ = (-B) ^ m * A ^ (ℓ - 1 - m) *
                      ((primRoot ℓ ^ (ℓ - y + m + 1)) ^ x.1 -
                        (primRoot ℓ ^ (ℓ - y + m)) ^ x.1) := by rw [hp1, hp2]
    simp_rw [hterm_x, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hgf_sum]
  have hdvd_aux : ∀ y' < ℓ, ∀ m < ℓ, (ℓ ∣ (ℓ - y' + m) ↔ m = y') := by
    intro y' hy' m hm
    refine ⟨fun hdvd ↦ ?_, fun hmy ↦ ?_⟩
    · obtain ⟨q, hq⟩ := hdvd
      have hpos : 0 < ℓ * q := by omega
      have hlt2 : ℓ * q < ℓ * 2 := by omega
      have hq1 : q = 1 := by
        have hq0 : 0 < q := Nat.pos_of_mul_pos_left hpos
        have hq2 : q < 2 := Nat.lt_of_mul_lt_mul_left hlt2
        omega
      rw [hq1, mul_one] at hq
      omega
    · refine ⟨1, ?_⟩
      rw [mul_one]
      omega
  have hdvd1 : ∀ m < ℓ, (ℓ ∣ (ℓ - y + m + 1) ↔ m = y - 1) := by
    intro m hm
    have hy2' : y < ℓ := hy2
    rw [show ℓ - y + m + 1 = ℓ - (y - 1) + m by omega]
    exact hdvd_aux (y - 1) (by omega) m hm
  have hdvd2 : ∀ m < ℓ, (ℓ ∣ (ℓ - y + m) ↔ m = y) :=
    fun m hm ↦ hdvd_aux y hy2 m hm
  have horth_diff : (∑ m ∈ Finset.range ℓ, (-B) ^ m * A ^ (ℓ - 1 - m) *
        ((∑ x : Fin ℓ, (primRoot ℓ ^ (ℓ - y + m + 1)) ^ x.1) -
          (∑ x : Fin ℓ, (primRoot ℓ ^ (ℓ - y + m)) ^ x.1))) =
      (ℓ : ℂ) * ((-B) ^ (y - 1) * A ^ (ℓ - 1 - (y - 1)) - (-B) ^ y * A ^ (ℓ - 1 - y)) := by
    have hsplit : (∑ m ∈ Finset.range ℓ, (-B) ^ m * A ^ (ℓ - 1 - m) *
          ((∑ x : Fin ℓ, (primRoot ℓ ^ (ℓ - y + m + 1)) ^ x.1) -
            (∑ x : Fin ℓ, (primRoot ℓ ^ (ℓ - y + m)) ^ x.1))) =
        (∑ m ∈ Finset.range ℓ, (-B) ^ m * A ^ (ℓ - 1 - m) *
          (∑ x : Fin ℓ, (primRoot ℓ ^ (ℓ - y + m + 1)) ^ x.1)) -
        (∑ m ∈ Finset.range ℓ, (-B) ^ m * A ^ (ℓ - 1 - m) *
          (∑ x : Fin ℓ, (primRoot ℓ ^ (ℓ - y + m)) ^ x.1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hsplit]
    have hs1 : (∑ m ∈ Finset.range ℓ, (-B) ^ m * A ^ (ℓ - 1 - m) *
          (∑ x : Fin ℓ, (primRoot ℓ ^ (ℓ - y + m + 1)) ^ x.1)) =
        (-B) ^ (y - 1) * A ^ (ℓ - 1 - (y - 1)) * (ℓ : ℂ) := by
      rw [Finset.sum_eq_single (y - 1)]
      · rw [sum_primRoot_pow hℓ_pos,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h ((hdvd1 (y - 1) (by omega)).mpr rfl)))]
      · intro m hm hne
        rw [sum_primRoot_pow hℓ_pos,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hne ((hdvd1 m (Finset.mem_range.mp hm)).mp h))),
          mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    have hs2 : (∑ m ∈ Finset.range ℓ, (-B) ^ m * A ^ (ℓ - 1 - m) *
          (∑ x : Fin ℓ, (primRoot ℓ ^ (ℓ - y + m)) ^ x.1)) =
        (-B) ^ y * A ^ (ℓ - 1 - y) * (ℓ : ℂ) := by
      rw [Finset.sum_eq_single y]
      · rw [sum_primRoot_pow hℓ_pos,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h ((hdvd2 y hy2).mpr rfl)))]
      · intro m hm hne
        rw [sum_primRoot_pow hℓ_pos,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hne ((hdvd2 m (Finset.mem_range.mp hm)).mp h))),
          mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hy2))
    rw [hs1, hs2]
    ring
  rw [horth_diff]
  have hy_succ : y = (y - 1) + 1 := (Nat.sub_add_cancel hy1).symm
  have hℓy_succ : ℓ - 1 - (y - 1) = (ℓ - 1 - y) + 1 := by omega
  have hpA : A ^ (ℓ - 1 - (y - 1)) = A ^ (ℓ - 1 - y) * A := by
    rw [hℓy_succ, pow_succ]
  have hpB : (-B) ^ y = (-B) ^ (y - 1) * (-B) := by
    conv_lhs => rw [hy_succ, pow_succ]
  have hdiff_C : (-B) ^ (y - 1) * A ^ (ℓ - 1 - (y - 1)) - (-B) ^ y * A ^ (ℓ - 1 - y) =
      (-B) ^ (y - 1) * A ^ (ℓ - 1 - y) := by
    rw [hpA, hpB]
    have hAB1 : A + B = 1 := by
      dsimp only [A, B]
      ring
    calc (-B) ^ (y - 1) * (A ^ (ℓ - 1 - y) * A) - (-B) ^ (y - 1) * (-B) * A ^ (ℓ - 1 - y)
        = (-B) ^ (y - 1) * A ^ (ℓ - 1 - y) * (A + B) := by ring
      _ = (-B) ^ (y - 1) * A ^ (ℓ - 1 - y) * 1 := by rw [hAB1]
      _ = (-B) ^ (y - 1) * A ^ (ℓ - 1 - y) := mul_one _
  rw [hdiff_C]
  have hordC : (cyclicOrder d u : ℂ) ≠ 0 := hℓC
  dsimp only [ℓ, D, A, B]
  push_cast
  field_simp [hordC, hD_ne]

end CyclicOrderAndRates

/-! ### 4. Irreducible eternal non-Markovianity and convex-mixture theorem -/

section IrreducibleENMAndTheorem1

/-- Monotonically increasing exponential mixing parameter $p(t) = r(1 - e^{-ct})$. -/
noncomputable def expRiseParam (r c t : ℝ) : ℝ :=
  r * (1 - Real.exp (-c * t))

/-- Definitional expansion of `expRiseParam`. -/
theorem expRiseParam_def (r c t : ℝ) :
    expRiseParam r c t = r * (1 - Real.exp (-c * t)) := rfl

/-- At `t = 0`, `expRiseParam r c 0 = 0`. -/
@[simp]
theorem expRiseParam_zero (r c : ℝ) :
    expRiseParam r c 0 = 0 := by
  simp [expRiseParam]

private noncomputable def expRiseParamDeriv (r c t : ℝ) : ℝ :=
  r * (c * Real.exp (-c * t))

private lemma hasDerivAt_expRiseParam (r c t : ℝ) :
    HasDerivAt (fun s ↦ expRiseParam r c s) (expRiseParamDeriv r c t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
    simpa using (hasDerivAt_id t).const_mul (-c)
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-c * s)) (c * Real.exp (-c * t)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub h1.exp using 1
    ring
  simpa [expRiseParam, expRiseParamDeriv] using h2.const_mul r

private lemma expRiseParam_pos_and_lt {r c t : ℝ} (hr0 : 0 < r) (hc : 0 < c) (ht : 0 < t) :
    0 < expRiseParam r c t ∧ expRiseParam r c t < r := by
  have hct : 0 < c * t := mul_pos hc ht
  have hexp_pos : 0 < Real.exp (-c * t) := Real.exp_pos _
  have hexp_lt1 : Real.exp (-c * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  dsimp only [expRiseParam]
  exact ⟨mul_pos hr0 (by linarith), by nlinarith⟩

private lemma expRiseParamDeriv_pos {r c t : ℝ} (hr0 : 0 < r) (hc : 0 < c) :
    0 < expRiseParamDeriv r c t := by
  dsimp only [expRiseParamDeriv]
  exact mul_pos hr0 (mul_pos hc (Real.exp_pos _))

private lemma expRiseParam_strictMono {r c : ℝ} (hr0 : 0 < r) (hc : 0 < c) :
    StrictMono (expRiseParam r c) := by
  intro t₁ t₂ ht
  have hlt : -c * t₂ < -c * t₁ := by nlinarith
  have hexp : Real.exp (-c * t₂) < Real.exp (-c * t₁) := Real.exp_lt_exp.mpr hlt
  dsimp only [expRiseParam]
  exact mul_lt_mul_of_pos_left (by linarith) hr0

private lemma zsmul_ne_zero_of_pos_lt {d : ℕ} [NeZero d] {u : PhaseSpace d}
    {y : ℕ} (hy1 : 1 ≤ y) (hy2 : y < cyclicOrder d u) :
    y • u ≠ 0 := by
  intro h0
  have hdvd : cyclicOrder d u ∣ y := (nsmul_eq_zero_iff_cyclicOrder_dvd u y).mp h0
  exact Nat.not_dvd_of_pos_of_lt hy1 hy2 hdvd

private lemma zsmul_ne_self_of_two_le_lt {d : ℕ} [NeZero d] {u : PhaseSpace d}
    {y : ℕ} (hy2 : 2 ≤ y) (hylt : y < cyclicOrder d u) :
    y • u ≠ u := by
  intro heq
  have hsub0 : (y - 1) • u = 0 := by
    have hadd : (y - 1) • u + 1 • u = 1 • u := by
      rw [← add_nsmul, Nat.sub_add_cancel (by omega), one_nsmul, heq]
    exact add_right_cancel (hadd.trans (zero_add _).symm)
  have hdvd : cyclicOrder d u ∣ (y - 1) :=
    (nsmul_eq_zero_iff_cyclicOrder_dvd u (y - 1)).mp hsub0
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd

/-- **Repaired irreducible eternal non-Markovianity lemma**: for $u \neq 0$ and
$p(t) = r(1 - e^{-ct})$ with $0 < r \le 1$ and $c > 0$, the Weyl dephasing map $\mathcal{E}_u^p(t)$
is eternally non-Markovian whenever either $\ell = d / \gcd(i, j, d) \ge 3$ is odd, or
$\ell \ge 4$ is even and $0 < r \le 1/2$. -/
theorem lem_ENM_Weyl_dephasing_repaired (d : ℕ) [NeZero d] {u : PhaseSpace d} (hu : u ≠ 0)
    {r c : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hc : 0 < c)
    (hcase : (Odd (cyclicOrder d u) ∧ 3 ≤ cyclicOrder d u) ∨
      (Even (cyclicOrder d u) ∧ 4 ≤ cyclicOrder d u ∧ r ≤ 1 / 2)) :
    IsWeylEternallyNonMarkovian d (fun t ↦ dephasingWeights d u (expRiseParam r c t)) := by
  let p : ℝ → ℝ := expRiseParam r c
  let p' : ℝ → ℝ := expRiseParamDeriv r c
  let ℓ : ℕ := cyclicOrder d u
  rw [isWeylEternallyNonMarkovian_iff_of_hasDerivAt d
    (p' := fun t v ↦ dephasingWeightsDeriv d u (p' t) v)
    (fun t _ v ↦ hasDerivAt_dephasingWeights d u (hasDerivAt_expRiseParam r c t) v)]
  rcases hcase with ⟨hodd, hℓ3⟩ | ⟨heven, hℓ4, hr12⟩
  · refine ⟨(ℓ - 1) • u, zsmul_ne_zero_of_pos_lt (by omega) (by omega), ?_, fun t ht ↦ ?_⟩
    · rw [expRiseParam_zero]
      exact decayRate_dephasingWeights_at_zero d u (p' 0)
        (zsmul_ne_zero_of_pos_lt (by omega) (by omega))
        (zsmul_ne_self_of_two_le_lt (by omega) (by omega))
    · obtain ⟨hpt0, hptr⟩ := expRiseParam_pos_and_lt hr0 hc ht
      have hpt1 : p t < 1 := lt_of_lt_of_le hptr hr1
      have hodd_sub : Odd (ℓ - 1 - 1) := by
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k - 1, by omega⟩
      have hden_pos : 0 < (1 - p t) ^ ℓ - (-p t) ^ ℓ := by
        rw [hodd.neg_pow]
        have h1 : 0 < (1 - p t) ^ ℓ := pow_pos (by linarith) ℓ
        have h2 : 0 < (p t) ^ ℓ := pow_pos hpt0 ℓ
        linarith
      rw [decayRate_dephasingWeights_zsmul d hu (p t) (p' t) (by omega) (by omega)
        hpt0 hpt1 hden_pos.ne']
      have hnum_neg : p' t * (-p t) ^ (ℓ - 1 - 1) * (1 - p t) ^ (ℓ - 1 - (ℓ - 1)) < 0 := by
        rw [hodd_sub.neg_pow]
        have hp' : 0 < p' t := expRiseParamDeriv_pos hr0 hc
        have hpow_p : 0 < (p t) ^ (ℓ - 1 - 1) := pow_pos hpt0 _
        have hpow_1p : 0 < (1 - p t) ^ (ℓ - 1 - (ℓ - 1)) := pow_pos (by linarith) _
        have hmul1 : p' t * -(p t) ^ (ℓ - 1 - 1) < 0 :=
          mul_neg_of_pos_of_neg hp' (neg_lt_zero.mpr hpow_p)
        exact mul_neg_of_neg_of_pos hmul1 hpow_1p
      exact div_neg_of_neg_of_pos hnum_neg hden_pos
  · refine ⟨2 • u, zsmul_ne_zero_of_pos_lt (by omega) (by omega), ?_, fun t ht ↦ ?_⟩
    · rw [expRiseParam_zero]
      exact decayRate_dephasingWeights_at_zero d u (p' 0)
        (zsmul_ne_zero_of_pos_lt (by omega) (by omega))
        (zsmul_ne_self_of_two_le_lt le_rfl (by omega))
    · obtain ⟨hpt0, hptr⟩ := expRiseParam_pos_and_lt hr0 hc ht
      have hpt_half : p t < 1 / 2 := lt_of_lt_of_le hptr hr12
      have hpt1 : p t < 1 := by linarith
      have hpt_lt : p t < 1 - p t := by linarith
      have hden_pos : 0 < (1 - p t) ^ ℓ - (-p t) ^ ℓ := by
        rw [heven.neg_pow]
        have hpow_lt : (p t) ^ ℓ < (1 - p t) ^ ℓ :=
          pow_lt_pow_left₀ hpt_lt hpt0.le (by omega)
        linarith
      rw [decayRate_dephasingWeights_zsmul d hu (p t) (p' t) (by omega) (by omega)
        hpt0 hpt1 hden_pos.ne']
      have hnum_neg : p' t * (-p t) ^ (2 - 1) * (1 - p t) ^ (ℓ - 1 - 2) < 0 := by
        have hp' : 0 < p' t := expRiseParamDeriv_pos hr0 hc
        have hpow_1p : 0 < (1 - p t) ^ (ℓ - 1 - 2) := pow_pos (by linarith) _
        have hmul1 : p' t * (-p t) ^ (2 - 1) < 0 := by
          rw [show 2 - 1 = 1 by norm_num, pow_one]
          exact mul_neg_of_pos_of_neg hp' (neg_lt_zero.mpr hpt0)
        exact mul_neg_of_neg_of_pos hmul1 hpow_1p
      exact div_neg_of_neg_of_pos hnum_neg hden_pos

/-- When $\ell = 2$ and $0 < r \le 1/2$, $c > 0$, the Weyl dephasing map with
$p(t) = r(1 - e^{-ct})$ has nonnegative GKLS decay rates for all $t \ge 0$ (Weyl-Markovian). -/
theorem isWeylMarkovian_of_cyclicOrder_eq_two (d : ℕ) [NeZero d] {u : PhaseSpace d}
    (hord : cyclicOrder d u = 2) {r c : ℝ} (hr0 : 0 < r) (hr12 : r ≤ 1 / 2) (hc : 0 < c) :
    IsWeylMarkovian d (fun t ↦ dephasingWeights d u (expRiseParam r c t)) := by
  have hu : u ≠ 0 := by
    intro hu0
    subst hu0
    have hcard : Nat.card (AddSubgroup.zmultiples (0 : PhaseSpace d)) = 1 := by
      rw [AddSubgroup.zmultiples_zero_eq_bot, Nat.card_unique]
    rw [card_zmultiples_eq_cyclicOrder, hord] at hcard
    omega
  let p : ℝ → ℝ := expRiseParam r c
  let p' : ℝ → ℝ := expRiseParamDeriv r c
  rw [isWeylMarkovian_iff_of_hasDerivAt d
    (p' := fun t v ↦ dephasingWeightsDeriv d u (p' t) v)
    (fun t _ v ↦ hasDerivAt_dephasingWeights d u (hasDerivAt_expRiseParam r c t) v)]
  intro t ht α hα0
  by_cases hα_mem : α ∈ AddSubgroup.zmultiples u
  · obtain ⟨y, hy_lt, hy_eq⟩ := exists_nat_lt_cyclicOrder_nsmul_eq u hα_mem
    have hy_lt2 : y < 2 := hord ▸ hy_lt
    have hy_ne0 : y ≠ 0 := by
      intro hy0
      apply hα0
      rw [← hy_eq, hy0, zero_nsmul]
    have hy1 : y = 1 := by omega
    have hαu : α = u := by
      rw [← hy_eq, hy1, one_nsmul]
    rw [hαu]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [expRiseParam_zero, decayRate_dephasingWeights_at_zero_self d hu]
      exact (expRiseParamDeriv_pos hr0 hc).le
    · obtain ⟨hpt0, hptr⟩ := expRiseParam_pos_and_lt hr0 hc ht_pos
      have hpt_half : p t < 1 / 2 := lt_of_lt_of_le hptr hr12
      have hpt1 : p t < 1 := by linarith
      have hden_pos : 0 < (1 - p t) ^ cyclicOrder d u - (-p t) ^ cyclicOrder d u := by
        rw [hord]
        have hlin : (1 - p t) ^ 2 - (-p t) ^ 2 = 1 - 2 * p t := by ring
        rw [hlin]
        linarith
      have hgoal :
          decayRate d (dephasingWeights d u (p t)) (dephasingWeightsDeriv d u (p' t)) u =
            decayRate d (dephasingWeights d u (p t)) (dephasingWeightsDeriv d u (p' t))
              (1 • u) := by
        rw [one_nsmul]
      rw [hgoal, decayRate_dephasingWeights_zsmul d hu (p t) (p' t) le_rfl (by omega)
        hpt0 hpt1 hden_pos.ne']
      refine div_nonneg ?_ hden_pos.le
      have hp' : 0 ≤ p' t := (expRiseParamDeriv_pos hr0 hc).le
      have hpow1 : 0 ≤ (-p t) ^ (1 - 1) := by simp
      have hpow2 : 0 ≤ (1 - p t) ^ (cyclicOrder d u - 1 - 1) := pow_nonneg (by linarith) _
      exact mul_nonneg (mul_nonneg hp' hpow1) hpow2
  · rw [decayRate_dephasingWeights_of_not_mem d u (p t) (p' t) hα_mem]

/-- When $\ell = 2$ and $0 < r \le 1/2$, $c > 0$, the Weyl dephasing map with
$p(t) = r(1 - e^{-ct})$ is not eternally non-Markovian. -/
theorem not_ENM_of_cyclicOrder_eq_two (d : ℕ) [NeZero d] {u : PhaseSpace d}
    (hord : cyclicOrder d u = 2) {r c : ℝ} (hr0 : 0 < r) (hr12 : r ≤ 1 / 2) (hc : 0 < c) :
    ¬ IsWeylEternallyNonMarkovian d (fun t ↦ dephasingWeights d u (expRiseParam r c t)) :=
  fun h ↦ h.isWeylNonMarkovian.not_isWeylMarkovian
    (isWeylMarkovian_of_cyclicOrder_eq_two d hord hr0 hr12 hc)

/-- For any even cyclic order $\ell \ge 2$ and supercritical amplitude $1/2 < r \le 1$ ($c > 0$),
the Weyl dephasing map with $p(t) = r(1 - e^{-ct})$ is not eternally non-Markovian. -/
theorem not_ENM_of_even_cyclicOrder_of_half_lt (d : ℕ) [NeZero d] {u : PhaseSpace d}
    (hu : u ≠ 0) (heven : Even (cyclicOrder d u)) {r c : ℝ}
    (hr_half : 1 / 2 < r) (hr1 : r ≤ 1) (hc : 0 < c) :
    ¬ IsWeylEternallyNonMarkovian d (fun t ↦ dephasingWeights d u (expRiseParam r c t)) := by
  intro henm
  let p : ℝ → ℝ := expRiseParam r c
  let p' : ℝ → ℝ := expRiseParamDeriv r c
  let ℓ : ℕ := cyclicOrder d u
  have hℓ2 : 2 ≤ ℓ := two_le_cyclicOrder_of_ne_zero hu
  rw [isWeylEternallyNonMarkovian_iff_of_hasDerivAt d
    (p' := fun t v ↦ dephasingWeightsDeriv d u (p' t) v)
    (fun t _ v ↦ hasDerivAt_dephasingWeights d u (hasDerivAt_expRiseParam r c t) v)] at henm
  obtain ⟨α, hα0, _, hneg⟩ := henm
  by_cases hα_mem : α ∈ AddSubgroup.zmultiples u
  · obtain ⟨y, hy_lt, hy_eq⟩ := exists_nat_lt_cyclicOrder_nsmul_eq u hα_mem
    have hy1 : 1 ≤ y := by
      by_contra hlt
      have hy0 : y = 0 := by omega
      apply hα0
      rw [← hy_eq, hy0, zero_nsmul]
    have hr0 : 0 < r := by linarith
    have h2r1_pos : 0 < 2 * r - 1 := by linarith
    have h2r_pos : 0 < 2 * r := by linarith
    have hquot_gt1 : 1 < 2 * r / (2 * r - 1) := (one_lt_div h2r1_pos).mpr (by linarith)
    have hlog_pos : 0 < Real.log (2 * r / (2 * r - 1)) := Real.log_pos hquot_gt1
    let tStar : ℝ := (1 / c) * Real.log (2 * r / (2 * r - 1))
    have htStar_pos : 0 < tStar := mul_pos (one_div_pos.mpr hc) hlog_pos
    have hp_tStar : p tStar = 1 / 2 := by
      have hexp : Real.exp (-c * tStar) = (2 * r - 1) / (2 * r) := by
        have harg : -c * tStar = -Real.log (2 * r / (2 * r - 1)) := by
          dsimp only [tStar]
          field_simp [hc.ne']
        rw [harg, Real.exp_neg, Real.exp_log (div_pos h2r_pos h2r1_pos), inv_div]
      dsimp only [p, expRiseParam]
      rw [hexp]
      field_simp [h2r_pos.ne']
      ring
    rcases Nat.even_or_odd y with hy_even | hy_odd
    · let t₂ : ℝ := 2 * tStar
      have ht₂_pos : 0 < t₂ := by dsimp only [t₂]; linarith
      obtain ⟨hpt0, hptr⟩ := expRiseParam_pos_and_lt hr0 hc ht₂_pos
      have hpt1 : p t₂ < 1 := lt_of_lt_of_le hptr hr1
      have hpt_gt_half : 1 / 2 < p t₂ := by
        rw [← hp_tStar]
        exact expRiseParam_strictMono hr0 hc (by dsimp only [t₂]; linarith)
      have h1p_lt : 1 - p t₂ < p t₂ := by linarith
      have hden_neg : (1 - p t₂) ^ ℓ - (-p t₂) ^ ℓ < 0 := by
        rw [heven.neg_pow]
        have hpow_lt : (1 - p t₂) ^ ℓ < (p t₂) ^ ℓ :=
          pow_lt_pow_left₀ h1p_lt (by linarith) (by omega)
        linarith
      have hodd_y1 : Odd (y - 1) := by
        obtain ⟨k, hk⟩ := hy_even
        exact ⟨k - 1, by omega⟩
      have hnum_neg : p' t₂ * (-p t₂) ^ (y - 1) * (1 - p t₂) ^ (ℓ - 1 - y) < 0 := by
        rw [hodd_y1.neg_pow]
        have hp' : 0 < p' t₂ := expRiseParamDeriv_pos hr0 hc
        have hpow_p : 0 < (p t₂) ^ (y - 1) := pow_pos hpt0 _
        have hpow_1p : 0 < (1 - p t₂) ^ (ℓ - 1 - y) := pow_pos (by linarith) _
        have hmul1 : p' t₂ * -(p t₂) ^ (y - 1) < 0 :=
          mul_neg_of_pos_of_neg hp' (neg_lt_zero.mpr hpow_p)
        exact mul_neg_of_neg_of_pos hmul1 hpow_1p
      have hrate_pos : 0 < decayRate d (dephasingWeights d u (p t₂))
          (dephasingWeightsDeriv d u (p' t₂)) (y • u) := by
        rw [decayRate_dephasingWeights_zsmul d hu (p t₂) (p' t₂) hy1 hy_lt
          hpt0 hpt1 hden_neg.ne]
        exact div_pos_of_neg_of_neg hnum_neg hden_neg
      have hneg_t₂ := hneg t₂ ht₂_pos
      rw [← hy_eq] at hneg_t₂
      linarith
    · let t₁ : ℝ := tStar / 2
      have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; linarith
      obtain ⟨hpt0, hptr⟩ := expRiseParam_pos_and_lt hr0 hc ht₁_pos
      have hpt1 : p t₁ < 1 := lt_of_lt_of_le hptr hr1
      have hpt_lt_half : p t₁ < 1 / 2 := by
        rw [← hp_tStar]
        exact expRiseParam_strictMono hr0 hc (by dsimp only [t₁]; linarith)
      have hpt_lt_1p : p t₁ < 1 - p t₁ := by linarith
      have hden_pos : 0 < (1 - p t₁) ^ ℓ - (-p t₁) ^ ℓ := by
        rw [heven.neg_pow]
        have hpow_lt : (p t₁) ^ ℓ < (1 - p t₁) ^ ℓ :=
          pow_lt_pow_left₀ hpt_lt_1p hpt0.le (by omega)
        linarith
      have heven_y1 : Even (y - 1) := by
        obtain ⟨k, hk⟩ := hy_odd
        exact ⟨k, by omega⟩
      have hnum_pos : 0 < p' t₁ * (-p t₁) ^ (y - 1) * (1 - p t₁) ^ (ℓ - 1 - y) := by
        rw [heven_y1.neg_pow]
        have hp' : 0 < p' t₁ := expRiseParamDeriv_pos hr0 hc
        have hpow_p : 0 < (p t₁) ^ (y - 1) := pow_pos hpt0 _
        have hpow_1p : 0 < (1 - p t₁) ^ (ℓ - 1 - y) := pow_pos (by linarith) _
        exact mul_pos (mul_pos hp' hpow_p) hpow_1p
      have hrate_pos : 0 < decayRate d (dephasingWeights d u (p t₁))
          (dephasingWeightsDeriv d u (p' t₁)) (y • u) := by
        rw [decayRate_dephasingWeights_zsmul d hu (p t₁) (p' t₁) hy1 hy_lt
          hpt0 hpt1 hden_pos.ne']
        exact div_pos hnum_pos hden_pos
      have hneg_t₁ := hneg t₁ ht₁_pos
      rw [← hy_eq] at hneg_t₁
      linarith
  · have hzero := decayRate_dephasingWeights_of_not_mem d u (p 1) (p' 1) hα_mem
    have hneg_1 := hneg 1 zero_lt_one
    linarith

private lemma isoSemigroupParam_eq_expRiseParam (K : ℕ) (c t : ℝ) :
    isoSemigroupParam K c t = expRiseParam (((K : ℝ) - 1) / (K : ℝ)) c t := by
  rw [isoSemigroupParam_def, expRiseParam_def]

private lemma two_le_card_of_mem_of_ne_zero {d : ℕ} [NeZero d]
    {G : AddSubgroup (PhaseSpace d)} {u : PhaseSpace d} (huG : u ∈ G) (hu0 : u ≠ 0) :
    2 ≤ Nat.card G := by
  have hdvd : cyclicOrder d u ∣ Nat.card G := by
    rw [← card_zmultiples_eq_cyclicOrder u]
    exact AddSubgroup.card_dvd_of_le (AddSubgroup.zmultiples_le.mpr huG)
  have hle : cyclicOrder d u ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos hdvd
  have h2 : 2 ≤ cyclicOrder d u := two_le_cyclicOrder_of_ne_zero hu0
  omega

/-- **Convex mixture of eternally non-Markovian Weyl dephasing maps**: for $|G| \ge 3$, $c > 0$,
and any $u \in G \setminus \{0\}$ whose cyclic order $\ell = d / \gcd(i, j, d) \ge 3$ is odd,
the isotropic Weyl map $\mathcal{E}_{\mathrm{iso}}(t)$ with $p(t) = \frac{|G|-1}{|G|}(1 - e^{-ct})$
is a Markovian semigroup while the constituent Weyl dephasing map $\mathcal{E}_u^p(t)$ is
eternally non-Markovian. -/
theorem theorem1_odd_part (d : ℕ) [NeZero d] {G : AddSubgroup (PhaseSpace d)}
    (hG : 3 ≤ Nat.card G) {c : ℝ} (hc : 0 < c) {u : PhaseSpace d}
    (huG : u ∈ G) (hu0 : u ≠ 0) (hodd : Odd (cyclicOrder d u) ∧ 3 ≤ cyclicOrder d u) :
    IsMarkovianSemigroup (isoWeylMap d G (isoSemigroupParam (Nat.card G) c)) ∧
      IsWeylEternallyNonMarkovian d
        (fun t ↦ dephasingWeights d u (isoSemigroupParam (Nat.card G) c t)) := by
  refine ⟨isMarkovianSemigroup_isoWeylMap_of_nonneg d
    (two_le_card_of_mem_of_ne_zero huG hu0) hc.le, ?_⟩
  have hK : (3 : ℝ) ≤ (Nat.card G : ℝ) := by exact_mod_cast hG
  have hr0 : 0 < ((Nat.card G : ℝ) - 1) / (Nat.card G : ℝ) :=
    div_pos (by linarith) (by linarith)
  have hr1 : ((Nat.card G : ℝ) - 1) / (Nat.card G : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hfun : (fun t ↦ dephasingWeights d u (isoSemigroupParam (Nat.card G) c t)) =
      fun t ↦ dephasingWeights d u (expRiseParam (((Nat.card G : ℝ) - 1) / (Nat.card G : ℝ)) c t) :=
    funext fun t ↦ by rw [isoSemigroupParam_eq_expRiseParam]
  rw [hfun]
  exact lem_ENM_Weyl_dephasing_repaired d hu0 hr0 hr1 hc (Or.inl hodd)

/-- **Convex mixture of non-eternally-non-Markovian Weyl dephasing maps**: for $|G| \ge 3$,
$c > 0$, and any $u \in G \setminus \{0\}$ whose cyclic order $\ell = d / \gcd(i, j, d) \ge 2$ is
even, the isotropic Weyl map $\mathcal{E}_{\mathrm{iso}}(t)$ with
$p(t) = \frac{|G|-1}{|G|}(1 - e^{-ct})$ is a Markovian semigroup while the constituent Weyl
dephasing map $\mathcal{E}_u^p(t)$ is not eternally non-Markovian. -/
theorem theorem1_even_part (d : ℕ) [NeZero d] {G : AddSubgroup (PhaseSpace d)}
    (hG : 3 ≤ Nat.card G) {c : ℝ} (hc : 0 < c) {u : PhaseSpace d}
    (huG : u ∈ G) (hu0 : u ≠ 0) (heven : Even (cyclicOrder d u) ∧ 2 ≤ cyclicOrder d u) :
    IsMarkovianSemigroup (isoWeylMap d G (isoSemigroupParam (Nat.card G) c)) ∧
      ¬ IsWeylEternallyNonMarkovian d
        (fun t ↦ dephasingWeights d u (isoSemigroupParam (Nat.card G) c t)) := by
  refine ⟨isMarkovianSemigroup_isoWeylMap_of_nonneg d
    (two_le_card_of_mem_of_ne_zero huG hu0) hc.le, ?_⟩
  have hK : (3 : ℝ) ≤ (Nat.card G : ℝ) := by exact_mod_cast hG
  have hr_half : 1 / 2 < ((Nat.card G : ℝ) - 1) / (Nat.card G : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hr1 : ((Nat.card G : ℝ) - 1) / (Nat.card G : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hfun : (fun t ↦ dephasingWeights d u (isoSemigroupParam (Nat.card G) c t)) =
      fun t ↦ dephasingWeights d u (expRiseParam (((Nat.card G : ℝ) - 1) / (Nat.card G : ℝ)) c t) :=
    funext fun t ↦ by rw [isoSemigroupParam_eq_expRiseParam]
  rw [hfun]
  exact not_ENM_of_even_cyclicOrder_of_half_lt d hu0 heven.1 hr_half hr1.le hc

end IrreducibleENMAndTheorem1

end Papers.arxiv_2605_23852
