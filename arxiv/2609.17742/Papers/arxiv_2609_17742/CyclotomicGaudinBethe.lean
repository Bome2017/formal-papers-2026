module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Tarasov, Alexander Varchenko,
   "Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step", arXiv:2609.17742
   (v2), https://arxiv.org/abs/2609.17742v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2609_17742.CyclotomicGaudinComm
public import Papers.arxiv_2609_17742.IntegralRepCoboundary

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import all Papers.arxiv_2609_17742.MultConnection

/-!
# Cyclotomic Gaudin Bethe Ansatz and Diagonalization (Appendix A.3--A.5)

Formalizes the semiclassical scalar/weight asymptotics, the cyclotomic Gaudin Bethe vector, its
diagonalization of the cyclotomic Gaudin Hamiltonians (Theorem `\ref{thm VY BA}`, eqs.
`\eqref{bae cy}`, `\eqref{Int cy}`, `\eqref{ei cy}`, L2216--2269), and its `t`- and `z`-shift
properties (Remark, L2407--2421) from Appendix A of Tarasov--Varchenko (`arXiv:2609.17742v2`)
under standard Lean axioms:

1. Semiclassical scalar functions `gaudinXi`, `gaudinZeta`, `tildeXi`, `tildeZeta` (`L2220--2229`,
   `L2350--2360`), root-of-unity sum identities (`L2364--2371`), and first-order `ε → 0`
   expansions of `masterPhi` at `κ = ϑ(1 - 4 μ_tw ε)` (`L2310`, `\eqref{PhiX}`), `masterPsi`,
   and their monodromies (`\eqref{Xit}`, `L2378--2380`).
2. Classical weight function `classicalWeightCoeff` / `classicalWeightVec` (`\eqref{WFF}`,
   `L2233--2242`), cyclotomic Gaudin Bethe vector `gaudinBetheVec` (`\eqref{Int cy}`,
   `L2259--2261`), its semiclassical limit `tendsto_weightCoeffPart_one_sub` (`L2390--2391`), and
   its `t`- and `z`-shift properties (`gaudinBetheVec_shift_t`, `gaudinBetheVec_shift_t_one`,
   `gaudinBetheVec_shift_z`, `L2413--2416`).
3. Finite-orbit multiplicative monodromy identity for the trigonometric qKZ integral
   representation and the semiclassical `ε → 0` proof of Theorem `\ref{thm VY BA}`
   (`cyclotomicGaudinOp_eigen_gaudinBetheVec`, `cyclotomicGaudinOp_apply_gaudinBetheVec`,
   `L2245--2269`, `L2334--2405`).

## Formalization Notes

In `arXiv:2609.17742v2` (Appendix A.5, Remark, L2407--2421), eq. L2416 prints
`J(t^0; p z_m^0) = ϑ^{(Λ_m - \mathbf{h}^{(m)})/2} J(t^0; z^0)` (`gaudinBetheVec_shift_z`),
while eq. L2413 still prints `J(p t_l^0; z^0) = J(t^0; z^0)` without the factor `ϑ⁻¹`
(`gaudinBetheVec_shift_t`, reducing to `1` at `ϑ = 1`).
-/

namespace Papers.arxiv_2609_17742

public section

open Filter
open scoped BigOperators Topology

/-! ### Part 1: Scalar Functions, Root-of-Unity Sums, and Monodromy Expansions -/

section ScalarAsymptotics
variable {n r : ℕ}

/-- First-order logarithmic derivative `\Xi_l(t; z)` of `\Phi_l(t; z)` at
`κ = ϑ(1 - 4 μ_tw ε)` as `q = 1 - ε → 1` (eq. `\eqref{Xi}`, L2351--2356). -/
noncomputable def gaudinXi (Λ : Fin n → ℂ) (μ_tw p : ℂ) (l : Fin r) (t : Fin r → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  -4 * μ_tw + (∑ i : Fin n, Λ i * ((t l / z i) / (1 - t l / z i) + (1 - p * (t l / z i))⁻¹)) -
    2 * ∑ j ∈ Finset.univ.erase l, ((1 - t l / t j)⁻¹ + (p * (t l / t j)) / (1 - p * (t l / t j)))

theorem gaudinXi_def (Λ : Fin n → ℂ) (μ_tw p : ℂ) (l : Fin r) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    gaudinXi Λ μ_tw p l t z = -4 * μ_tw +
      (∑ i : Fin n, Λ i * ((t l / z i) / (1 - t l / z i) + (1 - p * (t l / z i))⁻¹)) -
      2 * ∑ j ∈ Finset.univ.erase l,
        ((1 - t l / t j)⁻¹ + (p * (t l / t j)) / (1 - p * (t l / t j))) := by rfl

/-- First-order logarithmic derivative `\Zeta_m(t; z)` of `\Psi_m(t; z)` as `q = 1 - ε → 1`
(eq. `\eqref{Xi}`, L2359--2360). -/
noncomputable def gaudinZeta (Λ : Fin n → ℂ) (p : ℂ) (m : Fin n) (t : Fin r → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  -Λ m * ∑ j : Fin r, ((1 - t j / z m)⁻¹ + (t j / z m) / (p - t j / z m))

theorem gaudinZeta_def (Λ : Fin n → ℂ) (p : ℂ) (m : Fin n) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    gaudinZeta Λ p m t z =
      -Λ m * ∑ j : Fin r, ((1 - t j / z m)⁻¹ + (t j / z m) / (p - t j / z m)) := by rfl

/-- Cyclotomic Bethe ansatz function `\tilde\Xi_l(t; z)` (eq. `\eqref{Xil}`, L2221--2224). -/
noncomputable def tildeXi (Λ : Fin n → ℂ) (μ_tw : ℂ) (k : ℕ) (l : Fin r) (t : Fin r → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  -4 * μ_tw + 2 * (r : ℂ) - 2 - (∑ i : Fin n, Λ i) +
    (∑ i : Fin n, 2 * Λ i / (1 - t l ^ k / z i ^ k)) -
    ∑ j ∈ Finset.univ.erase l, 4 / (1 - t l ^ k / t j ^ k)

theorem tildeXi_def (Λ : Fin n → ℂ) (μ_tw : ℂ) (k : ℕ) (l : Fin r) (t : Fin r → ℂ)
    (z : Fin n → ℂ) :
    tildeXi Λ μ_tw k l t z = -4 * μ_tw + 2 * (r : ℂ) - 2 - (∑ i : Fin n, Λ i) +
      (∑ i : Fin n, 2 * Λ i / (1 - t l ^ k / z i ^ k)) -
      ∑ j ∈ Finset.univ.erase l, 4 / (1 - t l ^ k / t j ^ k) := by rfl

/-- Cyclotomic Gaudin eigenvalue parameter `\tilde\Zeta_m(t; z)` (up to factor `k / 2`,
L2227--2229). -/
noncomputable def tildeZeta (Λ : Fin n → ℂ) (k : ℕ) (m : Fin n) (t : Fin r → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  (r : ℂ) * Λ m - ∑ j : Fin r, 2 * Λ m / (1 - t j ^ k / z m ^ k)

theorem tildeZeta_def (Λ : Fin n → ℂ) (k : ℕ) (m : Fin n) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    tildeZeta Λ k m t z = (r : ℂ) * Λ m - ∑ j : Fin r, 2 * Λ m / (1 - t j ^ k / z m ^ k) := by rfl

/-- Explicit eigenvalue formula matching eq. `\eqref{ei cy}` (L2267). -/
theorem half_mul_tildeZeta_eq_eigenvalue (Λ : Fin n → ℂ) (k : ℕ) (m : Fin n) (t : Fin r → ℂ)
    (z : Fin n → ℂ) :
    (k : ℂ) / 2 * tildeZeta Λ k m t z =
      (1 / 2 : ℂ) * (k : ℂ) * (r : ℂ) * Λ m -
        ∑ j : Fin r, ((k : ℂ) * Λ m) / (1 - (t j / z m) ^ k) := by
  rw [tildeZeta_def, mul_sub, Finset.mul_sum]; congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [div_pow]; ring

/-- Explicit expansion of `k * tildeZeta Λ k m t z` (twice eq. `\eqref{ei cy}`, L2267). -/
theorem mul_tildeZeta_eq_eigenvalue (Λ : Fin n → ℂ) (k : ℕ) (m : Fin n) (t : Fin r → ℂ)
    (z : Fin n → ℂ) :
    (k : ℂ) * tildeZeta Λ k m t z =
      (k : ℂ) * (r : ℂ) * Λ m - ∑ j : Fin r, (2 * (k : ℂ) * Λ m) / (1 - (t j / z m) ^ k) := by
  rw [tildeZeta_def, mul_sub, Finset.mul_sum]; congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [div_pow]; ring

private theorem isPrimitiveRoot_inv_c {p : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k) :
    IsPrimitiveRoot p⁻¹ k :=
  ⟨by rw [inv_pow, hp.pow_eq_one, inv_one], fun l hl ↦ by
    rw [inv_pow, inv_eq_one] at hl; exact hp.dvd_of_pow_eq_one l hl⟩

private theorem one_sub_pow_mul_ne_zero {p : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k) (hk : k ≠ 0)
    {x : ℂ} (hx : 1 - x ^ k ≠ 0) (c : ℕ) : 1 - p ^ c * x ≠ 0 := fun h0 ↦ by
  have hpc : p ^ c = p ^ (c % k) := by
    conv_lhs => rw [← Nat.div_add_mod c k]
    rw [pow_add, pow_mul, hp.pow_eq_one, one_pow, one_mul]
  rw [hpc] at h0; have h := prod_range_sub_primitiveRoot_mul hp hk 1 x; rw [one_pow] at h
  exact hx (h ▸ Finset.prod_eq_zero
    (Finset.mem_range.mpr (Nat.mod_lt c (Nat.pos_of_ne_zero hk))) h0)

private theorem sum_range_shift_pow_one {p : ℂ} {k : ℕ} (hp : p ^ k = 1) (f : ℂ → ℂ) :
    ∑ c ∈ Finset.range k, f (p ^ (c + 1)) = ∑ c ∈ Finset.range k, f (p ^ c) := by
  have h1 := Finset.sum_range_succ (fun c ↦ f (p ^ c)) k
  have h2 := Finset.sum_range_succ' (fun c ↦ f (p ^ c)) k
  rw [pow_zero] at h2; rw [hp] at h1; exact add_right_cancel (h2.symm.trans h1)

private theorem hasDerivAt_finset_prod' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℂ → ℂ} {f' : ι → ℂ} {x : ℂ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y ↦ ∏ i ∈ s, f i y) (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) * f' i) x := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact hasDerivAt_const x (1 : ℂ)
  | insert a s ha ih =>
    rw [show (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y from
      funext fun y ↦ Finset.prod_insert ha]
    convert (hf a (Finset.mem_insert_self a s)).fun_mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (f' a), Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha]), mul_assoc]

private theorem hasDerivAt_finset_prod_mul {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (g : ι → ℂ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f i 0 * g i) 0) :
    HasDerivAt (fun ε : ℂ ↦ ∏ i ∈ s, f i ε) ((∏ i ∈ s, f i 0) * ∑ i ∈ s, g i) 0 := by
  classical
  convert hasDerivAt_finset_prod' s hf using 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [← mul_assoc, Finset.prod_erase_mul s _ hi]

private theorem div_deriv_log {N D N' D' : ℂ} (hN : N ≠ 0) (hD : D ≠ 0) :
    (N' * D - N * D') / D ^ 2 = (N / D) * (N' / N - D' / D) := by field_simp [hN, hD]

/-- Root-of-unity sum identity `∑_{j=0}^{k-1} (p^j x) / (1 - p^j x) = k x^k / (1 - x^k)`. -/
theorem sum_mul_div_one_sub_primitiveRoot_mul {p : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k)
    (hk : k ≠ 0) {x : ℂ} (hx : 1 - x ^ k ≠ 0) :
    ∑ j ∈ Finset.range k, (p ^ j * x) / (1 - p ^ j * x) = (k : ℂ) * x ^ k / (1 - x ^ k) := by
  have hd1 := hasDerivAt_finset_prod' (Finset.range k) (x := x)
    (f := fun j y ↦ 1 - p ^ j * y) (f' := fun j ↦ -p ^ j)
    fun j _ ↦ by simpa using ((hasDerivAt_id x).const_mul (p ^ j)).const_sub 1
  rw [show (fun y : ℂ ↦ ∏ j ∈ Finset.range k, (1 - p ^ j * y)) = fun y ↦ 1 - y ^ k from
    funext fun y ↦ by simpa [one_pow] using prod_range_sub_primitiveRoot_mul hp hk 1 y] at hd1
  have heq := hd1.unique (show HasDerivAt (fun y : ℂ ↦ 1 - y ^ k) (-(k : ℂ) * x ^ (k - 1)) x by
    simpa [neg_mul] using ((hasDerivAt_id x).pow k).const_sub 1)
  have hfac : (∑ j ∈ Finset.range k, (∏ i ∈ (Finset.range k).erase j, (1 - p ^ i * x)) * (-p ^ j)) =
      (1 - x ^ k) * ∑ j ∈ Finset.range k, (-p ^ j) / (1 - p ^ j * x) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h := prod_range_sub_primitiveRoot_mul hp hk 1 x; rw [one_pow] at h
    rw [← h, ← Finset.prod_erase_mul (Finset.range k) _ hj, mul_assoc,
      mul_div_cancel₀ _ (one_sub_pow_mul_ne_zero hp hk hx j)]
  rw [hfac] at heq; have hmul := congrArg ((-x) * ·) heq
  rw [show (-x) * (-(k : ℂ) * x ^ (k - 1)) = (k : ℂ) * x ^ k by
      rw [show (-x) * (-(k : ℂ) * x ^ (k - 1)) = (k : ℂ) * (x * x ^ (k - 1)) by ring,
        ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)],
    show (-x) * ((1 - x ^ k) * ∑ j ∈ Finset.range k, (-p ^ j) / (1 - p ^ j * x)) =
      (1 - x ^ k) * ∑ j ∈ Finset.range k, (p ^ j * x) / (1 - p ^ j * x) by
      rw [mul_left_comm, Finset.mul_sum]; exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)]
    at hmul
  exact (eq_div_iff hx).mpr (by rw [mul_comm]; exact hmul)

/-- Root-of-unity sum identity `∑_{j=0}^{k-1} (1 - p^j x)⁻¹ = k / (1 - x^k)`. -/
theorem sum_inv_one_sub_primitiveRoot_mul {p : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k)
    (hk : k ≠ 0) {x : ℂ} (hx : 1 - x ^ k ≠ 0) :
    ∑ j ∈ Finset.range k, (1 - p ^ j * x)⁻¹ = (k : ℂ) / (1 - x ^ k) := by
  rw [Finset.sum_congr rfl fun j _ ↦ show (1 - p ^ j * x)⁻¹ = 1 + (p ^ j * x) / (1 - p ^ j * x) by
      have hne := one_sub_pow_mul_ne_zero hp hk hx j; field_simp [hne]; ring,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    sum_mul_div_one_sub_primitiveRoot_mul hp hk hx]; field_simp [hx]; ring

private theorem sum_pair_primitiveRoot {p : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k) (hk : k ≠ 0)
    {x : ℂ} (hx : 1 - x ^ k ≠ 0) :
    (∑ c ∈ Finset.range k, ((p ^ c * x) / (1 - p ^ c * x) + (1 - p ^ (c + 1) * x)⁻¹)) =
        (k : ℂ) * (-1 + 2 / (1 - x ^ k)) ∧
      (∑ c ∈ Finset.range k, ((1 - p ^ c * x)⁻¹ + (p ^ (c + 1) * x) / (1 - p ^ (c + 1) * x))) =
        (k : ℂ) * (-1 + 2 / (1 - x ^ k)) :=
  ⟨by rw [Finset.sum_add_distrib, sum_range_shift_pow_one hp.pow_eq_one (fun u ↦ (1 - u * x)⁻¹),
      sum_mul_div_one_sub_primitiveRoot_mul hp hk hx, sum_inv_one_sub_primitiveRoot_mul hp hk hx]
      field_simp [hx]; ring,
   by rw [Finset.sum_add_distrib,
      sum_range_shift_pow_one hp.pow_eq_one (fun u ↦ (u * x) / (1 - u * x)),
      sum_inv_one_sub_primitiveRoot_mul hp hk hx, sum_mul_div_one_sub_primitiveRoot_mul hp hk hx]
      field_simp [hx]; ring⟩

/-- Orbit sum `∑_{c=0}^{k-1} \Xi_l(p^c t_l; z) = k \tilde\Xi_l(t; z)`. -/
theorem sum_gaudinXi_eq_mul_tildeXi (Λ : Fin n → ℂ) (μ_tw : ℂ) {p : ℂ} {k : ℕ}
    (hp : IsPrimitiveRoot p k) (hk : k ≠ 0) (l : Fin r) {t : Fin r → ℂ} {z : Fin n → ℂ}
    (htz : ∀ i : Fin n, 1 - (t l / z i) ^ k ≠ 0)
    (htt : ∀ j : Fin r, j ≠ l → 1 - (t l / t j) ^ k ≠ 0) :
    ∑ c ∈ Finset.range k, gaudinXi Λ μ_tw p l (mulShift t l (p ^ c)) z =
      (k : ℂ) * tildeXi Λ μ_tw k l t z := by
  simp_rw [gaudinXi_def, mulShift_same]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm (s := Finset.range k) (t := Finset.univ),
    Finset.sum_comm (s := Finset.range k) (t := Finset.univ.erase l)]
  have hS1 : (∑ i : Fin n, ∑ c ∈ Finset.range k, Λ i * ((p ^ c * t l / z i) /
        (1 - p ^ c * t l / z i) + (1 - p * (p ^ c * t l / z i))⁻¹)) =
      (k : ℂ) * (-(∑ i : Fin n, Λ i) + ∑ i : Fin n, 2 * Λ i / (1 - t l ^ k / z i ^ k)) := by
    rw [Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.mul_sum, Finset.sum_congr rfl fun c _ ↦ by
            rw [mul_div_assoc, ← mul_assoc, ← pow_succ'],
          (sum_pair_primitiveRoot hp hk (htz i)).1, div_pow],
      mul_add, mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hr1 : 1 ≤ r := by have := l.isLt; omega
  have hS2 : (∑ j ∈ Finset.univ.erase l, ∑ c ∈ Finset.range k,
        ((1 - p ^ c * t l / mulShift t l (p ^ c) j)⁻¹ +
          (p * (p ^ c * t l / mulShift t l (p ^ c) j)) /
            (1 - p * (p ^ c * t l / mulShift t l (p ^ c) j)))) =
      (k : ℂ) * (-((r : ℂ) - 1) + ∑ j ∈ Finset.univ.erase l, 2 / (1 - t l ^ k / t j ^ k)) := by
    rw [Finset.sum_congr rfl fun j hj ↦ by
        have hjl := (Finset.mem_erase.mp hj).1
        rw [Finset.sum_congr rfl fun c _ ↦ by
            rw [mulShift_ne t hjl, mul_div_assoc, ← mul_assoc, ← pow_succ'],
          (sum_pair_primitiveRoot hp hk (htt j hjl)).2, div_pow],
      ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hr1, Nat.cast_one]; ring
  rw [hS1, hS2, tildeXi_def, show ∑ j ∈ Finset.univ.erase l, (4 : ℂ) / (1 - t l ^ k / t j ^ k) =
    2 * ∑ j ∈ Finset.univ.erase l, 2 / (1 - t l ^ k / t j ^ k) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- Orbit sum `∑_{c=0}^{k-1} \Zeta_m(t; p^c z_m) = k \tilde\Zeta_m(t; z)`. -/
theorem sum_gaudinZeta_eq_mul_tildeZeta (Λ : Fin n → ℂ) {p : ℂ} {k : ℕ}
    (hp : IsPrimitiveRoot p k) (hk : k ≠ 0) (m : Fin n) {t : Fin r → ℂ} {z : Fin n → ℂ}
    (htz : ∀ j : Fin r, 1 - (t j / z m) ^ k ≠ 0) :
    ∑ c ∈ Finset.range k, gaudinZeta Λ p m t (mulShift z m (p ^ c)) =
      (k : ℂ) * tildeZeta Λ k m t z := by
  have hp0 : p ≠ 0 := hp.ne_zero hk; have hpi := isPrimitiveRoot_inv_c hp
  simp only [gaudinZeta_def, mulShift_same, ← Finset.mul_sum]; rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.sum_congr rfl fun c _ ↦ show (1 - t j / (p ^ c * z m))⁻¹ +
            (t j / (p ^ c * z m)) / (p - t j / (p ^ c * z m)) = (1 - p⁻¹ ^ c * (t j / z m))⁻¹ +
            (p⁻¹ ^ (c + 1) * (t j / z m)) / (1 - p⁻¹ ^ (c + 1) * (t j / z m)) by
          have h1 : t j / (p ^ c * z m) = p⁻¹ ^ c * (t j / z m) := by
            rw [inv_pow, div_mul_eq_div_div_swap, div_eq_inv_mul]
          rw [h1, pow_succ', mul_assoc]; congr 1; field_simp [hp0],
        (sum_pair_primitiveRoot hpi hk (htz j)).2, div_pow],
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, tildeZeta_def, show ∑ j : Fin r, 2 * Λ m / (1 - t j ^ k / z m ^ k) =
      Λ m * ∑ j : Fin r, 2 / (1 - t j ^ k / z m ^ k) from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- Leading `ε = 0` value `\Phi_l^0(t; z) = ϑ ∏_{i=1}^n (1 - t_l/z_i) / (1 - p t_l/z_i)`. -/
noncomputable def masterPhiZero (ϑ p : ℂ) (l : Fin r) (t : Fin r → ℂ) (z : Fin n → ℂ) : ℂ :=
  ϑ * ∏ i : Fin n, (1 - t l / z i) / (1 - p * (t l / z i))

/-- Leading `ε = 0` value `\Psi_m^0(t; z) = ∏_{j=1}^r (1 - t_j/z_m) / (1 - t_j/(p z_m))`. -/
noncomputable def masterPsiZero (p : ℂ) (m : Fin n) (t : Fin r → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∏ j : Fin r, (1 - t j / z m) / (1 - t j / (p * z m))

private theorem hasDerivAt_one_sub_cpow_c (Λ : ℂ) :
    HasDerivAt (fun ε : ℂ ↦ (1 - ε) ^ Λ) (-Λ) 0 := by
  simpa using ((hasDerivAt_id (0 : ℂ)).const_sub 1).cpow_const (c := Λ)
    (by simp [Complex.mem_slitPlane_iff])

/-- Value of `masterPhi` at `ε = 0`. -/
theorem masterPhi_at_zero (ϑ p : ℂ) (l : Fin r) {t : Fin r → ℂ} {z : Fin n → ℂ}
    (htt1 : ∀ j : Fin r, j ≠ l → 1 - t l / t j ≠ 0)
    (http : ∀ j : Fin r, j ≠ l → 1 - p * (t l / t j) ≠ 0) :
    masterPhi 1 (fun _ ↦ 1) ϑ p l t z = masterPhiZero ϑ p l t z := by
  rw [masterPhi_def, masterPhiZero,
    Finset.prod_eq_one (s := Finset.univ.erase l) fun j hj ↦ by
      have hjl := (Finset.mem_erase.mp hj).1; simp only [one_pow, mul_one]
      rw [mul_comm (1 - p * (t l / t j)), div_self (mul_ne_zero (htt1 j hjl) (http j hjl))]]
  simp only [one_mul, mul_one]

/-- Value of `masterPsi` at `ε = 0`. -/
theorem masterPsi_at_zero (p : ℂ) (m : Fin n) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    masterPsi (fun _ ↦ 1) p m t z = masterPsiZero p m t z := by simp [masterPsi_def, masterPsiZero]

/-- First-order semiclassical expansion of `\Phi_l(t; z)` at `κ = ϑ(1 - 4 μ_tw ε)` as
`q = 1 - ε → 1` (eq. `\eqref{PhiX}`, L2310, L2341--2342). -/
theorem hasDerivAt_masterPhi_one_sub (Λ : Fin n → ℂ) (ϑ μ_tw p : ℂ) (l : Fin r)
    {t : Fin r → ℂ} {z : Fin n → ℂ}
    (htz1 : ∀ i : Fin n, 1 - t l / z i ≠ 0) (htzp : ∀ i : Fin n, 1 - p * (t l / z i) ≠ 0)
    (htt1 : ∀ j : Fin r, j ≠ l → 1 - t l / t j ≠ 0)
    (http : ∀ j : Fin r, j ≠ l → 1 - p * (t l / t j) ≠ 0) :
    HasDerivAt
      (fun ε : ℂ ↦ masterPhi (1 - ε) (fun i ↦ (1 - ε) ^ Λ i) (ϑ * (1 - 4 * μ_tw * ε)) p l t z)
      (masterPhiZero ϑ p l t z * gaudinXi Λ μ_tw p l t z) 0 := by
  have hκ : HasDerivAt (fun ε : ℂ ↦ ϑ * (1 - 4 * μ_tw * ε)) (ϑ * (-(4 * μ_tw))) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (4 * μ_tw)).const_sub 1).const_mul ϑ
  have hP1 : HasDerivAt (fun ε : ℂ ↦ ∏ i : Fin n, (1 - (1 - ε) ^ Λ i * (t l / z i)) /
        ((1 - ε) ^ Λ i - p * (t l / z i)))
      ((∏ i : Fin n, (1 - t l / z i) / (1 - p * (t l / z i))) *
        ∑ i : Fin n, Λ i * ((t l / z i) / (1 - t l / z i) + (1 - p * (t l / z i))⁻¹)) 0 := by
    simpa only [sub_zero, Complex.one_cpow, one_mul] using
      hasDerivAt_finset_prod_mul (Finset.univ : Finset (Fin n))
        (fun i ε ↦ (1 - (1 - ε) ^ Λ i * (t l / z i)) / ((1 - ε) ^ Λ i - p * (t l / z i)))
        (fun i ↦ Λ i * ((t l / z i) / (1 - t l / z i) + (1 - p * (t l / z i))⁻¹)) fun i _ ↦ by
        set u := t l / z i
        convert (show HasDerivAt (fun ε : ℂ ↦ 1 - (1 - ε) ^ Λ i * u) (Λ i * u) 0 by
            simpa using ((hasDerivAt_one_sub_cpow_c (Λ i)).mul_const u).const_sub 1).fun_div
          (show HasDerivAt (fun ε : ℂ ↦ (1 - ε) ^ Λ i - p * u) (-Λ i) 0 by
            simpa using (hasDerivAt_one_sub_cpow_c (Λ i)).sub_const (p * u))
          (by simpa using htzp i) using 1
        simp only [sub_zero, Complex.one_cpow, one_mul]; rw [div_deriv_log (htz1 i) (htzp i)]; ring
  have hval0 : ∀ j ∈ Finset.univ.erase l,
      ((1 - p * (t l / t j)) * ((1 - (0 : ℂ)) ^ 2 - t l / t j)) /
        ((1 - t l / t j) * (1 - p * (1 - (0 : ℂ)) ^ 2 * (t l / t j))) = 1 := fun j hj ↦ by
    have hjl := (Finset.mem_erase.mp hj).1; simp only [sub_zero, one_pow, mul_one]
    rw [mul_comm (1 - p * (t l / t j)), div_self (mul_ne_zero (htt1 j hjl) (http j hjl))]
  have hP2 : HasDerivAt (fun ε : ℂ ↦ ∏ j ∈ Finset.univ.erase l,
        ((1 - p * (t l / t j)) * ((1 - ε) ^ 2 - t l / t j)) /
          ((1 - t l / t j) * (1 - p * (1 - ε) ^ 2 * (t l / t j))))
      (1 * ∑ j ∈ Finset.univ.erase l,
        (-2) * ((1 - t l / t j)⁻¹ + (p * (t l / t j)) / (1 - p * (t l / t j)))) 0 := by
    have hprod := hasDerivAt_finset_prod_mul (Finset.univ.erase l)
      (fun j ε ↦ ((1 - p * (t l / t j)) * ((1 - ε) ^ 2 - t l / t j)) /
        ((1 - t l / t j) * (1 - p * (1 - ε) ^ 2 * (t l / t j))))
      (fun j ↦ (-2) * ((1 - t l / t j)⁻¹ + (p * (t l / t j)) / (1 - p * (t l / t j)))) fun j hj ↦ by
      have hjl := (Finset.mem_erase.mp hj).1; set v := t l / t j
      have hv1 := htt1 j hjl; have hvp := http j hjl
      have hq2 : HasDerivAt (fun ε : ℂ ↦ (1 - ε) ^ 2) (-2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_sub 1).fun_pow 2
      have hden1 : HasDerivAt (fun ε : ℂ ↦ 1 - p * (1 - ε) ^ 2 * v) (2 * p * v) 0 := by
        convert ((hq2.const_mul p).mul_const v).const_sub 1 using 1; ring
      convert ((hq2.sub_const v).const_mul (1 - p * v)).fun_div (hden1.const_mul (1 - v))
        (by simp only [sub_zero, one_pow, mul_one]; exact mul_ne_zero hv1 hvp) using 1
      simp only [sub_zero, one_pow, mul_one]
      rw [div_deriv_log (mul_ne_zero hvp hv1) (mul_ne_zero hv1 hvp),
        mul_div_mul_left _ _ hvp, mul_div_mul_left _ _ hv1]; ring
    rwa [Finset.prod_eq_one hval0] at hprod
  convert (hκ.fun_mul hP1).fun_mul hP2 using 1
  · funext ε; exact masterPhi_def _ _ _ _ _ _ _
  · rw [Finset.prod_eq_one hval0]
    simp only [sub_zero, mul_zero, Complex.one_cpow, one_mul, mul_one, masterPhiZero,
      gaudinXi_def, ← Finset.mul_sum]; ring

/-- First-order semiclassical expansion of `\Psi_m(t; z)` as `q = 1 - ε → 1`
(eq. `\eqref{PhiX}`, L2345--2346). -/
theorem hasDerivAt_masterPsi_one_sub (Λ : Fin n → ℂ) {p : ℂ} (hp : p ≠ 0) (m : Fin n)
    {t : Fin r → ℂ} {z : Fin n → ℂ}
    (htz1 : ∀ j : Fin r, 1 - t j / z m ≠ 0) (htzp : ∀ j : Fin r, p - t j / z m ≠ 0) :
    HasDerivAt (fun ε : ℂ ↦ masterPsi (fun i ↦ (1 - ε) ^ Λ i) p m t z)
      (masterPsiZero p m t z * gaudinZeta Λ p m t z) 0 := by
  have hf := hasDerivAt_finset_prod_mul (Finset.univ : Finset (Fin r))
    (fun j ε ↦ ((1 - ε) ^ Λ m - t j / z m) / (1 - (1 - ε) ^ Λ m * t j / (p * z m)))
    (fun j ↦ -Λ m * ((1 - t j / z m)⁻¹ + (t j / z m) / (p - t j / z m))) fun j _ ↦ by
    set u := t j / z m; have hu1 := htz1 j; have hup := htzp j
    have hrew : ∀ ε : ℂ, (1 - ε) ^ Λ m * t j / (p * z m) = (1 - ε) ^ Λ m * (u / p) := fun ε ↦ by
      dsimp only [u]; rw [mul_div_assoc, div_mul_eq_div_div_swap]
    have hd0 : 1 - u / p ≠ 0 := by
      rw [show 1 - u / p = (p - u) / p by field_simp [hp]]; exact div_ne_zero hup hp
    convert (show HasDerivAt (fun ε : ℂ ↦ (1 - ε) ^ Λ m - u) (-Λ m) 0 by
        simpa using (hasDerivAt_one_sub_cpow_c (Λ m)).sub_const u).fun_div
      (show HasDerivAt (fun ε : ℂ ↦ 1 - (1 - ε) ^ Λ m * t j / (p * z m)) (Λ m * (u / p)) 0 by
        simp_rw [hrew]
        simpa using ((hasDerivAt_one_sub_cpow_c (Λ m)).mul_const (u / p)).const_sub 1)
      (by rw [hrew]; simpa using hd0) using 1
    rw [hrew]; simp only [sub_zero, Complex.one_cpow, one_mul]
    rw [div_deriv_log hu1 hd0, show 1 - u / p = (p - u) / p by field_simp [hp]]
    dsimp only [u]; field_simp [hp, hu1, hup]; ring
  convert hf using 1
  · funext ε; exact masterPsi_def _ _ _ _ _
  · simp only [sub_zero, Complex.one_cpow, one_mul, masterPsiZero, gaudinZeta_def, ← Finset.mul_sum]

/-- Value of the master monodromy `\tilde\Phi_l(t; z)` at `ε = 0`. -/
theorem masterMonodromyPhi_at_zero {ϑ p : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k)
    (hk : k ≠ 0) (hϑ : ϑ ^ k = 1) (l : Fin r) {t : Fin r → ℂ} {z : Fin n → ℂ}
    (htz : ∀ i : Fin n, 1 - (t l / z i) ^ k ≠ 0)
    (htt : ∀ j : Fin r, j ≠ l → 1 - (t l / t j) ^ k ≠ 0) :
    rankOneMulMonodromyT p k (masterPhi 1 (fun _ ↦ 1) ϑ p) l t z = 1 := by
  rw [masterMonodromyPhi_eq hp hk l t z htt, hϑ, one_mul,
    Finset.prod_eq_one fun i _ ↦ by simpa [div_pow] using div_self (htz i),
    Finset.prod_eq_one fun j hj ↦ by
      simpa [div_pow] using div_self (htt j (Finset.mem_erase.mp hj).1), one_mul]

/-- Value of the master monodromy `\tilde\Psi_m(t; z)` at `ε = 0`. -/
theorem masterMonodromyPsi_at_zero {p : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k) (hk : k ≠ 0)
    (m : Fin n) {t : Fin r → ℂ} {z : Fin n → ℂ} (htz : ∀ j : Fin r, 1 - (t j / z m) ^ k ≠ 0) :
    rankOneMulMonodromyZ p k (masterPsi (fun _ ↦ 1) p) m t z = 1 := by
  rw [masterMonodromyPsi_eq hp hk m t z]
  exact Finset.prod_eq_one fun j _ ↦ by simpa [div_pow] using div_self (htz j)

/-- First-order semiclassical expansion of `\tilde\Phi_l(t; z)` at `κ = ϑ(1 - 4 μ_tw ε)`:
`\tilde\Phi_l(t; z) = 1 + ε k \tilde\Xi_l(t; z) + o(ε)` (eq. `\eqref{Xit}`, L2379). -/
theorem hasDerivAt_masterMonodromyPhi_one_sub (Λ : Fin n → ℂ) {ϑ : ℂ} (μ_tw : ℂ)
    {p : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k) (hk : k ≠ 0) (hϑ : ϑ ^ k = 1) (l : Fin r)
    {t : Fin r → ℂ} {z : Fin n → ℂ} (htz : ∀ i : Fin n, 1 - (t l / z i) ^ k ≠ 0)
    (htt : ∀ j : Fin r, j ≠ l → 1 - (t l / t j) ^ k ≠ 0) :
    HasDerivAt (fun ε : ℂ ↦ rankOneMulMonodromyT p k
        (masterPhi (1 - ε) (fun i ↦ (1 - ε) ^ Λ i) (ϑ * (1 - 4 * μ_tw * ε)) p) l t z)
      ((k : ℂ) * tildeXi Λ μ_tw k l t z) 0 := by
  have hprod := hasDerivAt_finset_prod_mul (Finset.range k)
    (fun c ε ↦ masterPhi (1 - ε) (fun i ↦ (1 - ε) ^ Λ i) (ϑ * (1 - 4 * μ_tw * ε)) p l
      (mulShift t l (p ^ c)) z)
    (fun c ↦ gaudinXi Λ μ_tw p l (mulShift t l (p ^ c)) z) fun c _ ↦ by
    have htt1 : ∀ j, j ≠ l → 1 - mulShift t l (p ^ c) l / mulShift t l (p ^ c) j ≠ 0 :=
      fun j hjl ↦ by rw [mulShift_same, mulShift_ne t hjl, mul_div_assoc]
                     exact one_sub_pow_mul_ne_zero hp hk (htt j hjl) c
    have http : ∀ j, j ≠ l → 1 - p * (mulShift t l (p ^ c) l / mulShift t l (p ^ c) j) ≠ 0 :=
      fun j hjl ↦ by rw [mulShift_same, mulShift_ne t hjl, mul_div_assoc, ← mul_assoc, ← pow_succ']
                     exact one_sub_pow_mul_ne_zero hp hk (htt j hjl) (c + 1)
    rw [show masterPhi (1 - 0) (fun i ↦ (1 - 0) ^ Λ i) (ϑ * (1 - 4 * μ_tw * 0)) p l
      (mulShift t l (p ^ c)) z = masterPhiZero ϑ p l (mulShift t l (p ^ c)) z by
      simpa using masterPhi_at_zero ϑ p l htt1 http]
    exact hasDerivAt_masterPhi_one_sub Λ ϑ μ_tw p l
      (fun i ↦ by rw [mulShift_same, mul_div_assoc]; exact one_sub_pow_mul_ne_zero hp hk (htz i) c)
      (fun i ↦ by rw [mulShift_same, mul_div_assoc, ← mul_assoc, ← pow_succ']
                  exact one_sub_pow_mul_ne_zero hp hk (htz i) (c + 1)) htt1 http
  rw [show (∏ c ∈ Finset.range k, masterPhi (1 - 0) (fun i ↦ (1 - 0) ^ Λ i)
      (ϑ * (1 - 4 * μ_tw * 0)) p l (mulShift t l (p ^ c)) z) = 1 by
      simpa [rankOneMulMonodromyT_def] using masterMonodromyPhi_at_zero hp hk hϑ l htz htt,
    one_mul, sum_gaudinXi_eq_mul_tildeXi Λ μ_tw hp hk l htz htt] at hprod
  simpa only [rankOneMulMonodromyT_def] using hprod

/-- First-order semiclassical expansion of `\tilde\Psi_m(t; z)`:
`\tilde\Psi_m(t; z) = 1 + ε k \tilde\Zeta_m(t; z) + o(ε)` (eq. `\eqref{Xit}`, L2380). -/
theorem hasDerivAt_masterMonodromyPsi_one_sub (Λ : Fin n → ℂ) {p : ℂ} {k : ℕ}
    (hp : IsPrimitiveRoot p k) (hk : k ≠ 0) (m : Fin n) {t : Fin r → ℂ} {z : Fin n → ℂ}
    (htz : ∀ j : Fin r, 1 - (t j / z m) ^ k ≠ 0) :
    HasDerivAt (fun ε : ℂ ↦ rankOneMulMonodromyZ p k (masterPsi (fun i ↦ (1 - ε) ^ Λ i) p) m t z)
      ((k : ℂ) * tildeZeta Λ k m t z) 0 := by
  have hp0 : p ≠ 0 := hp.ne_zero hk; have hpi := isPrimitiveRoot_inv_c hp
  have hprod := hasDerivAt_finset_prod_mul (Finset.range k)
    (fun c ε ↦ masterPsi (fun i ↦ (1 - ε) ^ Λ i) p m t (mulShift z m (p ^ c)))
    (fun c ↦ gaudinZeta Λ p m t (mulShift z m (p ^ c))) fun c _ ↦ by
    rw [show masterPsi (fun i ↦ (1 - (0 : ℂ)) ^ Λ i) p m t (mulShift z m (p ^ c)) =
      masterPsiZero p m t (mulShift z m (p ^ c)) by simpa using masterPsi_at_zero p m t _]
    exact hasDerivAt_masterPsi_one_sub Λ hp0 m
      (fun j ↦ by rw [mulShift_same, show t j / (p ^ c * z m) = p⁻¹ ^ c * (t j / z m) by
          rw [inv_pow, div_mul_eq_div_div_swap, div_eq_inv_mul]]
                  exact one_sub_pow_mul_ne_zero hpi hk (htz j) c)
      (fun j ↦ by rw [mulShift_same, show p - t j / (p ^ c * z m) =
          p * (1 - p⁻¹ ^ (c + 1) * (t j / z m)) by
          rw [pow_succ', inv_pow, mul_sub, mul_one]; field_simp [hp0]]
                  exact mul_ne_zero hp0 (one_sub_pow_mul_ne_zero hpi hk (htz j) (c + 1)))
  rw [show (∏ c ∈ Finset.range k,
      masterPsi (fun i ↦ (1 - (0 : ℂ)) ^ Λ i) p m t (mulShift z m (p ^ c))) = 1 by
      simpa [rankOneMulMonodromyZ_def] using masterMonodromyPsi_at_zero hp hk m htz,
    one_mul, sum_gaudinZeta_eq_mul_tildeZeta Λ hp hk m htz] at hprod
  simpa only [rankOneMulMonodromyZ_def] using hprod

end ScalarAsymptotics

/-! ### Part 2: Classical Weight Function, Gaudin Bethe Vector, Limit, and Shift Properties -/

section ClassicalWeightAndBethe
variable {n r : ℕ}

/-- Classical weight function coordinate `\mathbf{W}_{\vec r}(t; z)` defined by symmetrization. -/
noncomputable def classicalWeightCoeff (idx : WeightIdx n r) (t : Fin r → ℂ) (z : Fin n → ℂ) : ℂ :=
  (∏ i : Fin n, ((idx.1 i).factorial : ℂ)⁻¹) * ∑ σ : Equiv.Perm (Fin r),
    ∏ j : Fin r, (t (σ j) / z (siteOfIdx idx j)) / (1 - t (σ j) / z (siteOfIdx idx j))

theorem classicalWeightCoeff_def (idx : WeightIdx n r) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    classicalWeightCoeff idx t z = (∏ i : Fin n, ((idx.1 i).factorial : ℂ)⁻¹) *
      ∑ σ : Equiv.Perm (Fin r),
        ∏ j : Fin r, (t (σ j) / z (siteOfIdx idx j)) / (1 - t (σ j) / z (siteOfIdx idx j)) := by rfl

/-- Partition-sum representation of `classicalWeightCoeff`, summing over `WeightAssign idx`. -/
theorem classicalWeightCoeff_eq_part (idx : WeightIdx n r) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    classicalWeightCoeff idx t z =
      ∑ f : WeightAssign idx, ∏ j : Fin r, (t j / z (f.1 j)) / (1 - t j / z (f.1 j)) := by
  classical
  let aOf : Equiv.Perm (Fin r) → WeightAssign idx := fun σ ↦
    ⟨fun u ↦ siteOfIdx idx (σ.symm u), fun i ↦
      (Finset.card_bij (fun u _ ↦ σ.symm u) (fun _ hu ↦ by simpa using hu)
        (fun _ _ _ _ h ↦ σ.symm.injective h)
        (fun j hj ↦ ⟨σ j, by simpa using hj, by simp⟩)).trans (card_filter_siteOfIdx idx i)⟩
  rw [classicalWeightCoeff_def,
    ← Finset.sum_fiberwise_of_maps_to (g := aOf) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.sum_congr rfl fun σ hσ ↦ show
        (∏ j : Fin r, (t (σ j) / z (siteOfIdx idx j)) / (1 - t (σ j) / z (siteOfIdx idx j))) =
          ∏ u : Fin r, (t u / z (f.1 u)) / (1 - t u / z (f.1 u)) by
        have hσf : ∀ j, f.1 (σ j) = siteOfIdx idx j := fun j ↦ by
          simpa [aOf] using (congrFun (congrArg Subtype.val (Finset.mem_filter.mp hσ).2) (σ j)).symm
        rw [← Equiv.prod_comp σ (fun u ↦ (t u / z (f.1 u)) / (1 - t u / z (f.1 u)))]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [hσf],
      Finset.sum_const, nsmul_eq_mul]
  have hsf : ∀ (g : Fin r → Fin n) (x : Fin r),
      (Equiv.sigmaFiberEquiv g).symm x = ⟨g x, ⟨x, rfl⟩⟩ :=
    fun g x ↦ (Equiv.sigmaFiberEquiv g).injective (by simp [Equiv.sigmaFiberEquiv])
  have hcard : (Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ aOf σ = f)).card =
      ∏ i : Fin n, (idx.1 i).factorial := by
    let e : { σ : Equiv.Perm (Fin r) // aOf σ = f } ≃
        (∀ i : Fin n, { j : Fin r // siteOfIdx idx j = i } ≃ { u : Fin r // f.1 u = i }) :=
      { toFun := fun ⟨σ, hσ⟩ i ↦
          { toFun := fun ⟨j, hj⟩ ↦ ⟨σ j, (by simpa [aOf] using
              (congrFun (congrArg Subtype.val hσ) (σ j)).symm : f.1 (σ j) = _).trans hj⟩
            invFun := fun ⟨u, hu⟩ ↦ ⟨σ.symm u, by
              simpa [aOf, hu] using congrFun (congrArg Subtype.val hσ) u⟩
            left_inv := fun _ ↦ Subtype.ext (by simp)
            right_inv := fun _ ↦ Subtype.ext (by simp) }
        invFun := fun φ ↦ ⟨(Equiv.sigmaFiberEquiv (siteOfIdx idx)).symm.trans
            ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv f.1)),
          Subtype.ext (funext fun u ↦ by
            change siteOfIdx idx ((Equiv.sigmaFiberEquiv (siteOfIdx idx))
              ((Equiv.sigmaCongrRight fun i ↦ (φ i).symm) ((Equiv.sigmaFiberEquiv f.1).symm u))) = _
            rw [hsf]; exact ((φ (f.1 u)).symm ⟨u, rfl⟩).2)⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (Equiv.ext fun j ↦ by
          change (Equiv.sigmaFiberEquiv f.1)
            ((Equiv.sigmaCongrRight _) ((Equiv.sigmaFiberEquiv (siteOfIdx idx)).symm j)) = σ j
          rw [hsf]; rfl)
        right_inv := fun φ ↦ funext fun i ↦ Equiv.ext fun ⟨j, hj⟩ ↦ Subtype.ext (by
          change (Equiv.sigmaFiberEquiv f.1)
            ((Equiv.sigmaCongrRight φ) ((Equiv.sigmaFiberEquiv (siteOfIdx idx)).symm j)) = _
          rw [hsf]; subst hj; rfl) }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hc1 : Fintype.card { j : Fin r // siteOfIdx idx j = i } = idx.1 i := by
      rw [Fintype.card_subtype, card_filter_siteOfIdx]
    have hc2 : Fintype.card { u : Fin r // f.1 u = i } = idx.1 i := by
      rw [Fintype.card_subtype, f.2 i]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (hc1.trans hc2.symm)), hc1]
  rw [hcard, Nat.cast_prod, ← mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one (fun i _ ↦ inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))),
    one_mul]

/-- Classical weight function vector `\mathbf{W}(t; z)` in `ClassicalWeightSpace Λ r`. -/
noncomputable def classicalWeightVec (Λ : Fin n → ℂ) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    ClassicalWeightSpace Λ r :=
  ∑ idx : WeightIdx n r, classicalWeightCoeff idx t z • classicalWeightSpaceBasis Λ r idx

theorem classicalWeightVec_def (Λ : Fin n → ℂ) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    classicalWeightVec Λ t z = ∑ idx : WeightIdx n r,
      classicalWeightCoeff idx t z • classicalWeightSpaceBasis Λ r idx := by rfl

/-- Cyclotomic Gaudin Bethe vector
`J(t; z) = ∑_{c_1, ..., c_r = 0}^{k-1} ϑ^{∑ c_i} \mathbf{W}(p^{c_1} t_1, ..., p^{c_r} t_r; z)`
(eq. `\eqref{Int cy}`, L2260--2261). -/
noncomputable def gaudinBetheVec (Λ : Fin n → ℂ) (ϑ p : ℂ) (k : ℕ) (t : Fin r → ℂ)
    (z : Fin n → ℂ) : ClassicalWeightSpace Λ r :=
  ∑ j : Fin r → Fin k,
    (ϑ ^ (∑ i : Fin r, (j i).1)) • classicalWeightVec Λ (fun i ↦ p ^ (j i).1 * t i) z

theorem gaudinBetheVec_def (Λ : Fin n → ℂ) (ϑ p : ℂ) (k : ℕ) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    gaudinBetheVec Λ ϑ p k t z = ∑ j : Fin r → Fin k,
      (ϑ ^ (∑ i : Fin r, (j i).1)) • classicalWeightVec Λ (fun i ↦ p ^ (j i).1 * t i) z := by rfl

/-- Semiclassical limit of the weight function coordinate:
`W_{\vec r}(t; z) → \mathbf{W}_{\vec r}(t; z) ∏_{m=1}^n ∏_{l=1}^r (1 - t_l / z_m)` as `ε → 0`
(L2390--2391). -/
theorem tendsto_weightCoeffPart_one_sub (Λ : Fin n → ℂ) (idx : WeightIdx n r)
    {t : Fin r → ℂ} {z : Fin n → ℂ} (htz : ∀ (i : Fin n) (j : Fin r), 1 - t j / z i ≠ 0)
    (htt : ∀ (a b : Fin r), a ≠ b → 1 - t a / t b ≠ 0) :
    Tendsto (fun ε : ℂ ↦ weightCoeffPart (1 - ε) (fun i ↦ (1 - ε) ^ Λ i) idx t z) (𝓝 0)
      (𝓝 (classicalWeightCoeff idx t z * ∏ i : Fin n, ∏ j : Fin r, (1 - t j / z i))) := by
  have h1 : Tendsto (fun ε : ℂ ↦ 1 - ε) (𝓝 (0 : ℂ)) (𝓝 (1 : ℂ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_id (x := 𝓝 (0 : ℂ)))
  have hcpow : ∀ i, Tendsto (fun ε : ℂ ↦ (1 - ε) ^ Λ i) (𝓝 (0 : ℂ)) (𝓝 (1 : ℂ)) := fun i ↦ by
    simpa using (hasDerivAt_one_sub_cpow_c (Λ i)).continuousAt.tendsto
  have hsite : ∀ (i : Fin n) (j : Fin r),
      Tendsto (fun ε : ℂ ↦ weightSiteFactor (fun m ↦ (1 - ε) ^ Λ m) i (t j) z) (𝓝 0)
        (𝓝 (((t j / z i) / (1 - t j / z i)) * ∏ m : Fin n, (1 - t j / z m))) := fun i j ↦ by
    have ht0 : Tendsto (fun ε : ℂ ↦ weightSiteFactor (fun m ↦ (1 - ε) ^ Λ m) i (t j) z) (𝓝 0)
        (𝓝 (weightSiteFactor (fun _ ↦ 1) i (t j) z)) := by
      simp_rw [weightSiteFactor_def]
      exact (tendsto_const_nhds.mul (tendsto_finsetProd _ fun i' _ ↦ by
        simpa using tendsto_const_nhds.sub ((hcpow i').mul tendsto_const_nhds))).mul
        (tendsto_finsetProd _ fun i'' _ ↦ by simpa using (hcpow i'').sub tendsto_const_nhds)
    rwa [show weightSiteFactor (fun _ ↦ 1) i (t j) z =
        ((t j / z i) / (1 - t j / z i)) * ∏ m : Fin n, (1 - t j / z m) by
      rw [weightSiteFactor_def]; simp only [one_mul]
      rw [mul_assoc, show (∏ i' ∈ Finset.univ.filter (fun i' ↦ i' < i), (1 - t j / z i')) *
          (∏ i'' ∈ Finset.univ.filter (fun i'' ↦ i < i''), (1 - t j / z i'')) =
          ∏ m ∈ Finset.univ.erase i, (1 - t j / z m) by
        rw [← Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_gt h1 h2)]
        exact Finset.prod_congr (by
          ext m; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, and_true, ne_iff_lt_or_gt]) fun _ _ ↦ rfl,
        ← Finset.mul_prod_erase Finset.univ (fun m ↦ 1 - t j / z m) (Finset.mem_univ i)]
      field_simp [htz i j]] at ht0
  have hpre : Tendsto (fun ε : ℂ ↦ ∏ i : Fin n, (1 - ε) ^ (idx.1 i * (idx.1 i - 1))) (𝓝 0) (𝓝 1) :=
    by simpa using tendsto_finsetProd Finset.univ fun i _ ↦ h1.pow (idx.1 i * (idx.1 i - 1))
  have hsum : Tendsto (fun ε : ℂ ↦ ∑ f : WeightAssign idx,
        (∏ j : Fin r, weightSiteFactor (fun i ↦ (1 - ε) ^ Λ i) (f.1 j) (t j) z) *
          ∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ f.1 a < f.1 b),
            (1 - (1 - ε) ^ 2 * (t a / t b)) / (1 - t a / t b)) (𝓝 0)
      (𝓝 (∑ f : WeightAssign idx, (∏ j : Fin r, (t j / z (f.1 j)) / (1 - t j / z (f.1 j))) *
          ∏ i : Fin n, ∏ j : Fin r, (1 - t j / z i))) :=
    tendsto_finsetSum _ fun f _ ↦ by
      have hp1 := tendsto_finsetProd Finset.univ fun j _ ↦ hsite (f.1 j) j
      rw [Finset.prod_mul_distrib, Finset.prod_comm] at hp1
      have haux := tendsto_finsetProd (Finset.univ : Finset (Fin r)) fun a _ ↦
        tendsto_finsetProd (Finset.univ.filter (fun b ↦ f.1 a < f.1 b)) fun b hb ↦ by
          have hab : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ (Finset.mem_filter.mp hb).2
          simpa [div_self (htt a b hab)] using ((tendsto_const_nhds (x := (1 : ℂ))).sub
            ((h1.pow 2).mul (tendsto_const_nhds (x := t a / t b)))).div_const (1 - t a / t b)
      rw [show (∏ _a : Fin r, ∏ _b ∈ Finset.univ.filter (fun b ↦ f.1 _a < f.1 b), (1 : ℂ)) = 1
        by simp] at haux
      simpa using hp1.mul haux
  have hfull := hpre.mul hsum; simp_rw [← weightCoeffPart_def] at hfull
  simpa [classicalWeightCoeff_eq_part, Finset.sum_mul] using hfull

private def finCycleSucc {k : ℕ} (hk : 0 < k) : Fin k ≃ Fin k where
  toFun a := if h : a.1 + 1 < k then ⟨a.1 + 1, h⟩ else ⟨0, hk⟩
  invFun a := if h : 0 < a.1 then ⟨a.1 - 1, by omega⟩ else ⟨k - 1, by omega⟩
  left_inv a := by
    by_cases h : a.1 + 1 < k
    · simp [h]
    · simp only [h, ↓reduceDIte, lt_self_iff_false, Fin.ext_iff]; omega
  right_inv a := by
    by_cases h : 0 < a.1
    · simp [h, show a.1 - 1 + 1 < k by omega, Fin.ext_iff]; omega
    · simp [h, show ¬ (k - 1 + 1 < k) by omega, Fin.ext_iff]; omega

private def finOrbitCycle {k : ℕ} (hk : 0 < k) (P : Fin r → Prop) [DecidablePred P] :
    (Fin r → Fin k) ≃ (Fin r → Fin k) where
  toFun j i := if P i then finCycleSucc hk (j i) else j i
  invFun j i := if P i then (finCycleSucc hk).symm (j i) else j i
  left_inv j := funext fun i ↦ by by_cases hi : P i <;> simp [hi]
  right_inv j := funext fun i ↦ by by_cases hi : P i <;> simp [hi]

private theorem pow_finCycleSucc {k : ℕ} (hk : 0 < k) {c : ℂ} (hc : c ^ k = 1) (a : Fin k) :
    c ^ (finCycleSucc hk a).1 = c ^ (a.1 + 1) := by
  change c ^ (if h : a.1 + 1 < k then (⟨a.1 + 1, h⟩ : Fin k) else ⟨0, hk⟩).1 = _
  split_ifs with h
  · rfl
  · rw [show a.1 + 1 = k by omega, hc, pow_zero]

private theorem pow_finCycleSucc_symm {k : ℕ} (hk : 0 < k) {c : ℂ} (hc : c ^ k = 1) (a : Fin k) :
    c * c ^ ((finCycleSucc hk).symm a).1 = c ^ a.1 := by
  rw [← pow_succ', ← pow_finCycleSucc hk hc, Equiv.apply_symm_apply]

/-- Shift property of `gaudinBetheVec` in the integration variable `t_l`:
`J(p t_l; z) = ϑ⁻¹ J(t; z)` when `p ^ k = 1` and `ϑ ^ k = 1`
(Remark, L2413 omits `ϑ⁻¹` for general `ϑ`). -/
theorem gaudinBetheVec_shift_t (Λ : Fin n → ℂ) {ϑ p : ℂ} {k : ℕ}
    (hp : p ^ k = 1) (hϑ : ϑ ^ k = 1) (l : Fin r) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    gaudinBetheVec Λ ϑ p k (mulShift t l p) z = ϑ⁻¹ • gaudinBetheVec Λ ϑ p k t z := by
  rcases eq_or_ne k 0 with rfl | hk
  · have : IsEmpty (Fin r → Fin 0) := ⟨fun f ↦ (f l).elim0⟩; simp [gaudinBetheVec]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hϑ0 : ϑ ≠ 0 := by rintro rfl; simp [zero_pow hk] at hϑ
    let e := finOrbitCycle hkpos (fun i : Fin r ↦ i = l)
    rw [gaudinBetheVec_def, gaudinBetheVec_def, Finset.smul_sum]
    conv_rhs => rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [smul_smul]
    have ht_eq : (fun i : Fin r ↦ p ^ (j i).1 * mulShift t l p i) =
        fun i : Fin r ↦ p ^ (e j i).1 * t i := funext fun i ↦ by
      by_cases hi : i = l
      · subst hi; simp only [e, finOrbitCycle, Equiv.coe_fn_mk, ↓reduceIte, mulShift_same,
          pow_finCycleSucc hkpos hp, pow_succ]; ring
      · simp [e, finOrbitCycle, hi]
    have hprod : ϑ ^ (∑ i : Fin r, (e j i).1) = ϑ * ϑ ^ (∑ i : Fin r, (j i).1) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
        Finset.prod_congr rfl fun i hi ↦ show ϑ ^ (e j i).1 = ϑ ^ (j i).1 by
          simp [e, finOrbitCycle, (Finset.mem_erase.mp hi).1]]
      simp only [e, finOrbitCycle, Equiv.coe_fn_mk, ↓reduceIte, pow_finCycleSucc hkpos hϑ,
        pow_succ']; ring
    rw [ht_eq, hprod, inv_mul_cancel_left₀ hϑ0]

/-- At `ϑ = 1`, `gaudinBetheVec` is `p`-periodic in each integration variable `t_l`
(Remark, L2413 at `ϑ = 1`). -/
theorem gaudinBetheVec_shift_t_one (Λ : Fin n → ℂ) {p : ℂ} {k : ℕ} (hp : p ^ k = 1) (l : Fin r)
    (t : Fin r → ℂ) (z : Fin n → ℂ) :
    gaudinBetheVec Λ 1 p k (mulShift t l p) z = gaudinBetheVec Λ 1 p k t z := by
  simpa using gaudinBetheVec_shift_t Λ hp (one_pow k) l t z

/-- Shift property of `gaudinBetheVec` in the evaluation variable `z_m`:
`J(t; p z_m) = ϑ^{r_m} J(t; z)` (using `classicalTwistOp Λ ϑ r m`, i.e.,
`ϑ^{(Λ_m - \mathbf{h}^{(m)}) / 2}`, Remark, L2416). -/
theorem gaudinBetheVec_shift_z (Λ : Fin n → ℂ) {ϑ p : ℂ} {k : ℕ}
    (hp : p ^ k = 1) (hϑ : ϑ ^ k = 1) (m : Fin n) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    gaudinBetheVec Λ ϑ p k t (mulShift z m p) =
      classicalTwistOp Λ ϑ r m (gaudinBetheVec Λ ϑ p k t z) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rcases eq_or_ne r 0 with rfl | hr
    · simp only [gaudinBetheVec_def, classicalWeightVec_def, map_sum, map_smul,
        classicalTwistOp_basis_apply]
      refine Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.sum_congr rfl fun idx _ ↦ ?_)
      simp [classicalWeightCoeff_def, (Finset.sum_eq_zero_iff.mp idx.2) m (Finset.mem_univ m)]
    · have : IsEmpty (Fin r → Fin 0) := ⟨fun f ↦ (f ⟨0, Nat.pos_of_ne_zero hr⟩).elim0⟩
      simp [gaudinBetheVec]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hp0 : p ≠ 0 := by rintro rfl; simp [zero_pow hk] at hp
    rw [gaudinBetheVec_def, gaudinBetheVec_def]
    simp only [classicalWeightVec_def, Finset.smul_sum, smul_smul, map_sum, map_smul,
      classicalTwistOp_basis_apply]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin r → Fin k))]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_; rw [← Finset.sum_smul, ← Finset.sum_smul]; congr 1
    simp_rw [classicalWeightCoeff_eq_part, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin r → Fin k))]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    let e := (finOrbitCycle hkpos (fun i : Fin r ↦ f.1 i = m)).symm
    conv_rhs => rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hprod_eq : (∏ i : Fin r, (p ^ (j i).1 * t i / mulShift z m p (f.1 i)) /
          (1 - p ^ (j i).1 * t i / mulShift z m p (f.1 i))) =
        ∏ i : Fin r, (p ^ (e j i).1 * t i / z (f.1 i)) / (1 - p ^ (e j i).1 * t i / z (f.1 i)) :=
      Finset.prod_congr rfl fun i _ ↦ by
        by_cases hi : f.1 i = m
        · rw [show p ^ (j i).1 * t i / mulShift z m p (f.1 i) = p ^ (e j i).1 * t i / z (f.1 i) by
            simp only [e, finOrbitCycle, Equiv.coe_fn_symm_mk, hi, ↓reduceIte, mulShift_same]
            rw [← pow_finCycleSucc_symm hkpos hp (j i), mul_assoc, mul_div_mul_left _ _ hp0]]
        · simp [e, finOrbitCycle, hi]
    have hϑ_eq : ϑ ^ (∑ i : Fin r, (j i).1) = ϑ ^ (idx.1 m) * ϑ ^ (∑ i : Fin r, (e j i).1) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← f.2 m, ← Finset.prod_const,
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin r ↦ f.1 i = m)
          (fun i ↦ ϑ ^ (j i).1),
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin r ↦ f.1 i = m)
          (fun i ↦ ϑ ^ (e j i).1), ← mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      · exact Finset.prod_congr rfl fun i hi ↦ by
          simp only [e, finOrbitCycle, Equiv.coe_fn_symm_mk, (Finset.mem_filter.mp hi).2,
            ↓reduceIte, pow_finCycleSucc_symm hkpos hϑ (j i)]
      · exact Finset.prod_congr rfl fun i hi ↦ by
          simp [e, finOrbitCycle, (Finset.mem_filter.mp hi).2]
    rw [hprod_eq, hϑ_eq]; ring

end ClassicalWeightAndBethe

/-! ### Part 3: Finite-Orbit Monodromy Identity and Diagonalization (Theorem `\ref{thm VY BA}`) -/

section CyclotomicGaudinBetheProof
variable {n r : ℕ}

private def orbitShiftT (p : ℂ) (t0 : Fin r → ℂ) (j : Fin r → ℕ) (s : ℕ) : Fin r → ℂ :=
  fun i ↦ if i.1 < s then p ^ (j i) * t0 i else t0 i

private def orbitPointT (p : ℂ) (t0 : Fin r → ℂ) (j : Fin r → ℕ) : Fin r → ℂ :=
  fun i ↦ p ^ (j i) * t0 i

private lemma orbitShiftT_succ (p : ℂ) (t0 : Fin r → ℂ) (j : Fin r → ℕ) {s : ℕ} (hs : s < r) :
    orbitShiftT p t0 j (s + 1) = mulShift (orbitShiftT p t0 j s) ⟨s, hs⟩ (p ^ (j ⟨s, hs⟩)) :=
  funext fun i ↦ by
    by_cases hi : i = ⟨s, hs⟩
    · subst hi; simp [orbitShiftT]
    · simp [orbitShiftT, hi, show (i.1 < s + 1) ↔ (i.1 < s) by
        have : i.1 ≠ s := fun h ↦ hi (Fin.ext h); omega]

private lemma orbitShiftT_update_of_le (p : ℂ) (t0 : Fin r → ℂ) (j : Fin r → ℕ) (l : Fin r)
    (a : ℕ) {s : ℕ} (hs : s ≤ l.1) :
    orbitShiftT p t0 (Function.update j l a) s = orbitShiftT p t0 j s :=
  funext fun i ↦ by by_cases hi : i.1 < s <;>
    simp [orbitShiftT, hi, show i.1 < s → i ≠ l from fun h h' ↦ by subst h'; omega]

private lemma orbitShiftT_update_succ_of_gt (p : ℂ) (t0 : Fin r → ℂ) (j : Fin r → ℕ) (l : Fin r)
    {s : ℕ} (hs : l.1 < s) :
    orbitShiftT p t0 (Function.update j l (j l + 1)) s = mulShift (orbitShiftT p t0 j s) l p :=
  funext fun i ↦ by by_cases hi : i = l <;> simp [orbitShiftT, hs, hi, pow_succ', mul_assoc]

private noncomputable def mulTransportTUpto (p : ℂ)
    (Φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (t0 : Fin r → ℂ) (z0 : Fin n → ℂ)
    (j : Fin r → ℕ) : ℕ → ℂ
  | 0 => 1
  | s + 1 => if hs : s < r then mulTransportTUpto p Φ t0 z0 j s *
      ∏ a ∈ Finset.range (j ⟨s, hs⟩), Φ ⟨s, hs⟩ (mulShift (orbitShiftT p t0 j s) ⟨s, hs⟩ (p ^ a)) z0
    else mulTransportTUpto p Φ t0 z0 j s

private noncomputable def mulTransportTZ (p : ℂ)
    (Φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ) (Ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ)
    (m : Fin n) (t0 : Fin r → ℂ) (z0 : Fin n → ℂ) (j : Fin r → ℕ) (c : ℕ) : ℂ :=
  mulTransportTUpto p Φ t0 z0 j r *
    ∏ b ∈ Finset.range c, Ψ m (orbitPointT p t0 j) (mulShift z0 m (p ^ b))

section MulTransport
variable {p : ℂ} {D : Set ((Fin r → ℂ) × (Fin n → ℂ))}
  {Φ : Fin r → (Fin r → ℂ) → (Fin n → ℂ) → ℂ} {Ψ : Fin n → (Fin r → ℂ) → (Fin n → ℂ) → ℂ}

private lemma mem_shift_t_pow (hD : IsJointMulShiftInvariant p D) {t : Fin r → ℂ} {z : Fin n → ℂ}
    (h : (t, z) ∈ D) (l : Fin r) : ∀ a : ℕ, (mulShift t l (p ^ a), z) ∈ D
  | 0 => by simpa using h
  | a + 1 => by
      rw [pow_succ, ← mulShift_mulShift_same]; exact ((hD _ (mem_shift_t_pow hD h l a)).1 l).1

private lemma mem_shift_z_pow (hD : IsJointMulShiftInvariant p D) {t : Fin r → ℂ} {z : Fin n → ℂ}
    (h : (t, z) ∈ D) (m : Fin n) : ∀ c : ℕ, (t, mulShift z m (p ^ c)) ∈ D
  | 0 => by simpa using h
  | c + 1 => by
      rw [pow_succ, ← mulShift_mulShift_same]; exact ((hD _ (mem_shift_z_pow hD h m c)).2 m).1

private lemma orbitShiftT_mem (hD : IsJointMulShiftInvariant p D) {t0 : Fin r → ℂ}
    {z0 : Fin n → ℂ} (h : (t0, z0) ∈ D) (j : Fin r → ℕ) :
    ∀ s ≤ r, (orbitShiftT p t0 j s, z0) ∈ D
  | 0, _ => by rwa [show orbitShiftT p t0 j 0 = t0 from funext fun _ ↦ by simp [orbitShiftT]]
  | s + 1, hs => by
      have hlt : s < r := Nat.lt_of_succ_le hs; rw [orbitShiftT_succ p t0 j hlt]
      exact mem_shift_t_pow hD (orbitShiftT_mem hD h j s (le_of_lt hlt)) ⟨s, hlt⟩ _

private lemma orbitPointT_mem (hD : IsJointMulShiftInvariant p D) {t0 : Fin r → ℂ}
    {z0 : Fin n → ℂ} (h : (t0, z0) ∈ D) (j : Fin r → ℕ) (m : Fin n) (c : ℕ) :
    (orbitPointT p t0 j, mulShift z0 m (p ^ c)) ∈ D := by
  rw [show orbitPointT p t0 j = orbitShiftT p t0 j r from
    funext fun i ↦ by simp [orbitShiftT, orbitPointT, i.isLt]]
  exact mem_shift_z_pow hD (orbitShiftT_mem hD h j r le_rfl) m c

private lemma orbitPointT_invariant (hD : IsJointMulShiftInvariant p D) {t0 : Fin r → ℂ}
    {z0 : Fin n → ℂ} (h0 : (t0, z0) ∈ D) (F : (Fin r → ℂ) → ℂ)
    (hinv : ∀ t l, (t, z0) ∈ D → F (mulShift t l p) = F t) (j : Fin r → ℕ) :
    F (orbitPointT p t0 j) = F t0 := by
  rw [show orbitPointT p t0 j = orbitShiftT p t0 j r from
    funext fun i ↦ by simp [orbitShiftT, orbitPointT, i.isLt]]
  suffices ∀ s ≤ r, F (orbitShiftT p t0 j s) = F t0 from this r le_rfl
  intro s hs; induction s with
  | zero => rw [show orbitShiftT p t0 j 0 = t0 from funext fun _ ↦ by simp [orbitShiftT]]
  | succ s ih =>
    have hlt : s < r := Nat.lt_of_succ_le hs; rw [orbitShiftT_succ p t0 j hlt]
    have hmem := orbitShiftT_mem hD h0 j s (le_of_lt hlt)
    have hpow : ∀ a : ℕ, F (mulShift (orbitShiftT p t0 j s) ⟨s, hlt⟩ (p ^ a)) =
        F (orbitShiftT p t0 j s) := fun a ↦ by induction a with
      | zero => simp
      | succ a iha => rw [pow_succ, ← mulShift_mulShift_same,
          hinv _ ⟨s, hlt⟩ (mem_shift_t_pow hD hmem ⟨s, hlt⟩ a), iha]
    rw [hpow, ih (le_of_lt hlt)]

private lemma mulTransportTUpto_update_succ (hD : IsJointMulShiftInvariant p D)
    (hconn : IsRankOneMulFlatConnOn p D Φ Ψ) {t0 : Fin r → ℂ} {z0 : Fin n → ℂ} (h0 : (t0, z0) ∈ D)
    (j : Fin r → ℕ) (l : Fin r) (s : ℕ) (hs : s ≤ r) :
    mulTransportTUpto p Φ t0 z0 (Function.update j l (j l + 1)) s =
      if l.1 < s then mulTransportTUpto p Φ t0 z0 j s * Φ l (orbitShiftT p t0 j s) z0
      else mulTransportTUpto p Φ t0 z0 j s := by
  have hcomm : ∀ {t : Fin r → ℂ}, (t, z0) ∈ D → ∀ {i : Fin r}, l ≠ i → ∀ a : ℕ,
      Φ l t z0 * ∏ b ∈ Finset.range a, Φ i (mulShift (mulShift t l p) i (p ^ b)) z0 =
        (∏ b ∈ Finset.range a, Φ i (mulShift t i (p ^ b)) z0) *
          Φ l (mulShift t i (p ^ a)) z0 := fun {t} ht {i} hli a ↦ by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, ih, mul_assoc, mul_assoc]
      congr 1
      have hflat := hconn.phi_phi (mulShift t i (p ^ a)) z0 (mem_shift_t_pow hD ht i a) l i
      rw [mulShift_mulShift_same, ← pow_succ] at hflat
      rw [mulShift_comm t hli, mul_comm (Φ l (mulShift t i (p ^ a)) z0), ← hflat, mul_comm]
  induction s with
  | zero => simp [mulTransportTUpto]
  | succ s ih =>
    have hlt : s < r := Nat.lt_of_succ_le hs; have ih' := ih (le_of_lt hlt)
    simp only [mulTransportTUpto, hlt, ↓reduceDIte]
    by_cases hls : l.1 < s
    · have hli : l ≠ ⟨s, hlt⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp only [hls, Nat.lt_succ_of_lt hls, ↓reduceIte] at ih' ⊢
      rw [ih', Function.update_of_ne hli.symm, orbitShiftT_update_succ_of_gt p t0 j l hls,
        mul_assoc, hcomm (orbitShiftT_mem hD h0 j s (le_of_lt hlt)) hli,
        ← mul_assoc, orbitShiftT_succ p t0 j hlt]
    · by_cases heq : l.1 = s
      · have hil : (⟨s, hlt⟩ : Fin r) = l := Fin.ext heq.symm
        simp only [hls, show l.1 < s + 1 by omega, ↓reduceIte] at ih' ⊢
        rw [ih', orbitShiftT_update_of_le p t0 j l _ (by omega), hil, Function.update_self,
          Finset.prod_range_succ, ← mul_assoc]; congr 1; rw [orbitShiftT_succ p t0 j hlt, hil]
      · have hli : l ≠ ⟨s, hlt⟩ := fun h ↦ heq (congrArg Fin.val h)
        simp only [hls, show ¬ (l.1 < s + 1) by omega, ↓reduceIte] at ih' ⊢
        rw [ih', Function.update_of_ne hli.symm, orbitShiftT_update_of_le p t0 j l _ (by omega)]

private lemma mulTransportTZ_update_succ (hD : IsJointMulShiftInvariant p D)
    (hconn : IsRankOneMulFlatConnOn p D Φ Ψ) {t0 : Fin r → ℂ} {z0 : Fin n → ℂ} (h0 : (t0, z0) ∈ D)
    (m : Fin n) (j : Fin r → ℕ) (l : Fin r) (c : ℕ) :
    mulTransportTZ p Φ Ψ m t0 z0 (Function.update j l (j l + 1)) c =
      mulTransportTZ p Φ Ψ m t0 z0 j c * Φ l (orbitPointT p t0 j) (mulShift z0 m (p ^ c)) := by
  have hfull : ∀ u, orbitShiftT p t0 u r = orbitPointT p t0 u := fun u ↦ funext fun i ↦ by
    simp [orbitShiftT, orbitPointT, i.isLt]
  have hT := mulTransportTUpto_update_succ hD hconn h0 j l r le_rfl
  simp only [l.isLt, ↓reduceIte, hfull] at hT
  have hpt : orbitPointT p t0 (Function.update j l (j l + 1)) = mulShift (orbitPointT p t0 j) l p :=
    by rw [← hfull, ← hfull, orbitShiftT_update_succ_of_gt _ _ _ _ l.isLt]
  have hZ : ∀ {t}, (t, z0) ∈ D →
      Φ l t z0 * ∏ b ∈ Finset.range c, Ψ m (mulShift t l p) (mulShift z0 m (p ^ b)) =
        (∏ b ∈ Finset.range c, Ψ m t (mulShift z0 m (p ^ b))) *
          Φ l t (mulShift z0 m (p ^ c)) := fun {t} ht ↦ by
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, ih, mul_assoc, mul_assoc]
      congr 1
      have hflat := hconn.psi_phi t (mulShift z0 m (p ^ c)) (mem_shift_z_pow hD ht m c) l m
      rw [mulShift_mulShift_same, ← pow_succ] at hflat
      rw [mul_comm (Φ l t (mulShift z0 m (p ^ c))), hflat, mul_comm]
  rw [mulTransportTZ, mulTransportTZ, hT, hpt, mul_assoc,
    hZ (by simpa using orbitPointT_mem hD h0 j m 0), ← mul_assoc]

private lemma mulTransportTZ_update_nat (hD : IsJointMulShiftInvariant p D)
    (hconn : IsRankOneMulFlatConnOn p D Φ Ψ) {t0 : Fin r → ℂ} {z0 : Fin n → ℂ} (h0 : (t0, z0) ∈ D)
    (m : Fin n) (j : Fin r → ℕ) (l : Fin r) (c : ℕ) : ∀ a : ℕ,
    mulTransportTZ p Φ Ψ m t0 z0 (Function.update j l a) c =
      mulTransportTZ p Φ Ψ m t0 z0 (Function.update j l 0) c *
        ∏ b ∈ Finset.range a,
          Φ l (mulShift (orbitPointT p t0 (Function.update j l 0)) l (p ^ b))
            (mulShift z0 m (p ^ c))
  | 0 => by simp
  | a + 1 => by
      have hupd : Function.update j l (a + 1) =
          Function.update (Function.update j l a) l (Function.update j l a l + 1) := by simp
      have hpt : orbitPointT p t0 (Function.update j l a) =
          mulShift (orbitPointT p t0 (Function.update j l 0)) l (p ^ a) := funext fun i ↦ by
        by_cases hi : i = l <;> simp [orbitPointT, hi]
      rw [hupd, mulTransportTZ_update_succ hD hconn h0 m _ l c,
        mulTransportTZ_update_nat hD hconn h0 m j l c a, Finset.prod_range_succ, mul_assoc, hpt]

end MulTransport

private def splitFinOrbitFun {k : ℕ} (hk : 0 < k) (l : Fin r) :
    (Fin r → Fin k) ≃ Fin k × { j : Fin r → Fin k // j l = ⟨0, hk⟩ } where
  toFun j := (j l, ⟨Function.update j l ⟨0, hk⟩, Function.update_self _ _ _⟩)
  invFun p := Function.update p.2.1 l p.1
  left_inv j := funext fun i ↦ by by_cases h : i = l <;> simp [h]
  right_inv := fun ⟨a, ⟨j0, hj0⟩⟩ ↦ Prod.ext (by simp) (Subtype.ext (funext fun i ↦ by
    by_cases h : i = l <;> simp [h, hj0]))

private noncomputable def orbitBetheCoord (q : ℂ) (μ : Fin n → ℂ) (κ p : ℂ) (k : ℕ) (m : Fin n)
    (t0 : Fin r → ℂ) (z0 : Fin n → ℂ) (c : ℕ) : WeightIdx n r → ℂ :=
  ∑ j : Fin r → Fin k,
    mulTransportTZ p (masterPhi q μ κ p) (masterPsi μ p) m t0 z0 (fun i ↦ (j i).1) c •
      fun idx ↦ weightCoeffPart q μ idx (orbitPointT p t0 (fun i ↦ (j i).1))
        (mulShift z0 m (p ^ c))

private noncomputable def orbitCoboundaryStep (q : ℂ) (μ : Fin n → ℂ) (κ p : ℂ) {k : ℕ}
    (hk : 0 < k) (l : Fin r) (m : Fin n) (t0 : Fin r → ℂ) (z0 : Fin n → ℂ) (c : ℕ) :
    WeightIdx n r → ℂ :=
  ∑ j0 : { j : Fin r → Fin k // j l = ⟨0, hk⟩ },
    mulTransportTZ p (masterPhi q μ κ p) (masterPsi μ p) m t0 z0 (fun i ↦ (j0.1 i).1) c •
      qkzCoboundaryGCoord q μ κ p l m (orbitPointT p t0 (fun i ↦ (j0.1 i).1))
        (mulShift z0 m (p ^ c))

private noncomputable def orbitCoboundaryAccum (q : ℂ) (μ : Fin n → ℂ) (κ p : ℂ) {k : ℕ}
    (hk : 0 < k) (l : Fin r) (m : Fin n) (t0 : Fin r → ℂ) (z0 : Fin n → ℂ) :
    ℕ → (WeightIdx n r → ℂ)
  | 0 => 0
  | s + 1 => qkzOpCLM q μ κ p r m (mulShift z0 m (p ^ s))
      (orbitCoboundaryAccum q μ κ p hk l m t0 z0 s) + orbitCoboundaryStep q μ κ p hk l m t0 z0 s

private theorem qkz_integralRep_coord {q : ℂ} {μ : Fin n → ℂ} {κ p : ℂ}
    (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (hp : p ≠ 0) (m : Fin n)
    {t : Fin r → ℂ} {z : Fin n → ℂ}
    (htz : (t, z) ∈ masterDomain q μ p) (hz : z ∈ qkzDomain q μ p r) :
    masterPsi μ p m t z • (fun idx ↦ weightCoeffPart q μ idx t (mulShift z m p)) =
      qkzOpCLM q μ κ p r m z (fun idx ↦ weightCoeffPart q μ idx t z) + ∑ l : Fin r,
        (masterPhi q μ κ p l t z • qkzCoboundaryGCoord q μ κ p l m (mulShift t l p) z -
          qkzCoboundaryGCoord q μ κ p l m t z) := by
  have hrepr : ∀ v idx, quantumWeightCoordEquiv hq hμ r v idx =
      (weightSpaceBasis hq hμ r).repr v idx := fun v idx ↦ by
    conv_lhs => rw [← (weightSpaceBasis hq hμ r).sum_repr v, map_sum]
    simp [Finset.sum_apply, Pi.single_apply]
  have hT : ∀ T v, quantumEndToCLM hq hμ r T (quantumWeightCoordEquiv hq hμ r v) =
      quantumWeightCoordEquiv hq hμ r (T v) := fun T v ↦ LinearMap.congr_fun
    ((weightSpaceBasis hq hμ r).ext fun idx ↦ funext fun idx' ↦ by
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe,
        quantumWeightCoordEquiv_basis, quantumEndToCLM_apply_single, hrepr] :
      (quantumEndToCLM hq hμ r T).toLinearMap.comp (quantumWeightCoordEquiv hq hμ r).toLinearMap =
        (quantumWeightCoordEquiv hq hμ r).toLinearMap.comp T) v
  have hid := congrArg (quantumWeightCoordEquiv hq hμ r)
    (qkz_integralRep (κ := κ) hq hμ hp m htz hz)
  simp only [map_smul, map_add, map_sum, map_sub] at hid
  rw [← hT, quantumEndToCLM_qkzOp hq hμ] at hid
  have hw : ∀ t' z', quantumWeightCoordEquiv hq hμ r (weightVec q μ t' z') =
      fun idx ↦ weightCoeffPart q μ idx t' z' := fun _ _ ↦ funext fun _ ↦ by
    rw [hrepr, weightSpaceBasis_repr_weightVec]
  have hg : ∀ l t' z', quantumWeightCoordEquiv hq hμ r (qkzCoboundaryG hq hμ κ p r l m t' z') =
      qkzCoboundaryGCoord q μ κ p l m t' z' := fun _ _ _ ↦ funext fun _ ↦ by
    rw [hrepr, weightSpaceBasis_repr_qkzCoboundaryG]
  simpa only [hw, hg] using hid

private theorem orbitBetheCoord_step {q : ℂ} {μ : Fin n → ℂ} {κ p : ℂ} {k : ℕ}
    (hk : 0 < k) (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (hκ : κ ≠ 0) (hp : p ^ k = 1) (m : Fin n)
    {t0 : Fin r → ℂ} {z0 : Fin n → ℂ}
    (htz0 : (t0, z0) ∈ masterDomain q μ p) (hz0 : z0 ∈ qkzDomain q μ p r) (c : ℕ) :
    orbitBetheCoord q μ κ p k m t0 z0 (c + 1) =
      qkzOpCLM q μ κ p r m (mulShift z0 m (p ^ c)) (orbitBetheCoord q μ κ p k m t0 z0 c) +
        ∑ l : Fin r, (rankOneMulMonodromyT p k (masterPhi q μ κ p) l t0 z0 - 1) •
          orbitCoboundaryStep q μ κ p hk l m t0 z0 c := by
  have hp0 : p ≠ 0 := by rintro rfl; simp [zero_pow (Nat.ne_of_gt hk)] at hp
  have hD := isJointMulShiftInvariant_masterDomain (q := q) (μ := μ) (r := r) hp0
  have hconn := isRankOneMulFlatConnOn_master (q := q) (μ := μ) (r := r) hκ hp0
  have hz_c := (isMulShiftInvariant_qkzDomain (q := q) (μ := μ) hp0 r).mulShift_pow hz0 m c
  let P := mulTransportTZ p (masterPhi q μ κ p) (masterPsi μ p) m t0 z0
  let zC := mulShift z0 m (p ^ c)
  let G := fun l u ↦ qkzCoboundaryGCoord q μ κ p l m (orbitPointT p t0 u) zC
  have hstep_j : ∀ j : Fin r → Fin k, let u : Fin r → ℕ := fun i ↦ (j i).1;
      P u (c + 1) • (fun idx ↦ weightCoeffPart q μ idx (orbitPointT p t0 u)
          (mulShift z0 m (p ^ (c + 1)))) =
        P u c • qkzOpCLM q μ κ p r m zC
            (fun idx ↦ weightCoeffPart q μ idx (orbitPointT p t0 u) zC) +
        ∑ l : Fin r, (P (Function.update u l (u l + 1)) c • G l (Function.update u l (u l + 1)) -
          P u c • G l u) := fun j ↦ by
    intro u
    have hid := qkz_integralRep_coord (κ := κ) hq hμ hp0 m (orbitPointT_mem hD htz0 u m c) hz_c
    rw [mulShift_mulShift_same, ← pow_succ] at hid
    have hPs : P u (c + 1) = P u c * masterPsi μ p m (orbitPointT p t0 u) zC := by
      simp [P, zC, mulTransportTZ, Finset.prod_range_succ, mul_assoc]
    rw [hPs, mul_smul, hid, smul_add, Finset.smul_sum]; congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hpt : orbitPointT p t0 (Function.update u l (u l + 1)) =
        mulShift (orbitPointT p t0 u) l p := funext fun i ↦ by
      by_cases hi : i = l <;> simp [orbitPointT, hi, pow_succ', mul_assoc]
    dsimp only [G]
    rw [smul_sub, smul_smul, ← mulTransportTZ_update_succ hD hconn htz0 m u l c, hpt]
  rw [orbitBetheCoord, Finset.sum_congr rfl fun j _ ↦ hstep_j j, Finset.sum_add_distrib,
    orbitBetheCoord, map_sum, Finset.sum_comm]; congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ (map_smul _ _ _).symm
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    let f : (Fin r → ℕ) → (WeightIdx n r → ℂ) := fun u ↦ P u c • G l u
    change ∑ j : Fin r → Fin k,
        (f (Function.update (fun i ↦ (j i).1) l ((j l).1 + 1)) - f (fun i ↦ (j i).1)) = _
    rw [← Equiv.sum_comp (splitFinOrbitFun hk l).symm, Fintype.sum_prod_type_right,
      orbitCoboundaryStep, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j0 _ ↦ ?_
    let u0 : Fin r → ℕ := fun i ↦ (j0.1 i).1
    have h1d : (∑ a : Fin k,
        (f (Function.update (fun i ↦ ((splitFinOrbitFun hk l).symm (a, j0) i).1)
            l (((splitFinOrbitFun hk l).symm (a, j0) l).1 + 1)) -
          f (fun i ↦ ((splitFinOrbitFun hk l).symm (a, j0) i).1))) =
        ∑ a ∈ Finset.range k, (f (Function.update u0 l (a + 1)) - f (Function.update u0 l a)) := by
      rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hfun : (fun i ↦ ((splitFinOrbitFun hk l).symm (a, j0) i).1) = Function.update u0 l a.1 :=
        funext fun i ↦ by by_cases hi : i = l <;> simp [splitFinOrbitFun, u0, hi]
      rw [hfun, show ((splitFinOrbitFun hk l).symm (a, j0) l).1 = a.1 by simp [splitFinOrbitFun],
        Function.update_idem]
    rw [h1d, Finset.sum_range_sub (fun a ↦ f (Function.update u0 l a))]
    have hupd0 : Function.update u0 l 0 = u0 := funext fun i ↦ by
      by_cases hi : i = l <;> simp [u0, j0.2, hi]
    have hptk : orbitPointT p t0 (Function.update u0 l k) = orbitPointT p t0 u0 := funext fun i ↦ by
      by_cases hi : i = l <;> simp [orbitPointT, hp, u0, j0.2, hi]
    have hz : ∀ c' t, (t, z0) ∈ masterDomain q μ p →
        rankOneMulMonodromyT p k (masterPhi q μ κ p) l t (mulShift z0 m (p ^ c')) =
          rankOneMulMonodromyT p k (masterPhi q μ κ p) l t z0 := fun c' t ht ↦ by
      induction c' with
      | zero => simp
      | succ c' ih => rw [pow_succ, ← mulShift_mulShift_same,
          rankOneMulMonodromyT_shift_z_on hD hconn hp l m (mem_shift_z_pow hD ht m c'), ih]
    have hmon_c : rankOneMulMonodromyT p k (masterPhi q μ κ p) l (orbitPointT p t0 u0) zC =
        rankOneMulMonodromyT p k (masterPhi q μ κ p) l t0 z0 := by
      rw [hz c _ (by simpa using orbitPointT_mem hD htz0 u0 m 0)]
      exact orbitPointT_invariant hD htz0
        (fun t ↦ rankOneMulMonodromyT p k (masterPhi q μ κ p) l t z0)
        (fun t i ht ↦ rankOneMulMonodromyT_shift_t_on hD hconn hp l i ht) u0
    have htrk : P (Function.update u0 l k) c =
        rankOneMulMonodromyT p k (masterPhi q μ κ p) l t0 z0 * P u0 c := by
      dsimp only [P]; rw [mulTransportTZ_update_nat hD hconn htz0 m u0 l c k, hupd0, mul_comm,
        ← rankOneMulMonodromyT_apply, hmon_c]
    dsimp only [f, G]; rw [hupd0, hptk, htrk, mul_smul, sub_smul, one_smul]

private theorem qkzMonodromyCLM_orbitBetheCoord {q : ℂ} {μ : Fin n → ℂ} {κ p : ℂ} {k : ℕ}
    (hk : 0 < k) (hq : q ≠ 0) (hμ : ∀ j, μ j ≠ 0) (hκ : κ ≠ 0) (hp : p ^ k = 1) (m : Fin n)
    {t0 : Fin r → ℂ} {z0 : Fin n → ℂ}
    (htz0 : (t0, z0) ∈ masterDomain q μ p) (hz0 : z0 ∈ qkzDomain q μ p r) :
    rankOneMulMonodromyZ p k (masterPsi μ p) m t0 z0 • orbitBetheCoord q μ κ p k m t0 z0 0 =
      qkzMonodromyCLM q μ κ p k r m z0 (orbitBetheCoord q μ κ p k m t0 z0 0) +
        ∑ l : Fin r, (rankOneMulMonodromyT p k (masterPhi q μ κ p) l t0 z0 - 1) •
          orbitCoboundaryAccum q μ κ p hk l m t0 z0 k := by
  have hp0 : p ≠ 0 := by rintro rfl; simp [zero_pow (Nat.ne_of_gt hk)] at hp
  have hD := isJointMulShiftInvariant_masterDomain (q := q) (μ := μ) (r := r) hp0
  have hconn := isRankOneMulFlatConnOn_master (q := q) (μ := μ) (r := r) hκ hp0
  have hind : ∀ s : ℕ, orbitBetheCoord q μ κ p k m t0 z0 s =
      qkzMonodromyCLM q μ κ p s r m z0 (orbitBetheCoord q μ κ p k m t0 z0 0) +
        ∑ l : Fin r, (rankOneMulMonodromyT p k (masterPhi q μ κ p) l t0 z0 - 1) •
          orbitCoboundaryAccum q μ κ p hk l m t0 z0 s := fun s ↦ by
    induction s with
    | zero => simp [orbitCoboundaryAccum]
    | succ s ih =>
      rw [orbitBetheCoord_step hk hq hμ hκ hp m htz0 hz0 s, ih, map_add, map_sum,
        qkzMonodromyCLM_succ, mul_apply_eq_comp, add_assoc, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, ← smul_add]; rfl
  have hIk : orbitBetheCoord q μ κ p k m t0 z0 k =
      rankOneMulMonodromyZ p k (masterPsi μ p) m t0 z0 • orbitBetheCoord q μ κ p k m t0 z0 0 := by
    rw [orbitBetheCoord, orbitBetheCoord, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hp, mulShift_one, pow_zero, mulShift_one, smul_smul]; congr 1
    simp only [mulTransportTZ, Finset.range_zero, Finset.prod_empty, mul_one]
    have hmon := orbitPointT_invariant hD htz0
      (fun t ↦ rankOneMulMonodromyZ p k (masterPsi μ p) m t z0)
      (fun t i ht ↦ rankOneMulMonodromyZ_shift_t_on hD hconn hp m i ht) (fun i ↦ (j i).1)
    rw [rankOneMulMonodromyZ_apply] at hmon; rw [hmon, mul_comm]
  rw [← hIk]; exact hind k

private lemma tendsto_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {l : Filter ℂ} {f : ℂ → E →L[ℂ] E} {g : ℂ → E} {A : E →L[ℂ] E} {v : E}
    (hf : Tendsto f l (𝓝 A)) (hg : Tendsto g l (𝓝 v)) :
    Tendsto (fun ε ↦ f ε (g ε)) l (𝓝 (A v)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (A, v)).comp (hf.prodMk_nhds hg)

private lemma eventually_mem_masterDomain_one_sub (Λ : Fin n → ℂ) {p : ℂ} {k : ℕ}
    (hp : p ^ k = 1) (hk : 0 < k) {t0 : Fin r → ℂ} {z0 : Fin n → ℂ}
    (ht0 : ∀ i : Fin r, t0 i ≠ 0) (hz0 : ∀ j : Fin n, z0 j ≠ 0)
    (htz : ∀ (i : Fin r) (j : Fin n) (c : ℤ), 1 - p ^ c * (t0 i / z0 j) ≠ 0)
    (htt : ∀ (i j : Fin r), i ≠ j → ∀ c : ℤ, 1 - p ^ c * (t0 i / t0 j) ≠ 0) :
    ∀ᶠ ε : ℂ in 𝓝 0, (t0, z0) ∈ masterDomain (1 - ε) (fun i ↦ (1 - ε) ^ Λ i) p := by
  have hp0 : p ≠ 0 := by rintro rfl; simp [zero_pow (Nat.ne_of_gt hk)] at hp
  have hcpow : ∀ i, ContinuousAt (fun ε : ℂ ↦ (1 - ε) ^ Λ i) 0 := fun i ↦
    (hasDerivAt_one_sub_cpow_c (Λ i)).continuousAt
  have hq2 : ContinuousAt (fun ε : ℂ ↦ (1 - ε) ^ 2) 0 :=
    (continuousAt_const.sub continuousAt_id).pow 2
  have hmod : ∀ c : ℤ, ∃ c' : Fin k, p ^ c = p ^ c'.1 := fun c ↦ by
    have hkpos : (0 : ℤ) < k := Nat.cast_pos.mpr hk
    refine ⟨⟨(c % (k : ℤ)).toNat, by have := Int.emod_lt_of_pos c hkpos; omega⟩, ?_⟩
    conv_lhs => rw [← Int.mul_ediv_add_emod c (k : ℤ)]
    rw [zpow_add₀ hp0, zpow_mul, zpow_natCast, hp, one_zpow, one_mul, ← zpow_natCast,
      Int.toNat_of_nonneg (Int.emod_nonneg c (ne_of_gt hkpos))]
  have htz_fin : ∀ᶠ ε : ℂ in 𝓝 0, ∀ (l : Fin r) (i : Fin n) (c : Fin k),
      1 - (1 - ε) ^ Λ i * (p ^ c.1 * (t0 l / z0 i)) ≠ 0 ∧
        (1 - ε) ^ Λ i - p ^ c.1 * (t0 l / z0 i) ≠ 0 :=
    Filter.eventually_all.mpr fun l ↦ Filter.eventually_all.mpr fun i ↦
      Filter.eventually_all.mpr fun c ↦
        ((continuousAt_const.sub ((hcpow i).mul continuousAt_const)).eventually_ne
          (by simpa [zpow_natCast] using htz l i (c.1 : ℤ))).and
        (((hcpow i).sub continuousAt_const).eventually_ne
          (by simpa [zpow_natCast] using htz l i (c.1 : ℤ)))
  have htt_fin : ∀ᶠ ε : ℂ in 𝓝 0, ∀ (l j : Fin r) (c : Fin k), l ≠ j →
      (1 - ε) ^ 2 - p ^ c.1 * (t0 l / t0 j) ≠ 0 ∧
        1 - (1 - ε) ^ 2 * (p ^ c.1 * (t0 l / t0 j)) ≠ 0 :=
    Filter.eventually_all.mpr fun l ↦ Filter.eventually_all.mpr fun j ↦
      Filter.eventually_all.mpr fun c ↦ by
        by_cases hlj : l ≠ j
        · exact (((hq2.sub continuousAt_const).eventually_ne
              (by simpa [zpow_natCast] using htt l j hlj (c.1 : ℤ))).and
            ((continuousAt_const.sub (hq2.mul continuousAt_const)).eventually_ne
              (by simpa [zpow_natCast] using htt l j hlj (c.1 : ℤ)))).mono fun _ h _ ↦ h
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hlj
  filter_upwards [htz_fin, htt_fin] with ε htzε httε
  exact ⟨ht0, hz0, fun l i c ↦ by rcases hmod c with ⟨c', hc'⟩; rw [hc']; exact htzε l i c',
    fun l j hlj c ↦ by rcases hmod c with ⟨c', hc'⟩; exact ⟨htt l j hlj c, by
      rw [hc']; exact httε l j c' hlj⟩⟩

private lemma one_sub_zpow_ratio_ne {p a b : ℂ} (hp0 : p ≠ 0)
    (h : ∀ c : ℤ, 1 - p ^ c * (a / b) ≠ 0) (c : ℤ) (e₁ e₂ : ℕ) :
    1 - p ^ c * (p ^ e₁ * a / (p ^ e₂ * b)) ≠ 0 := by
  have h1 := h (c + (e₁ : ℤ) - (e₂ : ℤ))
  rw [zpow_sub₀ hp0, zpow_add₀ hp0, zpow_natCast, zpow_natCast] at h1
  convert h1 using 1; field_simp [pow_ne_zero e₂ hp0]

private lemma mulTransportTUpto_zero_eval (ϑ p : ℂ) (t0 : Fin r → ℂ) (z0 : Fin n → ℂ)
    (j : Fin r → ℕ) (htz : ∀ (i : Fin r) (u : Fin n) (a : ℕ), 1 - p ^ a * (t0 i / z0 u) ≠ 0)
    (s : ℕ) (hs : s ≤ r) :
    mulTransportTUpto p (masterPhiZero ϑ p) t0 z0 j s =
      ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.1 < s),
        (ϑ ^ (j i) * ∏ u : Fin n, (1 - t0 i / z0 u) / (1 - p ^ (j i) * (t0 i / z0 u))) := by
  have htel : ∀ (g : ℕ → ℂ) (m : ℕ), (∀ a ≤ m, g a ≠ 0) →
      ∏ a ∈ Finset.range m, g a / g (a + 1) = g 0 / g m := fun g m hg ↦ by
    induction m with
    | zero => simp [div_self (hg 0 le_rfl)]
    | succ m ih => rw [Finset.prod_range_succ, ih (fun a ha ↦ hg a (Nat.le_succ_of_le ha)),
        div_mul_div_comm, mul_comm (g 0), mul_div_mul_left _ _ (hg m (Nat.le_succ m))]
  induction s with
  | zero => simp [mulTransportTUpto]
  | succ s ih =>
    have hlt : s < r := Nat.lt_of_succ_le hs; let i0 : Fin r := ⟨s, hlt⟩
    simp only [mulTransportTUpto, hlt, ↓reduceDIte]; rw [ih (le_of_lt hlt)]
    have hfilt : Finset.univ.filter (fun i : Fin r ↦ i.1 < s + 1) =
        insert i0 (Finset.univ.filter (fun i : Fin r ↦ i.1 < s)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, i0]; omega
    rw [hfilt, Finset.prod_insert (by simp [i0]), mul_comm]; congr 1
    rw [Finset.prod_congr rfl fun a _ ↦ show
        masterPhiZero ϑ p i0 (mulShift (orbitShiftT p t0 j s) i0 (p ^ a)) z0 =
          ϑ * ∏ u : Fin n, (1 - p ^ a * (t0 i0 / z0 u)) / (1 - p ^ (a + 1) * (t0 i0 / z0 u)) by
        rw [masterPhiZero, mulShift_same, show orbitShiftT p t0 j s i0 = t0 i0 by
          simp [orbitShiftT, i0]]
        exact congrArg (ϑ * ·) (Finset.prod_congr rfl fun u _ ↦ by
          rw [mul_div_assoc, pow_succ', mul_assoc]),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_comm]
    exact congrArg (ϑ ^ j i0 * ·) (Finset.prod_congr rfl fun u _ ↦ by
      simpa only [pow_zero, one_mul] using
        htel (fun a ↦ 1 - p ^ a * (t0 i0 / z0 u)) (j i0) (fun a _ ↦ htz i0 u a))

private lemma tendsto_mulTransportTZ_one_sub (Λ : Fin n → ℂ) (ϑ μ_tw : ℂ) {p : ℂ} (hp0 : p ≠ 0)
    (m : Fin n) {t0 : Fin r → ℂ} {z0 : Fin n → ℂ}
    (htz : ∀ (i : Fin r) (u : Fin n) (c : ℤ), 1 - p ^ c * (t0 i / z0 u) ≠ 0)
    (htt : ∀ (i j : Fin r), i ≠ j → ∀ c : ℤ, 1 - p ^ c * (t0 i / t0 j) ≠ 0)
    (j : Fin r → ℕ) (c : ℕ) :
    Tendsto (fun ε : ℂ ↦ mulTransportTZ p
        (masterPhi (1 - ε) (fun i ↦ (1 - ε) ^ Λ i) (ϑ * (1 - 4 * μ_tw * ε)) p)
        (masterPsi (fun i ↦ (1 - ε) ^ Λ i) p) m t0 z0 j c)
      (𝓝 0) (𝓝 (mulTransportTZ p (masterPhiZero ϑ p) (masterPsiZero p) m t0 z0 j c)) := by
  have hphi_lim (l : Fin r) (u : Fin r → ℕ) :
      Tendsto (fun ε : ℂ ↦ masterPhi (1 - ε) (fun i ↦ (1 - ε) ^ Λ i) (ϑ * (1 - 4 * μ_tw * ε)) p l
          (orbitPointT p t0 u) z0)
        (𝓝 0) (𝓝 (masterPhiZero ϑ p l (orbitPointT p t0 u) z0)) := by
    have htt1 : ∀ a, a ≠ l → 1 - orbitPointT p t0 u l / orbitPointT p t0 u a ≠ 0 := fun a hal ↦ by
      simpa [orbitPointT] using one_sub_zpow_ratio_ne hp0 (htt l a hal.symm) 0 _ _
    have http : ∀ a, a ≠ l → 1 - p * (orbitPointT p t0 u l / orbitPointT p t0 u a) ≠ 0 :=
      fun a hal ↦ by simpa [orbitPointT] using one_sub_zpow_ratio_ne hp0 (htt l a hal.symm) 1 _ _
    simpa [masterPhi_at_zero ϑ p l htt1 http] using (hasDerivAt_masterPhi_one_sub Λ ϑ μ_tw p l
      (fun i ↦ by simpa [orbitPointT] using one_sub_zpow_ratio_ne hp0 (htz l i) 0 (u l) 0)
      (fun i ↦ by simpa [orbitPointT] using one_sub_zpow_ratio_ne hp0 (htz l i) 1 (u l) 0)
      htt1 http).continuousAt.tendsto
  have hT : ∀ s ≤ r, Tendsto (fun ε : ℂ ↦ mulTransportTUpto p
      (masterPhi (1 - ε) (fun i ↦ (1 - ε) ^ Λ i) (ϑ * (1 - 4 * μ_tw * ε)) p) t0 z0 j s)
      (𝓝 0) (𝓝 (mulTransportTUpto p (masterPhiZero ϑ p) t0 z0 j s)) := fun s hs ↦ by
    induction s with
    | zero => simp [mulTransportTUpto]
    | succ s ih =>
      have hlt : s < r := Nat.lt_of_succ_le hs; simp only [mulTransportTUpto, hlt, ↓reduceDIte]
      refine (ih (le_of_lt hlt)).mul (tendsto_finsetProd _ fun a _ ↦ ?_)
      let u : Fin r → ℕ := fun i ↦ if i.1 < s then j i else if i = ⟨s, hlt⟩ then a else 0
      rw [show mulShift (orbitShiftT p t0 j s) ⟨s, hlt⟩ (p ^ a) = orbitPointT p t0 u from
        funext fun i ↦ by
          by_cases hi : i = ⟨s, hlt⟩
          · subst hi; simp [orbitShiftT, orbitPointT, u]
          · by_cases hlt' : i.1 < s <;> simp [orbitShiftT, orbitPointT, u, hi, hlt']]
      exact hphi_lim ⟨s, hlt⟩ u
  refine (hT r le_rfl).mul (tendsto_finsetProd _ fun b _ ↦ ?_)
  simpa [masterPsi_at_zero] using (hasDerivAt_masterPsi_one_sub Λ hp0 m
    (fun i ↦ by simpa [orbitPointT] using one_sub_zpow_ratio_ne hp0 (htz i m) 0 (j i) b)
    (fun i ↦ by
      rw [show p - orbitPointT p t0 j i / mulShift z0 m (p ^ b) m =
        p * (1 - p ^ (-1 : ℤ) * (p ^ j i * t0 i / (p ^ b * z0 m))) by
        dsimp [orbitPointT]; rw [mulShift_same, zpow_neg_one]; field_simp [hp0]]
      exact mul_ne_zero hp0
        (one_sub_zpow_ratio_ne hp0 (htz i m) (-1) (j i) b))).continuousAt.tendsto

private lemma tendsto_orbitCoboundaryAccum_one_sub (Λ : Fin n → ℂ) {ϑ : ℂ} (hϑ : ϑ ≠ 0)
    (μ_tw : ℂ) {p : ℂ} {k : ℕ} (hk : 0 < k) (hp0 : p ≠ 0) (l : Fin r) (m : Fin n)
    {t0 : Fin r → ℂ} {z0 : Fin n → ℂ} (hz0 : ∀ j : Fin n, z0 j ≠ 0)
    (htz : ∀ (i : Fin r) (j : Fin n) (c : ℤ), 1 - p ^ c * (t0 i / z0 j) ≠ 0)
    (htt : ∀ (i j : Fin r), i ≠ j → ∀ c : ℤ, 1 - p ^ c * (t0 i / t0 j) ≠ 0)
    (hzz : ∀ (i j : Fin n), i ≠ j → ∀ c : ℤ, 1 - p ^ c * (z0 i / z0 j) ≠ 0) : ∀ s : ℕ,
    ∃ L : WeightIdx n r → ℂ,
      Tendsto (fun ε : ℂ ↦ orbitCoboundaryAccum (1 - ε) (fun i ↦ (1 - ε) ^ Λ i)
          (ϑ * (1 - 4 * μ_tw * ε)) p hk l m t0 z0 s) (𝓝 0) (𝓝 L)
  | 0 => ⟨0, by simp [orbitCoboundaryAccum]⟩
  | s + 1 => by
    obtain ⟨Ls, hLs⟩ := tendsto_orbitCoboundaryAccum_one_sub Λ hϑ μ_tw hk hp0 l m hz0 htz htt hzz s
    have hK := (hasDerivAt_qkzOpCLM Λ hϑ μ_tw p r m (mulShift z0 m (p ^ s))
      (fun i hi hdiv ↦ by
        rw [mulShift_same, mulShift_ne z0 (ne_of_lt hi)] at hdiv
        have h := one_sub_zpow_ratio_ne hp0 (hzz m i (ne_of_gt hi)) 1 s 0
        rw [zpow_one, pow_zero, one_mul] at h
        exact h (by rw [show p * (p ^ s * z0 m / z0 i) = p * (p ^ s * z0 m) / z0 i by ring,
          hdiv, sub_self]))
      (fun i hi hdiv ↦ by
        rw [mulShift_same, mulShift_ne z0 (ne_of_gt hi)] at hdiv
        have h := one_sub_zpow_ratio_ne hp0 (hzz m i (ne_of_lt hi)) 0 s 0
        rw [zpow_zero, one_mul, pow_zero, one_mul] at h; exact h (by rw [hdiv, sub_self]))
      ).continuousAt.tendsto
    have hH := tendsto_finsetSum (Finset.univ : Finset { j : Fin r → Fin k // j l = ⟨0, hk⟩ })
      fun j0 _ ↦ (tendsto_mulTransportTZ_one_sub Λ ϑ μ_tw hp0 m htz htt
          (fun i ↦ (j0.1 i).1) s).smul
        (tendsto_pi_nhds.mpr fun idx ↦ tendsto_qkzCoboundaryG_coord_one_sub Λ ϑ (4 * μ_tw) hp0 l m
          (t := orbitPointT p t0 (fun i ↦ (j0.1 i).1)) (z := mulShift z0 m (p ^ s))
          (fun i ↦ by
            by_cases hi : i = m
            · rw [hi, mulShift_same]; exact mul_ne_zero (pow_ne_zero s hp0) (hz0 m)
            · rw [mulShift_ne z0 hi]; exact hz0 i)
          (fun i u c ↦ by
            by_cases hu : u = m
            · rw [hu, mulShift_same]
              simpa [orbitPointT] using one_sub_zpow_ratio_ne hp0 (htz i m) c (j0.1 i).1 s
            · rw [mulShift_ne z0 hu]
              simpa [orbitPointT] using one_sub_zpow_ratio_ne hp0 (htz i u) c (j0.1 i).1 0)
          (fun i u hiu c ↦ by simpa [orbitPointT] using
            one_sub_zpow_ratio_ne hp0 (htt i u hiu) c (j0.1 i).1 (j0.1 u).1)
          (fun i u hiu c ↦ by
            by_cases hi : i = m
            · rw [hi, mulShift_same, mulShift_ne z0 (hi ▸ hiu.symm)]
              simpa using one_sub_zpow_ratio_ne hp0 (hzz m u (hi ▸ hiu)) c s 0
            · by_cases hu : u = m
              · rw [hu, mulShift_ne z0 hi, mulShift_same]
                simpa using one_sub_zpow_ratio_ne hp0 (hzz i m (hu ▸ hiu)) c 0 s
              · rw [mulShift_ne z0 hi, mulShift_ne z0 hu]; exact hzz i u hiu c) idx)
    exact ⟨_, (tendsto_clm_apply hK hLs).add hH⟩

/-- **Theorem `\ref{thm VY BA}` (Appendix A.3, A.5, L2245--2269, L2334--2405)**: diagonalization
of the cyclotomic Gaudin Hamiltonians `\tilde X_m(z^0)` on the Bethe vector `J(t^0; z^0)`
(`\eqref{Int cy}`) at any regular solution `(t^0; z^0)` of the cyclotomic Bethe ansatz equations
`\tilde\Xi_l(t^0; z^0) = 0` (`\eqref{bae cy}`), with eigenvalue `(k / 2) \tilde\Zeta_m(t^0; z^0)`
(`\eqref{ei cy}`). -/
theorem cyclotomicGaudinOp_eigen_gaudinBetheVec (Λ : Fin n → ℂ) {ϑ : ℂ} (μ_tw : ℂ)
    {p : ℂ} {k : ℕ} (hk : 0 < k) (hp : IsPrimitiveRoot p k) (hϑ : ϑ ^ k = 1)
    {t0 : Fin r → ℂ} {z0 : Fin n → ℂ}
    (ht0 : ∀ i : Fin r, t0 i ≠ 0) (hz0 : ∀ j : Fin n, z0 j ≠ 0)
    (htz : ∀ (i : Fin r) (j : Fin n) (c : ℤ), 1 - p ^ c * (t0 i / z0 j) ≠ 0)
    (htt : ∀ (i j : Fin r), i ≠ j → ∀ c : ℤ, 1 - p ^ c * (t0 i / t0 j) ≠ 0)
    (hzz : ∀ (i j : Fin n), i ≠ j → ∀ c : ℤ, 1 - p ^ c * (z0 i / z0 j) ≠ 0)
    (hbae : ∀ l : Fin r, tildeXi Λ μ_tw k l t0 z0 = 0) (m : Fin n) :
    cyclotomicGaudinOp Λ ϑ μ_tw p k r m z0 (gaudinBetheVec Λ ϑ p k t0 z0) =
      ((k : ℂ) / 2 * tildeZeta Λ k m t0 z0) • gaudinBetheVec Λ ϑ p k t0 z0 := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk; have hp0 : p ≠ 0 := hp.ne_zero hk0
  have hϑ0 : ϑ ≠ 0 := by rintro rfl; simp [zero_pow hk0] at hϑ
  have hpow_ne : ∀ {x : ℂ}, (∀ c : ℤ, 1 - p ^ c * x ≠ 0) → 1 - x ^ k ≠ 0 := fun {x} hx ↦ by
    have h := prod_range_sub_primitiveRoot_mul hp hk0 1 x; rw [one_pow] at h; rw [← h]
    exact Finset.prod_ne_zero_iff.mpr fun c _ ↦ by simpa [zpow_natCast] using hx (c : ℤ)
  have hsep : ∀ i j : Fin n, i ≠ j → ∀ c ∈ Finset.range k, p ^ c * z0 i ≠ z0 j :=
    fun i j hij c _ heq ↦ by
      have h := hzz i j hij (c : ℤ)
      rw [zpow_natCast, ← mul_div_assoc, heq, div_self (hz0 j), sub_self] at h; exact h rfl
  let C : ℂ := ∏ u : Fin n, ∏ i : Fin r, (1 - t0 i / z0 u)
  have hC : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ ↦
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by simpa using htz i u 0
  let Jcoord : WeightIdx n r → ℂ := classicalWeightCoordEquiv Λ r (gaudinBetheVec Λ ϑ p k t0 z0)
  have hJcoord : Jcoord = ∑ j : Fin r → Fin k, (ϑ ^ (∑ i : Fin r, (j i).1)) •
      fun idx ↦ classicalWeightCoeff idx (orbitPointT p t0 (fun i ↦ (j i).1)) z0 := by
    dsimp only [Jcoord]; rw [gaudinBetheVec_def, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul]; congr 1; ext idx
    rw [classicalWeightVec_def, map_sum, Finset.sum_apply]
    simp only [map_smul, classicalWeightCoordEquiv_basis, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    rw [Finset.sum_eq_single idx (fun _ _ hne ↦ by simp [Ne.symm hne])
      (fun h ↦ absurd (Finset.mem_univ idx) h)]; simp; rfl
  let I : ℂ → (WeightIdx n r → ℂ) := fun ε ↦
    orbitBetheCoord (1 - ε) (fun i ↦ (1 - ε) ^ Λ i) (ϑ * (1 - 4 * μ_tw * ε)) p k m t0 z0 0
  have hI_lim : Tendsto I (𝓝 0) (𝓝 (C • Jcoord)) := by
    rw [hJcoord, Finset.smul_sum]; simp only [I, orbitBetheCoord, pow_zero, mulShift_one]
    refine tendsto_finsetSum _ fun j _ ↦ ?_; let u : Fin r → ℕ := fun i ↦ (j i).1
    have hP := tendsto_mulTransportTZ_one_sub Λ ϑ μ_tw hp0 m htz htt u 0
    have hW := tendsto_pi_nhds.mpr fun idx ↦ tendsto_weightCoeffPart_one_sub Λ idx
      (t := orbitPointT p t0 u) (z := z0)
      (fun a i ↦ by simpa [orbitPointT] using one_sub_zpow_ratio_ne hp0 (htz i a) 0 (u i) 0)
      (fun a b hab ↦ by simpa [orbitPointT] using one_sub_zpow_ratio_ne hp0 (htt a b hab) 0 _ _)
    convert hP.smul hW using 2; ext idx
    simp only [mulTransportTZ, Finset.range_zero, Finset.prod_empty, mul_one, Pi.smul_apply,
      smul_eq_mul]
    rw [mulTransportTUpto_zero_eval ϑ p t0 z0 u
      (fun i a c ↦ by simpa [zpow_natCast] using htz i a (c : ℤ)) r le_rfl,
      show Finset.univ.filter (fun i : Fin r ↦ i.1 < r) = Finset.univ by ext i; simp,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_mul_mul_comm, mul_comm (ϑ ^ _),
      ← mul_assoc, show (∏ i : Fin r, ∏ a : Fin n, (1 - t0 i / z0 a) /
          (1 - p ^ u i * (t0 i / z0 a))) *
          (∏ a : Fin n, ∏ i : Fin r, (1 - orbitPointT p t0 u i / z0 a)) = C by
        rw [Finset.prod_comm (s := Finset.univ (α := Fin r)), ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ ↦ by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ by
            dsimp only [orbitPointT]
            rw [mul_div_assoc, div_mul_cancel₀ _
              (by simpa [zpow_natCast] using htz i a (u i : ℤ))]]; ring
  let M : ℂ → (WeightIdx n r → ℂ) →L[ℂ] (WeightIdx n r → ℂ) := fun ε ↦
    qkzMonodromyCLM (1 - ε) (fun i ↦ (1 - ε) ^ Λ i) (ϑ * (1 - 4 * μ_tw * ε)) p k r m z0
  let Ψm : ℂ → ℂ := fun ε ↦
    rankOneMulMonodromyZ p k (masterPsi (fun i ↦ (1 - ε) ^ Λ i) p) m t0 z0
  let Φm : Fin r → ℂ → ℂ := fun l ε ↦ rankOneMulMonodromyT p k
    (masterPhi (1 - ε) (fun i ↦ (1 - ε) ^ Λ i) (ϑ * (1 - 4 * μ_tw * ε)) p) l t0 z0
  let H : Fin r → ℂ → (WeightIdx n r → ℂ) := fun l ε ↦
    orbitCoboundaryAccum (1 - ε) (fun i ↦ (1 - ε) ^ Λ i) (ϑ * (1 - 4 * μ_tw * ε)) p hk l m t0 z0 k
  have hM_slope : Tendsto (fun ε : ℂ ↦ ε⁻¹ • (M ε - 1)) (𝓝[≠] 0)
      (𝓝 ((2 : ℂ) • classicalEndToCLM Λ r (cyclotomicGaudinOp Λ ϑ μ_tw p k r m z0))) := by
    simpa only [M, zero_add, sub_zero, Complex.one_cpow, mul_zero, mul_one,
      qkzMonodromyCLM_at_zero Λ hp.pow_eq_one hϑ r m hz0 (fun i hi ↦ hsep m i hi.symm)] using
      (hasDerivAt_qkzMonodromyCLM Λ μ_tw hp.pow_eq_one hϑ r m hz0
        (fun i hi ↦ hsep m i hi.symm)).tendsto_slope_zero
  have hΨ_slope : Tendsto (fun ε : ℂ ↦ ε⁻¹ * (Ψm ε - 1)) (𝓝[≠] 0)
      (𝓝 ((k : ℂ) * tildeZeta Λ k m t0 z0)) := by
    simpa only [Ψm, zero_add, sub_zero, Complex.one_cpow, smul_eq_mul,
      masterMonodromyPsi_at_zero hp hk0 m (fun j ↦ hpow_ne (htz j m))] using
      (hasDerivAt_masterMonodromyPsi_one_sub Λ hp hk0 m
        (fun j ↦ hpow_ne (htz j m))).tendsto_slope_zero
  have hH_zero : Tendsto (fun ε : ℂ ↦ ∑ l : Fin r, (ε⁻¹ * (Φm l ε - 1)) • H l ε) (𝓝[≠] 0) (𝓝 0) :=
    by
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin r)) fun l _ ↦ by
      have h := (hasDerivAt_masterMonodromyPhi_one_sub Λ μ_tw hp hk0 hϑ l
        (fun i ↦ hpow_ne (htz l i)) (fun j hjl ↦ hpow_ne (htt l j hjl.symm))).tendsto_slope_zero
      rw [hbae l, mul_zero] at h
      obtain ⟨Ll, hLl⟩ := tendsto_orbitCoboundaryAccum_one_sub Λ hϑ0 μ_tw hk hp0 l m hz0
        htz htt hzz k
      simpa only [Φm, zero_add, sub_zero, Complex.one_cpow, mul_zero, mul_one, smul_eq_mul,
        zero_smul, masterMonodromyPhi_at_zero hp hk0 hϑ l (fun i ↦ hpow_ne (htz l i))
          (fun j hjl ↦ hpow_ne (htt l j hjl.symm))] using h.smul (hLl.mono_left nhdsWithin_le_nhds)
    rwa [show (∑ _l : Fin r, (0 : WeightIdx n r → ℂ)) = 0 by simp] at hsum
  have heq_ev : ∀ᶠ ε : ℂ in 𝓝[≠] 0, (ε⁻¹ * (Ψm ε - 1)) • I ε =
      (ε⁻¹ • (M ε - 1)) (I ε) + ∑ l : Fin r, (ε⁻¹ * (Φm l ε - 1)) • H l ε := by
    have hκ_ne : ∀ᶠ ε : ℂ in 𝓝 (0 : ℂ), ϑ * (1 - 4 * μ_tw * ε) ≠ 0 :=
      (continuousAt_const.mul (continuousAt_const.sub
        (continuousAt_const.mul continuousAt_id))).eventually_ne (by simpa using hϑ0)
    filter_upwards [nhdsWithin_le_nhds (eventually_mem_qkzDomain Λ hp.pow_eq_one hk0 r hz0 hsep),
      nhdsWithin_le_nhds (eventually_mem_masterDomain_one_sub Λ hp.pow_eq_one hk ht0 hz0 htz htt),
      nhdsWithin_le_nhds hκ_ne] with ε ⟨hq, hμ, hzε⟩ htzε hκ
    have hsub : (Ψm ε - 1) • I ε = (M ε - 1) (I ε) + ∑ l : Fin r, (Φm l ε - 1) • H l ε := by
      rw [sub_smul, one_smul, sub_apply, one_apply_eq_self]
      change Ψm ε • I ε - I ε = M ε (I ε) - I ε + ∑ l : Fin r, (Φm l ε - 1) • H l ε
      rw [qkzMonodromyCLM_orbitBetheCoord hk hq hμ hκ hp.pow_eq_one m htzε hzε]; abel
    simpa only [smul_smul, smul_add, Finset.smul_sum, smul_apply] using
      congrArg (fun v : WeightIdx n r → ℂ ↦ ε⁻¹ • v) hsub
  have heig_C := tendsto_nhds_unique
    ((hΨ_slope.smul (hI_lim.mono_left nhdsWithin_le_nhds)).congr' heq_ev)
    (by simpa only [add_zero] using
      (tendsto_clm_apply hM_slope (hI_lim.mono_left nhdsWithin_le_nhds)).add hH_zero)
  rw [smul_apply, map_smul, smul_smul, smul_smul] at heig_C
  have h2C : (2 : ℂ) * C ≠ 0 := mul_ne_zero (by norm_num) hC
  have heig_coord : classicalEndToCLM Λ r (cyclotomicGaudinOp Λ ϑ μ_tw p k r m z0) Jcoord =
      ((k : ℂ) / 2 * tildeZeta Λ k m t0 z0) • Jcoord := by
    have hscaled := congrArg (fun v : WeightIdx n r → ℂ ↦ ((2 : ℂ) * C)⁻¹ • v) heig_C.symm
    simp only [smul_smul, inv_mul_cancel₀ h2C, one_smul] at hscaled
    rw [hscaled]; congr 1; field_simp [hC]
  have hrepr : ∀ v idx, classicalWeightCoordEquiv Λ r v idx =
      (classicalWeightSpaceBasis Λ r).repr v idx := fun v idx ↦ by
    conv_lhs => rw [← (classicalWeightSpaceBasis Λ r).sum_repr v, map_sum]
    simp [Finset.sum_apply, Pi.single_apply]
  have hT_coord := LinearMap.congr_fun ((classicalWeightSpaceBasis Λ r).ext fun idx ↦ funext fun _ ↦
    by simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe,
        classicalWeightCoordEquiv_basis, classicalEndToCLM_apply_single, hrepr] :
    (classicalEndToCLM Λ r (cyclotomicGaudinOp Λ ϑ μ_tw p k r m z0)).toLinearMap.comp
        (classicalWeightCoordEquiv Λ r).toLinearMap =
      (classicalWeightCoordEquiv Λ r).toLinearMap.comp (cyclotomicGaudinOp Λ ϑ μ_tw p k r m z0))
    (gaudinBetheVec Λ ϑ p k t0 z0)
  exact (classicalWeightCoordEquiv Λ r).injective (by
    rw [map_smul]; exact hT_coord.symm.trans heig_coord)

/-- **Theorem `\ref{thm VY BA}` (Appendix A.3, A.5, L2245--2269)** with the explicit eigenvalue
formula `\frac{1}{2} k r \Lambda_m - \sum_{j=1}^r \frac{k \Lambda_m}{1 - (t_j^0 / z_m^0)^k}`
(eq. `\eqref{ei cy}`, L2267). -/
theorem cyclotomicGaudinOp_apply_gaudinBetheVec (Λ : Fin n → ℂ) {ϑ : ℂ} (μ_tw : ℂ)
    {p : ℂ} {k : ℕ} (hk : 0 < k) (hp : IsPrimitiveRoot p k) (hϑ : ϑ ^ k = 1)
    {t0 : Fin r → ℂ} {z0 : Fin n → ℂ}
    (ht0 : ∀ i : Fin r, t0 i ≠ 0) (hz0 : ∀ j : Fin n, z0 j ≠ 0)
    (htz : ∀ (i : Fin r) (j : Fin n) (c : ℤ), 1 - p ^ c * (t0 i / z0 j) ≠ 0)
    (htt : ∀ (i j : Fin r), i ≠ j → ∀ c : ℤ, 1 - p ^ c * (t0 i / t0 j) ≠ 0)
    (hzz : ∀ (i j : Fin n), i ≠ j → ∀ c : ℤ, 1 - p ^ c * (z0 i / z0 j) ≠ 0)
    (hbae : ∀ l : Fin r, tildeXi Λ μ_tw k l t0 z0 = 0) (m : Fin n) :
    cyclotomicGaudinOp Λ ϑ μ_tw p k r m z0 (gaudinBetheVec Λ ϑ p k t0 z0) =
      ((1 / 2 : ℂ) * (k : ℂ) * (r : ℂ) * Λ m -
        ∑ j : Fin r, ((k : ℂ) * Λ m) / (1 - (t0 j / z0 m) ^ k)) •
        gaudinBetheVec Λ ϑ p k t0 z0 := by
  rw [← half_mul_tildeZeta_eq_eigenvalue]
  exact cyclotomicGaudinOp_eigen_gaudinBetheVec Λ μ_tw hk hp hϑ ht0 hz0 htz htt hzz hbae m

end CyclotomicGaudinBetheProof

end

end Papers.arxiv_2609_17742
