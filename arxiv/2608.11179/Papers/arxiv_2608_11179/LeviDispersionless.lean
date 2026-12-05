module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Aydogmus, Mustafa Mullahasanoglu,
   "Arithmetic selection rules in dispersionless Hamiltonian systems", arXiv:2608.11179 (v1),
   https://arxiv.org/abs/2608.11179v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2608_11179.MotzkinIntegrability
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

/-!
# Dispersionless Levi System, Shifted Motzkin Hierarchy, and Transformations

Formalizes Section 3.1 (equations `\eqref{Levi}`–`\eqref{eq:levi-to-dnls}`) of Fatma Aydogmus
and Mustafa Mullahasanoglu, *Arithmetic selection rules in dispersionless Hamiltonian systems*
(`arXiv:2608.11179v1`).

## Main declarations

- `Papers.arxiv_2608_11179.IsLeviSystem`, `Papers.arxiv_2608_11179.IsParametricLevi`,
  `Papers.arxiv_2608_11179.IsExtendedMotzkinHydro`: Full dispersive Levi system (`\eqref{Levi}`),
  $\epsilon$-parameterized Levi system, and extended Motzkin hydrodynamic system
  (`\eqref{eMotzkinHydro}`), with $\epsilon = 0$ dispersionless limit equivalence.
- `Papers.arxiv_2608_11179.shiftedMotzkinPoly`,
  `Papers.arxiv_2608_11179.shiftedMotzkinPoly_eq_binomial_sum`: Shifted Motzkin polynomials
  $\bar{P}_n(\alpha, \beta) = P_n(\alpha, \beta + k)$, their explicit expansion for $n = 2,\dots,6$,
  and general binomial linear-combination identity
  $\bar{P}_n = \sum_{r=0}^{n-2} \binom{n-2}{r} k^r P_{n-r}$.
- `Papers.arxiv_2608_11179.extendedMotzkinHamiltonianDensity`,
  `Papers.arxiv_2608_11179.isLiouvilleIntegrable_extendedMotzkin`: Extended Motzkin Hamiltonian
  `\eqref{eMotzkinHamiltonian}` and complete Liouville integrability of the shifted Motzkin
  charges.
- `Papers.arxiv_2608_11179.dispersionlessLeviU`, `Papers.arxiv_2608_11179.dispersionlessLeviV`,
  `Papers.arxiv_2608_11179.commutator_dispersionlessLeviV_U`: Abelian zero-curvature limit
  obtained by dropping the derivative matrix from $V$.
- `Papers.arxiv_2608_11179.IsLeviNLSBacklund`,
  `Papers.arxiv_2608_11179.leviNLSBacklund_potential_compatibility`: Bäcklund transformation
  `\eqref{eq:levi-to-nls}` to NLS and its differential compatibility with the Levi flow.
- `Papers.arxiv_2608_11179.leviDNLSSubstU`, `Papers.arxiv_2608_11179.leviDNLSSubstV`,
  `Papers.arxiv_2608_11179.leviDNLS_flux_and_noncommuting_truncation`: Differential substitution
  `\eqref{eq:levi-to-dnls}` and proof that suppressing $b_x$ before substituting does not
  reproduce the dispersionless DNLS flux.

## Source correspondence

- `\eqref{Levi}`: `IsLeviSystem`, `IsParametricLevi`, `isParametricLevi_zero_iff`
- Lines 203–214: `shiftedMotzkinPoly`, `shiftedMotzkinPoly_eq_binomial_sum`
- `\eqref{eMotzkinHamiltonian}`, `\eqref{eMotzkinHydro}`: `extendedMotzkinHamiltonianDensity`,
  `IsExtendedMotzkinHydro`, `isHydrodynamicSystem_extendedMotzkin_iff`
- `\eqref{eq:levi-UV}` (dispersionless Abelian limit): `dispersionlessLeviU`,
  `dispersionlessLeviV`, `commutator_dispersionlessLeviV_U`
- `\eqref{eq:levi-to-nls}`: `IsLeviNLSBacklund`, `leviNLSBacklund_potential_compatibility`
- `\eqref{eq:levi-to-dnls}`: `leviDNLSSubstU`, `leviDNLSSubstV`,
  `leviDNLS_flux_and_noncommuting_truncation`

## Formalization Notes

In `\eqref{eq:levi-UV}` (line 238), the derivative matrix in the full dispersive $V$ carries an
extra factor of $2$; see `Papers.arxiv_2608_11179.ErrataCounterexamples`.
-/

public section

namespace Papers.arxiv_2608_11179

open Finset MeasureTheory intervalIntegral

/-! ### 1. Dispersive Levi System and Dispersionless Limit -/

/-- Full dispersive Levi system `\eqref{Levi}`:
$u_t = u_{xx} + (u^2 + 2uv + ku)_x$, $v_t = -v_{xx} + (v^2 + 2uv + kv)_x$. -/
def IsLeviSystem (k : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    dt u x t = dx (fun y ↦ dx2 u y t) x +
      dx (fun y ↦ u y t ^ 2 + 2 * u y t * v y t + k * u y t) x ∧
    dt v x t = -dx (fun y ↦ dx2 v y t) x +
      dx (fun y ↦ v y t ^ 2 + 2 * u y t * v y t + k * v y t) x

/-- Definitional unfolding of `IsLeviSystem`. -/
theorem isLeviSystem_iff (k : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsLeviSystem k u v ↔
      ∀ x t : ℝ,
        dt u x t = dx (fun y ↦ dx2 u y t) x +
          dx (fun y ↦ u y t ^ 2 + 2 * u y t * v y t + k * u y t) x ∧
        dt v x t = -dx (fun y ↦ dx2 v y t) x +
          dx (fun y ↦ v y t ^ 2 + 2 * u y t * v y t + k * v y t) x :=
  Iff.rfl

/-- Dispersion-parameterized Levi system (line 254):
$u_t = \epsilon u_{xx} + (u^2 + 2uv + ku)_x$, $v_t = -\epsilon v_{xx} + (v^2 + 2uv + kv)_x$. -/
def IsParametricLevi (ε k : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    dt u x t = ε * dx (fun y ↦ dx2 u y t) x +
      dx (fun y ↦ u y t ^ 2 + 2 * u y t * v y t + k * u y t) x ∧
    dt v x t = -ε * dx (fun y ↦ dx2 v y t) x +
      dx (fun y ↦ v y t ^ 2 + 2 * u y t * v y t + k * v y t) x

/-- Definitional unfolding of `IsParametricLevi`. -/
theorem isParametricLevi_iff (ε k : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsParametricLevi ε k u v ↔
      ∀ x t : ℝ,
        dt u x t = ε * dx (fun y ↦ dx2 u y t) x +
          dx (fun y ↦ u y t ^ 2 + 2 * u y t * v y t + k * u y t) x ∧
        dt v x t = -ε * dx (fun y ↦ dx2 v y t) x +
          dx (fun y ↦ v y t ^ 2 + 2 * u y t * v y t + k * v y t) x :=
  Iff.rfl

/-- Extended Motzkin hydrodynamic system `\eqref{eMotzkinHydro}`:
$u_t = (u^2 + 2uv + ku)_x$, $v_t = (v^2 + 2uv + kv)_x$. -/
def IsExtendedMotzkinHydro (k : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    dt u x t = dx (fun y ↦ u y t ^ 2 + 2 * u y t * v y t + k * u y t) x ∧
    dt v x t = dx (fun y ↦ v y t ^ 2 + 2 * u y t * v y t + k * v y t) x

/-- Definitional unfolding of `IsExtendedMotzkinHydro`. -/
theorem isExtendedMotzkinHydro_iff (k : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsExtendedMotzkinHydro k u v ↔
      ∀ x t : ℝ,
        dt u x t = dx (fun y ↦ u y t ^ 2 + 2 * u y t * v y t + k * u y t) x ∧
        dt v x t = dx (fun y ↦ v y t ^ 2 + 2 * u y t * v y t + k * v y t) x :=
  Iff.rfl

/-- At $\epsilon = 1$, `IsParametricLevi 1 k` coincides with the full Levi system `\eqref{Levi}`. -/
theorem isParametricLevi_one_iff (k : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsParametricLevi 1 k u v ↔ IsLeviSystem k u v := by
  simp [isParametricLevi_iff, isLeviSystem_iff]

/-- In the dispersionless limit $\epsilon = 0$, the Levi system reduces identically to the
extended Motzkin hydrodynamic system `\eqref{eMotzkinHydro}`. -/
theorem isParametricLevi_zero_iff (k : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsParametricLevi 0 k u v ↔ IsExtendedMotzkinHydro k u v := by
  simp [isParametricLevi_iff, isExtendedMotzkinHydro_iff]

/-- At $k = 0$, `IsExtendedMotzkinHydro 0` reduces to the unshifted Motzkin hydrodynamic system
`\eqref{MotzkinHydro}`. -/
theorem isExtendedMotzkinHydro_zero_iff (u v : ℝ → ℝ → ℝ) :
    IsExtendedMotzkinHydro 0 u v ↔ IsHydrodynamicSystem motzkinHamiltonianDensity u v := by
  rw [isExtendedMotzkinHydro_iff, isHydrodynamicSystem_motzkin_iff]
  simp

/-! ### 2. Shifted Motzkin Polynomials and Binomial Expansion -/

/-- Shifted Motzkin polynomial $\bar{P}_n(\alpha, \beta) = P_n(\alpha, \beta + k)$ with
$\bar{\beta} = \beta + k$. -/
@[expose]
noncomputable def shiftedMotzkinPoly (n : ℕ) (k α β : ℝ) : ℝ :=
  motzkinPoly n α (β + k)

/-- Definitional unfolding of `shiftedMotzkinPoly`. -/
theorem shiftedMotzkinPoly_def (n : ℕ) (k α β : ℝ) :
    shiftedMotzkinPoly n k α β = motzkinPoly n α (β + k) := rfl

/-- Zero shift recovers `motzkinPoly`. -/
@[simp]
theorem shiftedMotzkinPoly_zero_shift (n : ℕ) (α β : ℝ) :
    shiftedMotzkinPoly n 0 α β = motzkinPoly n α β := by
  simp [shiftedMotzkinPoly_def]

/-- $\bar{P}_2(\alpha, \beta) = \alpha = P_2(\alpha, \beta)$. -/
theorem shiftedMotzkinPoly_two (k α β : ℝ) :
    shiftedMotzkinPoly 2 k α β = motzkinPoly 2 α β := by
  simp [shiftedMotzkinPoly_def, motzkinPoly_two]

/-- $\bar{P}_3(\alpha, \beta) = \alpha(\beta + k) = P_3 + k P_2$. -/
theorem shiftedMotzkinPoly_three (k α β : ℝ) :
    shiftedMotzkinPoly 3 k α β = motzkinPoly 3 α β + k * motzkinPoly 2 α β := by
  simp only [shiftedMotzkinPoly_def, motzkinPoly_three, motzkinPoly_two]
  ring

/-- $\bar{P}_4(\alpha, \beta) = P_4 + 2k P_3 + k^2 P_2$. -/
theorem shiftedMotzkinPoly_four (k α β : ℝ) :
    shiftedMotzkinPoly 4 k α β =
      motzkinPoly 4 α β + 2 * k * motzkinPoly 3 α β + k ^ 2 * motzkinPoly 2 α β := by
  simp only [shiftedMotzkinPoly_def, motzkinPoly_four, motzkinPoly_three, motzkinPoly_two]
  ring

/-- $\bar{P}_5(\alpha, \beta) = P_5 + 3k P_4 + 3k^2 P_3 + k^3 P_2$. -/
theorem shiftedMotzkinPoly_five (k α β : ℝ) :
    shiftedMotzkinPoly 5 k α β =
      motzkinPoly 5 α β + 3 * k * motzkinPoly 4 α β +
        3 * k ^ 2 * motzkinPoly 3 α β + k ^ 3 * motzkinPoly 2 α β := by
  simp only [shiftedMotzkinPoly_def, motzkinPoly_five, motzkinPoly_four,
    motzkinPoly_three, motzkinPoly_two]
  ring

/-- $\bar{P}_6(\alpha, \beta) = P_6 + 4k P_5 + 6k^2 P_4 + 4k^3 P_3 + k^4 P_2$. -/
theorem shiftedMotzkinPoly_six (k α β : ℝ) :
    shiftedMotzkinPoly 6 k α β =
      motzkinPoly 6 α β + 4 * k * motzkinPoly 5 α β +
        6 * k ^ 2 * motzkinPoly 4 α β + 4 * k ^ 3 * motzkinPoly 3 α β +
        k ^ 4 * motzkinPoly 2 α β := by
  simp only [shiftedMotzkinPoly_def, motzkinPoly_six, motzkinPoly_five, motzkinPoly_four,
    motzkinPoly_three, motzkinPoly_two]
  ring

private lemma choose_mul_motzkinCoeff {n j r : ℕ} (hj : 1 ≤ j) (hjr : 2 * j + r ≤ n) :
    ((n - 2 * j).choose r : ℝ) * motzkinCoeff n j =
      ((n - 2).choose r : ℝ) * motzkinCoeff (n - r) j := by
  have hn2 : 2 ≤ n := by omega
  rw [motzkinCoeff_def, motzkinCoeff_def, mul_div_assoc', mul_div_assoc',
    div_eq_div_iff (by positivity) (by positivity)]
  have h1 : (n - 2 * j).choose r * r.factorial * (n - 2 * j - r).factorial =
      (n - 2 * j).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : (n - 2).choose r * r.factorial * (n - 2 - r).factorial =
      (n - 2).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
  have hsub1 : n - r - 2 = n - 2 - r := by omega
  have hsub2 : n - r - 2 * j = n - 2 * j - r := by omega
  rw [hsub1, hsub2]
  have hnat : (n - 2 * j).choose r * (n - 2).factorial *
      ((n - 2 * j - r).factorial * j.factorial * (j - 1).factorial) =
      (n - 2).choose r * (n - 2 - r).factorial *
      ((n - 2 * j).factorial * j.factorial * (j - 1).factorial) := by
    calc
      (n - 2 * j).choose r * (n - 2).factorial *
          ((n - 2 * j - r).factorial * j.factorial * (j - 1).factorial)
        = (n - 2 * j).choose r *
            ((n - 2).choose r * r.factorial * (n - 2 - r).factorial) *
            ((n - 2 * j - r).factorial * j.factorial * (j - 1).factorial) := by rw [h2]
      _ = ((n - 2 * j).choose r * r.factorial * (n - 2 * j - r).factorial) *
            (n - 2).choose r * (n - 2 - r).factorial * j.factorial * (j - 1).factorial := by
          ring
      _ = (n - 2 * j).factorial * (n - 2).choose r * (n - 2 - r).factorial *
            j.factorial * (j - 1).factorial := by rw [h1]
      _ = (n - 2).choose r * (n - 2 - r).factorial *
            ((n - 2 * j).factorial * j.factorial * (j - 1).factorial) := by ring
  exact_mod_cast hnat

/-- **General binomial expansion of shifted Motzkin polynomials**: for every $n \ge 2$,
$\bar{P}_n(\alpha, \beta) = P_n(\alpha, \beta + k) =
\sum_{r=0}^{n-2} \binom{n-2}{r} k^r P_{n-r}(\alpha, \beta)$. -/
theorem shiftedMotzkinPoly_eq_binomial_sum {n : ℕ} (hn : 2 ≤ n) (k α β : ℝ) :
    shiftedMotzkinPoly n k α β =
      ∑ r ∈ Finset.range (n - 1), ((n - 2).choose r : ℝ) * k ^ r * motzkinPoly (n - r) α β := by
  rw [shiftedMotzkinPoly_def, motzkinPoly_of_two_le hn]
  have hexp : ∀ j ∈ Finset.Icc 1 (n / 2),
      α ^ j * (β + k) ^ (n - 2 * j) * motzkinCoeff n j =
        ∑ r ∈ Finset.range (n - 1),
          if 2 * j + r ≤ n then
            ((n - 2).choose r : ℝ) * k ^ r *
              (α ^ j * β ^ (n - r - 2 * j) * motzkinCoeff (n - r) j)
          else 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have h2j : 2 * j ≤ n := by omega
    rw [add_pow]
    have hsub_sum : ∑ m ∈ Finset.range (n - 2 * j + 1),
        β ^ m * k ^ (n - 2 * j - m) * ((n - 2 * j).choose m : ℝ) =
        ∑ r ∈ Finset.range (n - 1),
          if 2 * j + r ≤ n then
            ((n - 2 * j).choose r : ℝ) * k ^ r * β ^ (n - r - 2 * j)
          else 0 := by
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun r _ ↦ n - 2 * j - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_filter, Finset.mem_range] at hr; rw [Finset.mem_range]; omega
      · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂; omega
      · intro m hm; rw [Finset.mem_range] at hm
        refine ⟨n - 2 * j - m, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      · intro r hr; rw [Finset.mem_filter, Finset.mem_range] at hr
        have h1 : n - 2 * j - (n - 2 * j - r) = r := by omega
        have h2 : n - r - 2 * j = n - 2 * j - r := by omega
        rw [h1, h2, Nat.choose_symm (by omega : r ≤ n - 2 * j)]
        ring
    rw [hsub_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with h2jr
    · have hc := choose_mul_motzkinCoeff hj.1 h2jr
      calc
        α ^ j * (((n - 2 * j).choose r : ℝ) * k ^ r * β ^ (n - r - 2 * j)) * motzkinCoeff n j
          = k ^ r * (α ^ j * β ^ (n - r - 2 * j) *
              (((n - 2 * j).choose r : ℝ) * motzkinCoeff n j)) := by ring
        _ = k ^ r * (α ^ j * β ^ (n - r - 2 * j) *
              (((n - 2).choose r : ℝ) * motzkinCoeff (n - r) j)) := by rw [hc]
        _ = ((n - 2).choose r : ℝ) * k ^ r *
              (α ^ j * β ^ (n - r - 2 * j) * motzkinCoeff (n - r) j) := by ring
    · ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hnr : 2 ≤ n - r := by omega
  rw [motzkinPoly_of_two_le hnr, Finset.mul_sum]
  have hsub : Finset.Icc 1 ((n - r) / 2) ⊆ Finset.Icc 1 (n / 2) :=
    Finset.Icc_subset_Icc_right (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    simp [show 2 * j + r ≤ n by omega]
  · intro j hj hnot
    rw [Finset.mem_Icc] at hj hnot
    simp [show ¬(2 * j + r ≤ n) by omega]

/-! ### 3. Extended Motzkin Hamiltonian and Liouville Integrability -/

/-- Shifted Motzkin charge density $\bar{P}_n(\pi\phi', \pi + \phi')$. -/
noncomputable def shiftedMotzkinChargeDensity (n : ℕ) (k : ℝ) (p : ℝ × ℝ) : ℝ :=
  shiftedMotzkinPoly n k (p.1 * p.2) (p.1 + p.2)

/-- Definitional unfolding of `shiftedMotzkinChargeDensity`. -/
theorem shiftedMotzkinChargeDensity_def (n : ℕ) (k : ℝ) (p : ℝ × ℝ) :
    shiftedMotzkinChargeDensity n k p = shiftedMotzkinPoly n k (p.1 * p.2) (p.1 + p.2) := by
  unfold shiftedMotzkinChargeDensity; rfl

/-- Smoothness of `shiftedMotzkinChargeDensity n k` for every $n \in \mathbb{N}$. -/
theorem contDiff_shiftedMotzkinChargeDensity (n : ℕ) (k : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (shiftedMotzkinChargeDensity n k) := by
  cases n with
  | zero => exact contDiff_const
  | succ n =>
    cases n with
    | zero => exact (contDiff_fst.add contDiff_snd).add contDiff_const
    | succ n =>
      have heq : shiftedMotzkinChargeDensity (n + 2) k = fun p : ℝ × ℝ ↦
          ∑ r ∈ Finset.range (n + 1),
            ((n.choose r : ℝ) * k ^ r) * motzkinChargeDensity (n + 2 - r) p := by
        ext ⟨u, v⟩
        simpa [shiftedMotzkinChargeDensity_def, motzkinChargeDensity_def] using
          shiftedMotzkinPoly_eq_binomial_sum (by omega : 2 ≤ n + 2) k (u * v) (u + v)
      rw [heq]
      refine ContDiff.sum fun r _ ↦ ?_
      exact contDiff_const.mul (contDiff_motzkinChargeDensity (n + 2 - r))

/-- Extended Motzkin Hamiltonian density `\eqref{eMotzkinHamiltonian}`:
$\mathcal{H}_k(\pi, \phi') = \pi^2 \phi' + \pi \phi'^2 + k \pi \phi'$. -/
def extendedMotzkinHamiltonianDensity (k : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 * p.2 + p.1 * p.2 ^ 2 + k * p.1 * p.2

/-- Definitional unfolding of `extendedMotzkinHamiltonianDensity`. -/
theorem extendedMotzkinHamiltonianDensity_def (k : ℝ) (p : ℝ × ℝ) :
    extendedMotzkinHamiltonianDensity k p = p.1 ^ 2 * p.2 + p.1 * p.2 ^ 2 + k * p.1 * p.2 := by
  unfold extendedMotzkinHamiltonianDensity; rfl

/-- Pointwise evaluation of `extendedMotzkinHamiltonianDensity`. -/
@[simp]
theorem extendedMotzkinHamiltonianDensity_apply (k u v : ℝ) :
    extendedMotzkinHamiltonianDensity k (u, v) = u ^ 2 * v + u * v ^ 2 + k * u * v := by
  unfold extendedMotzkinHamiltonianDensity; rfl

/-- Identity $\mathcal{H}_k(\pi, \phi') = \bar{P}_3(\pi\phi', \pi + \phi')$
(`\eqref{eMotzkinHamiltonian}`). -/
theorem extendedMotzkinHamiltonianDensity_eq_shiftedChargeThree (k : ℝ) :
    extendedMotzkinHamiltonianDensity k = shiftedMotzkinChargeDensity 3 k := by
  ext ⟨u, v⟩
  simp only [extendedMotzkinHamiltonianDensity_apply, shiftedMotzkinChargeDensity_def,
    shiftedMotzkinPoly_three, motzkinPoly_three, motzkinPoly_two]
  ring

private lemma deriv_extendedMotzkinHamiltonian_fst (k u v : ℝ) :
    deriv (fun a ↦ extendedMotzkinHamiltonianDensity k (a, v)) u =
      2 * u * v + v ^ 2 + k * v := by
  have hd : HasDerivAt (fun a ↦ a ^ 2 * v + a * v ^ 2 + k * a * v)
      (((2 * u ^ 1) * v + 1 * v ^ 2) + k * 1 * v) u :=
    (((hasDerivAt_pow 2 u).mul_const v).add ((hasDerivAt_id' u).mul_const (v ^ 2))).add
      (((hasDerivAt_id' u).const_mul k).mul_const v)
  have h := hd.deriv
  simpa [extendedMotzkinHamiltonianDensity_apply, pow_one] using by linarith

private lemma deriv_extendedMotzkinHamiltonian_snd (k u v : ℝ) :
    deriv (fun b ↦ extendedMotzkinHamiltonianDensity k (u, b)) v =
      u ^ 2 + 2 * u * v + k * u := by
  have hd : HasDerivAt (fun b ↦ u ^ 2 * b + u * b ^ 2 + k * u * b)
      ((u ^ 2 * 1 + u * (2 * v ^ 1)) + (k * u) * 1) v :=
    (((hasDerivAt_id' v).const_mul (u ^ 2)).add ((hasDerivAt_pow 2 v).const_mul u)).add
      ((hasDerivAt_id' v).const_mul (k * u))
  have h := hd.deriv
  simpa [extendedMotzkinHamiltonianDensity_apply, pow_one] using by linarith

/-- Equivalence between `IsHydrodynamicSystem (extendedMotzkinHamiltonianDensity k)` and the
extended Motzkin hydrodynamic system `\eqref{eMotzkinHydro}`. -/
theorem isHydrodynamicSystem_extendedMotzkin_iff (k : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsHydrodynamicSystem (extendedMotzkinHamiltonianDensity k) u v ↔
      IsExtendedMotzkinHydro k u v := by
  rw [isHydrodynamicSystem_iff, isExtendedMotzkinHydro_iff]
  refine forall₂_congr fun x t ↦ ?_
  have hb : (fun y ↦ deriv (fun b ↦ extendedMotzkinHamiltonianDensity k (u y t, b)) (v y t)) =
      fun y ↦ u y t ^ 2 + 2 * u y t * v y t + k * u y t :=
    funext fun y ↦ deriv_extendedMotzkinHamiltonian_snd k _ _
  have ha : (fun y ↦ deriv (fun a ↦ extendedMotzkinHamiltonianDensity k (a, v y t)) (u y t)) =
      fun y ↦ v y t ^ 2 + 2 * u y t * v y t + k * v y t :=
    funext fun y ↦ by rw [deriv_extendedMotzkinHamiltonian_fst]; ring
  rw [hb, ha]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      convert IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) using 1
      ext x; simp
    rw [intervalIntegral.integral_add (f := f i) (g := fun x ↦ ∑ j ∈ s, f j x)
      (hf i (Finset.mem_insert_self i s)) hsum_int,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Shifted Motzkin charge functional as a binomial linear combination of unshifted charges:
$\bar{I}_n = \sum_{r=0}^{n-2} \binom{n-2}{r} k^r I_{n-r}$ for $n \ge 2$. -/
theorem chargeFunctional_shiftedMotzkin_eq_sum {n : ℕ} (hn : 2 ≤ n) (L k : ℝ) {φ π : ℝ → ℝ}
    (hπ : ContDiff ℝ 1 π) (hv : ContDiff ℝ 1 (dx φ)) :
    chargeFunctional L (shiftedMotzkinChargeDensity n k) φ π =
      ∑ r ∈ Finset.range (n - 1),
        ((n - 2).choose r : ℝ) * k ^ r * chargeFunctional L (motzkinChargeDensity (n - r)) φ π := by
  simp only [chargeFunctional_def, shiftedMotzkinChargeDensity_def, motzkinChargeDensity_def,
    shiftedMotzkinPoly_eq_binomial_sum hn]
  rw [intervalIntegral_finset_sum]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
  · intro r _
    exact ((contDiff_const.mul (contDiff_motzkinChargeDensity (n - r))).comp
      (hπ.prodMk hv)).continuous.intervalIntegrable 0 L

private lemma functionalPoissonBracket_shiftedMotzkin_step {k : ℝ} {φ π : ℝ → ℝ}
    (m : ℕ) (x : ℝ) :
    varDerivPhi (shiftedMotzkinChargeDensity 1 k) φ π x *
        varDerivPi (shiftedMotzkinChargeDensity m k) φ π x -
      varDerivPi (shiftedMotzkinChargeDensity 1 k) φ π x *
        varDerivPhi (shiftedMotzkinChargeDensity m k) φ π x =
      varDerivPhi (motzkinChargeDensity 1) φ π x *
        varDerivPi (shiftedMotzkinChargeDensity m k) φ π x -
      varDerivPi (motzkinChargeDensity 1) φ π x *
        varDerivPhi (shiftedMotzkinChargeDensity m k) φ π x := by
  have heq : shiftedMotzkinChargeDensity 1 k = fun p ↦ motzkinChargeDensity 1 p + k := by
    ext ⟨u, v⟩; simp [shiftedMotzkinChargeDensity_def, shiftedMotzkinPoly_def]
  have hpi : varDerivPi (shiftedMotzkinChargeDensity 1 k) φ π x =
      varDerivPi (motzkinChargeDensity 1) φ π x := by
    rw [varDerivPi_def, varDerivPi_def, heq]
    have hd : HasDerivAt (fun u ↦ motzkinChargeDensity 1 (u, dx φ x) + k)
        (deriv (fun u ↦ motzkinChargeDensity 1 (u, dx φ x)) (π x)) (π x) :=
      (((contDiff_motzkinChargeDensity 1 (m := 1)).differentiable one_ne_zero).comp
        (differentiable_id.prodMk (differentiable_const (dx φ x))) (π x)).hasDerivAt.add_const k
    exact hd.deriv
  have hphi : varDerivPhi (shiftedMotzkinChargeDensity 1 k) φ π x =
      varDerivPhi (motzkinChargeDensity 1) φ π x := by
    rw [varDerivPhi_def, varDerivPhi_def, heq]
    congr 2 with y
    have hd : HasDerivAt (fun v ↦ motzkinChargeDensity 1 (π y, v) + k)
        (deriv (fun v ↦ motzkinChargeDensity 1 (π y, v)) (dx φ y)) (dx φ y) :=
      (((contDiff_motzkinChargeDensity 1 (m := 1)).differentiable one_ne_zero).comp
        ((differentiable_const (π y)).prodMk differentiable_id) (dx φ y)).hasDerivAt.add_const k
    exact hd.deriv
  rw [hpi, hphi]

private lemma functionalPoissonBracket_shiftedMotzkin_with_unshifted {L k : ℝ} (n m : ℕ)
    {φ π : ℝ → ℝ} (hπ : ContDiff ℝ 1 π) (hv : ContDiff ℝ 1 (dx φ))
    (hπ_per : Function.Periodic π L) (hv_per : Function.Periodic (dx φ) L) :
    functionalPoissonBracket L (shiftedMotzkinChargeDensity n k) (motzkinChargeDensity m) φ π =
      0 := by
  cases n with
  | zero =>
    rw [functionalPoissonBracket_def]
    have h0 : ∀ x, varDerivPhi (shiftedMotzkinChargeDensity 0 k) φ π x = 0 ∧
        varDerivPi (shiftedMotzkinChargeDensity 0 k) φ π x = 0 := by
      intro x
      simp [varDerivPhi_def, varDerivPi_def, shiftedMotzkinChargeDensity_def,
        shiftedMotzkinPoly_def, dx_def]
    simp [h0]
  | succ n =>
    cases n with
    | zero =>
      have h1 : shiftedMotzkinChargeDensity 1 k = fun p ↦ motzkinChargeDensity 1 p + k := by
        ext ⟨u, v⟩; simp [shiftedMotzkinChargeDensity_def, shiftedMotzkinPoly_def]
      have hbr : functionalPoissonBracket L (shiftedMotzkinChargeDensity 1 k)
          (motzkinChargeDensity m) φ π =
          functionalPoissonBracket L (motzkinChargeDensity 1) (motzkinChargeDensity m) φ π := by
        rw [functionalPoissonBracket_def, functionalPoissonBracket_def]
        congr 1 with x
        have hpi : varDerivPi (shiftedMotzkinChargeDensity 1 k) φ π x =
            varDerivPi (motzkinChargeDensity 1) φ π x := by
          rw [varDerivPi_def, varDerivPi_def, h1]
          have hd : HasDerivAt (fun u ↦ motzkinChargeDensity 1 (u, dx φ x) + k)
              (deriv (fun u ↦ motzkinChargeDensity 1 (u, dx φ x)) (π x)) (π x) :=
            (((contDiff_motzkinChargeDensity 1 (m := 1)).differentiable one_ne_zero).comp
              (differentiable_id.prodMk (differentiable_const (dx φ x)))
              (π x)).hasDerivAt.add_const k
          exact hd.deriv
        have hphi : varDerivPhi (shiftedMotzkinChargeDensity 1 k) φ π x =
            varDerivPhi (motzkinChargeDensity 1) φ π x := by
          rw [varDerivPhi_def, varDerivPhi_def, h1]
          congr 2 with y
          have hd : HasDerivAt (fun v ↦ motzkinChargeDensity 1 (π y, v) + k)
              (deriv (fun v ↦ motzkinChargeDensity 1 (π y, v)) (dx φ y)) (dx φ y) :=
            (((contDiff_motzkinChargeDensity 1 (m := 1)).differentiable one_ne_zero).comp
              ((differentiable_const (π y)).prodMk differentiable_id)
              (dx φ y)).hasDerivAt.add_const k
          exact hd.deriv
        rw [hpi, hphi]
      rw [hbr]
      exact functionalPoissonBracket_motzkin_eq_zero 1 m hπ hv hπ_per hv_per
    | succ n =>
      let Φ : ℝ × ℝ → ℝ := fun p ↦
        ∑ r ∈ Finset.range (n + 1),
          ((n.choose r : ℝ) * k ^ r) * motzkinFlux (n + 2 - r) m p
      have hΦ_cd : ContDiff ℝ 1 Φ :=
        ContDiff.sum fun r _ ↦ contDiff_const.mul (contDiff_motzkinFlux (n + 2 - r) m)
      refine functionalPoissonBracket_eq_zero_of_flux hΦ_cd hπ hv hπ_per hv_per fun x ↦ ?_
      have heq : shiftedMotzkinChargeDensity (n + 2) k = fun p : ℝ × ℝ ↦
          ∑ r ∈ Finset.range (n + 1),
            ((n.choose r : ℝ) * k ^ r) * motzkinChargeDensity (n + 2 - r) p := by
        ext ⟨u, v⟩
        simpa [shiftedMotzkinChargeDensity_def, motzkinChargeDensity_def] using
          shiftedMotzkinPoly_eq_binomial_sum (by omega : 2 ≤ n + 2) k (u * v) (u + v)
      have hpi_sum : varDerivPi (shiftedMotzkinChargeDensity (n + 2) k) φ π x =
          ∑ r ∈ Finset.range (n + 1),
            ((n.choose r : ℝ) * k ^ r) * varDerivPi (motzkinChargeDensity (n + 2 - r)) φ π x := by
        rw [varDerivPi_def, heq]
        have hterm : ∀ r ∈ Finset.range (n + 1),
            HasDerivAt (fun u ↦ ((n.choose r : ℝ) * k ^ r) *
                motzkinChargeDensity (n + 2 - r) (u, dx φ x))
              (((n.choose r : ℝ) * k ^ r) *
                deriv (fun u ↦ motzkinChargeDensity (n + 2 - r) (u, dx φ x)) (π x)) (π x) :=
          fun r _ ↦ (((contDiff_motzkinChargeDensity (n + 2 - r) (m := 1)).differentiable
            one_ne_zero).comp (differentiable_id.prodMk (differentiable_const (dx φ x)))
            (π x)).hasDerivAt.const_mul _
        have hd : HasDerivAt (fun u ↦ ∑ r ∈ Finset.range (n + 1),
              ((n.choose r : ℝ) * k ^ r) * motzkinChargeDensity (n + 2 - r) (u, dx φ x))
            (∑ r ∈ Finset.range (n + 1),
              ((n.choose r : ℝ) * k ^ r) *
                deriv (fun u ↦ motzkinChargeDensity (n + 2 - r) (u, dx φ x)) (π x)) (π x) := by
          convert HasDerivAt.sum hterm using 1
          ext _; simp
        exact hd.deriv
      have hphi_sum : varDerivPhi (shiftedMotzkinChargeDensity (n + 2) k) φ π x =
          ∑ r ∈ Finset.range (n + 1),
            ((n.choose r : ℝ) * k ^ r) * varDerivPhi (motzkinChargeDensity (n + 2 - r)) φ π x := by
        rw [varDerivPhi_def]
        have hinner : (fun y ↦ deriv (fun v ↦ shiftedMotzkinChargeDensity (n + 2) k (π y, v))
            (dx φ y)) =
            fun y ↦ ∑ r ∈ Finset.range (n + 1),
              ((n.choose r : ℝ) * k ^ r) *
                deriv (fun v ↦ motzkinChargeDensity (n + 2 - r) (π y, v)) (dx φ y) := by
          ext y
          rw [heq]
          have hterm : ∀ r ∈ Finset.range (n + 1),
              HasDerivAt (fun v ↦ ((n.choose r : ℝ) * k ^ r) *
                  motzkinChargeDensity (n + 2 - r) (π y, v))
                (((n.choose r : ℝ) * k ^ r) *
                  deriv (fun v ↦ motzkinChargeDensity (n + 2 - r) (π y, v)) (dx φ y)) (dx φ y) :=
            fun r _ ↦ (((contDiff_motzkinChargeDensity (n + 2 - r) (m := 1)).differentiable
              one_ne_zero).comp ((differentiable_const (π y)).prodMk differentiable_id)
              (dx φ y)).hasDerivAt.const_mul _
          have hd : HasDerivAt (fun v ↦ ∑ r ∈ Finset.range (n + 1),
                ((n.choose r : ℝ) * k ^ r) * motzkinChargeDensity (n + 2 - r) (π y, v))
              (∑ r ∈ Finset.range (n + 1),
                ((n.choose r : ℝ) * k ^ r) *
                  deriv (fun v ↦ motzkinChargeDensity (n + 2 - r) (π y, v)) (dx φ y)) (dx φ y) := by
            convert HasDerivAt.sum hterm using 1
            ext _; simp
          exact hd.deriv
        rw [hinner, dx_def]
        have hd_outer : HasDerivAt (fun y ↦ ∑ r ∈ Finset.range (n + 1),
              ((n.choose r : ℝ) * k ^ r) *
                deriv (fun v ↦ motzkinChargeDensity (n + 2 - r) (π y, v)) (dx φ y))
            (∑ r ∈ Finset.range (n + 1),
              ((n.choose r : ℝ) * k ^ r) *
                dx (fun y ↦ deriv (fun v ↦ motzkinChargeDensity (n + 2 - r) (π y, v))
                  (dx φ y)) x) x := by
          have hterm : ∀ r ∈ Finset.range (n + 1),
              HasDerivAt (fun y ↦ ((n.choose r : ℝ) * k ^ r) *
                  deriv (fun v ↦ motzkinChargeDensity (n + 2 - r) (π y, v)) (dx φ y))
                (((n.choose r : ℝ) * k ^ r) *
                  dx (fun y ↦ deriv (fun v ↦ motzkinChargeDensity (n + 2 - r) (π y, v))
                    (dx φ y)) x) x := by
            intro r _
            have hcd_v : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
                deriv (fun v ↦ motzkinChargeDensity (n + 2 - r) (p.1, v)) p.2) := by
              have h1 : (fun p : ℝ × ℝ ↦
                  deriv (fun v ↦ motzkinChargeDensity (n + 2 - r) (p.1, v)) p.2) =
                  fun p ↦ fderiv ℝ (motzkinChargeDensity (n + 2 - r)) p (0, 1) := by
                ext ⟨u, v⟩
                have hf := ((contDiff_motzkinChargeDensity (n + 2 - r) (m := 2)).differentiable
                  two_ne_zero (u, v)).hasFDerivAt
                have hpair : HasDerivAt (fun v' : ℝ ↦ (u, v')) ((0 : ℝ), (1 : ℝ)) v :=
                  (hasDerivAt_const v u).prodMk (hasDerivAt_id' v)
                exact (hf.comp_hasDerivAt v hpair).deriv
              rw [h1]
              exact ((contDiff_motzkinChargeDensity (n + 2 - r) (m := 2)).fderiv_right
                (m := 1) (by decide)).clm_apply contDiff_const
            rw [dx_def]
            exact ((hcd_v.comp (hπ.prodMk hv)).differentiable one_ne_zero x).hasDerivAt.const_mul _
          convert HasDerivAt.sum hterm using 1
          ext _; simp
        rw [hd_outer.deriv, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [varDerivPhi_def]; ring
      have hflux_dx : dx (fun y ↦ Φ (π y, dx φ y)) x =
          ∑ r ∈ Finset.range (n + 1),
            ((n.choose r : ℝ) * k ^ r) *
              dx (fun y ↦ motzkinFlux (n + 2 - r) m (π y, dx φ y)) x := by
        rw [dx_def]
        have hd : HasDerivAt (fun y ↦ Φ (π y, dx φ y))
            (∑ r ∈ Finset.range (n + 1),
              ((n.choose r : ℝ) * k ^ r) *
                dx (fun y ↦ motzkinFlux (n + 2 - r) m (π y, dx φ y)) x) x := by
          have hterm : ∀ r ∈ Finset.range (n + 1),
              HasDerivAt (fun y ↦ ((n.choose r : ℝ) * k ^ r) *
                  motzkinFlux (n + 2 - r) m (π y, dx φ y))
                (((n.choose r : ℝ) * k ^ r) *
                  dx (fun y ↦ motzkinFlux (n + 2 - r) m (π y, dx φ y)) x) x := by
            intro r _
            rw [dx_def]
            have hcd_flux : ContDiff ℝ 1 (motzkinFlux (n + 2 - r) m) :=
              contDiff_motzkinFlux (n + 2 - r) m
            exact ((hcd_flux.comp (hπ.prodMk hv)).differentiable
              one_ne_zero x).hasDerivAt.const_mul _
          convert HasDerivAt.sum hterm using 1
          ext _; simp [Φ]
        exact hd.deriv
      rw [hpi_sum, hphi_sum, hflux_dx, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hpt := motzkin_poissonBracket_integrand_eq_dx_flux (n + 2 - r) m hπ hv x
      calc
        ((n.choose r : ℝ) * k ^ r) *
              varDerivPhi (motzkinChargeDensity (n + 2 - r)) φ π x *
            varDerivPi (motzkinChargeDensity m) φ π x -
          ((n.choose r : ℝ) * k ^ r) *
              varDerivPi (motzkinChargeDensity (n + 2 - r)) φ π x *
            varDerivPhi (motzkinChargeDensity m) φ π x
          = ((n.choose r : ℝ) * k ^ r) *
              (varDerivPhi (motzkinChargeDensity (n + 2 - r)) φ π x *
                varDerivPi (motzkinChargeDensity m) φ π x -
              varDerivPi (motzkinChargeDensity (n + 2 - r)) φ π x *
                varDerivPhi (motzkinChargeDensity m) φ π x) := by ring
        _ = ((n.choose r : ℝ) * k ^ r) *
              dx (fun y ↦ motzkinFlux (n + 2 - r) m (π y, dx φ y)) x := by rw [hpt]

/-- **Mutual involution of shifted Motzkin charges**: $\{\bar{I}_n, \bar{I}_m\} = 0$ for all
$n, m \in \mathbb{N}$ on $L$-periodic $C^1$ fields. -/
theorem functionalPoissonBracket_shiftedMotzkin_eq_zero (n m : ℕ) {L k : ℝ} {φ π : ℝ → ℝ}
    (hπ : ContDiff ℝ 1 π) (hv : ContDiff ℝ 1 (dx φ))
    (hπ_per : Function.Periodic π L) (hv_per : Function.Periodic (dx φ) L) :
    functionalPoissonBracket L (shiftedMotzkinChargeDensity n k)
      (shiftedMotzkinChargeDensity m k) φ π = 0 := by
  cases m with
  | zero =>
    have h0 : shiftedMotzkinChargeDensity 0 k = fun _ ↦ 0 := by
      ext p; simp [shiftedMotzkinChargeDensity_def, shiftedMotzkinPoly_def]
    rw [functionalPoissonBracket_def, h0]
    simp [varDerivPhi_def, varDerivPi_def, dx_def]
  | succ m =>
    cases m with
    | zero =>
      have h1 : shiftedMotzkinChargeDensity 1 k = fun p ↦ motzkinChargeDensity 1 p + k := by
        ext ⟨u, v⟩; simp [shiftedMotzkinChargeDensity_def, shiftedMotzkinPoly_def]
      rw [functionalPoissonBracket_skew]
      have hbr : functionalPoissonBracket L (shiftedMotzkinChargeDensity 1 k)
          (shiftedMotzkinChargeDensity n k) φ π =
          functionalPoissonBracket L (motzkinChargeDensity 1)
            (shiftedMotzkinChargeDensity n k) φ π := by
        rw [functionalPoissonBracket_def, functionalPoissonBracket_def]
        congr 1 with x
        exact functionalPoissonBracket_shiftedMotzkin_step n x
      rw [hbr, functionalPoissonBracket_skew,
        functionalPoissonBracket_shiftedMotzkin_with_unshifted n 1 hπ hv hπ_per hv_per]
      ring
    | succ m =>
      have heq : shiftedMotzkinChargeDensity (m + 2) k = fun p : ℝ × ℝ ↦
          ∑ r ∈ Finset.range (m + 1),
            ((m.choose r : ℝ) * k ^ r) * motzkinChargeDensity (m + 2 - r) p := by
        ext ⟨u, v⟩
        simpa [shiftedMotzkinChargeDensity_def, motzkinChargeDensity_def] using
          shiftedMotzkinPoly_eq_binomial_sum (by omega : 2 ≤ m + 2) k (u * v) (u + v)
      rw [functionalPoissonBracket_def]
      have hpi_sum : ∀ x, varDerivPi (shiftedMotzkinChargeDensity (m + 2) k) φ π x =
          ∑ r ∈ Finset.range (m + 1),
            ((m.choose r : ℝ) * k ^ r) * varDerivPi (motzkinChargeDensity (m + 2 - r)) φ π x := by
        intro x
        rw [varDerivPi_def, heq]
        have hterm : ∀ r ∈ Finset.range (m + 1),
            HasDerivAt (fun u ↦ ((m.choose r : ℝ) * k ^ r) *
                motzkinChargeDensity (m + 2 - r) (u, dx φ x))
              (((m.choose r : ℝ) * k ^ r) *
                deriv (fun u ↦ motzkinChargeDensity (m + 2 - r) (u, dx φ x)) (π x)) (π x) :=
          fun r _ ↦ (((contDiff_motzkinChargeDensity (m + 2 - r) (m := 1)).differentiable
            one_ne_zero).comp (differentiable_id.prodMk (differentiable_const (dx φ x)))
            (π x)).hasDerivAt.const_mul _
        have hd : HasDerivAt (fun u ↦ ∑ r ∈ Finset.range (m + 1),
              ((m.choose r : ℝ) * k ^ r) * motzkinChargeDensity (m + 2 - r) (u, dx φ x))
            (∑ r ∈ Finset.range (m + 1),
              ((m.choose r : ℝ) * k ^ r) *
                deriv (fun u ↦ motzkinChargeDensity (m + 2 - r) (u, dx φ x)) (π x)) (π x) := by
          convert HasDerivAt.sum hterm using 1
          ext _; simp
        exact hd.deriv
      have hphi_sum : ∀ x, varDerivPhi (shiftedMotzkinChargeDensity (m + 2) k) φ π x =
          ∑ r ∈ Finset.range (m + 1),
            ((m.choose r : ℝ) * k ^ r) * varDerivPhi (motzkinChargeDensity (m + 2 - r)) φ π x := by
        intro x
        rw [varDerivPhi_def]
        have hinner : (fun y ↦ deriv (fun v ↦ shiftedMotzkinChargeDensity (m + 2) k (π y, v))
            (dx φ y)) =
            fun y ↦ ∑ r ∈ Finset.range (m + 1),
              ((m.choose r : ℝ) * k ^ r) *
                deriv (fun v ↦ motzkinChargeDensity (m + 2 - r) (π y, v)) (dx φ y) := by
          ext y
          rw [heq]
          have hterm : ∀ r ∈ Finset.range (m + 1),
              HasDerivAt (fun v ↦ ((m.choose r : ℝ) * k ^ r) *
                  motzkinChargeDensity (m + 2 - r) (π y, v))
                (((m.choose r : ℝ) * k ^ r) *
                  deriv (fun v ↦ motzkinChargeDensity (m + 2 - r) (π y, v)) (dx φ y)) (dx φ y) :=
            fun r _ ↦ (((contDiff_motzkinChargeDensity (m + 2 - r) (m := 1)).differentiable
              one_ne_zero).comp ((differentiable_const (π y)).prodMk differentiable_id)
              (dx φ y)).hasDerivAt.const_mul _
          have hd : HasDerivAt (fun v ↦ ∑ r ∈ Finset.range (m + 1),
                ((m.choose r : ℝ) * k ^ r) * motzkinChargeDensity (m + 2 - r) (π y, v))
              (∑ r ∈ Finset.range (m + 1),
                ((m.choose r : ℝ) * k ^ r) *
                  deriv (fun v ↦ motzkinChargeDensity (m + 2 - r) (π y, v)) (dx φ y)) (dx φ y) := by
            convert HasDerivAt.sum hterm using 1
            ext _; simp
          exact hd.deriv
        rw [hinner, dx_def]
        have hd_outer : HasDerivAt (fun y ↦ ∑ r ∈ Finset.range (m + 1),
              ((m.choose r : ℝ) * k ^ r) *
                deriv (fun v ↦ motzkinChargeDensity (m + 2 - r) (π y, v)) (dx φ y))
            (∑ r ∈ Finset.range (m + 1),
              ((m.choose r : ℝ) * k ^ r) *
                dx (fun y ↦ deriv (fun v ↦ motzkinChargeDensity (m + 2 - r) (π y, v))
                  (dx φ y)) x) x := by
          have hterm : ∀ r ∈ Finset.range (m + 1),
              HasDerivAt (fun y ↦ ((m.choose r : ℝ) * k ^ r) *
                  deriv (fun v ↦ motzkinChargeDensity (m + 2 - r) (π y, v)) (dx φ y))
                (((m.choose r : ℝ) * k ^ r) *
                  dx (fun y ↦ deriv (fun v ↦ motzkinChargeDensity (m + 2 - r) (π y, v))
                    (dx φ y)) x) x := by
            intro r _
            have hcd_v : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
                deriv (fun v ↦ motzkinChargeDensity (m + 2 - r) (p.1, v)) p.2) := by
              have h1 : (fun p : ℝ × ℝ ↦
                  deriv (fun v ↦ motzkinChargeDensity (m + 2 - r) (p.1, v)) p.2) =
                  fun p ↦ fderiv ℝ (motzkinChargeDensity (m + 2 - r)) p (0, 1) := by
                ext ⟨u, v⟩
                have hf := ((contDiff_motzkinChargeDensity (m + 2 - r) (m := 2)).differentiable
                  two_ne_zero (u, v)).hasFDerivAt
                have hpair : HasDerivAt (fun v' : ℝ ↦ (u, v')) ((0 : ℝ), (1 : ℝ)) v :=
                  (hasDerivAt_const v u).prodMk (hasDerivAt_id' v)
                exact (hf.comp_hasDerivAt v hpair).deriv
              rw [h1]
              exact ((contDiff_motzkinChargeDensity (m + 2 - r) (m := 2)).fderiv_right
                (m := 1) (by decide)).clm_apply contDiff_const
            rw [dx_def]
            exact ((hcd_v.comp (hπ.prodMk hv)).differentiable one_ne_zero x).hasDerivAt.const_mul _
          convert HasDerivAt.sum hterm using 1
          ext _; simp
        rw [hd_outer.deriv, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [varDerivPhi_def]; ring
      have hint_eq_pt : ∀ x,
          varDerivPhi (shiftedMotzkinChargeDensity n k) φ π x *
            varDerivPi (shiftedMotzkinChargeDensity (m + 2) k) φ π x -
          varDerivPi (shiftedMotzkinChargeDensity n k) φ π x *
            varDerivPhi (shiftedMotzkinChargeDensity (m + 2) k) φ π x =
          ∑ r ∈ Finset.range (m + 1),
            ((m.choose r : ℝ) * k ^ r) *
              (varDerivPhi (shiftedMotzkinChargeDensity n k) φ π x *
                varDerivPi (motzkinChargeDensity (m + 2 - r)) φ π x -
              varDerivPi (shiftedMotzkinChargeDensity n k) φ π x *
                varDerivPhi (motzkinChargeDensity (m + 2 - r)) φ π x) := by
        intro x
        rw [hpi_sum, hphi_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      simp_rw [hint_eq_pt]
      rw [intervalIntegral_finset_sum]
      · refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, ← functionalPoissonBracket_def,
          functionalPoissonBracket_shiftedMotzkin_with_unshifted n (m + 2 - r) hπ hv hπ_per hv_per,
          mul_zero]
      · intro r _
        have hc1 : Continuous (varDerivPhi (shiftedMotzkinChargeDensity n k) φ π) := by
          have hvar : varDerivPhi (shiftedMotzkinChargeDensity n k) φ π =
              fun x ↦ -dx (fun y ↦ deriv (fun v ↦ shiftedMotzkinChargeDensity n k (π y, v))
                (dx φ y)) x := funext fun x ↦ varDerivPhi_def _ _ _ x
          rw [hvar]
          have hcd_v : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
              deriv (fun v ↦ shiftedMotzkinChargeDensity n k (p.1, v)) p.2) := by
            have h1 : (fun p : ℝ × ℝ ↦
                deriv (fun v ↦ shiftedMotzkinChargeDensity n k (p.1, v)) p.2) =
                fun p ↦ fderiv ℝ (shiftedMotzkinChargeDensity n k) p (0, 1) := by
              ext ⟨u, v⟩
              have hf := ((contDiff_shiftedMotzkinChargeDensity n k (m := 2)).differentiable
                two_ne_zero (u, v)).hasFDerivAt
              have hpair : HasDerivAt (fun v' : ℝ ↦ (u, v')) ((0 : ℝ), (1 : ℝ)) v :=
                (hasDerivAt_const v u).prodMk (hasDerivAt_id' v)
              exact (hf.comp_hasDerivAt v hpair).deriv
            rw [h1]
            exact ((contDiff_shiftedMotzkinChargeDensity n k (m := 2)).fderiv_right
              (m := 1) (by decide)).clm_apply contDiff_const
          have hcomp : ContDiff ℝ 1 ((fun p : ℝ × ℝ ↦
              deriv (fun v ↦ shiftedMotzkinChargeDensity n k (p.1, v)) p.2) ∘
              fun x ↦ (π x, dx φ x)) := hcd_v.comp (hπ.prodMk hv)
          have heq_deriv : dx (fun y ↦ deriv (fun v ↦ shiftedMotzkinChargeDensity n k (π y, v))
              (dx φ y)) = fun x ↦ fderiv ℝ ((fun p : ℝ × ℝ ↦
              deriv (fun v ↦ shiftedMotzkinChargeDensity n k (p.1, v)) p.2) ∘
              fun x ↦ (π x, dx φ x)) x 1 := by
            ext x
            have hfd := (hcomp.differentiable one_ne_zero x).hasFDerivAt
            rw [dx_def]
            exact (hfd.comp_hasDerivAt x (hasDerivAt_id' x)).deriv
          rw [heq_deriv]
          exact ((hcomp.fderiv_right (m := 0) (by decide)).continuous.clm_apply
            continuous_const).neg
        have hc2 : Continuous (varDerivPi (motzkinChargeDensity (m + 2 - r)) φ π) := by
          have hvar : varDerivPi (motzkinChargeDensity (m + 2 - r)) φ π =
              fun x ↦ deriv (fun u ↦ motzkinChargeDensity (m + 2 - r) (u, dx φ x)) (π x) :=
            funext fun x ↦ varDerivPi_def _ _ _ x
          rw [hvar]
          have h1 : (fun x ↦ deriv (fun u ↦ motzkinChargeDensity (m + 2 - r) (u, dx φ x)) (π x)) =
              fun x ↦ fderiv ℝ (motzkinChargeDensity (m + 2 - r)) (π x, dx φ x) (1, 0) := by
            ext x
            have hf := ((contDiff_motzkinChargeDensity (m + 2 - r) (m := 1)).differentiable
              one_ne_zero (π x, dx φ x)).hasFDerivAt
            have hpair : HasDerivAt (fun u' : ℝ ↦ (u', dx φ x)) ((1 : ℝ), (0 : ℝ)) (π x) :=
              (hasDerivAt_id' (π x)).prodMk (hasDerivAt_const _ (dx φ x))
            exact (hf.comp_hasDerivAt (π x) hpair).deriv
          rw [h1]
          exact (((contDiff_motzkinChargeDensity (m + 2 - r) (m := 1)).fderiv_right
            (m := 0) (by decide)).continuous.clm_apply continuous_const).comp
            (hπ.continuous.prodMk hv.continuous)
        have hc3 : Continuous (varDerivPi (shiftedMotzkinChargeDensity n k) φ π) := by
          have hvar : varDerivPi (shiftedMotzkinChargeDensity n k) φ π =
              fun x ↦ deriv (fun u ↦ shiftedMotzkinChargeDensity n k (u, dx φ x)) (π x) :=
            funext fun x ↦ varDerivPi_def _ _ _ x
          rw [hvar]
          have h1 : (fun x ↦ deriv (fun u ↦ shiftedMotzkinChargeDensity n k (u, dx φ x)) (π x)) =
              fun x ↦ fderiv ℝ (shiftedMotzkinChargeDensity n k) (π x, dx φ x) (1, 0) := by
            ext x
            have hf := ((contDiff_shiftedMotzkinChargeDensity n k (m := 1)).differentiable
              one_ne_zero (π x, dx φ x)).hasFDerivAt
            have hpair : HasDerivAt (fun u' : ℝ ↦ (u', dx φ x)) ((1 : ℝ), (0 : ℝ)) (π x) :=
              (hasDerivAt_id' (π x)).prodMk (hasDerivAt_const _ (dx φ x))
            exact (hf.comp_hasDerivAt (π x) hpair).deriv
          rw [h1]
          exact (((contDiff_shiftedMotzkinChargeDensity n k (m := 1)).fderiv_right
            (m := 0) (by decide)).continuous.clm_apply continuous_const).comp
            (hπ.continuous.prodMk hv.continuous)
        have hc4 : Continuous (varDerivPhi (motzkinChargeDensity (m + 2 - r)) φ π) := by
          have hvar : varDerivPhi (motzkinChargeDensity (m + 2 - r)) φ π =
              fun x ↦ -dx (fun y ↦ deriv (fun v ↦ motzkinChargeDensity (m + 2 - r) (π y, v))
                (dx φ y)) x := funext fun x ↦ varDerivPhi_def _ _ _ x
          rw [hvar]
          have hcd_v : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
              deriv (fun v ↦ motzkinChargeDensity (m + 2 - r) (p.1, v)) p.2) := by
            have h1 : (fun p : ℝ × ℝ ↦
                deriv (fun v ↦ motzkinChargeDensity (m + 2 - r) (p.1, v)) p.2) =
                fun p ↦ fderiv ℝ (motzkinChargeDensity (m + 2 - r)) p (0, 1) := by
              ext ⟨u, v⟩
              have hf := ((contDiff_motzkinChargeDensity (m + 2 - r) (m := 2)).differentiable
                two_ne_zero (u, v)).hasFDerivAt
              have hpair : HasDerivAt (fun v' : ℝ ↦ (u, v')) ((0 : ℝ), (1 : ℝ)) v :=
                (hasDerivAt_const v u).prodMk (hasDerivAt_id' v)
              exact (hf.comp_hasDerivAt v hpair).deriv
            rw [h1]
            exact ((contDiff_motzkinChargeDensity (m + 2 - r) (m := 2)).fderiv_right
              (m := 1) (by decide)).clm_apply contDiff_const
          have hcomp : ContDiff ℝ 1 ((fun p : ℝ × ℝ ↦
              deriv (fun v ↦ motzkinChargeDensity (m + 2 - r) (p.1, v)) p.2) ∘
              fun x ↦ (π x, dx φ x)) := hcd_v.comp (hπ.prodMk hv)
          have heq_deriv : dx (fun y ↦ deriv (fun v ↦ motzkinChargeDensity (m + 2 - r) (π y, v))
              (dx φ y)) = fun x ↦ fderiv ℝ ((fun p : ℝ × ℝ ↦
              deriv (fun v ↦ motzkinChargeDensity (m + 2 - r) (p.1, v)) p.2) ∘
              fun x ↦ (π x, dx φ x)) x 1 := by
            ext x
            have hfd := (hcomp.differentiable one_ne_zero x).hasFDerivAt
            rw [dx_def]
            exact (hfd.comp_hasDerivAt x (hasDerivAt_id' x)).deriv
          rw [heq_deriv]
          exact ((hcomp.fderiv_right (m := 0) (by decide)).continuous.clm_apply
            continuous_const).neg
        exact (continuous_const.mul ((hc1.mul hc2).sub (hc3.mul hc4))).intervalIntegrable 0 L

private lemma periodic_dx_slice_levi {φ : ℝ → ℝ → ℝ} {L : ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hφ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ φ x t) L) (t : ℝ) :
    Function.Periodic (dx (fun x ↦ φ x t)) L := by
  intro x
  rw [dx_def, dx_def]
  have hshift : (fun y ↦ φ y t) = fun y ↦ φ (y + L) t := funext fun y ↦ (hφ_per t y).symm
  conv_rhs => rw [hshift]
  have hd : HasDerivAt (fun y ↦ φ (y + L) t) (deriv (fun y ↦ φ y t) (x + L)) x := by
    have hd0 : HasDerivAt (fun y ↦ φ y t) (deriv (fun y ↦ φ y t) (x + L)) (x + L) :=
      ((hφ.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const) |>.differentiable
        one_ne_zero (x + L)).hasDerivAt
    exact (hd0.comp x ((hasDerivAt_id' x).add_const L)).congr_deriv (mul_one _)
  exact hd.deriv.symm

private lemma contDiff_dx_slice_levi {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (t : ℝ) :
    ContDiff ℝ 1 (dx (fun x ↦ φ x t)) := by
  have hslice : ContDiff ℝ 2 (fun x ↦ φ x t) := hφ.comp (contDiff_id.prodMk contDiff_const)
  have h := hslice.fderiv_right (m := 1) (by decide)
  have heq : dx (fun x ↦ φ x t) = fun y ↦ fderiv ℝ (fun x ↦ φ x t) y 1 := by
    ext y
    have hfd := (hslice.differentiable two_ne_zero y).hasFDerivAt
    rw [dx_def]
    exact (hfd.comp_hasDerivAt y (hasDerivAt_id' y)).deriv
  rw [heq]
  exact h.clm_apply contDiff_const

/-- **Liouville integrability of the extended Motzkin model**: shifting $\beta \mapsto \beta + k$
preserves full Liouville integrability of the hierarchy $\{\bar{I}_n\}_{n \in \mathbb{N}}$ under
the extended Motzkin Hamiltonian `\eqref{eMotzkinHamiltonian}`. -/
theorem isLiouvilleIntegrable_extendedMotzkin {L k : ℝ} {φ π : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hπ : ContDiff ℝ 2 (Function.uncurry π))
    (hφ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ φ x t) L)
    (hπ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ π x t) L)
    (heom : IsHamiltonianEvolution (extendedMotzkinHamiltonianDensity k) φ π) :
    IsLiouvilleIntegrable L (fun n ↦ shiftedMotzkinChargeDensity n k) φ π := by
  have hinv : ∀ n m : ℕ, ∀ t : ℝ,
      functionalPoissonBracket L (shiftedMotzkinChargeDensity n k)
        (shiftedMotzkinChargeDensity m k) (fun y ↦ φ y t) (fun y ↦ π y t) = 0 := by
    intro n m t
    have hπ_t : ContDiff ℝ 1 (fun y ↦ π y t) :=
      (hπ.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)
    exact functionalPoissonBracket_shiftedMotzkin_eq_zero n m hπ_t (contDiff_dx_slice_levi hφ t)
      (hπ_per t) (periodic_dx_slice_levi hφ hφ_per t)
  refine ⟨fun n t ↦ ?_, hinv⟩
  rw [extendedMotzkinHamiltonianDensity_eq_shiftedChargeThree k] at heom
  exact deriv_chargeFunctional_eq_zero_of_involution
    (contDiff_shiftedMotzkinChargeDensity n k) (contDiff_shiftedMotzkinChargeDensity 3 k)
    hφ hπ hφ_per hπ_per heom (hinv n 3) t

/-! ### 4. Abelian Dispersionless Zero-Curvature Limit (Lines 248–253) -/

/-- Lax matrix $U$ of `\eqref{eq:levi-UV}` with $s = \frac{1}{2}(u + v + k/2)$. -/
noncomputable def dispersionlessLeviU (u v : ℝ → ℝ) (k lam x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let s := (u x + v x + k / 2) / 2
  !![s - lam, -v x; u x, lam - s]

/-- Abelian dispersionless Lax matrix $V_{\mathrm{abel}} = 2(\lambda + s) U$ obtained by
removing the derivative-dependent matrix term from $V$ (line 252). -/
noncomputable def dispersionlessLeviV (u v : ℝ → ℝ) (k lam x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 * (lam + (u x + v x + k / 2) / 2)) • dispersionlessLeviU u v k lam x

/-- **Abelian commutation**: removing the derivative term from $V$ makes $V_{\mathrm{abel}}$ a
scalar multiple of $U$, so $[V_{\mathrm{abel}}, U] = V_{\mathrm{abel}} U - U V_{\mathrm{abel}} = 0$
identically (lines 252, 281–283). -/
theorem commutator_dispersionlessLeviV_U (u v : ℝ → ℝ) (k lam x : ℝ) :
    dispersionlessLeviV u v k lam x * dispersionlessLeviU u v k lam x -
      dispersionlessLeviU u v k lam x * dispersionlessLeviV u v k lam x = 0 := by
  unfold dispersionlessLeviV
  rw [smul_mul_assoc, mul_smul_comm, sub_self]

/-- Off-diagonal spatial derivative entries of $V_{\mathrm{abel}, x} + [V_{\mathrm{abel}}, U]$:
$(2(\lambda + s) u)_x$ and $-(2(\lambda + s) v)_x$. -/
theorem dispersionlessLevi_zeroCurvature_offDiag (u v : ℝ → ℝ) (k lam x : ℝ) :
    let V := dispersionlessLeviV u v k lam
    let U := dispersionlessLeviU u v k lam
    dx (fun y ↦ V y 1 0) x + (V x * U x - U x * V x) 1 0 =
      dx (fun y ↦ (u y + v y + k / 2 + 2 * lam) * u y) x ∧
    dx (fun y ↦ V y 0 1) x + (V x * U x - U x * V x) 0 1 =
      -dx (fun y ↦ (u y + v y + k / 2 + 2 * lam) * v y) x := by
  intro V U
  have hcomm : V x * U x - U x * V x = 0 := commutator_dispersionlessLeviV_U u v k lam x
  rw [hcomm]
  simp only [Matrix.zero_apply, add_zero]
  have h10 : (fun y ↦ V y 1 0) = fun y ↦ (u y + v y + k / 2 + 2 * lam) * u y := by
    ext y
    dsimp only [V, dispersionlessLeviV, dispersionlessLeviU, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul]
    ring
  have h01 : (fun y ↦ V y 0 1) = fun y ↦ -((u y + v y + k / 2 + 2 * lam) * v y) := by
    ext y
    dsimp only [V, dispersionlessLeviV, dispersionlessLeviU, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul]
    ring
  rw [h10, h01]
  refine ⟨rfl, ?_⟩
  rw [dx_def, dx_def]
  set g : ℝ → ℝ := fun y ↦ (u y + v y + k / 2 + 2 * lam) * v y
  by_cases hg : DifferentiableAt ℝ g x
  · exact hg.hasDerivAt.neg.deriv
  · have hng : ¬DifferentiableAt ℝ (fun y ↦ -g y) x := fun h ↦ hg (by simpa using h.neg)
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hng, neg_zero]

/-! ### 5. Bäcklund Transformation to NLS and Differential Substitution to DNLS -/

/-- Bäcklund transformation `\eqref{eq:levi-to-nls}` relating the Levi fields $(u, v)$ to $(p, q)$:
$p q = u v - v_x$ and $p_x = p (u + v + k)$. -/
def IsLeviNLSBacklund (k : ℝ) (u v p q : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    p x t * q x t = u x t * v x t - dx2 v x t ∧
    dx2 p x t = p x t * (u x t + v x t + k)

/-- Definitional unfolding of `IsLeviNLSBacklund`. -/
theorem isLeviNLSBacklund_iff (k : ℝ) (u v p q : ℝ → ℝ → ℝ) :
    IsLeviNLSBacklund k u v p q ↔
      ∀ x t : ℝ,
        p x t * q x t = u x t * v x t - dx2 v x t ∧
        dx2 p x t = p x t * (u x t + v x t + k) :=
  Iff.rfl

/-- **Bäcklund compatibility identity** (`\eqref{eq:levi-to-nls}`, lines 264–266):
if $(u, v)$ solves the Levi system `\eqref{Levi}` and $(p, q)$ satisfies `\eqref{eq:levi-to-nls}`
with $p \ne 0$, then $(u + v + k)_t = \partial_x\left(\frac{p_{xx} - k p_x + 2 p^2 q}{p}\right)$,
so $p$ satisfies the NLS flow $p_t = p_{xx} - k p_x + 2 p^2 q$ up to a gauge function of $t$. -/
theorem leviNLSBacklund_potential_compatibility {k : ℝ} {u v p q : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hv : ContDiff ℝ 2 (Function.uncurry v))
    (hp : ContDiff ℝ 2 (Function.uncurry p))
    (hp_ne : ∀ x t : ℝ, p x t ≠ 0)
    (hlevi : IsLeviSystem k u v) (hback : IsLeviNLSBacklund k u v p q) (x t : ℝ) :
    dt (fun y s ↦ u y s + v y s + k) x t =
      dx (fun y ↦
        (dx (fun z ↦ dx2 p z t) y - k * dx2 p y t + 2 * p y t ^ 2 * q y t) / p y t) x := by
  have hu_x : ContDiff ℝ 1 (fun y ↦ u y t) :=
    (hu.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)
  have hv_x : ContDiff ℝ 1 (fun y ↦ v y t) :=
    (hv.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)
  have hp_x : ContDiff ℝ 2 (fun y ↦ p y t) := hp.comp (contDiff_id.prodMk contDiff_const)
  have hS_x : ContDiff ℝ 1 (fun y ↦ u y t + v y t + k) := (hu_x.add hv_x).add contDiff_const
  have hpx_eq : (fun y ↦ dx2 p y t) = fun y ↦ p y t * (u y t + v y t + k) :=
    funext fun y ↦ (hback y t).2
  have hpxx : ∀ y, dx (fun z ↦ dx2 p z t) y =
      p y t * ((u y t + v y t + k) ^ 2 + dx (fun z ↦ u z t + v z t + k) y) := by
    intro y
    rw [hpx_eq, dx_def]
    have hdp : HasDerivAt (fun z ↦ p z t) (p y t * (u y t + v y t + k)) y := by
      have h0 := ((hp_x.of_le one_le_two).differentiable one_ne_zero y).hasDerivAt
      have hdx_eq : deriv (fun z ↦ p z t) y = dx2 p y t := rfl
      rw [hdx_eq, (hback y t).2] at h0
      exact h0
    have hdS : HasDerivAt (fun z ↦ u z t + v z t + k)
        (dx (fun z ↦ u z t + v z t + k) y) y :=
      (hS_x.differentiable one_ne_zero y).hasDerivAt
    have hmul : HasDerivAt (fun z ↦ p z t * (u z t + v z t + k))
        ((p y t * (u y t + v y t + k)) * (u y t + v y t + k) +
          p y t * dx (fun z ↦ u z t + v z t + k) y) y := hdp.mul hdS
    rw [hmul.deriv]
    ring
  have hquot : (fun y ↦
      (dx (fun z ↦ dx2 p z t) y - k * dx2 p y t + 2 * p y t ^ 2 * q y t) / p y t) =
      fun y ↦ dx (fun z ↦ u z t + v z t + k) y + (u y t + v y t + k) ^ 2 -
        k * (u y t + v y t + k) + 2 * (u y t * v y t - dx2 v y t) := by
    ext y
    have hpy : p y t ≠ 0 := hp_ne y t
    rw [hpxx y, (hback y t).2]
    have hpq : 2 * p y t ^ 2 * q y t = 2 * p y t * (u y t * v y t - dx2 v y t) := by
      calc 2 * p y t ^ 2 * q y t = 2 * p y t * (p y t * q y t) := by ring
        _ = 2 * p y t * (u y t * v y t - dx2 v y t) := by rw [(hback y t).1]
    rw [hpq]
    field_simp [hpy]
    ring
  rw [hquot]
  have hdtS : dt (fun y s ↦ u y s + v y s + k) x t = dt u x t + dt v x t := by
    have hdu : HasDerivAt (fun s ↦ u x s) (dt u x t) t :=
      (((hu.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)).differentiable
        one_ne_zero t).hasDerivAt
    have hdv : HasDerivAt (fun s ↦ v x s) (dt v x t) t :=
      (((hv.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)).differentiable
        one_ne_zero t).hasDerivAt
    rw [dt_def]
    exact ((hdu.add hdv).add_const k).deriv
  rw [hdtS, (hlevi x t).1, (hlevi x t).2, dx_def, dx_def, dx_def]
  have hfun_eq : (fun y ↦ dx (fun z ↦ u z t + v z t + k) y + (u y t + v y t + k) ^ 2 -
      k * (u y t + v y t + k) + 2 * (u y t * v y t - dx2 v y t)) =
      fun y ↦ (dx2 u y t + (u y t ^ 2 + 2 * u y t * v y t + k * u y t)) +
        (-dx2 v y t + (v y t ^ 2 + 2 * u y t * v y t + k * v y t)) := by
    ext y
    have hdS : dx (fun z ↦ u z t + v z t + k) y = dx2 u y t + dx2 v y t := by
      have hdu : HasDerivAt (fun z ↦ u z t) (dx2 u y t) y :=
        (hu_x.differentiable one_ne_zero y).hasDerivAt
      have hdv : HasDerivAt (fun z ↦ v z t) (dx2 v y t) y :=
        (hv_x.differentiable one_ne_zero y).hasDerivAt
      rw [dx_def]
      exact ((hdu.add hdv).add_const k).deriv
    rw [hdS]
    ring
  rw [hfun_eq]
  have hd_term1 : HasDerivAt (fun y ↦ dx2 u y t + (u y t ^ 2 + 2 * u y t * v y t + k * u y t))
      (deriv (fun y ↦ dx2 u y t) x +
        deriv (fun y ↦ u y t ^ 2 + 2 * u y t * v y t + k * u y t) x) x := by
    have hcd1 : ContDiff ℝ 1 (fun y ↦ dx2 u y t) := contDiff_dx_slice_levi hu t
    have hcd2 : ContDiff ℝ 1 (fun y ↦ u y t ^ 2 + 2 * u y t * v y t + k * u y t) :=
      ((hu_x.pow 2).add ((contDiff_const.mul hu_x).mul hv_x)).add (contDiff_const.mul hu_x)
    exact (hcd1.differentiable one_ne_zero x).hasDerivAt.add
      (hcd2.differentiable one_ne_zero x).hasDerivAt
  have hd_term2 : HasDerivAt (fun y ↦ -dx2 v y t + (v y t ^ 2 + 2 * u y t * v y t + k * v y t))
      (-deriv (fun y ↦ dx2 v y t) x +
        deriv (fun y ↦ v y t ^ 2 + 2 * u y t * v y t + k * v y t) x) x := by
    have hcd1 : ContDiff ℝ 1 (fun y ↦ dx2 v y t) := contDiff_dx_slice_levi hv t
    have hcd2 : ContDiff ℝ 1 (fun y ↦ v y t ^ 2 + 2 * u y t * v y t + k * v y t) :=
      ((hv_x.pow 2).add ((contDiff_const.mul hu_x).mul hv_x)).add (contDiff_const.mul hv_x)
    exact (hcd1.differentiable one_ne_zero x).hasDerivAt.neg.add
      (hcd2.differentiable one_ne_zero x).hasDerivAt
  have hd_sum : HasDerivAt
      (fun y ↦ (dx2 u y t + (u y t ^ 2 + 2 * u y t * v y t + k * u y t)) +
        (-dx2 v y t + (v y t ^ 2 + 2 * u y t * v y t + k * v y t)))
      ((deriv (fun y ↦ dx2 u y t) x +
          deriv (fun y ↦ u y t ^ 2 + 2 * u y t * v y t + k * u y t) x) +
        (-deriv (fun y ↦ dx2 v y t) x +
          deriv (fun y ↦ v y t ^ 2 + 2 * u y t * v y t + k * v y t) x)) x :=
    hd_term1.add hd_term2
  exact hd_sum.deriv.symm

/-- Differential substitution $u = \frac{b_x}{b} - \frac{ab}{2}$ in `\eqref{eq:levi-to-dnls}`. -/
noncomputable def leviDNLSSubstU (a b : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  dx2 b x t / b x t - a x t * b x t / 2

/-- Algebraic substitution $v = -\frac{ab}{2}$ in `\eqref{eq:levi-to-dnls}`. -/
noncomputable def leviDNLSSubstV (a b : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -(a x t * b x t / 2)

/-- **Flux evaluation and non-commuting dispersionless truncation** (`\eqref{eq:levi-to-dnls}`,
lines 270–279):
1. Under `leviDNLSSubstU` and `leviDNLSSubstV` ($b \ne 0$), the quadratic Levi flux satisfies
   $v^2 + 2uv = \frac{3}{4} a^2 b^2 - a b_x$.
2. Suppressing $b_x$ before substituting ($b_x = 0$, so $u = v = -ab/2$) yields
   $u^2 + 2uv = \frac{3}{4} a^2 b^2$, which differs from the dispersionless DNLS-I flux
   $2 a^2 b$ at $(a, b) = (1, 1)$ ($\frac{3}{4} \ne 2$). -/
theorem leviDNLS_flux_and_noncommuting_truncation {a b : ℝ → ℝ → ℝ}
    (hb : ∀ x t : ℝ, b x t ≠ 0) (x t : ℝ) :
    (leviDNLSSubstV a b x t ^ 2 + 2 * leviDNLSSubstU a b x t * leviDNLSSubstV a b x t =
      (3 / 4 : ℝ) * a x t ^ 2 * b x t ^ 2 - a x t * dx2 b x t) ∧
    ((-(1 * 1 / 2 : ℝ)) ^ 2 + 2 * (-(1 * 1 / 2 : ℝ)) * (-(1 * 1 / 2 : ℝ)) ≠
      2 * (1 ^ 2 * 1 : ℝ)) := by
  refine ⟨?_, by norm_num⟩
  have hbx : b x t ≠ 0 := hb x t
  unfold leviDNLSSubstU leviDNLSSubstV
  field_simp [hbx]
  ring

end Papers.arxiv_2608_11179
