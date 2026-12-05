module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng-Hong Lai, Jen-Chi Lee, Yi Yang,
   "Scattering Equations as the lowest order K-identities in the calculation of Stringy Scaling
   of Hard String Scattering Amplitudes", arXiv:2608.28311 (v2),
   https://arxiv.org/abs/2608.28311v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_28311/README.md.
-/

public import Papers.arxiv_2608_28311.OffShellKIdentities
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deriving K-Identities from String Theory and Stringy Scaling

Formalizes Section 4 of `arXiv:2608.28311v2` (`DK_identity_fixed__1_.tex`, lines 324–459)
under standard Lean axioms:

- Transverse solid angles `omegaVec` (Eq. (4.2) `\ref{228}`, lines 346–349) and center-of-mass
  spherical solid angles `solidAngle` (Eq. (4.5), lines 378–384), together with their
  sum-of-squares identities,
- Counterexample to the upper index `j - 2` in Eq. (4.5) (`DK_identity_fixed__1_.tex`, line 384)
  and the sharp upper-limit identities up to `j - 1`, `r + 1`, and `min (j - 1) (r + 1)`,
- General-`r` center-of-mass hard-scattering-limit momenta `hssaMomenta` (Eq. (4.4),
  lines 370–376) on `lorentzBilinReal (EuclideanSpace ℝ (Fin (r + 1)))`, their masslessness
  (`hssaMomenta_null`), and the transverse polarization basis `transverseBasis`
  (`lorentzBilinReal_transverseBasis`, lines 390–391),
- Gauge-fixed `K`-vector `gfKVec`, its derivative `gfDKVec`, and the second derivative `f₂₂` of
  `saddlePotentialGF`,
- Equivalence between zero-norm-state amplitude ratios `znsRatio` for high-energy states
  (Eq. (4.1), lines 335–341; Eq. (4.3) `\ref{100}`, lines 354–359) and saddle-point amplitude
  `saddlePointAmplitude` / ratio `saddlePointRatio` (Eq. (4.6) `\ref{rat}`, lines 393–401;
  Eq. (4.7) `\ref{zn}`, lines 404–410), yielding the `K`-identity `K_2 · K_2 + 2 k_2 · ∂_2 K_2 = 0`
  (Eq. `\ref{KI}`), the general-`r` and `n = 6, r = 3` identifications (`ratios_eq_of_c1`,
  `sq_sum_of_c1`, Eq. (4.8) lines 419–422, Eq. (4.9) `\ref{c1}` lines 425–428,
  Eq. (4.10) `\ref{scaling}` lines 431–436, Eq. (4.11) `\ref{sk}` lines 444–448),
- Degree of stringy scaling `stringyScalingDim n r = (r + 1)(2n - r - 6) / 2` (Eq. (4.12),
  lines 455–458).

## Formalization notes

- **Eq. (4.5) upper summation limit (`DK_identity_fixed__1_.tex`, line 384)**: Eq. (4.5) writes
  `∑_{i=1}^{j-2} (Ω_i^j)^2 = 1`, which gives `0 ≠ 1` at `j = 3, r = 1` when `φ_1^3 = π/2`
  (`solidAngle_erratum_counterexample`); the sharp sum of squares equals `1` when summing `i` up to
  `min (j - 1) (r + 1)` (`solidAngle_sq_sum_sub_one_eq_one`, `solidAngle_sq_sum_r_succ_eq_one`,
  `solidAngle_sq_sum_min_eq_one`).
-/

public section

namespace Papers.arxiv_2608_28311

section SolidAngles

/-- Transverse polarization solid angle `ω_i = cos(θ_i) ∏_{σ < i} sin(θ_σ)`
(Eq. (4.2) `\ref{228}`, lines 346–349). -/
noncomputable def omegaVec (r : ℕ) (θ : Fin r → ℝ) (i : Fin r) : ℝ :=
  Real.cos (θ i) * ∏ σ : Fin r with σ.val < i.val, Real.sin (θ σ)

theorem omegaVec_def (r : ℕ) (θ : Fin r → ℝ) (i : Fin r) :
    omegaVec r θ i = Real.cos (θ i) * ∏ σ : Fin r with σ.val < i.val, Real.sin (θ σ) := by
  rw [omegaVec]

/-- Spherical solid angle `Ω_i = cos(φ_i) ∏_{σ < i} sin(φ_σ)` on `ℕ` (Eq. (4.5), lines 378–384).
-/
noncomputable def solidAngle (φ : ℕ → ℝ) (i : ℕ) : ℝ :=
  Real.cos (φ i) * ∏ σ ∈ Finset.range i, Real.sin (φ σ)

theorem solidAngle_def (φ : ℕ → ℝ) (i : ℕ) :
    solidAngle φ i = Real.cos (φ i) * ∏ σ ∈ Finset.range i, Real.sin (φ σ) := by
  rw [solidAngle]

/-- Fundamental telescoping identity for `solidAngle`:
`∑_{i=0}^m Ω_i^2 + ∏_{σ=0}^m sin(φ_σ)^2 = 1`. -/
theorem solidAngle_sq_sum_add_prod_sin_sq (φ : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), solidAngle φ i ^ 2) +
      ∏ σ ∈ Finset.range (m + 1), Real.sin (φ σ) ^ 2 = 1 := by
  induction m with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, Finset.prod_singleton, solidAngle_def,
      Finset.range_zero, Finset.prod_empty, mul_one]
    exact Real.cos_sq_add_sin_sq (φ 0)
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, solidAngle_def, mul_pow,
      ← Finset.prod_pow]
    have htrig : Real.cos (φ (m + 1)) ^ 2 + Real.sin (φ (m + 1)) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (φ (m + 1))
    calc
      (∑ i ∈ Finset.range (m + 1), solidAngle φ i ^ 2) +
          Real.cos (φ (m + 1)) ^ 2 * ∏ σ ∈ Finset.range (m + 1), Real.sin (φ σ) ^ 2 +
          (∏ σ ∈ Finset.range (m + 1), Real.sin (φ σ) ^ 2) * Real.sin (φ (m + 1)) ^ 2
        = (∑ i ∈ Finset.range (m + 1), solidAngle φ i ^ 2) +
            (Real.cos (φ (m + 1)) ^ 2 + Real.sin (φ (m + 1)) ^ 2) *
              ∏ σ ∈ Finset.range (m + 1), Real.sin (φ σ) ^ 2 := by ring
      _ = (∑ i ∈ Finset.range (m + 1), solidAngle φ i ^ 2) +
            ∏ σ ∈ Finset.range (m + 1), Real.sin (φ σ) ^ 2 := by rw [htrig, one_mul]
      _ = 1 := ih

/-- If `φ m = 0` for some `m ≤ k`, then `∑_{i=0}^k solidAngle φ i ^ 2 = 1`. -/
theorem solidAngle_sq_sum_eq_one_of_le {φ : ℕ → ℝ} {m k : ℕ} (hmk : m ≤ k) (hφ : φ m = 0) :
    ∑ i ∈ Finset.range (k + 1), solidAngle φ i ^ 2 = 1 := by
  have hm : m ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hprod : ∏ σ ∈ Finset.range (k + 1), Real.sin (φ σ) ^ 2 = 0 :=
    Finset.prod_eq_zero hm (by simp [hφ])
  linarith [solidAngle_sq_sum_add_prod_sin_sq φ k]

/-- If `φ m = 0`, then `∑_{i=0}^m solidAngle φ i ^ 2 = 1`. -/
theorem solidAngle_sq_sum_eq_one (φ : ℕ → ℝ) {m : ℕ} (hφ : φ m = 0) :
    ∑ i ∈ Finset.range (m + 1), solidAngle φ i ^ 2 = 1 :=
  solidAngle_sq_sum_eq_one_of_le le_rfl hφ

/-- Normalization `∑_i ω_i^2 = 1` for `omegaVec` when `1 ≤ r` and `θ_{r-1} = 0`
(Eq. (4.2) `\ref{228}`). -/
theorem omegaVec_sq_sum_eq_one {r : ℕ} (hr : 1 ≤ r) {θ : Fin r → ℝ}
    (hθ : θ ⟨r - 1, by omega⟩ = 0) :
    ∑ i : Fin r, omegaVec r θ i ^ 2 = 1 := by
  let φ : ℕ → ℝ := fun k ↦ if h : k < r then θ ⟨k, h⟩ else 0
  have hω : ∀ i : Fin r, omegaVec r θ i = solidAngle φ i.val := by
    intro i
    rw [omegaVec_def, solidAngle_def]
    have hcos : θ i = φ i.val := by simp [φ, i.isLt]
    rw [hcos]
    congr 1
    refine Finset.prod_bij (fun σ _ ↦ σ.val) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact Finset.mem_range.mpr hσ
    · intro σ₁ _ σ₂ _ h
      exact Fin.ext h
    · intro k hk
      have hk' : k < i.val := Finset.mem_range.mp hk
      exact ⟨⟨k, lt_trans hk' i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
    · intro σ _
      simp [φ, σ.isLt]
  have hsum : (∑ i : Fin r, omegaVec r θ i ^ 2) = ∑ k ∈ Finset.range r, solidAngle φ k ^ 2 :=
    Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ congrArg (· ^ 2) (hω i))
  have hφ : φ (r - 1) = 0 := by simp [φ, Nat.sub_lt hr Nat.zero_lt_one, hθ]
  have hsq := solidAngle_sq_sum_eq_one φ hφ
  rw [Nat.sub_add_cancel hr] at hsq
  rw [hsum, hsq]

/-- Explicit `r = 3` vector form `ω = (cos θ_0, sin θ_0 cos θ_1, sin θ_0 sin θ_1)` when
`θ_2 = 0` (Eq. (4.8), lines 419–422). -/
theorem omegaVec_three_eq {θ : Fin 3 → ℝ} (hθ : θ 2 = 0) :
    omegaVec 3 θ =
      ![Real.cos (θ 0), Real.sin (θ 0) * Real.cos (θ 1),
        Real.sin (θ 0) * Real.sin (θ 1)] := by
  ext i
  rw [omegaVec_def]
  fin_cases i
  · have hs : (Finset.univ.filter fun σ : Fin 3 ↦ σ.val < 0) = ∅ := by decide
    rw [hs, Finset.prod_empty, mul_one]
    rfl
  · have hs : (Finset.univ.filter fun σ : Fin 3 ↦ σ.val < 1) = {0} := by decide
    rw [hs, Finset.prod_singleton, mul_comm]
    rfl
  · have hs : (Finset.univ.filter fun σ : Fin 3 ↦ σ.val < 2) = {0, 1} := by decide
    rw [hs, Finset.prod_pair (by decide)]
    simp [Fin.isValue, hθ]

/-- Counterexample for the upper index `j - 2` in Eq. (4.5) (`DK_identity_fixed__1_.tex`,
line 384): at `j = 3, r = 1`, `φ 0 = π/2` and `φ i = 0` for `i ≥ 1` satisfy `φ (3 - 2) = 0` and
`∀ i ≥ 1, φ i = 0`, while `∑ i ∈ Finset.range (3 - 2), solidAngle φ i ^ 2 = 0 ≠ 1`. -/
theorem solidAngle_erratum_counterexample :
    let φ : ℕ → ℝ := fun i ↦ if i = 0 then Real.pi / 2 else 0
    φ (3 - 2) = 0 ∧ (∀ i ≥ 1, φ i = 0) ∧
      ∑ i ∈ Finset.range (3 - 2), solidAngle φ i ^ 2 = 0 ∧
      ∑ i ∈ Finset.range (3 - 2), solidAngle φ i ^ 2 ≠ 1 := by
  intro φ
  refine ⟨by simp [φ], fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), ?_, ?_⟩
  · simp [φ, solidAngle_def]
  · simp [φ, solidAngle_def]

/-- Sharp form of Eq. (4.5) up to `j - 1`: for `3 ≤ j` and `φ (j - 2) = 0`,
`∑ i ∈ Finset.range (j - 1), solidAngle φ i ^ 2 = 1`. -/
theorem solidAngle_sq_sum_sub_one_eq_one {φ : ℕ → ℝ} {j : ℕ} (hj : 3 ≤ j)
    (hφ : φ (j - 2) = 0) :
    ∑ i ∈ Finset.range (j - 1), solidAngle φ i ^ 2 = 1 := by
  have h := solidAngle_sq_sum_eq_one φ hφ
  rwa [show j - 2 + 1 = j - 1 by omega] at h

/-- Sharp form of Eq. (4.5) up to `r + 1`: if `φ a = 0` for all `a ≥ r`, then
`∑ i ∈ Finset.range (r + 1), solidAngle φ i ^ 2 = 1`. -/
theorem solidAngle_sq_sum_r_succ_eq_one {φ : ℕ → ℝ} {r : ℕ} (hφ : ∀ a, r ≤ a → φ a = 0) :
    ∑ i ∈ Finset.range (r + 1), solidAngle φ i ^ 2 = 1 :=
  solidAngle_sq_sum_eq_one φ (hφ r le_rfl)

/-- Sharp combined form of Eq. (4.5) up to `min (j - 1) (r + 1)`. -/
theorem solidAngle_sq_sum_min_eq_one {φ : ℕ → ℝ} {j r : ℕ} (hj : 3 ≤ j)
    (hφj : φ (j - 2) = 0) (hφr : ∀ a, r ≤ a → φ a = 0) :
    ∑ i ∈ Finset.range (min (j - 1) (r + 1)), solidAngle φ i ^ 2 = 1 := by
  by_cases h : j - 1 ≤ r + 1
  · rw [min_eq_left h]
    exact solidAngle_sq_sum_sub_one_eq_one hj hφj
  · rw [min_eq_right (le_of_not_ge h)]
    exact solidAngle_sq_sum_r_succ_eq_one hφr

end SolidAngles

section HSSAMomenta

/-- Center-of-mass momenta in the hard scattering limit with `r` transverse directions
(Eq. (4.4), `DK_identity_fixed__1_.tex`, lines 370–384). -/
noncomputable def hssaMomenta (r : ℕ) (E : ℝ) {n : ℕ} (q : Fin n → ℝ) (φ : Fin n → ℕ → ℝ)
    (i : Fin n) : ℝ × EuclideanSpace ℝ (Fin (r + 1)) :=
  if i.val = 0 then
    (E, (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm (fun a ↦ if a.val = 0 then -E else 0))
  else if i.val = 1 then
    (E, (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm (fun a ↦ if a.val = 0 then E else 0))
  else
    (-q i, (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm (fun a ↦ -q i * solidAngle (φ i) a.val))

theorem hssaMomenta_def (r : ℕ) (E : ℝ) {n : ℕ} (q : Fin n → ℝ) (φ : Fin n → ℕ → ℝ)
    (i : Fin n) :
    hssaMomenta r E q φ i =
      if i.val = 0 then
        (E, (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm (fun a ↦ if a.val = 0 then -E else 0))
      else if i.val = 1 then
        (E, (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm (fun a ↦ if a.val = 0 then E else 0))
      else
        (-q i, (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm
          (fun a ↦ -q i * solidAngle (φ i) a.val)) := by
  rw [hssaMomenta]

theorem hssaMomenta_zero (r : ℕ) (E : ℝ) {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ)
    (φ : Fin n → ℕ → ℝ) :
    hssaMomenta r E q φ ⟨0, hn⟩ =
      (E, (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm (fun a ↦ if a.val = 0 then -E else 0)) := by
  simp [hssaMomenta_def]

theorem hssaMomenta_one (r : ℕ) (E : ℝ) {n : ℕ} (hn : 1 < n) (q : Fin n → ℝ)
    (φ : Fin n → ℕ → ℝ) :
    hssaMomenta r E q φ ⟨1, hn⟩ =
      (E, (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm (fun a ↦ if a.val = 0 then E else 0)) := by
  simp [hssaMomenta_def]

theorem hssaMomenta_of_two_le (r : ℕ) (E : ℝ) {n : ℕ} (q : Fin n → ℝ) (φ : Fin n → ℕ → ℝ)
    {i : Fin n} (hi : 2 ≤ i.val) :
    hssaMomenta r E q φ i =
      (-q i, (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm
        (fun a ↦ -q i * solidAngle (φ i) a.val)) := by
  have hi0 : i.val ≠ 0 := by omega
  have hi1 : i.val ≠ 1 := by omega
  simp [hssaMomenta_def, hi0, hi1]

/-- Every `hssaMomenta` vector is massless under `lorentzBilinReal (EuclideanSpace ℝ (Fin (r + 1)))`
provided `φ i (min (i.val - 1) r) = 0` for `2 ≤ i.val` (covering both `φ_{j-1}^j = 0` and
`φ_{i > r}^j = 0`). -/
theorem hssaMomenta_null {r : ℕ} (E : ℝ) {n : ℕ} (q : Fin n → ℝ) {φ : Fin n → ℕ → ℝ}
    (hφ : ∀ i : Fin n, 2 ≤ i.val → φ i (min (i.val - 1) r) = 0) (i : Fin n) :
    lorentzBilinReal (EuclideanSpace ℝ (Fin (r + 1)))
      (hssaMomenta r E q φ i) (hssaMomenta r E q φ i) = 0 := by
  rw [← minkowskiBilin_real_eq_lorentzBilinReal, minkowskiBilin_apply]
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, lt_of_eq_of_lt hi0.symm i.isLt⟩ := Fin.ext hi0
    rw [hi_eq, hssaMomenta_zero, Fin.sum_univ_succ]
    simp [EuclideanSpace.equiv]
  · by_cases hi1 : i.val = 1
    · have hi_eq : i = ⟨1, lt_of_eq_of_lt hi1.symm i.isLt⟩ := Fin.ext hi1
      rw [hi_eq, hssaMomenta_one, Fin.sum_univ_succ]; simp [EuclideanSpace.equiv]
    · have hi2 : 2 ≤ i.val := by omega
      rw [hssaMomenta_of_two_le r E q φ hi2]
      simp only [EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply]
      have hfin : (∑ a : Fin (r + 1), solidAngle (φ i) a.val ^ 2) =
          ∑ a ∈ Finset.range (r + 1), solidAngle (φ i) a ^ 2 := by
        refine Finset.sum_bij (fun a _ ↦ a.val) (fun a _ ↦ Finset.mem_range.mpr a.isLt)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      have hsum : (∑ a : Fin (r + 1), (-q i * solidAngle (φ i) a.val) *
          (-q i * solidAngle (φ i) a.val)) =
          q i ^ 2 * ∑ a ∈ Finset.range (r + 1), solidAngle (φ i) a ^ 2 := by
        calc
          (∑ a : Fin (r + 1), (-q i * solidAngle (φ i) a.val) *
              (-q i * solidAngle (φ i) a.val))
            = ∑ a : Fin (r + 1), q i ^ 2 * solidAngle (φ i) a.val ^ 2 :=
                Finset.sum_congr rfl fun a _ ↦ by ring
          _ = q i ^ 2 * ∑ a : Fin (r + 1), solidAngle (φ i) a.val ^ 2 :=
                (Finset.mul_sum _ _ _).symm
          _ = q i ^ 2 * ∑ a ∈ Finset.range (r + 1), solidAngle (φ i) a ^ 2 := by rw [hfin]
      have hsq : ∑ a ∈ Finset.range (r + 1), solidAngle (φ i) a ^ 2 = 1 :=
        solidAngle_sq_sum_eq_one_of_le (min_le_right (i.val - 1) r) (hφ i hi2)
      rw [hsum, hsq]
      ring

end HSSAMomenta

section GaugeFixedDerivatives

section

variable {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- Gauge-fixed `K`-vector obtained by sending `x_{n-1}` to infinity:
`-∑_{i < n - 1, i ≠ p} (x_i - x_p)⁻¹ • k_i`. -/
def gfKVec {n : ℕ} (k : Fin n → V) (x : Fin n → 𝕜) (p : Fin n) : V :=
  -∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - 1 ∧ i ≠ p), (x i - x p)⁻¹ • k i

theorem gfKVec_def {n : ℕ} (k : Fin n → V) (x : Fin n → 𝕜) (p : Fin n) :
    gfKVec k x p =
      -∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - 1 ∧ i ≠ p), (x i - x p)⁻¹ • k i :=
  by rw [gfKVec]

/-- Rewriting `gfKVec` using `Finset.Iio ⟨n - 1, _⟩` when `1 ≤ n`. -/
theorem gfKVec_eq_sum_Iio {n : ℕ} (hn : 1 ≤ n) (k : Fin n → V) (x : Fin n → 𝕜) (p : Fin n) :
    gfKVec k x p =
      -∑ i ∈ Finset.Iio (⟨n - 1, by omega⟩ : Fin n) with i ≠ p, (x i - x p)⁻¹ • k i := by
  rw [gfKVec_def]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp [Fin.lt_def]

/-- Coordinate derivative of `gfKVec`:
`-∑_{i < n - 1, i ≠ p} ((x_i - x_p)^2)⁻¹ • k_i`. -/
def gfDKVec {n : ℕ} (k : Fin n → V) (x : Fin n → 𝕜) (p : Fin n) : V :=
  -∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - 1 ∧ i ≠ p),
    ((x i - x p) ^ 2)⁻¹ • k i

theorem gfDKVec_def {n : ℕ} (k : Fin n → V) (x : Fin n → 𝕜) (p : Fin n) :
    gfDKVec k x p =
      -∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - 1 ∧ i ≠ p),
        ((x i - x p) ^ 2)⁻¹ • k i := by
  rw [gfDKVec]

/-- Rewriting `gfDKVec` using `Finset.Iio ⟨n - 1, _⟩` when `1 ≤ n`. -/
theorem gfDKVec_eq_sum_Iio {n : ℕ} (hn : 1 ≤ n) (k : Fin n → V) (x : Fin n → 𝕜) (p : Fin n) :
    gfDKVec k x p =
      -∑ i ∈ Finset.Iio (⟨n - 1, by omega⟩ : Fin n) with i ≠ p,
        ((x i - x p) ^ 2)⁻¹ • k i := by
  rw [gfDKVec_def]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp [Fin.lt_def]

end

/-- Agreement of `gfKVec` with `fourPointK2` for `n = 4, p = 1`. -/
theorem gfKVec_fourPoint (E φ x₂ x₃ : ℝ) :
    gfKVec (fourPointHSLMomenta E φ) ![0, x₂, 1, x₃] 1 = fourPointK2 E φ x₂ := by
  rw [gfKVec_eq_sum_Iio (by omega), fourPointK2_eq_gfVec]

/-- Agreement of `gfDKVec` with `fourPointDK2` for `n = 4, p = 1`. -/
theorem gfDKVec_fourPoint (E φ x₂ x₃ : ℝ) :
    gfDKVec (fourPointHSLMomenta E φ) ![0, x₂, 1, x₃] 1 = fourPointDK2 E φ x₂ := by
  rw [gfDKVec_eq_sum_Iio (by omega), fourPointDK2_def]
  have hS : (Finset.Iio (⟨3, by omega⟩ : Fin 4)).filter (· ≠ 1) = {0, 2} := by decide
  have h0 : (![0, x₂, 1, x₃] : Fin 4 → ℝ) 0 = 0 := rfl
  have h1 : (![0, x₂, 1, x₃] : Fin 4 → ℝ) 1 = x₂ := rfl
  have h2 : (![0, x₂, 1, x₃] : Fin 4 → ℝ) 2 = 1 := rfl
  rw [hS, Finset.sum_pair (by decide), h0, h1, h2, zero_sub, neg_sq]
  abel

/-- Analytic derivative of the coordinate-`p` first derivative expression
`t ↦ -(B (k p) (gfKVec k (Function.update x p t) p)) / saddleLambda B k hn`. -/
theorem hasDerivAt_saddlePotentialGF_deriv_coord {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (B : LinearMap.BilinForm ℝ V) (k : Fin n → V) (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : Set.InjOn x {i : Fin n | i.val < n - 1})
    {p : Fin n} (hp : p.val < n - 1) :
    HasDerivAt
      (fun t ↦ -(B (k p) (gfKVec k (Function.update x p t) p)) / saddleLambda B k hn)
      (-(B (k p) (gfDKVec k x p)) / saddleLambda B k hn) (x p) := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < n - 1 ∧ i ≠ p)
  have hfun :
      (fun t ↦ -(B (k p) (gfKVec k (Function.update x p t) p)) / saddleLambda B k hn) =
        fun t ↦ (∑ i ∈ S, (x i - t)⁻¹ * B (k p) (k i)) / saddleLambda B k hn := by
    ext t
    rw [gfKVec_def, map_neg, map_sum, neg_neg]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hip : i ≠ p := (Finset.mem_filter.mp hi).2.2
    rw [LinearMap.map_smul, smul_eq_mul, Function.update_of_ne hip, Function.update_self]
  have hterm :
      ∀ i ∈ S, HasDerivAt (fun t ↦ (x i - t)⁻¹ * B (k p) (k i))
        (((x i - x p) ^ 2)⁻¹ * B (k p) (k i)) (x p) := by
    intro i hi
    have hi_lt : i.val < n - 1 := (Finset.mem_filter.mp hi).2.1
    have hip : i ≠ p := (Finset.mem_filter.mp hi).2.2
    have hnz : x i - x p ≠ 0 := sub_ne_zero.mpr (hx.ne hi_lt hp hip)
    have hinv : HasDerivAt (fun t ↦ (x i - t)⁻¹) (((x i - x p) ^ 2)⁻¹) (x p) := by
      have h' := ((hasDerivAt_id' (x p)).const_sub (x i)).fun_inv hnz
      simpa only [neg_neg, one_div] using h'
    exact hinv.mul_const (B (k p) (k i))
  have hsum := (HasDerivAt.fun_sum hterm).div_const (saddleLambda B k hn)
  have hval :
      (∑ i ∈ S, ((x i - x p) ^ 2)⁻¹ * B (k p) (k i)) / saddleLambda B k hn =
        -(B (k p) (gfDKVec k x p)) / saddleLambda B k hn := by
    rw [gfDKVec_def, map_neg, map_sum, neg_neg]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul, smul_eq_mul]
  simpa only [← hfun, hval] using hsum

/-- Second coordinate derivative of `saddlePotentialGF` at `x p` for `p.val < n - 1`, matching
`2 * Λ * f₂₂ = -2 * k_p · ∂_p K_p`. -/
theorem hasDerivAt_deriv_saddlePotentialGF_coord {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (k : Fin n → V) (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : Set.InjOn x {i : Fin n | i.val < n - 1})
    {p : Fin n} (hp : p.val < n - 1) :
    HasDerivAt
      (fun t ↦ deriv (fun s ↦ saddlePotentialGF B k hn (Function.update x p s)) t)
      (-(B (k p) (gfDKVec k x p)) / saddleLambda B k hn) (x p) := by
  have hev_ne : ∀ i : Fin n, i.val < n - 1 → i ≠ p → ∀ᶠ t in nhds (x p), t ≠ x i := by
    intro i hi hip
    exact eventually_ne_nhds (hx.ne hp hi hip.symm)
  have hev_all : ∀ᶠ t in nhds (x p), ∀ i : Fin n, i.val < n - 1 → i ≠ p → t ≠ x i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i.val < n - 1
    · by_cases hip : i ≠ p
      · exact Filter.Eventually.mono (hev_ne i hi hip) (fun t ht _ _ ↦ ht)
      · exact Filter.Eventually.of_forall fun _ _ h ↦ absurd h hip
    · exact Filter.Eventually.of_forall fun _ h _ ↦ absurd h hi
  have hev_eq :
      (fun t ↦ deriv (fun s ↦ saddlePotentialGF B k hn (Function.update x p s)) t) =ᶠ[nhds (x p)]
        fun t ↦ -(B (k p) (gfKVec k (Function.update x p t) p)) / saddleLambda B k hn := by
    refine hev_all.mono fun t ht ↦ ?_
    dsimp only
    have hxt : Set.InjOn (Function.update x p t) {i : Fin n | i.val < n - 1} := by
      intro i hi j hj hij
      by_cases hip : i = p <;> by_cases hjp : j = p
      · rw [hip, hjp]
      · subst hip
        rw [Function.update_self, Function.update_of_ne hjp] at hij
        exact absurd hij (ht j hj hjp)
      · subst hjp
        rw [Function.update_of_ne hip, Function.update_self] at hij
        exact absurd hij.symm (ht i hi hip)
      · rw [Function.update_of_ne hip, Function.update_of_ne hjp] at hij
        exact hx hi hj hij
    have hd := hasDerivAt_saddlePotentialGF_coord hB k hn hxt hp
    have hupd :
        (fun s ↦ saddlePotentialGF B k hn (Function.update (Function.update x p t) p s)) =
          fun s ↦ saddlePotentialGF B k hn (Function.update x p s) := by
      ext s
      rw [Function.update_idem]
    rw [hupd, Function.update_self] at hd
    rw [hd.deriv, gfKVec_eq_sum_Iio (by omega), Function.update_self]
  exact (hasDerivAt_saddlePotentialGF_deriv_coord B k hn hx hp).congr_of_eventuallyEq hev_eq

/-- Value of the second coordinate derivative `∂_{x_p}^2 f` of `saddlePotentialGF`. -/
theorem deriv_deriv_saddlePotentialGF_coord {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (k : Fin n → V) (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : Set.InjOn x {i : Fin n | i.val < n - 1})
    {p : Fin n} (hp : p.val < n - 1) :
    deriv (fun t ↦ deriv (fun s ↦ saddlePotentialGF B k hn (Function.update x p s)) t) (x p) =
      -(B (k p) (gfDKVec k x p)) / saddleLambda B k hn :=
  (hasDerivAt_deriv_saddlePotentialGF_coord hB k hn hx hp).deriv

/-- Relation `2 * Λ * f₂₂ = -2 * k_p · ∂_p K_p` for the gauge-fixed saddle-point potential. -/
theorem two_mul_saddleLambda_mul_second_deriv_saddlePotentialGF {V : Type*} [AddCommGroup V]
    [Module ℝ V] {n : ℕ} {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (k : Fin n → V)
    (hn : 2 ≤ n) (hΛ : saddleLambda B k hn ≠ 0) {x : Fin n → ℝ}
    (hx : Set.InjOn x {i : Fin n | i.val < n - 1}) {p : Fin n} (hp : p.val < n - 1) :
    2 * saddleLambda B k hn *
        deriv (fun t ↦ deriv (fun s ↦ saddlePotentialGF B k hn (Function.update x p s)) t)
          (x p) =
      -2 * B (k p) (gfDKVec k x p) := by
  rw [deriv_deriv_saddlePotentialGF_coord hB k hn hx hp]
  field_simp

end GaugeFixedDerivatives

section StringRatiosAndKIdentity

/-- Zero-norm-state amplitude ratio at fixed mass level (Eq. (4.3) `\ref{100}`, lines 354–359). -/
noncomputable def znsRatio (r : ℕ) (M : ℝ) (θ : Fin r → ℝ) (p : Fin r → ℤ) (m q : ℕ) : ℝ :=
  (((2 * m).factorial : ℝ) / (m.factorial : ℝ)) *
    ((-1 / (2 * M)) ^ (2 * m + q)) *
    ∏ i : Fin r, omegaVec r θ i ^ p i

theorem znsRatio_def (r : ℕ) (M : ℝ) (θ : Fin r → ℝ) (p : Fin r → ℤ) (m q : ℕ) :
    znsRatio r M θ p m q =
      (((2 * m).factorial : ℝ) / (m.factorial : ℝ)) *
        ((-1 / (2 * M)) ^ (2 * m + q)) *
        ∏ i : Fin r, omegaVec r θ i ^ p i := by
  rw [znsRatio]

/-- Saddle-point amplitude ratio at fixed mass level (Eq. (4.7) `\ref{zn}`, lines 404–410). -/
noncomputable def saddlePointRatio (r : ℕ) (M₂ Λ f₂₂ : ℝ) (K_T : Fin r → ℝ)
    (p : Fin r → ℤ) (m q : ℕ) : ℝ :=
  (((2 * m).factorial : ℝ) / (m.factorial : ℝ)) *
    ((-1 / (2 * M₂)) ^ (2 * m + q)) *
    ∏ j : Fin r, (K_T j / Real.sqrt (2 * Λ * f₂₂)) ^ p j

theorem saddlePointRatio_def (r : ℕ) (M₂ Λ f₂₂ : ℝ) (K_T : Fin r → ℝ)
    (p : Fin r → ℤ) (m q : ℕ) :
    saddlePointRatio r M₂ Λ f₂₂ K_T p m q =
      (((2 * m).factorial : ℝ) / (m.factorial : ℝ)) *
        ((-1 / (2 * M₂)) ^ (2 * m + q)) *
        ∏ j : Fin r, (K_T j / Real.sqrt (2 * Λ * f₂₂)) ^ p j := by
  rw [saddlePointRatio]

private theorem prod_single_zpow {r : ℕ} (a : Fin r) (f : Fin r → ℝ) (e : ℤ) :
    (∏ i : Fin r, f i ^ (if i = a then e else 0)) = f a ^ e := by
  refine (Finset.prod_eq_single a (fun i _ hia ↦ by simp [hia])
    (fun h ↦ absurd (Finset.mem_univ a) h)).trans ?_
  simp

private theorem prod_pair_zpow {r : ℕ} {a b : Fin r} (hab : b ≠ a) (f : Fin r → ℝ) (ea eb : ℤ) :
    (∏ i : Fin r, f i ^ (if i = a then ea else if i = b then eb else 0)) =
      f a ^ ea * f b ^ eb := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  have ha : f a ^ (if a = a then ea else if a = b then eb else 0) = f a ^ ea := by simp
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ b⟩
  have hrest :
      (∏ i ∈ Finset.univ.erase a, f i ^ (if i = a then ea else if i = b then eb else 0)) =
        f b ^ eb := by
    refine (Finset.prod_eq_single b
      (fun i hi hib ↦ by simp [(Finset.mem_erase.mp hi).1, hib])
      (fun h ↦ absurd hb h)).trans ?_
    simp [hab]
  rw [ha, hrest]

/-- Matching `znsRatio` and `saddlePointRatio` on the two fundamental `m = 1, q = 0` mode families
fixes `K_T j ^ 2 = 2 * Λ * f₂₂ * ω_j^2` and hence `∑ j, K_T j ^ 2 = 2 * Λ * f₂₂`
(Eqs. (4.3) `\ref{100}`, (4.7) `\ref{zn}`, (4.11) `\ref{sk}`). -/
theorem transverse_sq_sum_of_zns_eq_saddleRatio {r : ℕ} (hr : 1 ≤ r)
    {M₂ Λ f₂₂ : ℝ} (hM₂ : 0 < M₂) (hΛ : 0 < Λ) (hf : 0 < f₂₂)
    {θ : Fin r → ℝ} (hθ_last : θ ⟨r - 1, by omega⟩ = 0)
    (hω : ∀ j : Fin r, omegaVec r θ j ≠ 0)
    {K_T : Fin r → ℝ}
    (hmode₁ :
      znsRatio r M₂ θ (fun i ↦ if i = ⟨0, by omega⟩ then -2 else 0) 1 0 =
        saddlePointRatio r M₂ Λ f₂₂ K_T (fun i ↦ if i = ⟨0, by omega⟩ then -2 else 0) 1 0)
    (hmode₂ : ∀ j : Fin r, j ≠ ⟨0, by omega⟩ →
      znsRatio r M₂ θ
          (fun i ↦ if i = ⟨0, by omega⟩ then -3 else if i = j then 1 else 0) 1 0 =
        saddlePointRatio r M₂ Λ f₂₂ K_T
          (fun i ↦ if i = ⟨0, by omega⟩ then -3 else if i = j then 1 else 0) 1 0) :
    (∀ j : Fin r, K_T j ^ 2 = 2 * Λ * f₂₂ * omegaVec r θ j ^ 2) ∧
      ∑ j : Fin r, K_T j ^ 2 = 2 * Λ * f₂₂ := by
  set j₀ : Fin r := ⟨0, by omega⟩
  let pref : ℝ := (((2 * 1).factorial : ℝ) / ((1 : ℕ).factorial : ℝ)) *
    ((-1 / (2 * M₂)) ^ (2 * 1 + 0))
  have hpref : pref ≠ 0 := by
    have hM : M₂ ≠ 0 := ne_of_gt hM₂
    positivity
  have hpos_rad : 0 < 2 * Λ * f₂₂ := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * Λ * f₂₂) := Real.sqrt_pos.mpr hpos_rad
  have hsqrt_ne : Real.sqrt (2 * Λ * f₂₂) ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : Real.sqrt (2 * Λ * f₂₂) ^ 2 = 2 * Λ * f₂₂ :=
    Real.sq_sqrt (le_of_lt hpos_rad)
  have hω₀ : omegaVec r θ j₀ ≠ 0 := hω j₀
  have heq₁ : omegaVec r θ j₀ ^ (-2 : ℤ) =
      (K_T j₀ / Real.sqrt (2 * Λ * f₂₂)) ^ (-2 : ℤ) := by
    have hmode₁' := hmode₁
    rw [znsRatio_def, saddlePointRatio_def,
      prod_single_zpow j₀ (omegaVec r θ) (-2),
      prod_single_zpow j₀ (fun j ↦ K_T j / Real.sqrt (2 * Λ * f₂₂)) (-2)] at hmode₁'
    exact mul_left_cancel₀ hpref hmode₁'
  have hK₀ : K_T j₀ ≠ 0 := by
    intro h0
    have hrhs : (K_T j₀ / Real.sqrt (2 * Λ * f₂₂)) ^ (-2 : ℤ) = 0 := by
      rw [h0, zero_div, zero_zpow (-2) (by decide)]
    rw [hrhs] at heq₁
    exact zpow_ne_zero (-2) hω₀ heq₁
  have hK₀_sq : K_T j₀ ^ 2 = 2 * Λ * f₂₂ * omegaVec r θ j₀ ^ 2 := by
    have heq₁' : (omegaVec r θ j₀ ^ 2)⁻¹ = (2 * Λ * f₂₂) / K_T j₀ ^ 2 := by
      have heq₁_copy := heq₁
      rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
        div_pow, inv_div, hsqrt_sq] at heq₁_copy
      exact heq₁_copy
    have hmul : (omegaVec r θ j₀ ^ 2)⁻¹ * K_T j₀ ^ 2 = 2 * Λ * f₂₂ := by
      rw [heq₁', div_mul_cancel₀ _ (pow_ne_zero 2 hK₀)]
    calc
      K_T j₀ ^ 2 = omegaVec r θ j₀ ^ 2 * ((omegaVec r θ j₀ ^ 2)⁻¹ * K_T j₀ ^ 2) := by
        field_simp
      _ = 2 * Λ * f₂₂ * omegaVec r θ j₀ ^ 2 := by rw [hmul]; ring
  have hsq_all : ∀ j : Fin r, K_T j ^ 2 = 2 * Λ * f₂₂ * omegaVec r θ j ^ 2 := by
    intro j
    by_cases hj : j = j₀
    · rw [hj]
      exact hK₀_sq
    · have heq₂ : omegaVec r θ j₀ ^ (-3 : ℤ) * omegaVec r θ j =
          (K_T j₀ / Real.sqrt (2 * Λ * f₂₂)) ^ (-3 : ℤ) *
            (K_T j / Real.sqrt (2 * Λ * f₂₂)) := by
        have hmode₂' := hmode₂ j hj
        rw [znsRatio_def, saddlePointRatio_def,
          prod_pair_zpow hj (omegaVec r θ) (-3) 1,
          prod_pair_zpow hj (fun i ↦ K_T i / Real.sqrt (2 * Λ * f₂₂)) (-3) 1,
          zpow_one, zpow_one] at hmode₂'
        exact mul_left_cancel₀ hpref hmode₂'
      have hK₀_div_ne : K_T j₀ / Real.sqrt (2 * Λ * f₂₂) ≠ 0 := div_ne_zero hK₀ hsqrt_ne
      have hratio : K_T j / K_T j₀ = omegaVec r θ j / omegaVec r θ j₀ := by
        have hz3_lhs : omegaVec r θ j₀ ^ (-3 : ℤ) =
            omegaVec r θ j₀ ^ (-2 : ℤ) * (omegaVec r θ j₀)⁻¹ := by
          rw [← zpow_neg_one, ← zpow_add₀ hω₀]; rfl
        have hz3_rhs : (K_T j₀ / Real.sqrt (2 * Λ * f₂₂)) ^ (-3 : ℤ) =
            omegaVec r θ j₀ ^ (-2 : ℤ) * (K_T j₀ / Real.sqrt (2 * Λ * f₂₂))⁻¹ := by
          rw [show (-3 : ℤ) = (-2 : ℤ) + -1 from rfl, zpow_add₀ hK₀_div_ne, zpow_neg_one, ← heq₁]
        have hstep : omegaVec r θ j₀ ^ (-2 : ℤ) * (omegaVec r θ j / omegaVec r θ j₀) =
            omegaVec r θ j₀ ^ (-2 : ℤ) * (K_T j / K_T j₀) := by
          rw [hz3_lhs, hz3_rhs] at heq₂
          calc
            omegaVec r θ j₀ ^ (-2 : ℤ) * (omegaVec r θ j / omegaVec r θ j₀)
              = omegaVec r θ j₀ ^ (-2 : ℤ) * (omegaVec r θ j₀)⁻¹ * omegaVec r θ j := by
                  rw [div_eq_mul_inv]; ring
            _ = omegaVec r θ j₀ ^ (-2 : ℤ) * (K_T j₀ / Real.sqrt (2 * Λ * f₂₂))⁻¹ *
                  (K_T j / Real.sqrt (2 * Λ * f₂₂)) := heq₂
            _ = omegaVec r θ j₀ ^ (-2 : ℤ) * (K_T j / K_T j₀) := by
                  rw [inv_div]
                  field_simp
        exact (mul_left_cancel₀ (zpow_ne_zero (-2) hω₀) hstep).symm
      have hKj : K_T j = K_T j₀ * (omegaVec r θ j / omegaVec r θ j₀) := by
        rw [← hratio, mul_div_cancel₀ _ hK₀]
      rw [hKj, mul_pow, div_pow, hK₀_sq]
      field_simp
  refine ⟨hsq_all, ?_⟩
  calc
    ∑ j : Fin r, K_T j ^ 2 = ∑ j : Fin r, 2 * Λ * f₂₂ * omegaVec r θ j ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ hsq_all j
    _ = 2 * Λ * f₂₂ * ∑ j : Fin r, omegaVec r θ j ^ 2 := by rw [← Finset.mul_sum]
    _ = 2 * Λ * f₂₂ := by rw [omegaVec_sq_sum_eq_one hr hθ_last, mul_one]

/-- Transverse polarization basis vector `e^{T_j}` in `(r + 2)`-dimensional Minkowski space,
with time component `0`, longitudinal component `0`, and `1` at `j.succ`
(`DK_identity_fixed__1_.tex`, lines 390–391). -/
noncomputable def transverseBasis (r : ℕ) (j : Fin r) :
    ℝ × EuclideanSpace ℝ (Fin (r + 1)) :=
  (0, (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm (fun a ↦ if a = j.succ then 1 else 0))

theorem transverseBasis_def (r : ℕ) (j : Fin r) :
    transverseBasis r j =
      (0, (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm (fun a ↦ if a = j.succ then 1 else 0)) :=
  by rw [transverseBasis]

/-- Transverse projection `K_2 · e^{T_j} = K_2^{T_j}`
(`DK_identity_fixed__1_.tex`, lines 390–391). -/
theorem lorentzBilinReal_transverseBasis (r : ℕ) (K₂ : ℝ × EuclideanSpace ℝ (Fin (r + 1)))
    (j : Fin r) :
    lorentzBilinReal (EuclideanSpace ℝ (Fin (r + 1))) K₂ (transverseBasis r j) = K₂.2 j.succ := by
  rw [← minkowskiBilin_real_eq_lorentzBilinReal, minkowskiBilin_apply, transverseBasis_def]
  simp only [EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply,
    mul_zero, sub_zero]
  refine (Finset.sum_eq_single j.succ (fun a _ ha ↦ by simp [ha])
    (fun h ↦ absurd (Finset.mem_univ j.succ) h)).trans ?_
  simp

/-- Inner product of `k₂ = (E, E, 0, ..., 0)` with any `K₂` in `ℝ × EuclideanSpace ℝ (Fin (r + 1))`.
-/
theorem lorentzBilinReal_k2_eq (r : ℕ) (E : ℝ) (K₂ : ℝ × EuclideanSpace ℝ (Fin (r + 1))) :
    lorentzBilinReal (EuclideanSpace ℝ (Fin (r + 1)))
      (E, (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm (fun a ↦ if a.val = 0 then E else 0)) K₂ =
      E * (K₂.2 0 - K₂.1) := by
  rw [← minkowskiBilin_real_eq_lorentzBilinReal, minkowskiBilin_apply, Fin.sum_univ_succ]
  simp [EuclideanSpace.equiv]
  ring

/-- Deriving the `K`-identity `K_2 · K_2 + 2 k_2 · ∂_2 K_2 = 0` (Eq. `\ref{KI}`) from the
matching of ZNS and saddle-point amplitude ratios together with the saddle-point equation
`k_2 · K_2 = 0` and `2 Λ f₂₂ = -2 k_2 · ∂_2 K_2`. -/
theorem kIdentity_from_string_ratios {r : ℕ} (hr : 1 ≤ r)
    {E M₂ Λ f₂₂ : ℝ} (hE : E ≠ 0) (hM₂ : 0 < M₂) (hΛ : 0 < Λ) (hf : 0 < f₂₂)
    {θ : Fin r → ℝ} (hθ_last : θ ⟨r - 1, by omega⟩ = 0)
    (hω : ∀ j : Fin r, omegaVec r θ j ≠ 0)
    {K_T : Fin r → ℝ}
    (hmode₁ :
      znsRatio r M₂ θ (fun i ↦ if i = ⟨0, by omega⟩ then -2 else 0) 1 0 =
        saddlePointRatio r M₂ Λ f₂₂ K_T (fun i ↦ if i = ⟨0, by omega⟩ then -2 else 0) 1 0)
    (hmode₂ : ∀ j : Fin r, j ≠ ⟨0, by omega⟩ →
      znsRatio r M₂ θ
          (fun i ↦ if i = ⟨0, by omega⟩ then -3 else if i = j then 1 else 0) 1 0 =
        saddlePointRatio r M₂ Λ f₂₂ K_T
          (fun i ↦ if i = ⟨0, by omega⟩ then -3 else if i = j then 1 else 0) 1 0)
    {K₂ dK₂ : ℝ × EuclideanSpace ℝ (Fin (r + 1))}
    (hKT : ∀ j : Fin r, K₂.2 (Fin.succ j) = K_T j)
    (hspe : lorentzBilinReal (EuclideanSpace ℝ (Fin (r + 1)))
      (E, (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm (fun a ↦ if a.val = 0 then E else 0))
      K₂ = 0)
    (hf₂₂ : 2 * Λ * f₂₂ = -2 * lorentzBilinReal (EuclideanSpace ℝ (Fin (r + 1)))
      (E, (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm (fun a ↦ if a.val = 0 then E else 0))
      dK₂) :
    lorentzBilinReal (EuclideanSpace ℝ (Fin (r + 1))) K₂ K₂ +
      2 * lorentzBilinReal (EuclideanSpace ℝ (Fin (r + 1)))
        (E, (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm (fun a ↦ if a.val = 0 then E else 0))
        dK₂ = 0 := by
  have hsum := (transverse_sq_sum_of_zns_eq_saddleRatio hr hM₂ hΛ hf hθ_last hω
    hmode₁ hmode₂).2
  rw [lorentzBilinReal_k2_eq] at hspe
  have hKlong : K₂.2 0 = K₂.1 := sub_eq_zero.mp ((mul_eq_zero.mp hspe).resolve_left hE)
  have hKK : lorentzBilinReal (EuclideanSpace ℝ (Fin (r + 1))) K₂ K₂ = ∑ j : Fin r, K_T j ^ 2 := by
    rw [← minkowskiBilin_real_eq_lorentzBilinReal, minkowskiBilin_apply, Fin.sum_univ_succ]
    dsimp only
    rw [hKlong]
    have hlong_cancel : K₂.1 * K₂.1 + (∑ j : Fin r, K₂.2 j.succ * K₂.2 j.succ) - K₂.1 * K₂.1 =
        ∑ j : Fin r, K₂.2 j.succ * K₂.2 j.succ := by ring
    rw [hlong_cancel]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    rw [hKT j]
    ring
  rw [hKK, hsum, hf₂₂]
  ring

/-- General-`r` identification of `znsRatio` (Eq. (4.3) `\ref{100}`) and `saddlePointRatio`
(Eq. (4.7) `\ref{zn}`) under Eq. (4.9) `\ref{c1}` (`K_T j = √(2 Λ f₂₂) * ω_j`, lines 425–428).
-/
theorem ratios_eq_of_c1 {r : ℕ} {M₂ Λ f₂₂ : ℝ} (hΛ : 0 < Λ) (hf : 0 < f₂₂)
    {θ : Fin r → ℝ} {K_T : Fin r → ℝ}
    (hc1 : ∀ j : Fin r, K_T j = Real.sqrt (2 * Λ * f₂₂) * omegaVec r θ j)
    {p : Fin r → ℤ} {m q : ℕ} :
    znsRatio r M₂ θ p m q = saddlePointRatio r M₂ Λ f₂₂ K_T p m q := by
  have hpos_rad : 0 < 2 * Λ * f₂₂ := by positivity
  have hsqrt_ne : Real.sqrt (2 * Λ * f₂₂) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos_rad)
  rw [znsRatio_def, saddlePointRatio_def]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hc1 j, mul_div_cancel_left₀ _ hsqrt_ne]

/-- General-`r` sum of transverse squares `∑ j, K_T j ^ 2 = 2 * Λ * f₂₂` from Eq. (4.9) `\ref{c1}`
(cf. Eq. (4.11) `\ref{sk}`). -/
theorem sq_sum_of_c1 {r : ℕ} (hr : 1 ≤ r) {Λ f₂₂ : ℝ} (hΛ : 0 ≤ Λ) (hf : 0 ≤ f₂₂)
    {θ : Fin r → ℝ} (hθ : θ ⟨r - 1, by omega⟩ = 0) {K_T : Fin r → ℝ}
    (hc1 : ∀ j : Fin r, K_T j = Real.sqrt (2 * Λ * f₂₂) * omegaVec r θ j) :
    ∑ j : Fin r, K_T j ^ 2 = 2 * Λ * f₂₂ := by
  have hsqrt_sq : Real.sqrt (2 * Λ * f₂₂) ^ 2 = 2 * Λ * f₂₂ := Real.sq_sqrt (by positivity)
  calc
    ∑ j : Fin r, K_T j ^ 2
      = ∑ j : Fin r, (Real.sqrt (2 * Λ * f₂₂) * omegaVec r θ j) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hc1 j]
    _ = Real.sqrt (2 * Λ * f₂₂) ^ 2 * ∑ j : Fin r, omegaVec r θ j ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
    _ = 2 * Λ * f₂₂ := by rw [hsqrt_sq, omegaVec_sq_sum_eq_one hr hθ, mul_one]

/-- For `n = 6, r = 3`, Eq. (4.9) `\ref{c1}` implies `znsRatio = saddlePointRatio` for any
integer mode `(p, m, q)` (lines 423–428). -/
theorem sixPoint_ratios_eq_of_c1 {M₂ Λ f₂₂ : ℝ} (hΛ : 0 < Λ) (hf : 0 < f₂₂)
    {θ : Fin 3 → ℝ} {K_T : Fin 3 → ℝ}
    (hc1 : ∀ j : Fin 3, K_T j = Real.sqrt (2 * Λ * f₂₂) * omegaVec 3 θ j)
    {p : Fin 3 → ℤ} {m q : ℕ} :
    znsRatio 3 M₂ θ p m q = saddlePointRatio 3 M₂ Λ f₂₂ K_T p m q :=
  ratios_eq_of_c1 hΛ hf hc1

/-- Sum of transverse squares for `n = 6, r = 3` (Eq. (4.11) `\ref{sk}`, lines 444–448). -/
theorem sixPoint_sq_sum_of_c1 {Λ f₂₂ : ℝ} (hΛ : 0 ≤ Λ) (hf : 0 ≤ f₂₂) {θ : Fin 3 → ℝ}
    (hθ₂ : θ 2 = 0) {K_T : Fin 3 → ℝ}
    (hc1 : ∀ j : Fin 3, K_T j = Real.sqrt (2 * Λ * f₂₂) * omegaVec 3 θ j) :
    K_T 0 ^ 2 + K_T 1 ^ 2 + K_T 2 ^ 2 = 2 * Λ * f₂₂ := by
  have h := sq_sum_of_c1 (r := 3) (by omega) hΛ hf hθ₂ hc1
  rw [Fin.sum_univ_three] at h
  linarith

/-- Recovery of `θ₀` as `arctan (√(K_T 1 ^ 2 + K_T 2 ^ 2) / K_T 0)` for `θ₀ ∈ [0, π/2)`
(Eq. (4.10) `\ref{scaling}`, lines 431–436). -/
theorem sixPoint_theta0_arctan_eq {Λ f₂₂ : ℝ} (hΛ : 0 < Λ) (hf : 0 < f₂₂)
    {θ : Fin 3 → ℝ} (hθ₀_nonneg : 0 ≤ θ 0) (hθ₀_lt : θ 0 < Real.pi / 2)
    (hθ₂ : θ 2 = 0) {K_T : Fin 3 → ℝ}
    (hc1 : ∀ j : Fin 3, K_T j = Real.sqrt (2 * Λ * f₂₂) * omegaVec 3 θ j) :
    Real.arctan (Real.sqrt (K_T 1 ^ 2 + K_T 2 ^ 2) / K_T 0) = θ 0 := by
  have hω_vec := omegaVec_three_eq hθ₂
  have hs0_nonneg : 0 ≤ Real.sin (θ 0) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ₀_nonneg (by linarith [Real.pi_pos])
  have hsqrt_pos : 0 < Real.sqrt (2 * Λ * f₂₂) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_ne : Real.sqrt (2 * Λ * f₂₂) ≠ 0 := ne_of_gt hsqrt_pos
  have hK0 : K_T 0 = Real.sqrt (2 * Λ * f₂₂) * Real.cos (θ 0) := by
    rw [hc1 0, hω_vec]; rfl
  have hK1 : K_T 1 = Real.sqrt (2 * Λ * f₂₂) * (Real.sin (θ 0) * Real.cos (θ 1)) := by
    rw [hc1 1, hω_vec]; rfl
  have hK2 : K_T 2 = Real.sqrt (2 * Λ * f₂₂) * (Real.sin (θ 0) * Real.sin (θ 1)) := by
    rw [hc1 2, hω_vec]; rfl
  have hsq : K_T 1 ^ 2 + K_T 2 ^ 2 = (Real.sqrt (2 * Λ * f₂₂) * Real.sin (θ 0)) ^ 2 := by
    rw [hK1, hK2]
    calc
      (Real.sqrt (2 * Λ * f₂₂) * (Real.sin (θ 0) * Real.cos (θ 1))) ^ 2 +
          (Real.sqrt (2 * Λ * f₂₂) * (Real.sin (θ 0) * Real.sin (θ 1))) ^ 2
        = (Real.sqrt (2 * Λ * f₂₂) * Real.sin (θ 0)) ^ 2 *
            (Real.cos (θ 1) ^ 2 + Real.sin (θ 1) ^ 2) := by ring
      _ = (Real.sqrt (2 * Λ * f₂₂) * Real.sin (θ 0)) ^ 2 := by
            rw [Real.cos_sq_add_sin_sq, mul_one]
  have hratio : Real.sqrt (K_T 1 ^ 2 + K_T 2 ^ 2) / K_T 0 = Real.tan (θ 0) := by
    rw [hsq, Real.sqrt_sq (mul_nonneg (le_of_lt hsqrt_pos) hs0_nonneg), hK0,
      Real.tan_eq_sin_div_cos, mul_div_mul_left _ _ hsqrt_ne]
  rw [hratio]
  exact Real.arctan_tan (by linarith [Real.pi_pos]) hθ₀_lt

/-- Recovery of `θ₁` as `arctan (K_T 2 / K_T 1)` for `θ₀ ∈ (0, π/2)` and `θ₁ ∈ (-π/2, π/2)`
(Eq. (4.10) `\ref{scaling}`, lines 431–436). -/
theorem sixPoint_theta1_arctan_eq {Λ f₂₂ : ℝ} (hΛ : 0 < Λ) (hf : 0 < f₂₂)
    {θ : Fin 3 → ℝ} (hθ₀_pos : 0 < θ 0) (hθ₀_lt : θ 0 < Real.pi / 2)
    (hθ₁_gt : -(Real.pi / 2) < θ 1) (hθ₁_lt : θ 1 < Real.pi / 2)
    (hθ₂ : θ 2 = 0) {K_T : Fin 3 → ℝ}
    (hc1 : ∀ j : Fin 3, K_T j = Real.sqrt (2 * Λ * f₂₂) * omegaVec 3 θ j) :
    Real.arctan (K_T 2 / K_T 1) = θ 1 := by
  have hω_vec := omegaVec_three_eq hθ₂
  have hs0_ne : Real.sin (θ 0) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith [Real.pi_pos]))
  have hsqrt_ne : Real.sqrt (2 * Λ * f₂₂) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hK1 : K_T 1 = Real.sqrt (2 * Λ * f₂₂) * (Real.sin (θ 0) * Real.cos (θ 1)) := by
    rw [hc1 1, hω_vec]; rfl
  have hK2 : K_T 2 = Real.sqrt (2 * Λ * f₂₂) * (Real.sin (θ 0) * Real.sin (θ 1)) := by
    rw [hc1 2, hω_vec]; rfl
  have hratio : K_T 2 / K_T 1 = Real.tan (θ 1) := by
    rw [hK1, hK2, Real.tan_eq_sin_div_cos, mul_div_mul_left _ _ hsqrt_ne,
      mul_div_mul_left _ _ hs0_ne]
  rw [hratio]
  exact Real.arctan_tan hθ₁_gt hθ₁_lt

end StringRatiosAndKIdentity

section StringyScalingDimension

/-- Degree of stringy scaling `dim ℳ₁ = (r + 1)(2n - r - 6) / 2` (Eq. (4.12), lines 455–458). -/
def stringyScalingDim (n r : ℕ) : ℕ :=
  (r + 1) * (2 * n - r - 6) / 2

theorem stringyScalingDim_def (n r : ℕ) :
    stringyScalingDim n r = (r + 1) * (2 * n - r - 6) / 2 := by
  rw [stringyScalingDim]

/-- Exact divisibility by `2` of the numerator `(r + 1)(2n - r - 6)` for `r + 3 ≤ n`. -/
theorem two_dvd_stringyScalingNumerator {n r : ℕ} (hn : r + 3 ≤ n) :
    2 ∣ (r + 1) * (2 * n - r - 6) := by
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨(2 * k + 1) * (n - k - 3), ?_⟩
    have hsub : 2 * n - (k + k) - 6 = 2 * (n - k - 3) := by omega
    rw [hsub]
    ring
  · refine ⟨(k + 1) * (2 * n - (2 * k + 1) - 6), ?_⟩
    ring

private theorem sum_Icc_sub_two (r : ℕ) :
    2 * ∑ j ∈ Finset.Icc 3 (r + 2), (j - 2) = r * (r + 1) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have hle : 3 ≤ r + 1 + 2 := by omega
    rw [show r + 1 + 2 = (r + 2) + 1 by omega, Finset.sum_Icc_succ_top hle]
    rw [mul_add, ih]
    have htop : r + 2 + 1 - 2 = r + 1 := by omega
    rw [htop]
    ring

private theorem sum_Icc_min_sub_two {n r : ℕ} (hn : r + 2 ≤ n) :
    2 * ∑ j ∈ Finset.Icc 3 n, min (j - 2) r = r * (r + 1) + 2 * (n - r - 2) * r := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hcongr : (∑ j ∈ Finset.Icc 3 (r + 2), min (j - 2) r) =
        ∑ j ∈ Finset.Icc 3 (r + 2), (j - 2) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := (Finset.mem_Icc.mp hj).2
      exact min_eq_left (by omega)
    rw [hcongr, sum_Icc_sub_two, show r + 2 - r - 2 = 0 by omega]
    ring
  | succ n hn ih =>
    have hle : 3 ≤ n + 1 := by omega
    rw [Finset.sum_Icc_succ_top hle, mul_add, ih]
    have hmin : min (n + 1 - 2) r = r := min_eq_right (by omega)
    have hsub : n + 1 - r - 2 = (n - r - 2) + 1 := by omega
    rw [hmin, hsub]
    ring

/-- Kinematic degree-of-freedom deficit for general `n`-point `1`-tensor HSSA with `r` transverse
directions (`1 ≤ r`, `r + 3 ≤ n`) equals `stringyScalingDim n r` (Eq. (4.12)). -/
theorem kinematic_dof_deficit {n r : ℕ} (hr : 1 ≤ r) (hn : r + 3 ≤ n) :
    (∑ j ∈ Finset.Icc 3 n, min (j - 2) r) + (n - 2) - (r + 2) - (r - 1) =
      stringyScalingDim n r := by
  have hsum := sum_Icc_min_sub_two (show r + 2 ≤ n by omega)
  let S := ∑ j ∈ Finset.Icc 3 n, min (j - 2) r
  change S + (n - 2) - (r + 2) - (r - 1) = stringyScalingDim n r
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 + r + 2 := ⟨n - r - 3, by omega⟩
  subst hk
  have hS : 2 * S = r * (r + 1) + 2 * (k + 1) * r := by
    have hsub : k + 1 + r + 2 - r - 2 = k + 1 := by omega
    rwa [hsub] at hsum
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hsub0 : r' + 1 - 1 = r' := by omega
  have hsub1 : k + 1 + (r' + 1) + 2 - 2 = k + r' + 2 := by omega
  have hsub2 : 2 * (k + 1 + (r' + 1) + 2) - (r' + 1) - 6 = 2 * k + r' + 1 := by omega
  have hS_ge : (r' + 1 + 2) + r' ≤ S + (k + r' + 2) := by nlinarith
  have h_lhs :
      2 * (S + (k + r' + 2) - (r' + 1 + 2) - r') + 2 * (r' + 1 + 2) + 2 * r' =
        2 * S + 2 * (k + r' + 2) := by omega
  have hnum : 2 * (S + (k + r' + 2) - (r' + 1 + 2) - r') =
      (r' + 1 + 1) * (2 * k + r' + 1) := by nlinarith
  rw [stringyScalingDim_def, hsub0, hsub1, hsub2, ← hnum, Nat.mul_div_right _ (by omega)]

/-- Degree of stringy scaling for `4`-point `r = 1` HSSA is `1`. -/
theorem stringyScalingDim_four_one : stringyScalingDim 4 1 = 1 := by
  rw [stringyScalingDim_def]

/-- Degree of stringy scaling for `6`-point `r = 3` HSSA is `6` (lines 438–440). -/
theorem stringyScalingDim_six_three : stringyScalingDim 6 3 = 6 := by
  rw [stringyScalingDim_def]

end StringyScalingDimension

section Section4Completeness

/-- Saddle-point `n`-point `1`-tensor amplitude `𝒯^{({p_i}, 2m, 2q)}`
(Eq. (4.6) `\ref{rat}`, lines 393–401). -/
noncomputable def saddlePointAmplitude (n : ℕ) (N : ℤ) (r : ℕ) (M₂ Λ ftilde f₂₂ K2Norm : ℝ)
    (xtilde : ℕ → ℝ) (K_T : Fin r → ℝ) (p : Fin r → ℤ) (m q : ℕ) : ℝ :=
  2 * Real.sqrt Real.pi * Real.exp (-Λ * ftilde) * |K2Norm| ^ (N - 1) *
    (∏ i ∈ Finset.Icc 3 (n - 2), (xtilde i / xtilde (i + 1)) ^ ((i : ℤ) - 2 - N)) *
    (((2 * m).factorial : ℝ) / (m.factorial : ℝ)) * ((-1 / (2 * M₂)) ^ (2 * m + q)) *
    ∏ j : Fin r, (K_T j / Real.sqrt (2 * Λ * f₂₂)) ^ p j

theorem saddlePointAmplitude_def (n : ℕ) (N : ℤ) (r : ℕ) (M₂ Λ ftilde f₂₂ K2Norm : ℝ)
    (xtilde : ℕ → ℝ) (K_T : Fin r → ℝ) (p : Fin r → ℤ) (m q : ℕ) :
    saddlePointAmplitude n N r M₂ Λ ftilde f₂₂ K2Norm xtilde K_T p m q =
      2 * Real.sqrt Real.pi * Real.exp (-Λ * ftilde) * |K2Norm| ^ (N - 1) *
        (∏ i ∈ Finset.Icc 3 (n - 2), (xtilde i / xtilde (i + 1)) ^ ((i : ℤ) - 2 - N)) *
        (((2 * m).factorial : ℝ) / (m.factorial : ℝ)) * ((-1 / (2 * M₂)) ^ (2 * m + q)) *
        ∏ j : Fin r, (K_T j / Real.sqrt (2 * Λ * f₂₂)) ^ p j := by
  rw [saddlePointAmplitude]

/-- Dividing `saddlePointAmplitude` by the leading amplitude (`p = 0, m = 0, q = 0`) recovers
`saddlePointRatio` (Eqs. (4.6) `\ref{rat}` → (4.7) `\ref{zn}`, lines 393–410). -/
theorem saddlePointAmplitude_div_leading {n : ℕ} {N : ℤ} {r : ℕ} {M₂ Λ ftilde f₂₂ K2Norm : ℝ}
    {xtilde : ℕ → ℝ} {K_T : Fin r → ℝ} {p : Fin r → ℤ} {m q : ℕ} (hK : K2Norm ≠ 0)
    (hx : ∀ i ∈ Finset.Icc 3 (n - 2), xtilde i ≠ 0 ∧ xtilde (i + 1) ≠ 0) :
    saddlePointAmplitude n N r M₂ Λ ftilde f₂₂ K2Norm xtilde K_T p m q /
        saddlePointAmplitude n N r M₂ Λ ftilde f₂₂ K2Norm xtilde K_T 0 0 0 =
      saddlePointRatio r M₂ Λ f₂₂ K_T p m q := by
  let pref : ℝ := 2 * Real.sqrt Real.pi * Real.exp (-Λ * ftilde) * |K2Norm| ^ (N - 1) *
    ∏ i ∈ Finset.Icc 3 (n - 2), (xtilde i / xtilde (i + 1)) ^ ((i : ℤ) - 2 - N)
  have hprod : (∏ i ∈ Finset.Icc 3 (n - 2),
      (xtilde i / xtilde (i + 1)) ^ ((i : ℤ) - 2 - N)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ zpow_ne_zero _ (div_ne_zero (hx i hi).1 (hx i hi).2)
  have hpref : pref ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))) (Real.exp_ne_zero _))
    (zpow_ne_zero _ (abs_ne_zero.mpr hK))) hprod
  have hnum : saddlePointAmplitude n N r M₂ Λ ftilde f₂₂ K2Norm xtilde K_T p m q =
      pref * saddlePointRatio r M₂ Λ f₂₂ K_T p m q := by
    rw [saddlePointAmplitude_def, saddlePointRatio_def]; dsimp only [pref]; ring
  have hden : saddlePointAmplitude n N r M₂ Λ ftilde f₂₂ K2Norm xtilde K_T 0 0 0 = pref := by
    rw [saddlePointAmplitude_def]; dsimp only [pref]; simp
  rw [hnum, hden, mul_div_cancel_left₀ _ hpref]

/-- For `n = 6, r = 3`, combining Eq. (4.11) `\ref{sk}` with `k_2 · K_2 = 0` and
`2 Λ f₂₂ = -2 k_2 · ∂_2 K_2` yields `K_2 · K_2 + 2 k_2 · ∂_2 K_2 = 0` (Eq. `\ref{KI}`). -/
theorem sixPoint_kIdentity_of_c1 {E Λ f₂₂ : ℝ} (hE : E ≠ 0) (hΛ : 0 ≤ Λ) (hf : 0 ≤ f₂₂)
    {θ : Fin 3 → ℝ} (hθ₂ : θ 2 = 0) {K_T : Fin 3 → ℝ}
    (hc1 : ∀ j : Fin 3, K_T j = Real.sqrt (2 * Λ * f₂₂) * omegaVec 3 θ j)
    {K₂ dK₂ : ℝ × EuclideanSpace ℝ (Fin 4)} (hKT : ∀ j : Fin 3, K₂.2 j.succ = K_T j)
    (hspe : lorentzBilinReal (EuclideanSpace ℝ (Fin 4))
      (E, (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun a ↦ if a.val = 0 then E else 0)) K₂ = 0)
    (hf₂₂ : 2 * Λ * f₂₂ = -2 * lorentzBilinReal (EuclideanSpace ℝ (Fin 4))
      (E, (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun a ↦ if a.val = 0 then E else 0)) dK₂) :
    lorentzBilinReal (EuclideanSpace ℝ (Fin 4)) K₂ K₂ +
      2 * lorentzBilinReal (EuclideanSpace ℝ (Fin 4)) (E, (EuclideanSpace.equiv (Fin 4) ℝ).symm
        (fun a ↦ if a.val = 0 then E else 0)) dK₂ = 0 := by
  rw [lorentzBilinReal_k2_eq] at hspe
  have hKlong : K₂.2 0 = K₂.1 := sub_eq_zero.mp ((mul_eq_zero.mp hspe).resolve_left hE)
  have hKK : lorentzBilinReal (EuclideanSpace ℝ (Fin 4)) K₂ K₂ =
      K_T 0 ^ 2 + K_T 1 ^ 2 + K_T 2 ^ 2 := by
    rw [← minkowskiBilin_real_eq_lorentzBilinReal, minkowskiBilin_apply, Fin.sum_univ_succ,
      Fin.sum_univ_three]; dsimp only; rw [hKlong, hKT 0, hKT 1, hKT 2]; ring
  rw [hKK, sixPoint_sq_sum_of_c1 hΛ hf hθ₂ hc1, hf₂₂]; ring

/-- Kinematic normalization scale `Λ = -k_0 · k_1 = 2 E^2` for `hssaMomenta`. -/
theorem hssaMomenta_saddleLambda (r : ℕ) (E : ℝ) {n : ℕ} (hn : 2 ≤ n) (q : Fin n → ℝ)
    (φ : Fin n → ℕ → ℝ) : saddleLambda (lorentzBilinReal (EuclideanSpace ℝ (Fin (r + 1))))
      (hssaMomenta r E q φ) hn = 2 * E ^ 2 := by
  rw [saddleLambda_def, (lorentzBilinReal_isSymm _).eq, hssaMomenta_zero, hssaMomenta_one,
    lorentzBilinReal_k2_eq]; simp [EuclideanSpace.equiv]; ring

/-- Direct gauge-fixed HSSA `K`-identity instantiating `kIdentity_from_string_ratios` on
`gfKVec`, `gfDKVec`, and the second derivative `f₂₂` of `saddlePotentialGF` at `x ⟨1, _⟩`. -/
theorem hssa_gf_kIdentity_from_string_ratios {r n : ℕ} (hr : 1 ≤ r) (hn : 2 < n)
    {E M₂ f₂₂ : ℝ} (hE : 0 < E) (hM₂ : 0 < M₂) (hf₂₂_pos : 0 < f₂₂)
    {q : Fin n → ℝ} {φ : Fin n → ℕ → ℝ} {x : Fin n → ℝ}
    (hx : Set.InjOn x {i : Fin n | i.val < n - 1})
    {θ : Fin r → ℝ} (hθ_last : θ ⟨r - 1, by omega⟩ = 0) (hω : ∀ j : Fin r, omegaVec r θ j ≠ 0)
    (hf₂₂_eq : f₂₂ = deriv (fun t ↦ deriv (fun s ↦ saddlePotentialGF (lorentzBilinReal
      (EuclideanSpace ℝ (Fin (r + 1)))) (hssaMomenta r E q φ) (by omega)
      (Function.update x ⟨1, by omega⟩ s)) t) (x ⟨1, by omega⟩))
    (hmode₁ : znsRatio r M₂ θ (fun i ↦ if i = ⟨0, by omega⟩ then -2 else 0) 1 0 =
      saddlePointRatio r M₂ (saddleLambda (lorentzBilinReal (EuclideanSpace ℝ (Fin (r + 1))))
        (hssaMomenta r E q φ) (by omega)) f₂₂ (fun j ↦ (gfKVec (hssaMomenta r E q φ) x
        ⟨1, by omega⟩).2 j.succ) (fun i ↦ if i = ⟨0, by omega⟩ then -2 else 0) 1 0)
    (hmode₂ : ∀ j : Fin r, j ≠ ⟨0, by omega⟩ → znsRatio r M₂ θ (fun i ↦
        if i = ⟨0, by omega⟩ then -3 else if i = j then 1 else 0) 1 0 = saddlePointRatio r M₂
      (saddleLambda (lorentzBilinReal (EuclideanSpace ℝ (Fin (r + 1)))) (hssaMomenta r E q φ)
        (by omega)) f₂₂ (fun j ↦ (gfKVec (hssaMomenta r E q φ) x ⟨1, by omega⟩).2 j.succ)
      (fun i ↦ if i = ⟨0, by omega⟩ then -3 else if i = j then 1 else 0) 1 0)
    (hcrit : deriv (fun t ↦ saddlePotentialGF (lorentzBilinReal (EuclideanSpace ℝ (Fin (r + 1))))
      (hssaMomenta r E q φ) (by omega) (Function.update x ⟨1, by omega⟩ t))
      (x ⟨1, by omega⟩) = 0) :
    lorentzBilinReal (EuclideanSpace ℝ (Fin (r + 1)))
        (gfKVec (hssaMomenta r E q φ) x ⟨1, by omega⟩)
        (gfKVec (hssaMomenta r E q φ) x ⟨1, by omega⟩) +
      2 * lorentzBilinReal (EuclideanSpace ℝ (Fin (r + 1))) (hssaMomenta r E q φ ⟨1, by omega⟩)
        (gfDKVec (hssaMomenta r E q φ) x ⟨1, by omega⟩) = 0 := by
  let B := lorentzBilinReal (EuclideanSpace ℝ (Fin (r + 1)))
  let k := hssaMomenta r E q φ
  let p : Fin n := ⟨1, by omega⟩
  have hΛ_pos : 0 < saddleLambda B k (by omega) := by
    rw [hssaMomenta_saddleLambda r E (by omega) q φ]; positivity
  have hk1 := hssaMomenta_one r E (by omega) q φ
  have hspe : B (E, (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm
      (fun a ↦ if a.val = 0 then E else 0)) (gfKVec k x p) = 0 := by
    have hd := (hasDerivAt_saddlePotentialGF_coord (lorentzBilinReal_isSymm _) k (by omega) hx
      (p := p) (by dsimp [p]; omega)).deriv
    rw [hcrit, ← gfKVec_eq_sum_Iio (by omega)] at hd; rw [← hk1]
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp hd.symm).resolve_right (ne_of_gt hΛ_pos))
  have hf₂₂ : 2 * saddleLambda B k (by omega) * f₂₂ = -2 * B (E, (EuclideanSpace.equiv
      (Fin (r + 1)) ℝ).symm (fun a ↦ if a.val = 0 then E else 0)) (gfDKVec k x p) := by
    rw [hf₂₂_eq, ← hk1]
    exact two_mul_saddleLambda_mul_second_deriv_saddlePotentialGF (lorentzBilinReal_isSymm _) k
      (by omega) (ne_of_gt hΛ_pos) hx (by dsimp [p]; omega)
  have hid := kIdentity_from_string_ratios hr (ne_of_gt hE) hM₂ hΛ_pos hf₂₂_pos hθ_last hω
    hmode₁ hmode₂ (K₂ := gfKVec k x p) (dK₂ := gfDKVec k x p)
    (fun _ ↦ rfl) hspe hf₂₂
  rwa [← hk1] at hid

private theorem extend_castLE_eq {r : ℕ} (hr : r ≤ 24) (f : Fin (r + 1) → ℝ) (a : Fin 25) :
    Function.extend (Fin.castLE (Nat.add_le_add_right hr 1)) f 0 a =
      if ha : a.val < r + 1 then f ⟨a.val, ha⟩ else 0 := by
  split_ifs with ha
  · exact (Fin.castLE_injective (Nat.add_le_add_right hr 1)).extend_apply f 0 ⟨a.val, ha⟩
  · exact Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ ↦ ha (hi ▸ i.isLt))

/-- Isometric linear embedding of `(r + 2)`-dimensional Minkowski space into `26`-dimensional
Minkowski space (`r ≤ 24`) padding unused spatial directions with `0` (lines 350, 369–384). -/
noncomputable def embedMinkowski (r : ℕ) (hr : r ≤ 24) :
    ℝ × EuclideanSpace ℝ (Fin (r + 1)) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 25) where
  toFun u := (u.1, (EuclideanSpace.equiv (Fin 25) ℝ).symm
    (Function.extend (Fin.castLE (Nat.add_le_add_right hr 1)) (fun i ↦ u.2 i) 0))
  map_add' u v := by
    ext <;> simp [EuclideanSpace.equiv, extend_castLE_eq hr]; split_ifs <;> simp
  map_smul' c u := by ext <;> simp [EuclideanSpace.equiv, extend_castLE_eq hr]

@[simp]
theorem embedMinkowski_fst (r : ℕ) (hr : r ≤ 24) (u : ℝ × EuclideanSpace ℝ (Fin (r + 1))) :
    (embedMinkowski r hr u).1 = u.1 := by simp [embedMinkowski]

@[simp]
theorem embedMinkowski_snd_apply (r : ℕ) (hr : r ≤ 24) (u : ℝ × EuclideanSpace ℝ (Fin (r + 1)))
    (a : Fin 25) : (embedMinkowski r hr u).2 a =
      if ha : a.val < r + 1 then u.2 ⟨a.val, ha⟩ else 0 := by
  simp [embedMinkowski, EuclideanSpace.equiv, extend_castLE_eq hr]

/-- `embedMinkowski` preserves `lorentzBilinReal` into `26`-dimensional Minkowski space. -/
theorem embedMinkowski_lorentzBilinReal (r : ℕ) (hr : r ≤ 24)
    (u v : ℝ × EuclideanSpace ℝ (Fin (r + 1))) :
    lorentzBilinReal (EuclideanSpace ℝ (Fin 25)) (embedMinkowski r hr u) (embedMinkowski r hr v) =
      lorentzBilinReal (EuclideanSpace ℝ (Fin (r + 1))) u v := by
  rw [← minkowskiBilin_real_eq_lorentzBilinReal, ← minkowskiBilin_real_eq_lorentzBilinReal,
    minkowskiBilin_apply, minkowskiBilin_apply, embedMinkowski_fst, embedMinkowski_fst]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin 25 ↦ a.val < r + 1),
    show (∑ a ∈ Finset.univ.filter (fun a : Fin 25 ↦ ¬a.val < r + 1),
      (embedMinkowski r hr u).2 a * (embedMinkowski r hr v).2 a) = 0 from
      Finset.sum_eq_zero fun a ha ↦ by simp [(Finset.mem_filter.mp ha).2], add_zero]
  refine Finset.sum_bij (fun a ha ↦ ⟨a.val, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
    fun a ha ↦ by simp [(Finset.mem_filter.mp ha).2]

/-- Under `φ i (min (i.val - 1) r) = 0`, `embedMinkowski` maps `hssaMomenta r` to
`hssaMomenta 24`. -/
theorem embedMinkowski_hssaMomenta {r : ℕ} (hr : r ≤ 24) (E : ℝ) {n : ℕ} (q : Fin n → ℝ)
    {φ : Fin n → ℕ → ℝ} (hφ : ∀ i : Fin n, 2 ≤ i.val → φ i (min (i.val - 1) r) = 0)
    (i : Fin n) : embedMinkowski r hr (hssaMomenta r E q φ i) = hssaMomenta 24 E q φ i := by
  ext
  · simp [hssaMomenta_def]; split_ifs <;> rfl
  · rename_i a
    rw [embedMinkowski_snd_apply]
    by_cases hi0 : i.val = 0
    · rw [(Fin.ext hi0 : i = ⟨0, lt_of_eq_of_lt hi0.symm i.isLt⟩),
        hssaMomenta_zero, hssaMomenta_zero]
      simp only [EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply]
      split_ifs <;> first | rfl | omega
    · by_cases hi1 : i.val = 1
      · rw [(Fin.ext hi1 : i = ⟨1, lt_of_eq_of_lt hi1.symm i.isLt⟩),
          hssaMomenta_one, hssaMomenta_one]
        simp only [EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply]
        split_ifs <;> first | rfl | omega
      · have hi2 : 2 ≤ i.val := by omega
        rw [hssaMomenta_of_two_le r E q φ hi2, hssaMomenta_of_two_le 24 E q φ hi2]
        simp only [EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply]
        split_ifs with ha
        · rfl
        · have hmem : min (i.val - 1) r ∈ Finset.range a.val :=
            Finset.mem_range.mpr (lt_of_le_of_lt (min_le_right (i.val - 1) r) (by omega))
          have hprod : ∏ σ ∈ Finset.range a.val, Real.sin (φ i σ) = 0 :=
            Finset.prod_eq_zero hmem (by simp [hφ i hi2])
          simp [solidAngle_def, hprod]

end Section4Completeness

end Papers.arxiv_2608_28311
