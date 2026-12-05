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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2609_17742.DiscreteConnection
public import Papers.arxiv_2609_17742.IntegralRepCoboundary
public import Papers.arxiv_2609_17742.QKZFlatness

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import all Papers.arxiv_2609_17742.MultConnection

/-!
# Logarithmic Coordinates, Additive qKZ Integral Representation, and Multiplicative Bethe Vectors

This module formalizes Section 5.5 and the Section 1.1 Bethe eigenvector of Tarasov--Varchenko
(`arXiv:2609.17742v2`):

1. **Logarithmic coordinates (`Sec. 5.5`, eqs. `\eqref{log coo}`--`\eqref{l1}`)**:
   - Exponential coordinate map `logExp u = exp (2 \pi i u)`, step `a = j / k`, period `b = j`,
     root of unity `logRoot j k = exp (2 \pi i j / k)`, and pullbacks `addQkzGL`, `addQkzPhi`,
     `addQkzPsi`, `addQkzWeight`, `addQkzCoboundaryG` on `addQkzDomain` / `addQkzJointDomain`
     (together with the explicit `(γ, Λ, δ)` specialization `q = exp(2πi γ)`,
     `q^{Λ_v} = exp(2πi γ Λ_v)`, `κ = exp(2πi δ)`).
   - **Lemma `\ref{lem int rep}`** (`isAddFlatConnOn_addQkzGL`, `isRankOneAddFlatConnOn_addQkz`,
     `isIntegralRepOn_addQkz`): `b`-periodicity, flatness, and integral representation of the
     additive qKZ connection.
2. **Corollary `\ref{cor 5.6}`**:
   - Instantiation of Theorems `\ref{thm sol0}`--`\ref{thm i sol}`, Corollary `\ref{cor eigen}`,
     and Theorem `\ref{thm ind}` for the `k`-resonant `b`-periodic discrete additive qKZ
     connection.
3. **Multiplicative Bethe vectors and Corollary `\ref{cor m eigen}` (eqs. `\eqref{m bae}`--
   `\eqref{Mon psi}`)**:
   - Explicit Bethe vector `qkzBetheVec` (`I(t^0; z^0)`), explicit multiplicative Bethe ansatz
     equations `SatisfiesExplicitMulBAE`, and monodromy eigenvalue formula `qkzMonodromyEigval`.
   - `qkzBetheVec_eigen` and `qkzBetheVec_eigen_qkzMonodromyGL` for any primitive `k`-th root of
     unity `p` (and `qkzBetheVec_eigen_logRoot` for `p = exp(2πi j / k)`), plus parallel
     transport extension `qkzBetheSection` in `flatSectionOnLattice` over `mulOrbit p z0`
     (`qkzBetheSection_eigen`).
4. **Motivating example (`Sec. 1.1`, `n = 2, r = 1, p = -1`)**:
   - Explicit specialization `qkzBetheVec_n2_r1_neg_one` and `motivatingExample_betheVec_eigen`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2609_17742

public section

open scoped BigOperators

/-! ### Part 1: Exponential Coordinate Map and Roots of Unity -/

section LogCoordinates

/-- Exponential coordinate map `u ↦ exp (2 \pi i u)`. -/
noncomputable def logExp (u : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * u)

theorem logExp_def (u : ℂ) : logExp u = Complex.exp (2 * Real.pi * Complex.I * u) := by rfl

theorem logExp_ne_zero (u : ℂ) : logExp u ≠ 0 :=
  Complex.exp_ne_zero _

@[simp]
theorem logExp_zero : logExp 0 = 1 := by
  simp [logExp]

theorem logExp_add (u v : ℂ) : logExp (u + v) = logExp u * logExp v := by
  rw [logExp_def, logExp_def, logExp_def, mul_add, Complex.exp_add]

theorem logExp_int (m : ℤ) : logExp (m : ℂ) = 1 := by
  rw [logExp_def, mul_comm (2 * (Real.pi : ℂ) * Complex.I) (m : ℂ)]
  exact Complex.exp_int_mul_two_pi_mul_I m

theorem logExp_nat (m : ℕ) : logExp (m : ℂ) = 1 := by
  simpa using logExp_int (m : ℤ)

@[simp]
theorem logExp_add_int (u : ℂ) (m : ℤ) : logExp (u + (m : ℂ)) = logExp u := by
  rw [logExp_add, logExp_int, mul_one]

@[simp]
theorem logExp_add_nat (u : ℂ) (m : ℕ) : logExp (u + (m : ℂ)) = logExp u := by
  rw [logExp_add, logExp_nat, mul_one]

theorem logExp_nat_mul (m : ℕ) (u : ℂ) : logExp ((m : ℂ) * u) = logExp u ^ m := by
  rw [logExp_def, logExp_def, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem logExp_int_mul (m : ℤ) (u : ℂ) : logExp ((m : ℂ) * u) = logExp u ^ m := by
  rw [logExp_def, logExp_def, ← Complex.exp_int_mul]
  congr 1
  ring

theorem logExp_neg (u : ℂ) : logExp (-u) = (logExp u)⁻¹ := by
  rw [logExp_def, logExp_def, mul_neg, Complex.exp_neg]

theorem exists_logExp_eq {w : ℂ} (hw : w ≠ 0) : ∃ u : ℂ, logExp u = w := by
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨Complex.log w / (2 * Real.pi * Complex.I), ?_⟩
  rw [logExp_def, mul_div_cancel₀ _ h2pi, Complex.exp_log hw]

/-- Coordinatewise exponential map `(x_1, \dots, x_m) \mapsto (e^{2\pi i x_1}, \dots)`. -/
noncomputable def logExpVec {m : ℕ} (x : Fin m → ℂ) : Fin m → ℂ :=
  fun i ↦ logExp (x i)

theorem logExpVec_def {m : ℕ} (x : Fin m → ℂ) :
    logExpVec x = fun i ↦ logExp (x i) := by rfl

@[simp]
theorem logExpVec_apply {m : ℕ} (x : Fin m → ℂ) (i : Fin m) :
    logExpVec x i = logExp (x i) := by rfl

theorem logExpVec_addShift {m : ℕ} (x : Fin m → ℂ) (i : Fin m) (c : ℂ) :
    logExpVec (addShift x i c) = mulShift (logExpVec x) i (logExp c) := by
  ext j
  by_cases h : j = i
  · subst h
    simp [logExp_add, mul_comm]
  · simp [h]

theorem logExpVec_addShift_nat {m : ℕ} (x : Fin m → ℂ) (i : Fin m) (j : ℕ) :
    logExpVec (addShift x i (j : ℂ)) = logExpVec x := by
  rw [logExpVec_addShift, logExp_nat, mulShift_one]

theorem logExpVec_addShift_nat_mul {m : ℕ} (x : Fin m → ℂ) (i : Fin m) (d : ℕ) (a : ℂ) :
    logExpVec (addShift x i ((d : ℂ) * a)) = mulShift (logExpVec x) i (logExp a ^ d) := by
  rw [logExpVec_addShift, logExp_nat_mul]

theorem exists_logExpVec_eq {m : ℕ} {z : Fin m → ℂ} (hz : ∀ i, z i ≠ 0) :
    ∃ x : Fin m → ℂ, logExpVec x = z := by
  choose x hx using fun i ↦ exists_logExp_eq (hz i)
  exact ⟨x, funext hx⟩

/-- Root of unity `p = e^{2\pi i j / k}` in logarithmic coordinates (`Sec. 5.5`). -/
noncomputable def logRoot (j k : ℕ) : ℂ :=
  logExp ((j : ℂ) / (k : ℂ))

theorem logRoot_def (j k : ℕ) : logRoot j k = logExp ((j : ℂ) / (k : ℂ)) := by rfl

theorem logRoot_ne_zero (j k : ℕ) : logRoot j k ≠ 0 :=
  logExp_ne_zero _

theorem logRoot_pow_eq_one {j k : ℕ} (hk : k ≠ 0) : logRoot j k ^ k = 1 := by
  rw [logRoot_def, ← logExp_nat_mul]
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [mul_div_cancel₀ _ hkC, logExp_nat]

/-- For `k ≠ 0` and `(j, k) = 1`, `logRoot j k = e^{2\pi i j / k}` is a primitive `k`-th root of
unity. -/
theorem isPrimitiveRoot_logRoot {j k : ℕ} (hk : k ≠ 0) (hjk : Nat.Coprime j k) :
    IsPrimitiveRoot (logRoot j k) k := by
  simpa [logRoot_def, logExp_def] using Complex.isPrimitiveRoot_exp_of_coprime j k hk hjk

/-- Every `k`-th root of unity in `ℂ` (`k ≠ 0`) equals `logRoot j k = e^{2\pi i j / k}` for some
natural number `1 ≤ j ≤ k`. -/
theorem exists_nat_logRoot_eq_of_pow_eq_one {p : ℂ} {k : ℕ} (hk : k ≠ 0) (hp : p ^ k = 1) :
    ∃ j : ℕ, 0 < j ∧ j ≤ k ∧ logRoot j k = p := by
  have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hk] at hp; exact zero_ne_one hp
  have hexp : Complex.exp ((k : ℂ) * Complex.log p) = 1 := by
    rw [Complex.exp_nat_mul, Complex.exp_log hp0, hp]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hlog : Complex.log p = 2 * Real.pi * Complex.I * ((m : ℂ) / (k : ℂ)) := by
    apply mul_left_cancel₀ hkC
    rw [hm]
    field_simp [hkC]
  have hp_eq : logExp ((m : ℂ) / (k : ℂ)) = p := by
    rw [logExp_def, ← hlog, Complex.exp_log hp0]
  have hkpos : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hk)
  let r : ℤ := m % (k : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg m (ne_of_gt hkpos)
  have hr_lt : r < (k : ℤ) := Int.emod_lt_of_pos m hkpos
  have hdiv : (m : ℂ) / (k : ℂ) = (r : ℂ) / (k : ℂ) + ((m / (k : ℤ) : ℤ) : ℂ) := by
    have hq : (m : ℤ) = (k : ℤ) * (m / (k : ℤ)) + r := (Int.mul_ediv_add_emod m (k : ℤ)).symm
    have hqC : (m : ℂ) = (k : ℂ) * ((m / (k : ℤ) : ℤ) : ℂ) + (r : ℂ) := by exact_mod_cast hq
    rw [hqC]
    field_simp [hkC]
    ring
  have hp_r : logExp ((r : ℂ) / (k : ℂ)) = p := by
    rw [← hp_eq, hdiv, logExp_add_int]
  by_cases hr0 : r = 0
  · refine ⟨k, Nat.pos_of_ne_zero hk, le_rfl, ?_⟩
    rw [logRoot_def, div_self hkC, show (1 : ℂ) = ((1 : ℕ) : ℂ) by simp, logExp_nat]
    rw [hr0, Int.cast_zero, zero_div, logExp_zero] at hp_r
    exact hp_r
  · refine ⟨r.toNat, by omega, by omega, ?_⟩
    have hr_cast : ((r.toNat : ℕ) : ℂ) = (r : ℂ) := by
      have : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
      exact_mod_cast this
    rw [logRoot_def, hr_cast, hp_r]

end LogCoordinates

/-! ### Part 2: Additive qKZ Connection and Lemma `\ref{lem int rep}` (Sec. 5.5) -/

section AdditiveQKZ

variable {q : ℂ} {n r : ℕ} {μ : Fin n → ℂ}

/-- Pullback of `qkzDomain` to logarithmic `x`-coordinates. -/
noncomputable def addQkzDomain (q : ℂ) {n : ℕ} (μ : Fin n → ℂ) (j k r : ℕ) : Set (Fin n → ℂ) :=
  logExpVec ⁻¹' qkzDomain q μ (logRoot j k) r

theorem addQkzDomain_def (q : ℂ) {n : ℕ} (μ : Fin n → ℂ) (j k r : ℕ) :
    addQkzDomain q μ j k r = logExpVec ⁻¹' qkzDomain q μ (logRoot j k) r := by rfl

@[simp]
theorem mem_addQkzDomain_iff (q : ℂ) {n : ℕ} (μ : Fin n → ℂ) (j k r : ℕ) (x : Fin n → ℂ) :
    x ∈ addQkzDomain q μ j k r ↔ logExpVec x ∈ qkzDomain q μ (logRoot j k) r := Iff.rfl

/-- Pullback of the joint domain `masterDomain × qkzDomain` to logarithmic `(s, x)`-coordinates. -/
def addQkzJointDomain (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (j k : ℕ) :
    Set ((Fin r → ℂ) × (Fin n → ℂ)) :=
  { sx | (logExpVec sx.1, logExpVec sx.2) ∈ masterDomain q μ (logRoot j k) ∧
    logExpVec sx.2 ∈ qkzDomain q μ (logRoot j k) r }

theorem addQkzJointDomain_def (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (j k : ℕ) :
    addQkzJointDomain q μ j k (r := r) =
      { sx | (logExpVec sx.1, logExpVec sx.2) ∈ masterDomain q μ (logRoot j k) ∧
        logExpVec sx.2 ∈ qkzDomain q μ (logRoot j k) r } := by rfl

@[simp]
theorem mem_addQkzJointDomain_iff (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (j k : ℕ)
    (sx : (Fin r → ℂ) × (Fin n → ℂ)) :
    sx ∈ addQkzJointDomain q μ j k ↔
      (logExpVec sx.1, logExpVec sx.2) ∈ masterDomain q μ (logRoot j k) ∧
        logExpVec sx.2 ∈ qkzDomain q μ (logRoot j k) r := Iff.rfl

/-- Additive qKZ connection `L_m(x) = K_m(e^{2\pi i x})` in `GL(WeightSpace q μ r)`
(eq. `\eqref{qkz log}`). -/
noncomputable def addQkzGL (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) (κ : ℂ) (j k r : ℕ)
    (m : Fin n) (x : Fin n → ℂ) : LinearMap.GeneralLinearGroup ℂ (WeightSpace q μ r) :=
  qkzGL hq hμ κ (logRoot j k) r m (logExpVec x)

theorem addQkzGL_def (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) (κ : ℂ) (j k r : ℕ)
    (m : Fin n) (x : Fin n → ℂ) :
    addQkzGL hq hμ κ j k r m x = qkzGL hq hμ κ (logRoot j k) r m (logExpVec x) := by rfl

/-- Additive master function `\phi_l(s; x) = \Phi_l(e^{2\pi i s}; e^{2\pi i x})`
(eq. `\eqref{l1}`). -/
noncomputable def addQkzPhi (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (κ : ℂ) (j k : ℕ)
    (l : Fin r) (s : Fin r → ℂ) (x : Fin n → ℂ) : ℂ :=
  masterPhi q μ κ (logRoot j k) l (logExpVec s) (logExpVec x)

theorem addQkzPhi_def (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (κ : ℂ) (j k : ℕ)
    (l : Fin r) (s : Fin r → ℂ) (x : Fin n → ℂ) :
    addQkzPhi q μ κ j k l s x =
      masterPhi q μ κ (logRoot j k) l (logExpVec s) (logExpVec x) := by rfl

/-- Additive master function `\psi_m(s; x) = \Psi_m(e^{2\pi i s}; e^{2\pi i x})`
(eq. `\eqref{l1}`). -/
noncomputable def addQkzPsi {n r : ℕ} (μ : Fin n → ℂ) (j k : ℕ)
    (m : Fin n) (s : Fin r → ℂ) (x : Fin n → ℂ) : ℂ :=
  masterPsi μ (logRoot j k) m (logExpVec s) (logExpVec x)

theorem addQkzPsi_def {n r : ℕ} (μ : Fin n → ℂ) (j k : ℕ)
    (m : Fin n) (s : Fin r → ℂ) (x : Fin n → ℂ) :
    addQkzPsi μ j k m s x =
      masterPsi μ (logRoot j k) m (logExpVec s) (logExpVec x) := by rfl

/-- Additive weight function `w(s; x) = W(e^{2\pi i s}; e^{2\pi i x})` (eq. `\eqref{l1}`). -/
noncomputable def addQkzWeight (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ)
    (s : Fin r → ℂ) (x : Fin n → ℂ) : WeightSpace q μ r :=
  weightVec q μ (logExpVec s) (logExpVec x)

theorem addQkzWeight_def (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ)
    (s : Fin r → ℂ) (x : Fin n → ℂ) :
    addQkzWeight q μ s x = weightVec q μ (logExpVec s) (logExpVec x) := by rfl

/-- Additive coboundary vector `g_{l,m}(s; x) = G_{l,m}(e^{2\pi i s}; e^{2\pi i x})`
(eq. `\eqref{l1}`). -/
noncomputable def addQkzCoboundaryG (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) (κ : ℂ) (j k r : ℕ)
    (l : Fin r) (m : Fin n) (s : Fin r → ℂ) (x : Fin n → ℂ) : WeightSpace q μ r :=
  qkzCoboundaryG hq hμ κ (logRoot j k) r l m (logExpVec s) (logExpVec x)

theorem addQkzCoboundaryG_def (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) (κ : ℂ) (j k r : ℕ)
    (l : Fin r) (m : Fin n) (s : Fin r → ℂ) (x : Fin n → ℂ) :
    addQkzCoboundaryG hq hμ κ j k r l m s x =
      qkzCoboundaryG hq hμ κ (logRoot j k) r l m (logExpVec s) (logExpVec x) := by rfl

/-- Explicit exponential-parameter specialization `L_m(x; \gamma, \Lambda, \delta)` of
eq. `\eqref{qkz log}` with `q = e^{2\pi i \gamma}`, `q^{\Lambda_v} = e^{2\pi i \gamma \Lambda_v}`,
`\kappa = e^{2\pi i \delta}`. -/
noncomputable def addQkzLogGL (γ : ℂ) (Λ : Fin n → ℂ) (δ : ℂ) (j k r : ℕ)
    (m : Fin n) (x : Fin n → ℂ) :
    LinearMap.GeneralLinearGroup ℂ (WeightSpace (logExp γ) (fun v ↦ logExp (γ * Λ v)) r) :=
  addQkzGL (logExp_ne_zero γ) (fun v ↦ logExp_ne_zero (γ * Λ v)) (logExp δ) j k r m x

theorem addQkzLogGL_def (γ : ℂ) (Λ : Fin n → ℂ) (δ : ℂ) (j k r : ℕ)
    (m : Fin n) (x : Fin n → ℂ) :
    addQkzLogGL γ Λ δ j k r m x =
      addQkzGL (logExp_ne_zero γ) (fun v ↦ logExp_ne_zero (γ * Λ v)) (logExp δ) j k r m x := by
  rfl

theorem isAddShiftInvariant_addQkzDomain (q : ℂ) (μ : Fin n → ℂ) (j k r : ℕ) :
    IsAddShiftInvariant ((j : ℂ) / (k : ℂ)) (addQkzDomain q μ j k r) := by
  rw [isAddShiftInvariant_iff]
  have hinv := isMulShiftInvariant_qkzDomain (q := q) (μ := μ) (logRoot_ne_zero j k) r
  intro x hx m
  simp only [mem_addQkzDomain_iff, logExpVec_addShift, logExp_neg]
  exact hinv (logExpVec x) hx m

theorem isJointAddShiftInvariant_addQkzJointDomain (q : ℂ) (μ : Fin n → ℂ) (j k r : ℕ) :
    IsJointAddShiftInvariant ((j : ℂ) / (k : ℂ)) (addQkzJointDomain q μ j k (r := r)) := by
  rw [isJointAddShiftInvariant_iff]
  have hM := isJointMulShiftInvariant_masterDomain (q := q) (μ := μ) (r := r) (logRoot_ne_zero j k)
  have hQ := isMulShiftInvariant_qkzDomain (q := q) (μ := μ) (logRoot_ne_zero j k) r
  rintro ⟨s, x⟩ ⟨hmem, hz⟩
  refine ⟨fun l ↦ ⟨⟨?_, hz⟩, ⟨?_, hz⟩⟩, fun m ↦ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · simpa [logExpVec_addShift, logRoot_def] using (hM (logExpVec s, logExpVec x) hmem).1 l |>.1
  · simpa [logExpVec_addShift, logExp_neg, logRoot_def] using
      (hM (logExpVec s, logExpVec x) hmem).1 l |>.2
  · simpa [logExpVec_addShift, logRoot_def] using (hM (logExpVec s, logExpVec x) hmem).2 m |>.1
  · simpa [logExpVec_addShift, logRoot_def] using (hQ (logExpVec x) hz m).1
  · simpa [logExpVec_addShift, logExp_neg, logRoot_def] using
      (hM (logExpVec s, logExpVec x) hmem).2 m |>.2
  · simpa [logExpVec_addShift, logExp_neg, logRoot_def] using (hQ (logExpVec x) hz m).2

/-- The additive qKZ operators `(L_m(x))` form a `j`-periodic discrete flat connection with step
`a = j / k` on `addQkzDomain` (Sec. 5.5, eqs. `\eqref{f qkz}` and `\eqref{p qkz}`). -/
theorem isAddFlatConnOn_addQkzGL (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) {κ : ℂ} (hκ : κ ≠ 0)
    (j k r : ℕ) :
    IsAddFlatConnOn ((j : ℂ) / (k : ℂ)) (j : ℂ) (addQkzDomain q μ j k r)
      (addQkzGL hq hμ κ j k r) where
  flat x hx l m := by
    simp only [addQkzGL_def, logExpVec_addShift]
    exact (isMulFlatConnOn_iff _ _ _).mp
      (isMulFlatConnOn_qkz hq hμ hκ (logRoot_ne_zero j k) r) (logExpVec x) hx l m
  per x _ l m := by
    simp only [addQkzGL_def, logExpVec_addShift_nat]

/-- The additive master functions `(\phi_l, \psi_m)` form a `j`-periodic rank-`1` discrete flat
connection with step `a = j / k` on `addQkzJointDomain` (Sec. 5.5). -/
theorem isRankOneAddFlatConnOn_addQkz (q : ℂ) (μ : Fin n → ℂ) {κ : ℂ} (hκ : κ ≠ 0) (j k r : ℕ) :
    IsRankOneAddFlatConnOn ((j : ℂ) / (k : ℂ)) (j : ℂ) (addQkzJointDomain q μ j k (r := r))
      (addQkzPhi q μ κ j k) (addQkzPsi μ j k) := by
  have hm := isRankOneMulFlatConnOn_master (q := q) (μ := μ) (r := r) hκ (logRoot_ne_zero j k)
  exact
    { phi_ne_zero := fun s x h l ↦ hm.phi_ne_zero _ _ h.1 l
      psi_ne_zero := fun s x h m ↦ hm.psi_ne_zero _ _ h.1 m
      phi_per_s := fun s x _ l i ↦ by simp only [addQkzPhi_def, logExpVec_addShift_nat]
      phi_per_x := fun s x _ l m ↦ by simp only [addQkzPhi_def, logExpVec_addShift_nat]
      psi_per_s := fun s x _ m i ↦ by simp only [addQkzPsi_def, logExpVec_addShift_nat]
      psi_per_x := fun s x _ m i ↦ by simp only [addQkzPsi_def, logExpVec_addShift_nat]
      phi_phi := fun s x h l i ↦ by
        simp only [addQkzPhi_def, logExpVec_addShift]
        exact hm.phi_phi _ _ h.1 l i
      psi_psi := fun s x h m i ↦ by
        simp only [addQkzPsi_def, logExpVec_addShift]
        exact hm.psi_psi _ _ h.1 m i
      psi_phi := fun s x h i m ↦ by
        simp only [addQkzPhi_def, addQkzPsi_def, logExpVec_addShift]
        exact hm.psi_phi _ _ h.1 i m }

/-- **Lemma `\ref{lem int rep}`** (Sec. 5.5, eq. `\eqref{IR 22}`):
the functions `w`, `g_{l,m}`, `\phi_l`, `\psi_m` are `b`-periodic (`b = j`) in `s` and `x` and
define an integral representation of the `k`-resonant `b`-periodic discrete flat additive qKZ
connection `(L_m(x))` with step `a = j / k`. -/
theorem isIntegralRepOn_addQkz (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) {κ : ℂ} (hκ : κ ≠ 0)
    (j k r : ℕ) :
    IsIntegralRepOn ((j : ℂ) / (k : ℂ)) (j : ℂ) (addQkzJointDomain q μ j k (r := r))
      (addQkzGL hq hμ κ j k r) (addQkzPhi q μ κ j k) (addQkzPsi μ j k)
      (addQkzWeight q μ) (addQkzCoboundaryG hq hμ κ j k r) where
  w_per_s s x _ l := by simp only [addQkzWeight_def, logExpVec_addShift_nat]
  w_per_x s x _ m := by simp only [addQkzWeight_def, logExpVec_addShift_nat]
  g_per_s s x _ l i m := by simp only [addQkzCoboundaryG_def, logExpVec_addShift_nat]
  g_per_x s x _ l m i := by simp only [addQkzCoboundaryG_def, logExpVec_addShift_nat]
  eq s x h m := by
    simp only [addQkzPsi_def, addQkzWeight_def, addQkzGL_def, addQkzPhi_def,
      addQkzCoboundaryG_def, logExpVec_addShift]
    rw [qkzGL_coe_of_mem hq hμ hκ (logRoot_ne_zero j k) r m h.2]
    exact qkz_integralRep hq hμ (logRoot_ne_zero j k) m h.1 h.2

/-- Explicit `(\gamma, \Lambda, \delta)` specialization of Lemma `\ref{lem int rep}` for
`addQkzLogGL` (eqs. `\eqref{log coo}`, `\eqref{qkz log}`, `\eqref{IR 22}`). -/
theorem isIntegralRepOn_addQkzLog (γ : ℂ) (Λ : Fin n → ℂ) (δ : ℂ) (j k r : ℕ) :
    IsIntegralRepOn ((j : ℂ) / (k : ℂ)) (j : ℂ)
      (addQkzJointDomain (logExp γ) (fun v ↦ logExp (γ * Λ v)) j k (r := r))
      (addQkzLogGL γ Λ δ j k r)
      (addQkzPhi (logExp γ) (fun v ↦ logExp (γ * Λ v)) (logExp δ) j k)
      (addQkzPsi (fun v ↦ logExp (γ * Λ v)) j k)
      (addQkzWeight (logExp γ) (fun v ↦ logExp (γ * Λ v)))
      (addQkzCoboundaryG (logExp_ne_zero γ) (fun v ↦ logExp_ne_zero (γ * Λ v)) (logExp δ)
        j k r) :=
  isIntegralRepOn_addQkz (logExp_ne_zero γ) (fun v ↦ logExp_ne_zero (γ * Λ v))
    (logExp_ne_zero δ) j k r

/-! #### Bridges Between Additive and Multiplicative Monodromies -/

theorem addMonodromy_addQkzGL_eq_qkzMonodromyGL (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) (κ : ℂ)
    (j k d r : ℕ) (m : Fin n) (x : Fin n → ℂ) :
    addMonodromy ((j : ℂ) / (k : ℂ)) d (addQkzGL hq hμ κ j k r) m x =
      qkzMonodromyGL hq hμ κ (logRoot j k) d r m (logExpVec x) := by
  induction d with
  | zero => rw [addMonodromy_zero, qkzMonodromyGL_zero]
  | succ d ih =>
    rw [addMonodromy_succ, qkzMonodromyGL_succ, ih, addQkzGL_def, logExpVec_addShift_nat_mul]
    rfl

theorem rankOneMonodromyS_addQkzPhi_eq (q : ℂ) (μ : Fin n → ℂ) (κ : ℂ) (j k d : ℕ)
    (l : Fin r) (s : Fin r → ℂ) (x : Fin n → ℂ) :
    rankOneMonodromyS ((j : ℂ) / (k : ℂ)) d (addQkzPhi q μ κ j k) l s x =
      rankOneMulMonodromyT (logRoot j k) d (masterPhi q μ κ (logRoot j k)) l
        (logExpVec s) (logExpVec x) := by
  rw [rankOneMonodromyS_apply, rankOneMulMonodromyT_apply]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [addQkzPhi_def, logExpVec_addShift_nat_mul, logRoot_def]

theorem rankOneMonodromyX_addQkzPsi_eq (μ : Fin n → ℂ) (j k d : ℕ)
    (m : Fin n) (s : Fin r → ℂ) (x : Fin n → ℂ) :
    rankOneMonodromyX ((j : ℂ) / (k : ℂ)) d (addQkzPsi μ j k) m s x =
      rankOneMulMonodromyZ (logRoot j k) d (masterPsi μ (logRoot j k)) m
        (logExpVec s) (logExpVec x) := by
  rw [rankOneMonodromyX_apply, rankOneMulMonodromyZ_apply]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [addQkzPsi_def, logExpVec_addShift_nat_mul, logRoot_def]

theorem satisfiesAddBAE_addQkz_iff (q : ℂ) (μ : Fin n → ℂ) (κ : ℂ) (j k : ℕ)
    (s : Fin r → ℂ) (x : Fin n → ℂ) :
    SatisfiesAddBAE ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) s x ↔
      SatisfiesMulBAE (logRoot j k) k (masterPhi q μ κ (logRoot j k))
        (logExpVec s) (logExpVec x) := by
  simp only [satisfiesAddBAE_iff, satisfiesMulBAE_iff, rankOneMonodromyS_addQkzPhi_eq]

/-! ### Part 3: Corollary `\ref{cor 5.6}` (Additive qKZ Solutions, Eigensections, Independence) -/

private theorem logStep_ne_zero {j k : ℕ} (hj : j ≠ 0) (hk : k ≠ 0) :
    ((j : ℂ) / (k : ℂ)) ≠ 0 :=
  div_ne_zero (Nat.cast_ne_zero.mpr hj) (Nat.cast_ne_zero.mpr hk)

private theorem logPeriod_eq_mul_step (j : ℕ) {k : ℕ} (hk : k ≠ 0) :
    (j : ℂ) = (k : ℂ) * ((j : ℂ) / (k : ℂ)) :=
  (mul_div_cancel₀ (j : ℂ) (Nat.cast_ne_zero.mpr hk)).symm

/-- **Corollary `\ref{cor 5.6}` (Theorem `\ref{thm sol0}` for additive qKZ)**:
difference relation for `integralSection` of the additive qKZ connection with boundary Stokes
terms. -/
theorem addQkz_integralSection_shift (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) {κ : ℂ} (hκ : κ ≠ 0)
    {j k : ℕ} (hj : j ≠ 0) (hk : k ≠ 0) {s0 : Fin r → ℂ} {x0 x1 : Fin n → ℂ}
    (hp0 : (s0, x0) ∈ addQkzJointDomain q μ j k)
    (hx1 : x1 ∈ addOrbit ((j : ℂ) / (k : ℂ)) x0) (m : Fin n) :
    integralSection ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) (addQkzPsi μ j k)
        (addQkzWeight q μ) s0 x0 (addShift x1 m ((j : ℂ) / (k : ℂ))) =
      (addQkzGL hq hμ κ j k r m x1 : Module.End ℂ (WeightSpace q μ r))
          (integralSection ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) (addQkzPsi μ j k)
            (addQkzWeight q μ) s0 x0 x1) +
        ∑ l : Fin r,
          (rankOneMonodromyS ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) l s0 x0 - 1) •
            discreteIntegralFixed ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) (addQkzPsi μ j k)
              s0 x0 l (addQkzCoboundaryG hq hμ κ j k r l m) x1 :=
  integralSection_shift_on
    (isJointAddShiftInvariant_addQkzJointDomain q μ j k r)
    (isRankOneAddFlatConnOn_addQkz q μ hκ j k r)
    (isIntegralRepOn_addQkz hq hμ hκ j k r)
    (logStep_ne_zero hj hk) (logPeriod_eq_mul_step j hk) hp0 hx1 m

/-- **Corollary `\ref{cor 5.6}` (Theorem `\ref{thm i sol0}` for additive qKZ)**:
monodromy action on `integralSection` of the additive qKZ connection with boundary error terms. -/
theorem addQkz_addMonodromy_integralSection (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) {κ : ℂ} (hκ : κ ≠ 0)
    {j k : ℕ} (hj : j ≠ 0) (hk : k ≠ 0) {s0 : Fin r → ℂ} {x0 x1 : Fin n → ℂ}
    (hp0 : (s0, x0) ∈ addQkzJointDomain q μ j k)
    (hx1 : x1 ∈ addOrbit ((j : ℂ) / (k : ℂ)) x0) (m : Fin n) :
    (addMonodromy ((j : ℂ) / (k : ℂ)) k (addQkzGL hq hμ κ j k r) m x1 :
        Module.End ℂ (WeightSpace q μ r))
        (integralSection ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) (addQkzPsi μ j k)
          (addQkzWeight q μ) s0 x0 x1) =
      rankOneMonodromyX ((j : ℂ) / (k : ℂ)) k (addQkzPsi μ j k) m s0 x0 •
          integralSection ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) (addQkzPsi μ j k)
            (addQkzWeight q μ) s0 x0 x1 -
        ∑ l : Fin r,
          (rankOneMonodromyS ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) l s0 x0 - 1) •
            tildeG ((j : ℂ) / (k : ℂ)) k (addQkzGL hq hμ κ j k r)
              (addQkzPhi q μ κ j k) (addQkzPsi μ j k) (addQkzCoboundaryG hq hμ κ j k r)
              s0 x0 l m x1 :=
  addMonodromy_integralSection_on
    (isJointAddShiftInvariant_addQkzJointDomain q μ j k r)
    (isRankOneAddFlatConnOn_addQkz q μ hκ j k r)
    (isIntegralRepOn_addQkz hq hμ hκ j k r)
    (logStep_ne_zero hj hk) (logPeriod_eq_mul_step j hk) hp0 hx1 m

/-- **Corollary `\ref{cor 5.6}` (Theorem `\ref{thm sol}` for additive qKZ)**:
under the Bethe ansatz equations, `integralSection` is a flat section of the additive qKZ
connection over `addOrbit (j / k) x0`. -/
theorem addQkz_integralSection_flat (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) {κ : ℂ} (hκ : κ ≠ 0)
    {j k : ℕ} (hj : j ≠ 0) (hk : k ≠ 0) {s0 : Fin r → ℂ} {x0 : Fin n → ℂ}
    (hp0 : (s0, x0) ∈ addQkzJointDomain q μ j k)
    (hbae : SatisfiesAddBAE ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) s0 x0) :
    IsAddFlatSectionOn ((j : ℂ) / (k : ℂ)) (addOrbit ((j : ℂ) / (k : ℂ)) x0)
      (addQkzGL hq hμ κ j k r)
      (integralSection ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) (addQkzPsi μ j k)
        (addQkzWeight q μ) s0 x0) :=
  integralSection_flat_on
    (isJointAddShiftInvariant_addQkzJointDomain q μ j k r)
    (isRankOneAddFlatConnOn_addQkz q μ hκ j k r)
    (isIntegralRepOn_addQkz hq hμ hκ j k r)
    (logStep_ne_zero hj hk) (logPeriod_eq_mul_step j hk) hp0 hbae

/-- **Corollary `\ref{cor 5.6}` (Theorem `\ref{thm i sol}` for additive qKZ)**:
under the Bethe ansatz equations, `integralSection` is a common eigensection of the additive qKZ
monodromy operators on `addOrbit (j / k) x0`. -/
theorem addQkz_integralSection_eigen (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) {κ : ℂ} (hκ : κ ≠ 0)
    {j k : ℕ} (hj : j ≠ 0) (hk : k ≠ 0) {s0 : Fin r → ℂ} {x0 x1 : Fin n → ℂ}
    (hp0 : (s0, x0) ∈ addQkzJointDomain q μ j k)
    (hx1 : x1 ∈ addOrbit ((j : ℂ) / (k : ℂ)) x0)
    (hbae : SatisfiesAddBAE ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) s0 x0) (m : Fin n) :
    (addMonodromy ((j : ℂ) / (k : ℂ)) k (addQkzGL hq hμ κ j k r) m x1 :
        Module.End ℂ (WeightSpace q μ r))
        (integralSection ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) (addQkzPsi μ j k)
          (addQkzWeight q μ) s0 x0 x1) =
      rankOneMonodromyX ((j : ℂ) / (k : ℂ)) k (addQkzPsi μ j k) m s0 x0 •
        integralSection ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) (addQkzPsi μ j k)
          (addQkzWeight q μ) s0 x0 x1 :=
  integralSection_eigen_on
    (isJointAddShiftInvariant_addQkzJointDomain q μ j k r)
    (isRankOneAddFlatConnOn_addQkz q μ hκ j k r)
    (isIntegralRepOn_addQkz hq hμ hκ j k r)
    (logStep_ne_zero hj hk) (logPeriod_eq_mul_step j hk) hp0 hx1 hbae m

/-- **Corollary `\ref{cor 5.6}` (Corollary `\ref{cor eigen}` for additive qKZ)**:
at the basepoint `x0`, `integralSection ... s0 x0 x0` is a common eigenvector of the additive qKZ
monodromy operators. -/
theorem addQkz_integralSection_eigen_at_base (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) {κ : ℂ} (hκ : κ ≠ 0)
    {j k : ℕ} (hj : j ≠ 0) (hk : k ≠ 0) {s0 : Fin r → ℂ} {x0 : Fin n → ℂ}
    (hp0 : (s0, x0) ∈ addQkzJointDomain q μ j k)
    (hbae : SatisfiesAddBAE ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) s0 x0) (m : Fin n) :
    (addMonodromy ((j : ℂ) / (k : ℂ)) k (addQkzGL hq hμ κ j k r) m x0 :
        Module.End ℂ (WeightSpace q μ r))
        (integralSection ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) (addQkzPsi μ j k)
          (addQkzWeight q μ) s0 x0 x0) =
      rankOneMonodromyX ((j : ℂ) / (k : ℂ)) k (addQkzPsi μ j k) m s0 x0 •
        integralSection ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) (addQkzPsi μ j k)
          (addQkzWeight q μ) s0 x0 x0 :=
  integralSection_eigen_at_base_on
    (isJointAddShiftInvariant_addQkzJointDomain q μ j k r)
    (isRankOneAddFlatConnOn_addQkz q μ hκ j k r)
    (isIntegralRepOn_addQkz hq hμ hκ j k r)
    (logStep_ne_zero hj hk) (logPeriod_eq_mul_step j hk) hp0 hbae m

/-- **Corollary `\ref{cor 5.6}` (Theorem `\ref{thm ind}` for additive qKZ)**:
dependence of the additive qKZ integral section on the basepoint `(s0, x0)` along a joint orbit is
given by scalar parallel transport. -/
theorem addQkz_integralSection_indep {κ : ℂ} (hκ : κ ≠ 0)
    {j k : ℕ} (hj : j ≠ 0) (hk : k ≠ 0) {s0 sBar : Fin r → ℂ} {x0 xBar x1 : Fin n → ℂ}
    (hp0 : (s0, x0) ∈ addQkzJointDomain q μ j k)
    (hBar : (sBar, xBar) ∈ addJointOrbit ((j : ℂ) / (k : ℂ)) s0 x0)
    (hx1 : x1 ∈ addOrbit ((j : ℂ) / (k : ℂ)) x0)
    (hbae : SatisfiesAddBAE ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) s0 x0) :
    integralSection ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) (addQkzPsi μ j k)
        (addQkzWeight q μ) s0 x0 x1 =
      parallelTransport ((j : ℂ) / (k : ℂ)) (addQkzPhi q μ κ j k) (addQkzPsi μ j k)
          (s0, x0) (sBar, xBar) •
        integralSection ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) (addQkzPsi μ j k)
          (addQkzWeight q μ) sBar xBar x1 :=
  integralSection_indep_on
    (isJointAddShiftInvariant_addQkzJointDomain q μ j k r)
    (isRankOneAddFlatConnOn_addQkz q μ hκ j k r)
    (logStep_ne_zero hj hk) (logPeriod_eq_mul_step j hk) hp0 hBar hx1 hbae
    (fun s x _ l ↦ by simp only [addQkzWeight_def, logExpVec_addShift_nat])

end AdditiveQKZ

/-! ### Part 4: Multiplicative Bethe Vector and Corollary `\ref{cor m eigen}` (Sec. 5.5) -/

section MultiplicativeBetheVector

variable {q : ℂ} {n r : ℕ} {μ : Fin n → ℂ}

/-- Explicit multiplicative Bethe ansatz equations (eq. `\eqref{m bae}`, Sec. 5.5). -/
def SatisfiesExplicitMulBAE (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (κ : ℂ) (k : ℕ)
    (t0 : Fin r → ℂ) (z0 : Fin n → ℂ) : Prop :=
  ∀ l : Fin r,
    κ ^ k * (∏ i : Fin n, (1 - μ i ^ k * (t0 l ^ k / z0 i ^ k)) /
        (μ i ^ k - t0 l ^ k / z0 i ^ k)) *
      (∏ j ∈ Finset.univ.erase l,
        (q ^ (2 * k) - t0 l ^ k / t0 j ^ k) / (1 - q ^ (2 * k) * (t0 l ^ k / t0 j ^ k))) = 1

theorem satisfiesExplicitMulBAE_def (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (κ : ℂ) (k : ℕ)
    (t0 : Fin r → ℂ) (z0 : Fin n → ℂ) :
    SatisfiesExplicitMulBAE q μ κ k t0 z0 =
      (∀ l : Fin r,
        κ ^ k * (∏ i : Fin n, (1 - μ i ^ k * (t0 l ^ k / z0 i ^ k)) /
            (μ i ^ k - t0 l ^ k / z0 i ^ k)) *
          (∏ j ∈ Finset.univ.erase l,
            (q ^ (2 * k) - t0 l ^ k / t0 j ^ k) /
              (1 - q ^ (2 * k) * (t0 l ^ k / t0 j ^ k))) = 1) := by rfl

@[simp]
theorem satisfiesExplicitMulBAE_iff (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (κ : ℂ) (k : ℕ)
    (t0 : Fin r → ℂ) (z0 : Fin n → ℂ) :
    SatisfiesExplicitMulBAE q μ κ k t0 z0 ↔
      ∀ l : Fin r,
        κ ^ k * (∏ i : Fin n, (1 - μ i ^ k * (t0 l ^ k / z0 i ^ k)) /
            (μ i ^ k - t0 l ^ k / z0 i ^ k)) *
          (∏ j ∈ Finset.univ.erase l,
            (q ^ (2 * k) - t0 l ^ k / t0 j ^ k) /
              (1 - q ^ (2 * k) * (t0 l ^ k / t0 j ^ k))) = 1 := Iff.rfl

/-- Explicit multiplicative Bethe vector `I(t^0; z^0)` in `WeightSpace q μ r`
(eq. `\eqref{mx0}`, Sec. 5.5). -/
noncomputable def qkzBetheVec (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (κ p : ℂ) (k : ℕ)
    (t0 : Fin r → ℂ) (z0 : Fin n → ℂ) : WeightSpace q μ r :=
  ∑ j : Fin r → Fin k,
    (∏ i : Fin r, ∏ d ∈ Finset.range (j i).1,
      masterPhi q μ κ p i
        (fun u ↦ if u < i then p ^ (j u).1 * t0 u
          else if u = i then p ^ d * t0 u else t0 u) z0) •
      weightVec q μ (fun u ↦ p ^ (j u).1 * t0 u) z0

theorem qkzBetheVec_def (q : ℂ) {n r : ℕ} (μ : Fin n → ℂ) (κ p : ℂ) (k : ℕ)
    (t0 : Fin r → ℂ) (z0 : Fin n → ℂ) :
    qkzBetheVec q μ κ p k t0 z0 =
      ∑ j : Fin r → Fin k,
        (∏ i : Fin r, ∏ d ∈ Finset.range (j i).1,
          masterPhi q μ κ p i
            (fun u ↦ if u < i then p ^ (j u).1 * t0 u
              else if u = i then p ^ d * t0 u else t0 u) z0) •
          weightVec q μ (fun u ↦ p ^ (j u).1 * t0 u) z0 := by rfl

/-- Explicit monodromy eigenvalue `\tilde\Psi_m(t^0; z^0)` of eq. `\eqref{Mon psi}`. -/
noncomputable def qkzMonodromyEigval {n r : ℕ} (μ : Fin n → ℂ) (k : ℕ) (m : Fin n)
    (t0 : Fin r → ℂ) (z0 : Fin n → ℂ) : ℂ :=
  ∏ j : Fin r, (μ m ^ k - (t0 j / z0 m) ^ k) / (1 - μ m ^ k * (t0 j / z0 m) ^ k)

theorem qkzMonodromyEigval_def {n r : ℕ} (μ : Fin n → ℂ) (k : ℕ) (m : Fin n)
    (t0 : Fin r → ℂ) (z0 : Fin n → ℂ) :
    qkzMonodromyEigval μ k m t0 z0 =
      ∏ j : Fin r, (μ m ^ k - (t0 j / z0 m) ^ k) / (1 - μ m ^ k * (t0 j / z0 m) ^ k) := by rfl

theorem rankOneMulMonodromyZ_masterPsi_eq_eigval {n r : ℕ} {μ : Fin n → ℂ} {p : ℂ} {k : ℕ}
    (hp : IsPrimitiveRoot p k) (hk : k ≠ 0) (m : Fin n) (t0 : Fin r → ℂ) (z0 : Fin n → ℂ) :
    rankOneMulMonodromyZ p k (masterPsi μ p) m t0 z0 = qkzMonodromyEigval μ k m t0 z0 := by
  rw [masterMonodromyPsi_eq hp hk m t0 z0, qkzMonodromyEigval_def]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [div_pow]

theorem satisfiesMulBAE_masterPhi_iff_explicit {q : ℂ} {n r : ℕ} {μ : Fin n → ℂ} {κ p : ℂ} {k : ℕ}
    (hp : IsPrimitiveRoot p k) (hk : k ≠ 0) {t0 : Fin r → ℂ} {z0 : Fin n → ℂ}
    (htz : (t0, z0) ∈ masterDomain q μ p) :
    SatisfiesMulBAE p k (masterPhi q μ κ p) t0 z0 ↔
      SatisfiesExplicitMulBAE q μ κ k t0 z0 := by
  simp only [satisfiesMulBAE_iff, satisfiesExplicitMulBAE_iff]
  exact forall_congr' fun l ↦ by rw [masterMonodromyPhi_eq_of_mem hp hk l htz]

/-- At the basepoint `x0`, the additive qKZ `integralSection` equals `qkzBetheVec` at
`(logExpVec s0, logExpVec x0)`. -/
theorem addQkz_integralSection_base_eq_qkzBetheVec (q : ℂ) (μ : Fin n → ℂ) (κ : ℂ)
    {j k : ℕ} (hj : j ≠ 0) (hk : k ≠ 0) (s0 : Fin r → ℂ) (x0 : Fin n → ℂ) :
    integralSection ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) (addQkzPsi μ j k)
        (addQkzWeight q μ) s0 x0 x0 =
      qkzBetheVec q μ κ (logRoot j k) k (logExpVec s0) (logExpVec x0) := by
  rw [integralSection_base_eq_prod (logStep_ne_zero hj hk), qkzBetheVec_def]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hwt : addQkzWeight q μ (fun i ↦ s0 i + ((idx i : ℕ) : ℂ) * ((j : ℂ) / (k : ℂ))) x0 =
      weightVec q μ (fun u ↦ logRoot j k ^ (idx u).1 * logExpVec s0 u) (logExpVec x0) := by
    rw [addQkzWeight_def]
    congr 1
    ext u
    rw [logExpVec_apply, logExp_add, logExp_nat_mul, logRoot_def, mul_comm]
    rfl
  rw [hwt]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun d _ ↦ ?_
  rw [addQkzPhi_def]
  congr 1
  ext u
  by_cases hlt : u < i
  · have hlt' : (u : ℕ) < (i : ℕ) := hlt
    simp only [hlt, hlt', ↓reduceIte, logExpVec_apply]
    rw [logExp_add, logExp_nat_mul, logRoot_def, mul_comm]
  · have hlt' : ¬ ((u : ℕ) < (i : ℕ)) := hlt
    by_cases heq : u = i
    · subst heq
      simp only [hlt, hlt', ↓reduceIte, logExpVec_apply]
      rw [logExp_add, logExp_nat_mul, logRoot_def, mul_comm]
    · simp only [hlt, hlt', heq, ↓reduceIte, logExpVec_apply]

/-- **Corollary `\ref{cor m eigen}`** (`GL`-valued form, general primitive `k`-th root `p`):
if `(t^0, z^0)` lies in `masterDomain × qkzDomain` and solves the explicit multiplicative Bethe
ansatz equations `\eqref{m bae}`, then `I(t^0; z^0)` is an eigenvector of `\tilde K_m(z^0)` with
eigenvalue `\tilde\Psi_m(t^0; z^0)` (eq. `\eqref{Mon psi}`). -/
theorem qkzBetheVec_eigen_qkzMonodromyGL (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) {κ p : ℂ}
    (hκ : κ ≠ 0) {k : ℕ} (hp : IsPrimitiveRoot p k) (hk : k ≠ 0)
    {t0 : Fin r → ℂ} {z0 : Fin n → ℂ}
    (htz : (t0, z0) ∈ masterDomain q μ p) (hz : z0 ∈ qkzDomain q μ p r)
    (hbae : SatisfiesExplicitMulBAE q μ κ k t0 z0) (m : Fin n) :
    (qkzMonodromyGL hq hμ κ p k r m z0 : Module.End ℂ (WeightSpace q μ r))
        (qkzBetheVec q μ κ p k t0 z0) =
      qkzMonodromyEigval μ k m t0 z0 • qkzBetheVec q μ κ p k t0 z0 := by
  obtain ⟨j, hjpos, _, rfl⟩ := exists_nat_logRoot_eq_of_pow_eq_one hk hp.pow_eq_one
  have hj : j ≠ 0 := hjpos.ne'
  obtain ⟨s0, hs0⟩ := exists_logExpVec_eq htz.1
  obtain ⟨x0, hx0⟩ := exists_logExpVec_eq htz.2.1
  have hp0 : (s0, x0) ∈ addQkzJointDomain q μ j k := by
    rw [mem_addQkzJointDomain_iff, hs0, hx0]
    exact ⟨htz, hz⟩
  have hbae_add : SatisfiesAddBAE ((j : ℂ) / (k : ℂ)) k (addQkzPhi q μ κ j k) s0 x0 := by
    rw [satisfiesAddBAE_addQkz_iff, hs0, hx0, satisfiesMulBAE_masterPhi_iff_explicit hp hk htz]
    exact hbae
  have heig := addQkz_integralSection_eigen_at_base hq hμ hκ hj hk hp0 hbae_add m
  rw [addMonodromy_addQkzGL_eq_qkzMonodromyGL, addQkz_integralSection_base_eq_qkzBetheVec q μ κ
      hj hk, rankOneMonodromyX_addQkzPsi_eq, hs0, hx0,
    rankOneMulMonodromyZ_masterPsi_eq_eigval hp hk] at heig
  exact heig

/-- **Corollary `\ref{cor m eigen}`** (endomorphism form, general primitive `k`-th root `p`):
if `(t^0, z^0)` lies in `masterDomain × qkzDomain` and solves eq. `\eqref{m bae}`, then
`qkzMonodromyOp ... m z0 (qkzBetheVec ... t0 z0) = qkzMonodromyEigval ... • qkzBetheVec ...`. -/
theorem qkzBetheVec_eigen (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) {κ p : ℂ}
    (hκ : κ ≠ 0) {k : ℕ} (hp : IsPrimitiveRoot p k) (hk : k ≠ 0)
    {t0 : Fin r → ℂ} {z0 : Fin n → ℂ}
    (htz : (t0, z0) ∈ masterDomain q μ p) (hz : z0 ∈ qkzDomain q μ p r)
    (hbae : SatisfiesExplicitMulBAE q μ κ k t0 z0) (m : Fin n) :
    qkzMonodromyOp hq hμ κ p k r m z0 (qkzBetheVec q μ κ p k t0 z0) =
      qkzMonodromyEigval μ k m t0 z0 • qkzBetheVec q μ κ p k t0 z0 := by
  rw [← qkzMonodromyGL_coe_of_mem hq hμ hκ (hp.ne_zero hk) k r m hz]
  exact qkzBetheVec_eigen_qkzMonodromyGL hq hμ hκ hp hk htz hz hbae m

/-- **Corollary `\ref{cor m eigen}`** specialized to `p = e^{2\pi i j / k}` with `(j, k) = 1`
(L1953--1982). -/
theorem qkzBetheVec_eigen_logRoot (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) {κ : ℂ} (hκ : κ ≠ 0)
    {j k : ℕ} (hk : k ≠ 0) (hjk : Nat.Coprime j k)
    {t0 : Fin r → ℂ} {z0 : Fin n → ℂ}
    (htz : (t0, z0) ∈ masterDomain q μ (logRoot j k))
    (hz : z0 ∈ qkzDomain q μ (logRoot j k) r)
    (hbae : SatisfiesExplicitMulBAE q μ κ k t0 z0) (m : Fin n) :
    qkzMonodromyOp hq hμ κ (logRoot j k) k r m z0 (qkzBetheVec q μ κ (logRoot j k) k t0 z0) =
      qkzMonodromyEigval μ k m t0 z0 • qkzBetheVec q μ κ (logRoot j k) k t0 z0 :=
  qkzBetheVec_eigen hq hμ hκ (isPrimitiveRoot_logRoot hk hjk) hk htz hz hbae m

/-- Parallel transport extension of `qkzBetheVec q μ κ p k t0 z0` to a multi-valued flat section
in `\Gamma(\mathcal{O}_{z^0}) = flatSectionOnLattice p (qkzGL ...) z0` (Corollary
`\ref{cor m eigen}`, L1984--1987). -/
noncomputable def qkzBetheSection (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) {κ p : ℂ}
    (hκ : κ ≠ 0) (hp0 : p ≠ 0) (k : ℕ) (t0 : Fin r → ℂ) {z0 : Fin n → ℂ}
    (hz : z0 ∈ qkzDomain q μ p r) :
    flatSectionOnLattice p (qkzGL hq hμ κ p r) z0 :=
  (qkzFlatSectionEquiv hq hμ hκ hp0 r hz).symm (qkzBetheVec q μ κ p k t0 z0)

theorem qkzBetheSection_def (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) {κ p : ℂ}
    (hκ : κ ≠ 0) (hp0 : p ≠ 0) (k : ℕ) (t0 : Fin r → ℂ) {z0 : Fin n → ℂ}
    (hz : z0 ∈ qkzDomain q μ p r) :
    qkzBetheSection hq hμ hκ hp0 k t0 hz =
      (qkzFlatSectionEquiv hq hμ hκ hp0 r hz).symm (qkzBetheVec q μ κ p k t0 z0) := by rfl

/-- At the basepoint `0 ∈ ℤ^n`, `qkzBetheSection` evaluates to `qkzBetheVec`. -/
@[simp]
theorem qkzBetheSection_zero (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) {κ p : ℂ}
    (hκ : κ ≠ 0) (hp0 : p ≠ 0) (k : ℕ) (t0 : Fin r → ℂ) {z0 : Fin n → ℂ}
    (hz : z0 ∈ qkzDomain q μ p r) :
    (qkzBetheSection hq hμ hκ hp0 k t0 hz).1 0 = qkzBetheVec q μ κ p k t0 z0 := by
  rw [← qkzFlatSectionEquiv_apply hq hμ hκ hp0 r hz, qkzBetheSection_def]
  exact (qkzFlatSectionEquiv hq hμ hκ hp0 r hz).apply_symm_apply (qkzBetheVec q μ κ p k t0 z0)

/-- **Corollary `\ref{cor m eigen}`** (parallel transport over `\mathcal{O}_{z^0}`, L1984--1987):
the parallel-transport extension `qkzBetheSection` in `\Gamma(\mathcal{O}_{z^0})` is a common
eigenvector of the lattice monodromy operators `qkzFlatSectionMonodromy` with eigenvalues
`qkzMonodromyEigval`. -/
theorem qkzBetheSection_eigen (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) {κ p : ℂ}
    (hκ : κ ≠ 0) {k : ℕ} (hp : IsPrimitiveRoot p k) (hk : k ≠ 0)
    {t0 : Fin r → ℂ} {z0 : Fin n → ℂ}
    (htz : (t0, z0) ∈ masterDomain q μ p) (hz : z0 ∈ qkzDomain q μ p r)
    (hbae : SatisfiesExplicitMulBAE q μ κ k t0 z0) (m : Fin n) :
    qkzFlatSectionMonodromy hq hμ hκ (hp.ne_zero hk) hp.pow_eq_one r hz m
        (qkzBetheSection hq hμ hκ (hp.ne_zero hk) k t0 hz) =
      qkzMonodromyEigval μ k m t0 z0 •
        qkzBetheSection hq hμ hκ (hp.ne_zero hk) k t0 hz := by
  apply (qkzFlatSectionEquiv hq hμ hκ (hp.ne_zero hk) r hz).injective
  rw [qkzFlatSectionEquiv_monodromy_apply, map_smul, qkzFlatSectionEquiv_apply,
    qkzBetheSection_zero]
  exact qkzBetheVec_eigen hq hμ hκ hp hk htz hz hbae m

/-- Pointwise orbit form of `qkzBetheSection_eigen`: at every lattice point `u : Fin n → ℤ`
(with `z(u) = (p^{u_i} z_i^0) ∈ mulOrbit p z0`), the transported Bethe vector is an eigenvector of
`qkzMonodromyGL ... m (z(u))` with eigenvalue `qkzMonodromyEigval μ k m t0 z0`. -/
theorem qkzBetheSection_eigen_at (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) {κ p : ℂ}
    (hκ : κ ≠ 0) {k : ℕ} (hp : IsPrimitiveRoot p k) (hk : k ≠ 0)
    {t0 : Fin r → ℂ} {z0 : Fin n → ℂ}
    (htz : (t0, z0) ∈ masterDomain q μ p) (hz : z0 ∈ qkzDomain q μ p r)
    (hbae : SatisfiesExplicitMulBAE q μ κ k t0 z0) (m : Fin n) (u : Fin n → ℤ) :
    (qkzMonodromyGL hq hμ κ p k r m (fun i ↦ p ^ u i * z0 i) :
        Module.End ℂ (WeightSpace q μ r))
        ((qkzBetheSection hq hμ hκ (hp.ne_zero hk) k t0 hz).1 u) =
      qkzMonodromyEigval μ k m t0 z0 •
        (qkzBetheSection hq hμ hκ (hp.ne_zero hk) k t0 hz).1 u := by
  have h := congrFun (congrArg Subtype.val
    (qkzBetheSection_eigen hq hμ hκ hp hk htz hz hbae m)) u
  rw [qkzFlatSectionMonodromy_def] at h
  rw [qkzMonodromyGL_def]
  exact h

/-- Pointwise `qkzMonodromyOp` orbit form of `qkzBetheSection_eigen`. -/
theorem qkzBetheSection_eigen_op_at (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) {κ p : ℂ}
    (hκ : κ ≠ 0) {k : ℕ} (hp : IsPrimitiveRoot p k) (hk : k ≠ 0)
    {t0 : Fin r → ℂ} {z0 : Fin n → ℂ}
    (htz : (t0, z0) ∈ masterDomain q μ p) (hz : z0 ∈ qkzDomain q μ p r)
    (hbae : SatisfiesExplicitMulBAE q μ κ k t0 z0) (m : Fin n) (u : Fin n → ℤ) :
    qkzMonodromyOp hq hμ κ p k r m (fun i ↦ p ^ u i * z0 i)
        ((qkzBetheSection hq hμ hκ (hp.ne_zero hk) k t0 hz).1 u) =
      qkzMonodromyEigval μ k m t0 z0 •
        (qkzBetheSection hq hμ hκ (hp.ne_zero hk) k t0 hz).1 u := by
  have hzu : (fun i ↦ p ^ u i * z0 i) ∈ qkzDomain q μ p r :=
    mulOrbit_subset (hp.ne_zero hk) (isMulShiftInvariant_qkzDomain (hp.ne_zero hk) r) hz
      ((mem_mulOrbit_iff p z0 _).mpr ⟨u, rfl⟩)
  rw [← qkzMonodromyGL_coe_of_mem hq hμ hκ (hp.ne_zero hk) k r m hzu]
  exact qkzBetheSection_eigen_at hq hμ hκ hp hk htz hz hbae m u

end MultiplicativeBetheVector

/-! ### Part 5: Section 1.1 Motivating Example (`n = 2`, `r = 1`, `p = -1`) -/

section MotivatingExampleBethe

/-- Explicit `n = 2, r = 1, p = -1` expansion of `qkzBetheVec` (`I(t^0; z_1^0, z_2^0) =
W(t^0; z_1^0, z_2^0) + \Phi(t^0; z_1^0, z_2^0; -1) W(-t^0; z_1^0, z_2^0)`,
Sec. 1.1, L488--489). -/
theorem qkzBetheVec_n2_r1_neg_one (q μ₁ μ₂ κ t₀ z₁ z₂ : ℂ) :
    qkzBetheVec q ![μ₁, μ₂] κ (-1) 2 ![t₀] ![z₁, z₂] =
      weightVec q ![μ₁, μ₂] ![t₀] ![z₁, z₂] +
        masterPhi q ![μ₁, μ₂] κ (-1) 0 ![t₀] ![z₁, z₂] •
          weightVec q ![μ₁, μ₂] ![-t₀] ![z₁, z₂] := by
  rw [qkzBetheVec_def]
  have hsum :
      (∑ j : Fin 1 → Fin 2,
          (∏ i : Fin 1, ∏ d ∈ Finset.range (j i).1,
            masterPhi q ![μ₁, μ₂] κ (-1) i
              (fun u ↦ if u < i then (-1 : ℂ) ^ (j u).1 * ![t₀] u
                else if u = i then (-1 : ℂ) ^ d * ![t₀] u else ![t₀] u) ![z₁, z₂]) •
            weightVec q ![μ₁, μ₂] (fun u ↦ (-1 : ℂ) ^ (j u).1 * ![t₀] u) ![z₁, z₂]) =
        ∑ c : Fin 2,
          (∏ d ∈ Finset.range c.1,
            masterPhi q ![μ₁, μ₂] κ (-1) 0 (fun _ : Fin 1 ↦ (-1 : ℂ) ^ d * t₀) ![z₁, z₂]) •
            weightVec q ![μ₁, μ₂] (fun _ : Fin 1 ↦ (-1 : ℂ) ^ c.1 * t₀) ![z₁, z₂] := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun j ↦ ?_
    simp only [Equiv.funUnique_apply, Fin.prod_univ_one]
    have hfun1 : (fun u : Fin 1 ↦ (-1 : ℂ) ^ (j u).1 * ![t₀] u) =
        fun _ : Fin 1 ↦ (-1 : ℂ) ^ (j 0).1 * t₀ := by
      ext u; fin_cases u; simp
    rw [hfun1]
    congr 1
  rw [hsum, Fin.sum_univ_two]
  have hf0 : (fun _ : Fin 1 ↦ t₀) = ![t₀] := by ext u; fin_cases u; simp
  have hf1 : (fun _ : Fin 1 ↦ -t₀) = ![-t₀] := by ext u; fin_cases u; simp
  simp [hf0, hf1]

/-- **Motivating Example (Sec. 1.1, L480--496)**:
for `n = 2, r = 1, p = -1`, whenever `(t^0; z_1^0, z_2^0)` lies in `masterDomain × qkzDomain` and
solves the `n = 2` Bethe ansatz equation (L483--484), the vector
`W(t^0; z_1^0, z_2^0) + \Phi(t^0; z_1^0, z_2^0; -1) \cdot W(-t^0; z_1^0, z_2^0)` is an
eigenvector of `\tilde K_m(z_1^0, z_2^0; -1)` (`m = 0, 1`) with eigenvalue
`(\mu_m^2 - (t^0 / z_m^0)^2) / (1 - \mu_m^2 (t^0 / z_m^0)^2)`. -/
theorem motivatingExample_betheVec_eigen {q μ₁ μ₂ κ t₀ z₁ z₂ : ℂ}
    (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (hκ : κ ≠ 0)
    (htz : (![t₀], ![z₁, z₂]) ∈ masterDomain q ![μ₁, μ₂] (-1))
    (hz : ![z₁, z₂] ∈ qkzDomain q ![μ₁, μ₂] (-1) 1)
    (hbae : κ ^ 2 * ((1 - μ₁ ^ 2 * (t₀ ^ 2 / z₁ ^ 2)) * (1 - μ₂ ^ 2 * (t₀ ^ 2 / z₂ ^ 2))) /
        ((μ₁ ^ 2 - t₀ ^ 2 / z₁ ^ 2) * (μ₂ ^ 2 - t₀ ^ 2 / z₂ ^ 2)) = 1)
    (m : Fin 2) :
    let hμ : ∀ j : Fin 2, ![μ₁, μ₂] j ≠ 0 := fun j ↦ by fin_cases j <;> assumption
    let v := weightVec q ![μ₁, μ₂] ![t₀] ![z₁, z₂] +
      masterPhi q ![μ₁, μ₂] κ (-1) 0 ![t₀] ![z₁, z₂] • weightVec q ![μ₁, μ₂] ![-t₀] ![z₁, z₂]
    qkzMonodromyOp hq hμ κ (-1) 2 1 m ![z₁, z₂] v =
      ((![μ₁, μ₂] m ^ 2 - (t₀ / ![z₁, z₂] m) ^ 2) /
        (1 - ![μ₁, μ₂] m ^ 2 * (t₀ / ![z₁, z₂] m) ^ 2)) • v := by
  intro hμ v
  have hbae' : SatisfiesExplicitMulBAE q ![μ₁, μ₂] κ 2 ![t₀] ![z₁, z₂] := by
    intro l
    have hl : l = 0 := Subsingleton.elim l 0
    subst hl
    have hempty : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by
      ext j; fin_cases j; simp
    rw [hempty, Finset.prod_empty, mul_one, Fin.prod_univ_two]
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_assoc, div_mul_div_comm] using hbae
  have heig := qkzBetheVec_eigen hq hμ hκ isPrimitiveRoot_neg_one (by decide) htz hz hbae' m
  rw [qkzBetheVec_n2_r1_neg_one, qkzMonodromyEigval_def, Fin.prod_univ_one] at heig
  simpa [v] using heig

/-- `GL`-valued form of the Section 1.1 motivating example Bethe eigenvector theorem. -/
theorem motivatingExample_betheVec_eigen_qkzMonodromyGL {q μ₁ μ₂ κ t₀ z₁ z₂ : ℂ}
    (hq : q ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (hκ : κ ≠ 0)
    (htz : (![t₀], ![z₁, z₂]) ∈ masterDomain q ![μ₁, μ₂] (-1))
    (hz : ![z₁, z₂] ∈ qkzDomain q ![μ₁, μ₂] (-1) 1)
    (hbae : κ ^ 2 * ((1 - μ₁ ^ 2 * (t₀ ^ 2 / z₁ ^ 2)) * (1 - μ₂ ^ 2 * (t₀ ^ 2 / z₂ ^ 2))) /
        ((μ₁ ^ 2 - t₀ ^ 2 / z₁ ^ 2) * (μ₂ ^ 2 - t₀ ^ 2 / z₂ ^ 2)) = 1)
    (m : Fin 2) :
    let hμ : ∀ j : Fin 2, ![μ₁, μ₂] j ≠ 0 := fun j ↦ by fin_cases j <;> assumption
    let v := weightVec q ![μ₁, μ₂] ![t₀] ![z₁, z₂] +
      masterPhi q ![μ₁, μ₂] κ (-1) 0 ![t₀] ![z₁, z₂] • weightVec q ![μ₁, μ₂] ![-t₀] ![z₁, z₂]
    (qkzMonodromyGL hq hμ κ (-1) 2 1 m ![z₁, z₂] :
        Module.End ℂ (WeightSpace q ![μ₁, μ₂] 1)) v =
      ((![μ₁, μ₂] m ^ 2 - (t₀ / ![z₁, z₂] m) ^ 2) /
        (1 - ![μ₁, μ₂] m ^ 2 * (t₀ / ![z₁, z₂] m) ^ 2)) • v := by
  intro hμ v
  rw [qkzMonodromyGL_coe_of_mem hq hμ hκ (by norm_num) 2 1 m hz]
  exact motivatingExample_betheVec_eigen hq hμ₁ hμ₂ hκ htz hz hbae m

end MotivatingExampleBethe

end

end Papers.arxiv_2609_17742
