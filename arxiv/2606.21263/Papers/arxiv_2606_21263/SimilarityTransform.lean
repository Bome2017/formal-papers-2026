module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry M. Polyakov, "Spectral asymptotics
   for two-term even-order differential operators with homogeneous delay", arXiv:2606.21263v1,
   https://arxiv.org/abs/2606.21263. Original paper copyright (c) 2026 Dmitry M. Polyakov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21263.Operators

/-!
# Similarity Transform Operators $J$ and $\Gamma$ for `arxiv-2606.21263`

This module formalizes Section 5 of Dmitry M. Polyakov, *"Spectral asymptotics for two-term
even-order differential operators with homogeneous delay"* (`arXiv:2606.21263v1`):

* The minimal Dirichlet/excited-mode spectral gap $\gamma_* = \pi^{2k}(2^{2k} - 1)$
  (`minSpectralGap`), the Neumann ground-state gap $\pi^{2k}$ (`neumannZeroGap`), the uniform basis
  minimal gap `basisMinGap`, and the mode-wise spectral gap
  $\gamma_n = \min_{l \ne n} |\mu_n - \mu_l|$ (`modeSpectralGap`), together with monotonicity,
  telescoping separation bounds, and the asymptotic lower bound
  $\gamma_n \ge \pi^{2k} n^{2k - 1}$ (Eq. (6.5)).
* The diagonal projection transformer $J : B(L^2(0, 1)) \to B(L^2(0, 1))$ (`diagTransform`,
  Equation `(5.3)`), its action on basis modes, idempotence $J^2 = J$, and exact
  operator norm $\|J\| = 1$ (Eq. (5.5)).
* The Friedrichs off-diagonal transformer $\Gamma : B(L^2(0, 1)) \to B(L^2(0, 1))$
  (`friedrichsTransform`, Equation `(5.4)`), its matrix entries, the operator norm
  bound $\|\Gamma\| \le 2 / \gamma_{\min}$ (Eq. (5.5)), and the column-wise eigenvector decay
  bound $\|(\Gamma X) e_n\|_{L^2(0, 1)} \le \|X e_n\|_{L^2(0, 1)} / \gamma_n$.
* The admissibility and commutator properties of $(B(L^2(0, 1)), J, \Gamma)$
  (Lemma 9): $J \circ \Gamma = 0$, $\Gamma \circ J = 0$, $J((\Gamma X)(J Y)) = 0$,
  invariance of $\mathfrak{D}(\mathcal{A})$ under $\Gamma X$, the commutator identity
  $\mathcal{A}(\Gamma X) u - (\Gamma X)\mathcal{A} u = (X - J X) u$ (Eq. (4.1)), and two-way
  invariance of $\mathfrak{D}(\mathcal{A})$ under $I + \Gamma X$ when $\|\Gamma X\| < 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_21263

open MeasureTheory Set Filter Complex ContinuousLinearMap
open scoped Real ENNReal NNReal InnerProductSpace ComplexConjugate LinearPMap Topology lp

/-! ### Section 1: Spectral Gaps $\gamma_n$, $\gamma_*$, and Asymptotic Lower Bounds -/

/-- The minimal spectral gap $\gamma_* = \pi^{2k}(2^{2k} - 1)$ between consecutive positive integer
modes $(\pi \cdot 2)^{2k} - (\pi \cdot 1)^{2k}$ (Section 5, lines 620–622 and 714–716). -/
def minSpectralGap (k : ℕ) : ℝ :=
  Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)

theorem minSpectralGap_def (k : ℕ) :
    minSpectralGap k = Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) := by rfl

/-- The spectral gap $\mu_1^N - \mu_0^N = \pi^{2k}$ between the $n = 0$ and $n = 1$ Neumann modes
when $k \ge 1$. -/
def neumannZeroGap (k : ℕ) : ℝ :=
  Real.pi ^ (2 * k)

theorem neumannZeroGap_def (k : ℕ) :
    neumannZeroGap k = Real.pi ^ (2 * k) := by rfl

/-- The true global minimum gap $\min_{m \ne n} |\mu_m - \mu_n|$ over all basis modes $m \ne n$
for boundary condition `bc`: equal to `minSpectralGap k = π^{2k}(2^{2k} - 1)` for Dirichlet modes
and `neumannZeroGap k = π^{2k}` for Neumann modes (including the $n = 0$ mode). -/
def basisMinGap (bc : BoundaryType) (k : ℕ) : ℝ :=
  if bc = .dirichlet then minSpectralGap k else Real.pi ^ (2 * k)

theorem basisMinGap_def (bc : BoundaryType) (k : ℕ) :
    basisMinGap bc k = if bc = .dirichlet then minSpectralGap k else Real.pi ^ (2 * k) := by rfl

@[simp] theorem basisMinGap_dirichlet (k : ℕ) :
    basisMinGap .dirichlet k = minSpectralGap k := by rfl

@[simp] theorem basisMinGap_neumann (k : ℕ) :
    basisMinGap .neumann k = Real.pi ^ (2 * k) := by rfl

/-- The mode-wise spectral gap $\gamma_n = \min_{l \ne n} |\mu_n - \mu_l|$ at mode index
$n \in \mathbb{N}$ (Equation `(5.5)`, line 621). -/
def modeSpectralGap (bc : BoundaryType) (k n : ℕ) : ℝ :=
  match n with
  | 0 => modeEigenvalue bc k 1 - modeEigenvalue bc k 0
  | n + 1 => modeEigenvalue bc k (n + 1) - modeEigenvalue bc k n

theorem modeSpectralGap_def (bc : BoundaryType) (k n : ℕ) :
    modeSpectralGap bc k n =
      match n with
      | 0 => modeEigenvalue bc k 1 - modeEigenvalue bc k 0
      | n + 1 => modeEigenvalue bc k (n + 1) - modeEigenvalue bc k n := by rfl

@[simp] theorem modeSpectralGap_zero (bc : BoundaryType) (k : ℕ) :
    modeSpectralGap bc k 0 = modeEigenvalue bc k 1 - modeEigenvalue bc k 0 := by rfl

@[simp] theorem modeSpectralGap_succ (bc : BoundaryType) (k n : ℕ) :
    modeSpectralGap bc k (n + 1) = modeEigenvalue bc k (n + 1) - modeEigenvalue bc k n := by rfl

private lemma two_le_two_mul_of_pos {k : ℕ} (hk : 0 < k) : 2 ≤ 2 * k := by omega

private lemma four_le_two_pow_two_mul {k : ℕ} (hk : 0 < k) :
    (4 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
  have h1 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h1]
  exact pow_le_pow_right₀ (by norm_num) (two_le_two_mul_of_pos hk)

private lemma one_le_pi_pow (d : ℕ) : (1 : ℝ) ≤ Real.pi ^ d :=
  one_le_pow₀ (by linarith [Real.two_le_pi])

private lemma modeNatIndex_succ (bc : BoundaryType) (n : ℕ) :
    modeNatIndex bc (n + 1) = modeNatIndex bc n + 1 := by
  cases bc <;> simp

theorem neumannZeroGap_pos (k : ℕ) : 0 < neumannZeroGap k := by
  rw [neumannZeroGap_def]
  exact pow_pos Real.pi_pos (2 * k)

theorem one_le_neumannZeroGap (k : ℕ) : 1 ≤ neumannZeroGap k := by
  rw [neumannZeroGap_def]
  exact one_le_pi_pow (2 * k)

theorem minSpectralGap_pos {k : ℕ} (hk : 0 < k) : 0 < minSpectralGap k := by
  rw [minSpectralGap_def]
  have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := four_le_two_pow_two_mul hk
  exact mul_pos (pow_pos Real.pi_pos (2 * k)) (by linarith)

theorem neumannZeroGap_le_minSpectralGap {k : ℕ} (hk : 0 < k) :
    neumannZeroGap k ≤ minSpectralGap k := by
  rw [neumannZeroGap_def, minSpectralGap_def]
  have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := four_le_two_pow_two_mul hk
  have hpi : 0 ≤ Real.pi ^ (2 * k) := by positivity
  nlinarith

theorem one_le_minSpectralGap {k : ℕ} (hk : 0 < k) : 1 ≤ minSpectralGap k :=
  (one_le_neumannZeroGap k).trans (neumannZeroGap_le_minSpectralGap hk)

theorem basisMinGap_pos (bc : BoundaryType) {k : ℕ} (hk : 0 < k) :
    0 < basisMinGap bc k := by
  cases bc
  · exact minSpectralGap_pos hk
  · exact neumannZeroGap_pos k

theorem one_le_basisMinGap (bc : BoundaryType) {k : ℕ} (hk : 0 < k) :
    1 ≤ basisMinGap bc k := by
  cases bc
  · exact one_le_minSpectralGap hk
  · exact one_le_neumannZeroGap k

theorem basisMinGap_le_minSpectralGap (bc : BoundaryType) {k : ℕ} (hk : 0 < k) :
    basisMinGap bc k ≤ minSpectralGap k := by
  cases bc
  · exact le_rfl
  · exact neumannZeroGap_le_minSpectralGap hk

theorem modeSpectralGap_dirichlet_zero (k : ℕ) :
    modeSpectralGap .dirichlet k 0 = minSpectralGap k := by
  rw [modeSpectralGap_zero, modeEigenvalue_dirichlet, modeEigenvalue_dirichlet,
    unperturbedEigenvalue_eq_pi_pow_mul_nat_pow, unperturbedEigenvalue_eq_pi_pow_mul_nat_pow,
    minSpectralGap_def]
  norm_num
  ring

theorem modeSpectralGap_neumann_zero {k : ℕ} (hk : 0 < k) :
    modeSpectralGap .neumann k 0 = neumannZeroGap k := by
  rw [modeSpectralGap_zero, modeEigenvalue_neumann, modeEigenvalue_neumann,
    unperturbedEigenvalue_eq_pi_pow_mul_nat_pow, unperturbedEigenvalue_eq_pi_pow_mul_nat_pow,
    neumannZeroGap_def, Nat.cast_one, Nat.cast_zero, one_pow, mul_one,
    zero_pow (by omega : 2 * k ≠ 0), mul_zero, sub_zero]

theorem modeSpectralGap_zero_eq_basisMinGap (bc : BoundaryType) {k : ℕ} (hk : 0 < k) :
    modeSpectralGap bc k 0 = basisMinGap bc k := by
  cases bc
  · exact modeSpectralGap_dirichlet_zero k
  · exact modeSpectralGap_neumann_zero hk

theorem modeSpectralGap_neumann_one {k : ℕ} (hk : 0 < k) :
    modeSpectralGap .neumann k 1 = neumannZeroGap k := by
  rw [modeSpectralGap_succ]
  exact modeSpectralGap_neumann_zero hk

theorem modeSpectralGap_neumann_two (k : ℕ) :
    modeSpectralGap .neumann k 2 = minSpectralGap k := by
  rw [modeSpectralGap_succ, modeEigenvalue_neumann, modeEigenvalue_neumann,
    unperturbedEigenvalue_eq_pi_pow_mul_nat_pow, unperturbedEigenvalue_eq_pi_pow_mul_nat_pow,
    minSpectralGap_def]
  norm_num
  ring

private lemma nat_pow_succ_sub_nonneg (d m : ℕ) :
    0 ≤ ((m + 1 : ℕ) : ℝ) ^ d - (m : ℝ) ^ d := by
  rw [sub_nonneg]
  exact pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast Nat.le_succ m) d

private lemma monotone_nat_pow_succ_sub (d : ℕ) :
    Monotone (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ d - (m : ℝ) ^ d) := by
  induction d with
  | zero =>
    intro m₁ m₂ _
    simp
  | succ d ih =>
    intro m₁ m₂ hm
    dsimp only
    have hsplit : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (d + 1) - (m : ℝ) ^ (d + 1) =
        ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ d - (m : ℝ) ^ d) + (m : ℝ) ^ d := by
      intro m
      rw [pow_succ', pow_succ']
      push_cast
      ring
    rw [hsplit m₁, hsplit m₂]
    refine add_le_add ?_ (pow_le_pow_left₀ (Nat.cast_nonneg m₁) (Nat.cast_le.mpr hm) d)
    exact mul_le_mul (by exact_mod_cast Nat.add_le_add_right hm 1) (ih hm)
      (nat_pow_succ_sub_nonneg d m₁) (by positivity)

theorem monotone_modeEigenvalue_succ_sub (bc : BoundaryType) (k : ℕ) :
    Monotone (fun n : ℕ ↦ modeEigenvalue bc k (n + 1) - modeEigenvalue bc k n) := by
  intro m₁ m₂ hm
  dsimp only
  simp only [modeEigenvalue_def, modeNatIndex_succ,
    unperturbedEigenvalue_eq_pi_pow_mul_nat_pow, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact monotone_nat_pow_succ_sub (2 * k) ((modeNatIndex_strictMono bc).monotone hm)

theorem monotone_modeSpectralGap (bc : BoundaryType) (k : ℕ) :
    Monotone (modeSpectralGap bc k) := by
  intro m₁ m₂ hm
  cases m₁ with
  | zero =>
    cases m₂ with
    | zero => exact le_rfl
    | succ m₂ =>
      simpa [modeSpectralGap] using monotone_modeEigenvalue_succ_sub bc k (Nat.zero_le m₂)
  | succ m₁ =>
    cases m₂ with
    | zero => omega
    | succ m₂ =>
      simpa [modeSpectralGap] using
        monotone_modeEigenvalue_succ_sub bc k (Nat.succ_le_succ_iff.mp hm)

theorem basisMinGap_le_modeSpectralGap (bc : BoundaryType) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    basisMinGap bc k ≤ modeSpectralGap bc k n := by
  rw [← modeSpectralGap_zero_eq_basisMinGap bc hk]
  exact monotone_modeSpectralGap bc k (Nat.zero_le n)

theorem basisMinGap_le_modeEigenvalue_succ_sub (bc : BoundaryType) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    basisMinGap bc k ≤ modeEigenvalue bc k (n + 1) - modeEigenvalue bc k n :=
  basisMinGap_le_modeSpectralGap bc hk (n + 1)

theorem minSpectralGap_le_modeSpectralGap_dirichlet (k n : ℕ) :
    minSpectralGap k ≤ modeSpectralGap .dirichlet k n := by
  rw [← modeSpectralGap_dirichlet_zero k]
  exact monotone_modeSpectralGap .dirichlet k (Nat.zero_le n)

theorem minSpectralGap_le_modeSpectralGap_neumann_of_two_le {k n : ℕ} (hn : 2 ≤ n) :
    minSpectralGap k ≤ modeSpectralGap .neumann k n := by
  rw [← modeSpectralGap_neumann_two k]
  exact monotone_modeSpectralGap .neumann k hn

theorem minSpectralGap_le_modeSpectralGap {bc : BoundaryType} {k n : ℕ}
    (h : bc = .dirichlet ∨ 2 ≤ n) :
    minSpectralGap k ≤ modeSpectralGap bc k n := by
  cases bc with
  | dirichlet => exact minSpectralGap_le_modeSpectralGap_dirichlet k n
  | neumann =>
    rcases h with h | hn
    · cases h
    · exact minSpectralGap_le_modeSpectralGap_neumann_of_two_le hn

theorem modeSpectralGap_pos (bc : BoundaryType) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    0 < modeSpectralGap bc k n :=
  (basisMinGap_pos bc hk).trans_le (basisMinGap_le_modeSpectralGap bc hk n)

theorem one_le_modeSpectralGap (bc : BoundaryType) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    1 ≤ modeSpectralGap bc k n :=
  (one_le_basisMinGap bc hk).trans (basisMinGap_le_modeSpectralGap bc hk n)

/-- For every $m \ne n$, the mode spectral gap $\gamma_n$ bounds $|\mu_m - \mu_n|$ from below
(Equation `(5.5)`). -/
theorem modeSpectralGap_le_abs_sub (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {m n : ℕ} (hmn : m ≠ n) :
    modeSpectralGap bc k n ≤ |modeEigenvalue bc k m - modeEigenvalue bc k n| := by
  have hmono := (modeEigenvalue_strictMono bc hk).monotone
  cases n with
  | zero =>
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hmn
    have hle : modeEigenvalue bc k 1 ≤ modeEigenvalue bc k m := hmono hm1
    have h0 : modeEigenvalue bc k 0 ≤ modeEigenvalue bc k 1 := hmono (Nat.zero_le 1)
    rw [modeSpectralGap_zero, abs_of_nonneg (by linarith)]
    linarith
  | succ n =>
    rcases lt_trichotomy m (n + 1) with hlt | rfl | hgt
    · have hm : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hle : modeEigenvalue bc k m ≤ modeEigenvalue bc k n := hmono hm
      have hn : modeEigenvalue bc k n ≤ modeEigenvalue bc k (n + 1) :=
        hmono (Nat.le_succ n)
      rw [modeSpectralGap_succ, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · exact (hmn rfl).elim
    · have hm : n + 2 ≤ m := hgt
      have hle : modeEigenvalue bc k (n + 2) ≤ modeEigenvalue bc k m := hmono hm
      have hn : modeEigenvalue bc k (n + 1) ≤ modeEigenvalue bc k (n + 2) :=
        hmono (Nat.le_succ (n + 1))
      have hgap : modeEigenvalue bc k (n + 1) - modeEigenvalue bc k n ≤
          modeEigenvalue bc k (n + 2) - modeEigenvalue bc k (n + 1) :=
        monotone_modeEigenvalue_succ_sub bc k (Nat.le_succ n)
      rw [modeSpectralGap_succ, abs_of_nonneg (by linarith)]
      linarith

private lemma mul_basisMinGap_le_modeEigenvalue_add_sub (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    (n d : ℕ) :
    (d : ℝ) * basisMinGap bc k ≤ modeEigenvalue bc k (n + d) - modeEigenvalue bc k n := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := basisMinGap_le_modeEigenvalue_succ_sub bc hk (n + d)
    rw [← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
    linarith

/-- Uniform linear separation of mode eigenvalues:
$|\mu_m - \mu_n| \ge |m - n| \cdot \mathrm{basisMinGap}(bc, k)$. -/
theorem abs_sub_mul_basisMinGap_le_abs_modeEigenvalue_sub (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    (m n : ℕ) :
    |(m : ℝ) - (n : ℝ)| * basisMinGap bc k ≤
      |modeEigenvalue bc k m - modeEigenvalue bc k n| := by
  rcases le_total n m with hnm | hmn
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hle := mul_basisMinGap_le_modeEigenvalue_add_sub bc hk n d
    have hpos : 0 ≤ (d : ℝ) * basisMinGap bc k :=
      mul_nonneg (Nat.cast_nonneg d) (basisMinGap_pos bc hk).le
    have hd : (n + d : ℕ) - (n : ℝ) = (d : ℝ) := by push_cast; ring
    rw [hd, abs_of_nonneg (Nat.cast_nonneg d), abs_of_nonneg (hpos.trans hle)]
    exact hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hle := mul_basisMinGap_le_modeEigenvalue_add_sub bc hk m d
    have hpos : 0 ≤ (d : ℝ) * basisMinGap bc k :=
      mul_nonneg (Nat.cast_nonneg d) (basisMinGap_pos bc hk).le
    have hd : (m : ℝ) - (m + d : ℕ) = -(d : ℝ) := by push_cast; ring
    rw [hd, abs_neg, abs_of_nonneg (Nat.cast_nonneg d), abs_sub_comm,
      abs_of_nonneg (hpos.trans hle)]
    exact hle

private lemma succ_pow_pred_le_succ_pow_sub_pow {d : ℕ} (hd : 1 ≤ d) (a : ℕ) :
    ((a + 1 : ℕ) : ℝ) ^ (d - 1) ≤ ((a + 1 : ℕ) : ℝ) ^ d - (a : ℝ) ^ d := by
  have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
  have hle : (a : ℝ) ^ (d - 1) ≤ ((a + 1 : ℕ) : ℝ) ^ (d - 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg a) (by exact_mod_cast Nat.le_succ a) (d - 1)
  have hmul : (a : ℝ) * (a : ℝ) ^ (d - 1) ≤ (a : ℝ) * ((a + 1 : ℕ) : ℝ) ^ (d - 1) :=
    mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg a)
  calc ((a + 1 : ℕ) : ℝ) ^ (d - 1)
      ≤ ((a + 1 : ℕ) : ℝ) ^ (d - 1) +
          ((a : ℝ) * ((a + 1 : ℕ) : ℝ) ^ (d - 1) - (a : ℝ) * (a : ℝ) ^ (d - 1)) := by linarith
    _ = ((a + 1 : ℕ) : ℝ) ^ ((d - 1) + 1) - (a : ℝ) ^ ((d - 1) + 1) := by
        rw [pow_succ', pow_succ']
        push_cast
        ring
    _ = ((a + 1 : ℕ) : ℝ) ^ d - (a : ℝ) ^ d := by rw [← hd_eq]

/-- Equation `(6.5)` (line 814): for $k \ge 1$ and $n \ge 1$,
$\gamma_n \ge \pi^{2k} (\mathrm{idx}(n))^{2k - 1}$. -/
theorem pi_pow_mul_modeNatIndex_pow_le_modeSpectralGap (bc : BoundaryType) {k n : ℕ}
    (hk : 0 < k) (hn : 1 ≤ n) :
    Real.pi ^ (2 * k) * (modeNatIndex bc n : ℝ) ^ (2 * k - 1) ≤ modeSpectralGap bc k n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 m, modeSpectralGap_succ, modeEigenvalue_def, modeEigenvalue_def,
    modeNatIndex_succ, unperturbedEigenvalue_eq_pi_pow_mul_nat_pow,
    unperturbedEigenvalue_eq_pi_pow_mul_nat_pow, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact succ_pow_pred_le_succ_pow_sub_pow (by omega) (modeNatIndex bc m)

/-- For Dirichlet boundary conditions, $\mathrm{idx}_D(n) = n + 1 \ge 1$ for every
$n \in \mathbb{N}$, so $\gamma_n^D \ge \pi^{2k} (n + 1)^{2k - 1}$ holds for all $n \ge 0$. -/
theorem pi_pow_mul_modeNatIndex_pow_le_modeSpectralGap_dirichlet {k : ℕ} (hk : 0 < k) (n : ℕ) :
    Real.pi ^ (2 * k) * (modeNatIndex .dirichlet n : ℝ) ^ (2 * k - 1) ≤
      modeSpectralGap .dirichlet k n := by
  cases n with
  | zero =>
    rw [modeSpectralGap_dirichlet_zero, minSpectralGap_def, modeNatIndex_dirichlet, zero_add,
      Nat.cast_one, one_pow]
    have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := four_le_two_pow_two_mul hk
    have hpi : 0 ≤ Real.pi ^ (2 * k) := by positivity
    nlinarith
  | succ m =>
    exact pi_pow_mul_modeNatIndex_pow_le_modeSpectralGap .dirichlet hk (Nat.succ_pos m)

/-! ### Section 2: Fourier Synthesis Helpers on `eigenHilbertBasis` -/

private lemma toReal_two : (2 : ℝ≥0∞).toReal = 2 := by norm_num

private lemma rpow_two_toReal (x : ℝ) : x ^ (2 : ℝ≥0∞).toReal = x ^ 2 := by
  rw [toReal_two, Real.rpow_two]

private lemma memℓp_two_of_forall_sum_sq_le {f : ℕ → ℂ} {C : ℝ}
    (hf : ∀ s : Finset ℕ, ∑ i ∈ s, ‖f i‖ ^ 2 ≤ C ^ 2) : Memℓp f 2 := by
  refine memℓp_gen' (C := C ^ 2) fun s ↦ ?_
  simpa only [rpow_two_toReal] using hf s

private def ofFourierCoeffs (bc : BoundaryType) (f : ℕ → ℂ) (hf : Memℓp f 2) : L2UnitInterval :=
  (eigenHilbertBasis bc).repr.symm ⟨f, hf⟩

private lemma inner_modeEigenLp_ofFourierCoeffs (bc : BoundaryType) (f : ℕ → ℂ) (hf : Memℓp f 2)
    (n : ℕ) :
    ⟪modeEigenLp bc n, ofFourierCoeffs bc f hf⟫_ℂ = f n := by
  rw [← eigenHilbertBasis_repr_apply, ofFourierCoeffs, LinearIsometryEquiv.apply_symm_apply]

private lemma norm_ofFourierCoeffs_le (bc : BoundaryType) (f : ℕ → ℂ) (hf : Memℓp f 2)
    {C : ℝ} (hC : 0 ≤ C) (hsum : ∀ s : Finset ℕ, ∑ i ∈ s, ‖f i‖ ^ 2 ≤ C ^ 2) :
    ‖ofFourierCoeffs bc f hf‖ ≤ C := by
  rw [ofFourierCoeffs, LinearIsometryEquiv.norm_map]
  refine lp.norm_le_of_forall_sum_le (by norm_num) hC fun s ↦ ?_
  simpa only [rpow_two_toReal] using hsum s

private lemma sum_norm_sq_inner_modeEigenLp_le (bc : BoundaryType) (u : L2UnitInterval)
    (s : Finset ℕ) :
    ∑ i ∈ s, ‖⟪modeEigenLp bc i, u⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) ((eigenHilbertBasis bc).repr u) s
  simp only [rpow_two_toReal, LinearIsometryEquiv.norm_map, eigenHilbertBasis_repr_apply] at h
  exact h

private lemma hasSum_norm_sq_ofFourierCoeffs (bc : BoundaryType) (f : ℕ → ℂ) (hf : Memℓp f 2) :
    HasSum (fun i : ℕ ↦ ‖f i‖ ^ 2) (‖ofFourierCoeffs bc f hf‖ ^ 2) := by
  rw [ofFourierCoeffs, LinearIsometryEquiv.norm_map]
  have h := lp.hasSum_norm (p := 2) (by norm_num) (⟨f, hf⟩ : lp (fun _ : ℕ ↦ ℂ) 2)
  simpa only [rpow_two_toReal] using h

private lemma hasSum_norm_sq_inner_modeEigenLp (bc : BoundaryType) (u : L2UnitInterval) :
    HasSum (fun i : ℕ ↦ ‖⟪modeEigenLp bc i, u⟫_ℂ‖ ^ 2) (‖u‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) ((eigenHilbertBasis bc).repr u)
  simpa only [rpow_two_toReal, LinearIsometryEquiv.norm_map, eigenHilbertBasis_repr_apply] using h

private lemma unique_of_forall_inner_modeEigenLp_eq' (bc : BoundaryType) {w₁ w₂ : L2UnitInterval}
    (h : ∀ m : ℕ, ⟪modeEigenLp bc m, w₁⟫_ℂ = ⟪modeEigenLp bc m, w₂⟫_ℂ) : w₁ = w₂ := by
  refine (eigenHilbertBasis bc).repr.injective ?_
  ext m
  rw [eigenHilbertBasis_repr_apply, eigenHilbertBasis_repr_apply, h m]

/-! ### Section 3: Diagonal Projection Transformer $J$ (Eqs. `(5.3)`, `(5.5)`) -/

private def diagCoeff (bc : BoundaryType) (X : L2UnitInterval →L[ℂ] L2UnitInterval)
    (u : L2UnitInterval) (n : ℕ) : ℂ :=
  ⟪modeEigenLp bc n, X (modeEigenLp bc n)⟫_ℂ * ⟪modeEigenLp bc n, u⟫_ℂ

private lemma norm_inner_modeEigenLp_apply_le (bc : BoundaryType)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (m n : ℕ) :
    ‖⟪modeEigenLp bc m, X (modeEigenLp bc n)⟫_ℂ‖ ≤ ‖X‖ := by
  calc ‖⟪modeEigenLp bc m, X (modeEigenLp bc n)⟫_ℂ‖
      ≤ ‖modeEigenLp bc m‖ * ‖X (modeEigenLp bc n)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖X‖ * ‖modeEigenLp bc n‖) := by
        rw [norm_modeEigenLp]
        exact mul_le_mul_of_nonneg_left (X.le_opNorm _) zero_le_one
    _ = ‖X‖ := by rw [norm_modeEigenLp, mul_one, one_mul]

private lemma sum_norm_sq_diagCoeff_le (bc : BoundaryType)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (u : L2UnitInterval) (s : Finset ℕ) :
    ∑ n ∈ s, ‖diagCoeff bc X u n‖ ^ 2 ≤ (‖X‖ * ‖u‖) ^ 2 := by
  calc ∑ n ∈ s, ‖diagCoeff bc X u n‖ ^ 2
      ≤ ∑ n ∈ s, ‖X‖ ^ 2 * ‖⟪modeEigenLp bc n, u⟫_ℂ‖ ^ 2 := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [diagCoeff, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_modeEigenLp_apply_le bc X n n) 2)
          (sq_nonneg _)
    _ = ‖X‖ ^ 2 * ∑ n ∈ s, ‖⟪modeEigenLp bc n, u⟫_ℂ‖ ^ 2 := (Finset.mul_sum ..).symm
    _ ≤ ‖X‖ ^ 2 * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_norm_sq_inner_modeEigenLp_le bc u s) (sq_nonneg _)
    _ = (‖X‖ * ‖u‖) ^ 2 := (mul_pow _ _ 2).symm

private def diagTransformVec (bc : BoundaryType) (X : L2UnitInterval →L[ℂ] L2UnitInterval)
    (u : L2UnitInterval) : L2UnitInterval :=
  ofFourierCoeffs bc (diagCoeff bc X u)
    (memℓp_two_of_forall_sum_sq_le (sum_norm_sq_diagCoeff_le bc X u))

private lemma inner_modeEigenLp_diagTransformVec (bc : BoundaryType)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (u : L2UnitInterval) (n : ℕ) :
    ⟪modeEigenLp bc n, diagTransformVec bc X u⟫_ℂ =
      ⟪modeEigenLp bc n, X (modeEigenLp bc n)⟫_ℂ * ⟪modeEigenLp bc n, u⟫_ℂ :=
  inner_modeEigenLp_ofFourierCoeffs bc (diagCoeff bc X u) _ n

private lemma norm_diagTransformVec_le (bc : BoundaryType)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (u : L2UnitInterval) :
    ‖diagTransformVec bc X u‖ ≤ ‖X‖ * ‖u‖ :=
  norm_ofFourierCoeffs_le bc (diagCoeff bc X u) _ (by positivity)
    (sum_norm_sq_diagCoeff_le bc X u)

private def diagTransformOp (bc : BoundaryType) (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    L2UnitInterval →L[ℂ] L2UnitInterval :=
  LinearMap.mkContinuous
    { toFun := diagTransformVec bc X
      map_add' := fun u₁ u₂ ↦ unique_of_forall_inner_modeEigenLp_eq' bc fun n ↦ by
        simp only [inner_modeEigenLp_diagTransformVec, inner_add_right, mul_add]
      map_smul' := fun c u ↦ unique_of_forall_inner_modeEigenLp_eq' bc fun n ↦ by
        simp only [inner_modeEigenLp_diagTransformVec, inner_smul_right, RingHom.id_apply,
          mul_left_comm] }
    ‖X‖ (norm_diagTransformVec_le bc X)

private lemma inner_modeEigenLp_diagTransformOp (bc : BoundaryType)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (u : L2UnitInterval) (n : ℕ) :
    ⟪modeEigenLp bc n, diagTransformOp bc X u⟫_ℂ =
      ⟪modeEigenLp bc n, X (modeEigenLp bc n)⟫_ℂ * ⟪modeEigenLp bc n, u⟫_ℂ :=
  inner_modeEigenLp_diagTransformVec bc X u n

private lemma norm_diagTransformOp_le (bc : BoundaryType)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    ‖diagTransformOp bc X‖ ≤ 1 * ‖X‖ := by
  rw [one_mul]
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg X) (norm_diagTransformVec_le bc X)

/-- The diagonal projection transformer $J : B(L^2(0, 1)) \to B(L^2(0, 1))$ picking out the main
diagonal $(J\mathcal{X})_{lj} = \delta_{l-j}\mathcal{X}_{lj}$ in the eigenbasis $\{e_n\}$
(Equation `(5.3)`, lines 608–611). -/
def diagTransform (bc : BoundaryType) :
    (L2UnitInterval →L[ℂ] L2UnitInterval) →L[ℂ] (L2UnitInterval →L[ℂ] L2UnitInterval) :=
  LinearMap.mkContinuous
    { toFun := diagTransformOp bc
      map_add' := fun X₁ X₂ ↦ ContinuousLinearMap.ext fun u ↦
        unique_of_forall_inner_modeEigenLp_eq' bc fun n ↦ by
          simp only [add_apply, inner_add_right, inner_modeEigenLp_diagTransformOp, add_mul]
      map_smul' := fun c X ↦ ContinuousLinearMap.ext fun u ↦
        unique_of_forall_inner_modeEigenLp_eq' bc fun n ↦ by
          simp only [smul_apply, inner_smul_right, inner_modeEigenLp_diagTransformOp,
            RingHom.id_apply, mul_assoc] }
    1 (norm_diagTransformOp_le bc)

theorem inner_modeEigenLp_diagTransform_apply (bc : BoundaryType)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (u : L2UnitInterval) (n : ℕ) :
    ⟪modeEigenLp bc n, diagTransform bc X u⟫_ℂ =
      ⟪modeEigenLp bc n, X (modeEigenLp bc n)⟫_ℂ * ⟪modeEigenLp bc n, u⟫_ℂ :=
  inner_modeEigenLp_diagTransformVec bc X u n

theorem inner_modeEigenLp_diagTransform (bc : BoundaryType)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (m n : ℕ) :
    ⟪modeEigenLp bc m, diagTransform bc X (modeEigenLp bc n)⟫_ℂ =
      if m = n then ⟪modeEigenLp bc n, X (modeEigenLp bc n)⟫_ℂ else 0 := by
  rw [inner_modeEigenLp_diagTransform_apply]
  by_cases h : m = n
  · subst h
    simp [norm_modeEigenLp]
  · simp [h, inner_modeEigenLp_of_ne bc h]

@[simp] theorem diagTransform_apply_modeEigenLp (bc : BoundaryType)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (n : ℕ) :
    diagTransform bc X (modeEigenLp bc n) =
      ⟪modeEigenLp bc n, X (modeEigenLp bc n)⟫_ℂ • modeEigenLp bc n := by
  refine unique_of_forall_inner_modeEigenLp_eq' bc fun m ↦ ?_
  rw [inner_modeEigenLp_diagTransform, inner_smul_right]
  by_cases h : m = n
  · subst h
    simp [norm_modeEigenLp]
  · simp [h, inner_modeEigenLp_of_ne bc h]

@[simp] theorem diagTransform_idempotent (bc : BoundaryType)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    diagTransform bc (diagTransform bc X) = diagTransform bc X := by
  refine ContinuousLinearMap.ext fun u ↦ unique_of_forall_inner_modeEigenLp_eq' bc fun n ↦ ?_
  rw [inner_modeEigenLp_diagTransform_apply, inner_modeEigenLp_diagTransform]
  simp [inner_modeEigenLp_diagTransform_apply]

theorem diagTransform_comp_self (bc : BoundaryType) :
    (diagTransform bc).comp (diagTransform bc) = diagTransform bc :=
  ContinuousLinearMap.ext (diagTransform_idempotent bc)

@[simp] theorem diagTransform_one (bc : BoundaryType) :
    diagTransform bc (1 : L2UnitInterval →L[ℂ] L2UnitInterval) = 1 := by
  refine ContinuousLinearMap.ext fun u ↦ unique_of_forall_inner_modeEigenLp_eq' bc fun n ↦ ?_
  rw [inner_modeEigenLp_diagTransform_apply, one_apply_eq_self, one_apply_eq_self,
    inner_modeEigenLp_self, one_mul]

theorem norm_diagTransform_apply_le (bc : BoundaryType)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    ‖diagTransform bc X‖ ≤ ‖X‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg X) (norm_diagTransformVec_le bc X)

theorem norm_diagTransform_le (bc : BoundaryType) :
    ‖diagTransform bc‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (norm_diagTransformOp_le bc)

private lemma norm_rieszProj_le_one (bc : BoundaryType) (m : ℕ) :
    ‖rieszProj bc m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [rieszProj_apply, norm_smul, norm_modeEigenLp, mul_one, one_mul]
  calc ‖⟪modeEigenLp bc m, x⟫_ℂ‖
      ≤ ‖modeEigenLp bc m‖ * ‖x‖ := norm_inner_le_norm _ _
    _ = ‖x‖ := by rw [norm_modeEigenLp, one_mul]

/-- Equation `(5.5)` (line 620):
$\|J\|_{B(B(L^2(0, 1)))} = 1$. -/
theorem norm_diagTransform_eq_one (bc : BoundaryType) :
    ‖diagTransform bc‖ = 1 := by
  refine le_antisymm (norm_diagTransform_le bc) ?_
  have heval : diagTransform bc (rieszProj bc 0) (modeEigenLp bc 0) = modeEigenLp bc 0 := by
    rw [diagTransform_apply_modeEigenLp, rieszProj_modeEigenLp_self, inner_modeEigenLp_self,
      one_smul]
  have h1 : (1 : ℝ) ≤ ‖diagTransform bc (rieszProj bc 0)‖ := by
    have hle := (diagTransform bc (rieszProj bc 0)).le_opNorm (modeEigenLp bc 0)
    rwa [heval, norm_modeEigenLp, mul_one] at hle
  calc (1 : ℝ)
      ≤ ‖diagTransform bc (rieszProj bc 0)‖ := h1
    _ ≤ ‖diagTransform bc‖ * ‖rieszProj bc 0‖ := (diagTransform bc).le_opNorm _
    _ ≤ ‖diagTransform bc‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_rieszProj_le_one bc 0) (norm_nonneg _)
    _ = ‖diagTransform bc‖ := mul_one _

/-! ### Section 4: Friedrichs Transformer $\Gamma$ (Eqs. `(5.4)`, `(5.5)`) -/

private def invSqSum (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1) ^ 2

private lemma invSqSum_le_two (N : ℕ) : invSqSum N ≤ 2 := by
  have hterm : ∀ i : ℕ, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤
      (2 : ℝ) / ((i : ℝ) + 1) - (2 : ℝ) / ((i : ℝ) + 2) := fun i ↦ by
    have h1 : 0 < (i : ℝ) + 1 := by positivity
    have h2 : 0 < (i : ℝ) + 2 := by positivity
    rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (sq_pos_of_pos h1) (mul_pos h1 h2)]
    nlinarith
  have htele := Finset.sum_range_sub' (fun i : ℕ ↦ (2 : ℝ) / ((i : ℝ) + 1)) N
  have hcongr : ∑ i ∈ Finset.range N, ((2 : ℝ) / ((i : ℝ) + 1) - (2 : ℝ) / ((i : ℝ) + 2)) =
      ∑ i ∈ Finset.range N, ((2 : ℝ) / ((i : ℝ) + 1) - (2 : ℝ) / (((i + 1 : ℕ) : ℝ) + 1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  have hpos : 0 ≤ (2 : ℝ) / ((N : ℝ) + 1) := by positivity
  have h0 : (2 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 2 := by norm_num
  calc invSqSum N
      ≤ ∑ i ∈ Finset.range N, ((2 : ℝ) / ((i : ℝ) + 1) - (2 : ℝ) / ((i : ℝ) + 2)) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (2 : ℝ) / (((0 : ℕ) : ℝ) + 1) - (2 : ℝ) / ((N : ℝ) + 1) := by rw [hcongr, htele]
    _ ≤ 2 := by linarith

private def offDiagInvSq (j l : ℕ) : ℝ :=
  if l = j then 0 else 1 / ((l : ℝ) - (j : ℝ)) ^ 2

private lemma offDiagInvSq_nonneg (j l : ℕ) : 0 ≤ offDiagInvSq j l := by
  unfold offDiagInvSq
  split_ifs <;> positivity

private lemma sum_offDiagInvSq_range_self (j : ℕ) :
    ∑ l ∈ Finset.range j, offDiagInvSq j l = invSqSum j := by
  rw [invSqSum, ← Finset.sum_range_reflect (fun i ↦ (1 : ℝ) / ((i : ℝ) + 1) ^ 2) j]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlt : l < j := Finset.mem_range.mp hl
  simp only [offDiagInvSq, hlt.ne, ↓reduceIte]
  have hsub : ((j - 1 - l : ℕ) : ℝ) + 1 = (j : ℝ) - (l : ℝ) := by
    have h1 : j - 1 - l + 1 = j - l := by omega
    exact_mod_cast (congrArg (Nat.cast : ℕ → ℝ) h1).trans (Nat.cast_sub hlt.le)
  rw [hsub, ← neg_sq, neg_sub]

private lemma sum_offDiagInvSq_range_add (j N : ℕ) :
    ∑ l ∈ Finset.range (j + 1 + N), offDiagInvSq j l =
      (∑ l ∈ Finset.range j, offDiagInvSq j l) + invSqSum N := by
  induction N with
  | zero =>
    simp [offDiagInvSq, invSqSum, Finset.sum_range_succ]
  | succ N ih =>
    have hinv : invSqSum (N + 1) = invSqSum N + (1 : ℝ) / ((N : ℝ) + 1) ^ 2 :=
      Finset.sum_range_succ _ N
    rw [Nat.add_succ, Finset.sum_range_succ, ih, hinv, ← add_assoc]
    congr 1
    have hne : j + 1 + N ≠ j := by omega
    simp only [offDiagInvSq, hne, ↓reduceIte]
    have hsub : ((j + 1 + N : ℕ) : ℝ) - (j : ℝ) = (N : ℝ) + 1 := by
      push_cast
      ring
    rw [hsub]

private lemma sum_offDiagInvSq_le_four (j : ℕ) (s : Finset ℕ) :
    ∑ l ∈ s, offDiagInvSq j l ≤ 4 := by
  let N := s.sup id + 1
  have hsub : s ⊆ Finset.range (j + 1 + N) := fun l hl ↦ by
    rw [Finset.mem_range]
    have hle : l ≤ s.sup id := Finset.le_sup (f := id) hl
    omega
  calc ∑ l ∈ s, offDiagInvSq j l
      ≤ ∑ l ∈ Finset.range (j + 1 + N), offDiagInvSq j l :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ ↦ offDiagInvSq_nonneg j l
    _ = invSqSum j + invSqSum N := by
        rw [sum_offDiagInvSq_range_add, sum_offDiagInvSq_range_self]
    _ ≤ 2 + 2 := add_le_add (invSqSum_le_two j) (invSqSum_le_two N)
    _ = 4 := by norm_num

private def friedrichsAuxCoeff (bc : BoundaryType) (k l : ℕ) (u : L2UnitInterval) (j : ℕ) : ℂ :=
  if j = l then 0
  else ⟪modeEigenLp bc j, u⟫_ℂ / ((modeEigenvalue bc k l : ℂ) - (modeEigenvalue bc k j : ℂ))

private lemma modeEigenvalue_zero_k (bc : BoundaryType) (m : ℕ) :
    modeEigenvalue bc 0 m = 1 := by
  rw [modeEigenvalue_def, unperturbedEigenvalue_def, mul_zero, pow_zero]

private lemma modeSpectralGap_zero_k (bc : BoundaryType) (l : ℕ) :
    modeSpectralGap bc 0 l = 0 := by
  cases l <;> simp [modeSpectralGap_zero, modeSpectralGap_succ, modeEigenvalue_zero_k]

private lemma friedrichsAuxCoeff_zero_k (bc : BoundaryType) (l : ℕ) (u : L2UnitInterval)
    (j : ℕ) :
    friedrichsAuxCoeff bc 0 l u j = 0 := by
  unfold friedrichsAuxCoeff
  split_ifs <;> simp [modeEigenvalue_zero_k]

private lemma norm_modeEigenvalue_sub_eq (bc : BoundaryType) (k l j : ℕ) :
    ‖(modeEigenvalue bc k l : ℂ) - (modeEigenvalue bc k j : ℂ)‖ =
      |modeEigenvalue bc k l - modeEigenvalue bc k j| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_friedrichsAuxCoeff_le_modeSpectralGap (bc : BoundaryType) (k l : ℕ)
    (u : L2UnitInterval) (j : ℕ) :
    ‖friedrichsAuxCoeff bc k l u j‖ ≤
      (modeSpectralGap bc k l)⁻¹ * ‖⟪modeEigenLp bc j, u⟫_ℂ‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [friedrichsAuxCoeff_zero_k, modeSpectralGap_zero_k]
  · unfold friedrichsAuxCoeff
    split_ifs with h
    · rw [norm_zero]
      exact mul_nonneg (inv_nonneg.mpr (modeSpectralGap_pos bc hk l).le) (norm_nonneg _)
    · rw [norm_div, norm_modeEigenvalue_sub_eq, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [abs_sub_comm]
      exact inv_anti₀ (modeSpectralGap_pos bc hk l)
        (modeSpectralGap_le_abs_sub bc hk h)

private lemma norm_sq_friedrichsAuxCoeff_le_offDiagInvSq (bc : BoundaryType) (k l : ℕ)
    (u : L2UnitInterval) (j : ℕ) :
    ‖friedrichsAuxCoeff bc k l u j‖ ^ 2 ≤
      (basisMinGap bc k)⁻¹ ^ 2 * offDiagInvSq j l * ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [friedrichsAuxCoeff_zero_k, norm_zero, sq, mul_zero]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (offDiagInvSq_nonneg j l)) (sq_nonneg _)
  · unfold friedrichsAuxCoeff offDiagInvSq
    by_cases hjl : j = l
    · subst hjl; simp
    · have hlj : l ≠ j := Ne.symm hjl
      simp only [hjl, hlj, ↓reduceIte, norm_div, norm_modeEigenvalue_sub_eq]
      have hgap_pos : 0 < basisMinGap bc k := basisMinGap_pos bc hk
      have hdiff_pos : 0 < |(l : ℝ) - (j : ℝ)| :=
        abs_pos.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hlj))
      have hsep := abs_sub_mul_basisMinGap_le_abs_modeEigenvalue_sub bc hk l j
      have hinv : |modeEigenvalue bc k l - modeEigenvalue bc k j|⁻¹ ≤
          (|(l : ℝ) - (j : ℝ)| * basisMinGap bc k)⁻¹ :=
        inv_anti₀ (mul_pos hdiff_pos hgap_pos) hsep
      have hinv_sq : (|modeEigenvalue bc k l - modeEigenvalue bc k j|⁻¹) ^ 2 ≤
          (basisMinGap bc k)⁻¹ ^ 2 * (1 / ((l : ℝ) - (j : ℝ)) ^ 2) := by
        calc (|modeEigenvalue bc k l - modeEigenvalue bc k j|⁻¹) ^ 2
            ≤ ((|(l : ℝ) - (j : ℝ)| * basisMinGap bc k)⁻¹) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hinv 2
          _ = (basisMinGap bc k)⁻¹ ^ 2 * (1 / |(l : ℝ) - (j : ℝ)| ^ 2) := by
              rw [mul_inv, mul_pow]
              ring
          _ = (basisMinGap bc k)⁻¹ ^ 2 * (1 / ((l : ℝ) - (j : ℝ)) ^ 2) := by
              rw [sq_abs]
      calc (‖⟪modeEigenLp bc j, u⟫_ℂ‖ / |modeEigenvalue bc k l - modeEigenvalue bc k j|) ^ 2
          = (|modeEigenvalue bc k l - modeEigenvalue bc k j|⁻¹) ^ 2 *
              ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2 := by
            rw [div_eq_inv_mul, mul_pow]
        _ ≤ (basisMinGap bc k)⁻¹ ^ 2 * (1 / ((l : ℝ) - (j : ℝ)) ^ 2) *
              ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg _)

private lemma sum_norm_sq_friedrichsAuxCoeff_le (bc : BoundaryType) (k l : ℕ)
    (u : L2UnitInterval) (s : Finset ℕ) :
    ∑ j ∈ s, ‖friedrichsAuxCoeff bc k l u j‖ ^ 2 ≤
      ((modeSpectralGap bc k l)⁻¹ * ‖u‖) ^ 2 := by
  calc ∑ j ∈ s, ‖friedrichsAuxCoeff bc k l u j‖ ^ 2
      ≤ ∑ j ∈ s, ((modeSpectralGap bc k l)⁻¹ * ‖⟪modeEigenLp bc j, u⟫_ℂ‖) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_friedrichsAuxCoeff_le_modeSpectralGap bc k l u j) 2
    _ = ((modeSpectralGap bc k l)⁻¹) ^ 2 * ∑ j ∈ s, ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
    _ ≤ ((modeSpectralGap bc k l)⁻¹) ^ 2 * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_norm_sq_inner_modeEigenLp_le bc u s) (sq_nonneg _)
    _ = ((modeSpectralGap bc k l)⁻¹ * ‖u‖) ^ 2 := (mul_pow _ _ 2).symm

private def friedrichsAuxVec (bc : BoundaryType) (k l : ℕ) (u : L2UnitInterval) :
    L2UnitInterval :=
  ofFourierCoeffs bc (friedrichsAuxCoeff bc k l u)
    (memℓp_two_of_forall_sum_sq_le (sum_norm_sq_friedrichsAuxCoeff_le bc k l u))

private lemma inner_modeEigenLp_friedrichsAuxVec (bc : BoundaryType) (k l : ℕ)
    (u : L2UnitInterval) (j : ℕ) :
    ⟪modeEigenLp bc j, friedrichsAuxVec bc k l u⟫_ℂ = friedrichsAuxCoeff bc k l u j :=
  inner_modeEigenLp_ofFourierCoeffs bc (friedrichsAuxCoeff bc k l u) _ j

private lemma hasSum_norm_sq_friedrichsAuxCoeff (bc : BoundaryType) (k l : ℕ)
    (u : L2UnitInterval) :
    HasSum (fun j : ℕ ↦ ‖friedrichsAuxCoeff bc k l u j‖ ^ 2)
      (‖friedrichsAuxVec bc k l u‖ ^ 2) :=
  hasSum_norm_sq_ofFourierCoeffs bc (friedrichsAuxCoeff bc k l u) _

private def friedrichsCoeff (bc : BoundaryType) (k : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (u : L2UnitInterval) (l : ℕ) : ℂ :=
  ⟪modeEigenLp bc l, X (friedrichsAuxVec bc k l u)⟫_ℂ

private lemma norm_sq_friedrichsCoeff_le (bc : BoundaryType) (k : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (u : L2UnitInterval) (l : ℕ) :
    ‖friedrichsCoeff bc k X u l‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖friedrichsAuxVec bc k l u‖ ^ 2 := by
  have h1 : ‖friedrichsCoeff bc k X u l‖ ≤ ‖X‖ * ‖friedrichsAuxVec bc k l u‖ := by
    calc ‖⟪modeEigenLp bc l, X (friedrichsAuxVec bc k l u)⟫_ℂ‖
        ≤ ‖modeEigenLp bc l‖ * ‖X (friedrichsAuxVec bc k l u)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖X‖ * ‖friedrichsAuxVec bc k l u‖) := by
          rw [norm_modeEigenLp]
          exact mul_le_mul_of_nonneg_left (X.le_opNorm _) zero_le_one
      _ = ‖X‖ * ‖friedrichsAuxVec bc k l u‖ := one_mul _
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ 2)

private lemma sum_norm_sq_friedrichsAuxVec_le (bc : BoundaryType) (k : ℕ)
    (u : L2UnitInterval) (s : Finset ℕ) :
    ∑ l ∈ s, ‖friedrichsAuxVec bc k l u‖ ^ 2 ≤
      ((2 / basisMinGap bc k) * ‖u‖) ^ 2 := by
  have hsum_l : ∀ l : ℕ, ‖friedrichsAuxVec bc k l u‖ ^ 2 =
      ∑' j : ℕ, ‖friedrichsAuxCoeff bc k l u j‖ ^ 2 :=
    fun l ↦ (hasSum_norm_sq_friedrichsAuxCoeff bc k l u).tsum_eq.symm
  have hsumm_l : ∀ l ∈ s, Summable (fun j : ℕ ↦ ‖friedrichsAuxCoeff bc k l u j‖ ^ 2) :=
    fun l _ ↦ (hasSum_norm_sq_friedrichsAuxCoeff bc k l u).summable
  have hsumm_u : Summable (fun j : ℕ ↦ ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2) :=
    (hasSum_norm_sq_inner_modeEigenLp bc u).summable
  rw [Finset.sum_congr rfl fun l _ ↦ hsum_l l,
    ← Summable.tsum_finsetSum hsumm_l]
  calc ∑' j : ℕ, ∑ l ∈ s, ‖friedrichsAuxCoeff bc k l u j‖ ^ 2
      ≤ ∑' j : ℕ, ((2 / basisMinGap bc k) ^ 2 * ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun j ↦ ?_)
          (summable_sum hsumm_l) (hsumm_u.mul_left ((2 / basisMinGap bc k) ^ 2))
        calc ∑ l ∈ s, ‖friedrichsAuxCoeff bc k l u j‖ ^ 2
            ≤ ∑ l ∈ s,
                ((basisMinGap bc k)⁻¹ ^ 2 * offDiagInvSq j l * ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2) :=
              Finset.sum_le_sum fun l _ ↦
                norm_sq_friedrichsAuxCoeff_le_offDiagInvSq bc k l u j
          _ = (basisMinGap bc k)⁻¹ ^ 2 * (∑ l ∈ s, offDiagInvSq j l) *
                ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2 := by
              simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          _ ≤ (basisMinGap bc k)⁻¹ ^ 2 * 4 * ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (sum_offDiagInvSq_le_four j s) (sq_nonneg _))
                (sq_nonneg _)
          _ = (2 / basisMinGap bc k) ^ 2 * ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2 := by ring
    _ = (2 / basisMinGap bc k) ^ 2 * ∑' j : ℕ, ‖⟪modeEigenLp bc j, u⟫_ℂ‖ ^ 2 :=
        tsum_mul_left
    _ = ((2 / basisMinGap bc k) * ‖u‖) ^ 2 := by
        rw [(hasSum_norm_sq_inner_modeEigenLp bc u).tsum_eq, mul_pow]

private lemma sum_norm_sq_friedrichsCoeff_le (bc : BoundaryType) (k : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (u : L2UnitInterval) (s : Finset ℕ) :
    ∑ l ∈ s, ‖friedrichsCoeff bc k X u l‖ ^ 2 ≤
      ((2 / basisMinGap bc k) * ‖X‖ * ‖u‖) ^ 2 := by
  calc ∑ l ∈ s, ‖friedrichsCoeff bc k X u l‖ ^ 2
      ≤ ∑ l ∈ s, ‖X‖ ^ 2 * ‖friedrichsAuxVec bc k l u‖ ^ 2 :=
        Finset.sum_le_sum fun l _ ↦ norm_sq_friedrichsCoeff_le bc k X u l
    _ = ‖X‖ ^ 2 * ∑ l ∈ s, ‖friedrichsAuxVec bc k l u‖ ^ 2 := (Finset.mul_sum ..).symm
    _ ≤ ‖X‖ ^ 2 * ((2 / basisMinGap bc k) * ‖u‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_norm_sq_friedrichsAuxVec_le bc k u s) (sq_nonneg _)
    _ = ((2 / basisMinGap bc k) * ‖X‖ * ‖u‖) ^ 2 := by ring

private def friedrichsTransformVec (bc : BoundaryType) (k : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (u : L2UnitInterval) : L2UnitInterval :=
  ofFourierCoeffs bc (friedrichsCoeff bc k X u)
    (memℓp_two_of_forall_sum_sq_le (sum_norm_sq_friedrichsCoeff_le bc k X u))

private lemma inner_modeEigenLp_friedrichsTransformVec (bc : BoundaryType) (k : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (u : L2UnitInterval) (l : ℕ) :
    ⟪modeEigenLp bc l, friedrichsTransformVec bc k X u⟫_ℂ =
      ⟪modeEigenLp bc l, X (friedrichsAuxVec bc k l u)⟫_ℂ :=
  inner_modeEigenLp_ofFourierCoeffs bc (friedrichsCoeff bc k X u) _ l

private lemma basisMinGap_nonneg (bc : BoundaryType) (k : ℕ) :
    0 ≤ basisMinGap bc k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · cases bc <;> simp [basisMinGap, minSpectralGap]
  · exact (basisMinGap_pos bc hk).le

private lemma norm_friedrichsTransformVec_le (bc : BoundaryType) (k : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (u : L2UnitInterval) :
    ‖friedrichsTransformVec bc k X u‖ ≤ (2 / basisMinGap bc k) * ‖X‖ * ‖u‖ :=
  norm_ofFourierCoeffs_le bc (friedrichsCoeff bc k X u) _
    (by have := basisMinGap_nonneg bc k; positivity)
    (sum_norm_sq_friedrichsCoeff_le bc k X u)

private lemma friedrichsAuxVec_add (bc : BoundaryType) (k l : ℕ) (u₁ u₂ : L2UnitInterval) :
    friedrichsAuxVec bc k l (u₁ + u₂) =
      friedrichsAuxVec bc k l u₁ + friedrichsAuxVec bc k l u₂ := by
  refine unique_of_forall_inner_modeEigenLp_eq' bc fun j ↦ ?_
  simp only [inner_add_right, inner_modeEigenLp_friedrichsAuxVec, friedrichsAuxCoeff]
  split_ifs
  · simp
  · exact add_div _ _ _

private lemma friedrichsAuxVec_smul (bc : BoundaryType) (k l : ℕ) (c : ℂ) (u : L2UnitInterval) :
    friedrichsAuxVec bc k l (c • u) = c • friedrichsAuxVec bc k l u := by
  refine unique_of_forall_inner_modeEigenLp_eq' bc fun j ↦ ?_
  simp only [inner_smul_right, inner_modeEigenLp_friedrichsAuxVec, friedrichsAuxCoeff]
  split_ifs
  · simp
  · exact mul_div_assoc _ _ _

private def friedrichsTransformOp (bc : BoundaryType) (k : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) : L2UnitInterval →L[ℂ] L2UnitInterval :=
  LinearMap.mkContinuous
    { toFun := friedrichsTransformVec bc k X
      map_add' := fun u₁ u₂ ↦ unique_of_forall_inner_modeEigenLp_eq' bc fun l ↦ by
        simp only [inner_modeEigenLp_friedrichsTransformVec, friedrichsAuxVec_add, map_add,
          inner_add_right]
      map_smul' := fun c u ↦ unique_of_forall_inner_modeEigenLp_eq' bc fun l ↦ by
        simp only [inner_modeEigenLp_friedrichsTransformVec, friedrichsAuxVec_smul, map_smul,
          inner_smul_right, RingHom.id_apply] }
    ((2 / basisMinGap bc k) * ‖X‖) (norm_friedrichsTransformVec_le bc k X)

private lemma inner_modeEigenLp_friedrichsTransformOp (bc : BoundaryType) (k : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (u : L2UnitInterval) (l : ℕ) :
    ⟪modeEigenLp bc l, friedrichsTransformOp bc k X u⟫_ℂ =
      ⟪modeEigenLp bc l, X (friedrichsAuxVec bc k l u)⟫_ℂ :=
  inner_modeEigenLp_friedrichsTransformVec bc k X u l

private lemma norm_friedrichsTransformOp_le (bc : BoundaryType) (k : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    ‖friedrichsTransformOp bc k X‖ ≤ (2 / basisMinGap bc k) * ‖X‖ :=
  LinearMap.mkContinuous_norm_le _
    (by have := basisMinGap_nonneg bc k; positivity)
    (norm_friedrichsTransformVec_le bc k X)

/-- The Friedrichs off-diagonal transformer $\Gamma : B(L^2(0, 1)) \to B(L^2(0, 1))$ with matrix
entries $(\Gamma\mathcal{X})_{lj} = \mathcal{X}_{lj} / (\mu_l - \mu_j)$ for $l \ne j$ and
$(\Gamma\mathcal{X})_{ll} = 0$ (Equation `(5.4)`, lines 612–616). -/
def friedrichsTransform (bc : BoundaryType) (k : ℕ) :
    (L2UnitInterval →L[ℂ] L2UnitInterval) →L[ℂ] (L2UnitInterval →L[ℂ] L2UnitInterval) :=
  LinearMap.mkContinuous
    { toFun := friedrichsTransformOp bc k
      map_add' := fun X₁ X₂ ↦ ContinuousLinearMap.ext fun u ↦
        unique_of_forall_inner_modeEigenLp_eq' bc fun l ↦ by
          simp only [add_apply, inner_add_right, inner_modeEigenLp_friedrichsTransformOp]
      map_smul' := fun c X ↦ ContinuousLinearMap.ext fun u ↦
        unique_of_forall_inner_modeEigenLp_eq' bc fun l ↦ by
          simp only [smul_apply, inner_smul_right, inner_modeEigenLp_friedrichsTransformOp,
            RingHom.id_apply] }
    (2 / basisMinGap bc k) (norm_friedrichsTransformOp_le bc k)

private lemma inner_modeEigenLp_friedrichsTransform_apply (bc : BoundaryType) (k : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (u : L2UnitInterval) (l : ℕ) :
    ⟪modeEigenLp bc l, friedrichsTransform bc k X u⟫_ℂ =
      ⟪modeEigenLp bc l, X (friedrichsAuxVec bc k l u)⟫_ℂ :=
  inner_modeEigenLp_friedrichsTransformVec bc k X u l

theorem norm_friedrichsTransform_apply_le (bc : BoundaryType) (k : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    ‖friedrichsTransform bc k X‖ ≤ (2 / basisMinGap bc k) * ‖X‖ :=
  norm_friedrichsTransformOp_le bc k X

/-- Equation `(5.5)` (line 620):
$\|\Gamma\|_{B(B(L^2(0, 1)))} \le 2 / \mathrm{basisMinGap}(bc, k)$. -/
theorem norm_friedrichsTransform_le (bc : BoundaryType) (k : ℕ) :
    ‖friedrichsTransform bc k‖ ≤ 2 / basisMinGap bc k :=
  LinearMap.mkContinuous_norm_le _
    (by have := basisMinGap_nonneg bc k; positivity)
    (norm_friedrichsTransformOp_le bc k)

theorem norm_friedrichsTransform_le_two (bc : BoundaryType) {k : ℕ} (hk : 0 < k) :
    ‖friedrichsTransform bc k‖ ≤ 2 := by
  refine (norm_friedrichsTransform_le bc k).trans ?_
  exact div_le_self zero_le_two (one_le_basisMinGap bc hk)

private lemma friedrichsAuxVec_modeEigenLp (bc : BoundaryType) (k l j : ℕ) :
    friedrichsAuxVec bc k l (modeEigenLp bc j) =
      if j = l then 0
      else ((modeEigenvalue bc k l : ℂ) - (modeEigenvalue bc k j : ℂ))⁻¹ • modeEigenLp bc j := by
  refine unique_of_forall_inner_modeEigenLp_eq' bc fun m ↦ ?_
  rw [inner_modeEigenLp_friedrichsAuxVec, friedrichsAuxCoeff]
  by_cases hjl : j = l
  · subst hjl
    by_cases hmj : m = j
    · subst hmj; simp
    · simp [hmj, inner_modeEigenLp_of_ne bc hmj]
  · simp only [hjl, ↓reduceIte, inner_smul_right]
    by_cases hmj : m = j
    · subst hmj
      simp [hjl, norm_modeEigenLp, div_eq_inv_mul]
    · simp [inner_modeEigenLp_of_ne bc hmj]

/-- Matrix entries of $\Gamma\mathcal{X}$ in the eigenbasis $\{e_n\}$ (Equation `(5.4)`,
lines 612–616):
$\langle e_l, (\Gamma\mathcal{X}) e_j \rangle_{\mathbb{C}} = \langle e_l, \mathcal{X} e_j \rangle /
(\mu_l - \mu_j)$ for $l \ne j$ and $0$ for $l = j$. -/
theorem inner_modeEigenLp_friedrichsTransform (bc : BoundaryType) (k : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (l j : ℕ) :
    ⟪modeEigenLp bc l, friedrichsTransform bc k X (modeEigenLp bc j)⟫_ℂ =
      if l = j then 0
      else ⟪modeEigenLp bc l, X (modeEigenLp bc j)⟫_ℂ /
        ((modeEigenvalue bc k l : ℂ) - (modeEigenvalue bc k j : ℂ)) := by
  rw [inner_modeEigenLp_friedrichsTransform_apply, friedrichsAuxVec_modeEigenLp]
  by_cases hlj : l = j
  · subst hlj
    simp
  · have hjl : j ≠ l := Ne.symm hlj
    simp [hlj, hjl, inner_smul_right, div_eq_inv_mul]

/-- Column-wise eigenvector decay estimate for the Friedrichs transformer $\Gamma$:
$\|(\Gamma\mathcal{X}) e_n\|_{L^2(0, 1)} \le \|\mathcal{X} e_n\|_{L^2(0, 1)} / \gamma_n$. -/
theorem norm_friedrichsTransform_modeEigenLp_le (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (n : ℕ) :
    ‖friedrichsTransform bc k X (modeEigenLp bc n)‖ ≤
      ‖X (modeEigenLp bc n)‖ / modeSpectralGap bc k n := by
  have hgap : 0 < modeSpectralGap bc k n := modeSpectralGap_pos bc hk n
  rw [div_eq_inv_mul]
  refine norm_ofFourierCoeffs_le bc (friedrichsCoeff bc k X (modeEigenLp bc n)) _
    (by positivity) fun s ↦ ?_
  calc ∑ l ∈ s, ‖friedrichsCoeff bc k X (modeEigenLp bc n) l‖ ^ 2
      ≤ ∑ l ∈ s, ((modeSpectralGap bc k n)⁻¹ *
          ‖⟪modeEigenLp bc l, X (modeEigenLp bc n)⟫_ℂ‖) ^ 2 := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have heq : friedrichsCoeff bc k X (modeEigenLp bc n) l =
            ⟪modeEigenLp bc l, friedrichsTransform bc k X (modeEigenLp bc n)⟫_ℂ :=
          (inner_modeEigenLp_friedrichsTransformVec bc k X (modeEigenLp bc n) l).symm
        rw [heq, inner_modeEigenLp_friedrichsTransform]
        by_cases hln : l = n
        · simp only [hln, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]
          exact sq_nonneg _
        · simp only [hln, ↓reduceIte]
          rw [norm_div, norm_modeEigenvalue_sub_eq, div_eq_inv_mul]
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact inv_anti₀ hgap (modeSpectralGap_le_abs_sub bc hk hln)
    _ = ((modeSpectralGap bc k n)⁻¹) ^ 2 *
          ∑ l ∈ s, ‖⟪modeEigenLp bc l, X (modeEigenLp bc n)⟫_ℂ‖ ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
    _ ≤ ((modeSpectralGap bc k n)⁻¹) ^ 2 * ‖X (modeEigenLp bc n)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (sum_norm_sq_inner_modeEigenLp_le bc (X (modeEigenLp bc n)) s) (sq_nonneg _)
    _ = ((modeSpectralGap bc k n)⁻¹ * ‖X (modeEigenLp bc n)‖) ^ 2 := (mul_pow _ _ 2).symm

/-! ### Section 5: Algebraic & Commutator Properties of $J$ and $\Gamma$ (Lemma 9) -/

@[simp] theorem diagTransform_comp_friedrichsTransform (bc : BoundaryType) (k : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    diagTransform bc (friedrichsTransform bc k X) = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ unique_of_forall_inner_modeEigenLp_eq' bc fun n ↦ ?_
  simp [inner_modeEigenLp_diagTransform_apply, inner_modeEigenLp_friedrichsTransform]

@[simp] theorem friedrichsTransform_comp_diagTransform (bc : BoundaryType) (k : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) :
    friedrichsTransform bc k (diagTransform bc X) = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ unique_of_forall_inner_modeEigenLp_eq' bc fun l ↦ ?_
  rw [zero_apply, inner_zero_right, inner_modeEigenLp_friedrichsTransform_apply,
    inner_modeEigenLp_diagTransform_apply, inner_modeEigenLp_friedrichsAuxVec,
    friedrichsAuxCoeff]
  simp

/-- Section 5 line 623: $J((\Gamma\mathcal{X})(J\mathcal{Y})) = 0$ for all
$\mathcal{X}, \mathcal{Y} \in B(L^2(0, 1))$. -/
@[simp] theorem diagTransform_friedrichsTransform_mul_diagTransform (bc : BoundaryType) (k : ℕ)
    (X Y : L2UnitInterval →L[ℂ] L2UnitInterval) :
    diagTransform bc ((friedrichsTransform bc k X).comp (diagTransform bc Y)) = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ unique_of_forall_inner_modeEigenLp_eq' bc fun n ↦ ?_
  simp [inner_modeEigenLp_diagTransform_apply, inner_smul_right,
    inner_modeEigenLp_friedrichsTransform]

@[simp] theorem diagTransform_diagTransform_mul_friedrichsTransform (bc : BoundaryType) (k : ℕ)
    (X Y : L2UnitInterval →L[ℂ] L2UnitInterval) :
    diagTransform bc ((diagTransform bc X).comp (friedrichsTransform bc k Y)) = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ unique_of_forall_inner_modeEigenLp_eq' bc fun n ↦ ?_
  simp [inner_modeEigenLp_diagTransform_apply, inner_modeEigenLp_friedrichsTransform]

private lemma friedrichsAuxVec_scale_sub_friedrichsAuxVec_unperturbedOp
    (bc : BoundaryType) {k : ℕ} (hk : 0 < k) (u : (unperturbedOp bc k).domain) (l : ℕ) :
    (modeEigenvalue bc k l : ℂ) • friedrichsAuxVec bc k l (u : L2UnitInterval) -
      friedrichsAuxVec bc k l (unperturbedOp bc k u) =
      (u : L2UnitInterval) - ⟪modeEigenLp bc l, (u : L2UnitInterval)⟫_ℂ • modeEigenLp bc l := by
  refine unique_of_forall_inner_modeEigenLp_eq' bc fun j ↦ ?_
  rw [inner_sub_right, inner_smul_right, inner_modeEigenLp_friedrichsAuxVec,
    inner_modeEigenLp_friedrichsAuxVec, friedrichsAuxCoeff, friedrichsAuxCoeff,
    inner_sub_right, inner_smul_right]
  by_cases hjl : j = l
  · subst hjl
    simp [norm_modeEigenLp]
  · simp only [hjl, ↓reduceIte, inner_modeEigenLp_of_ne bc hjl, mul_zero, sub_zero,
      inner_modeEigenLp_unperturbedOp]
    have hne : (modeEigenvalue bc k l : ℂ) - (modeEigenvalue bc k j : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero, sub_ne_zero]
      exact (modeEigenvalue_strictMono bc hk).injective.ne (Ne.symm hjl)
    calc (modeEigenvalue bc k l : ℂ) *
          (⟪modeEigenLp bc j, (u : L2UnitInterval)⟫_ℂ /
            ((modeEigenvalue bc k l : ℂ) - (modeEigenvalue bc k j : ℂ))) -
          (modeEigenvalue bc k j : ℂ) * ⟪modeEigenLp bc j, (u : L2UnitInterval)⟫_ℂ /
            ((modeEigenvalue bc k l : ℂ) - (modeEigenvalue bc k j : ℂ))
        = (((modeEigenvalue bc k l : ℂ) - (modeEigenvalue bc k j : ℂ)) /
            ((modeEigenvalue bc k l : ℂ) - (modeEigenvalue bc k j : ℂ))) *
            ⟪modeEigenLp bc j, (u : L2UnitInterval)⟫_ℂ := by ring
      _ = ⟪modeEigenLp bc j, (u : L2UnitInterval)⟫_ℂ := by rw [div_self hne, one_mul]

private lemma modeEigenvalue_mul_inner_friedrichsTransform (bc : BoundaryType) {k : ℕ}
    (hk : 0 < k) (X : L2UnitInterval →L[ℂ] L2UnitInterval)
    (u : (unperturbedOp bc k).domain) (l : ℕ) :
    (modeEigenvalue bc k l : ℂ) *
        ⟪modeEigenLp bc l, friedrichsTransform bc k X (u : L2UnitInterval)⟫_ℂ =
      ⟪modeEigenLp bc l,
        friedrichsTransform bc k X (unperturbedOp bc k u) +
          (X - diagTransform bc X) (u : L2UnitInterval)⟫_ℂ := by
  have hid := congrArg (fun v ↦ ⟪modeEigenLp bc l, X v⟫_ℂ)
    (friedrichsAuxVec_scale_sub_friedrichsAuxVec_unperturbedOp bc hk u l)
  simp only [map_sub, map_smul, inner_sub_right, inner_smul_right] at hid
  rw [inner_modeEigenLp_friedrichsTransform_apply, inner_add_right,
    inner_modeEigenLp_friedrichsTransform_apply, sub_apply, inner_sub_right,
    inner_modeEigenLp_diagTransform_apply]
  calc (modeEigenvalue bc k l : ℂ) *
        ⟪modeEigenLp bc l, X (friedrichsAuxVec bc k l (u : L2UnitInterval))⟫_ℂ
      = ⟪modeEigenLp bc l, X (friedrichsAuxVec bc k l (unperturbedOp bc k u))⟫_ℂ +
          (modeEigenvalue bc k l : ℂ) *
            ⟪modeEigenLp bc l, X (friedrichsAuxVec bc k l (u : L2UnitInterval))⟫_ℂ -
          ⟪modeEigenLp bc l, X (friedrichsAuxVec bc k l (unperturbedOp bc k u))⟫_ℂ := by ring
    _ = ⟪modeEigenLp bc l, X (friedrichsAuxVec bc k l (unperturbedOp bc k u))⟫_ℂ +
          (⟪modeEigenLp bc l, X (u : L2UnitInterval)⟫_ℂ -
            ⟪modeEigenLp bc l, (u : L2UnitInterval)⟫_ℂ *
              ⟪modeEigenLp bc l, X (modeEigenLp bc l)⟫_ℂ) := by rw [add_sub_assoc, hid]
    _ = ⟪modeEigenLp bc l, X (friedrichsAuxVec bc k l (unperturbedOp bc k u))⟫_ℂ +
          (⟪modeEigenLp bc l, X (u : L2UnitInterval)⟫_ℂ -
            ⟪modeEigenLp bc l, X (modeEigenLp bc l)⟫_ℂ *
              ⟪modeEigenLp bc l, (u : L2UnitInterval)⟫_ℂ) := by ring

/-- Condition 3 (part 1) of Definition 7 / Lemma 9 (lines 636–656):
for every $\mathcal{X} \in B(L^2(0, 1))$, $\Gamma\mathcal{X}$ maps $\mathfrak{D}(\mathcal{A})$
into $\mathfrak{D}(\mathcal{A})$. -/
theorem friedrichsTransform_mem_unperturbedOpDomain (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (u : (unperturbedOp bc k).domain) :
    friedrichsTransform bc k X (u : L2UnitInterval) ∈ (unperturbedOp bc k).domain := by
  let v : L2UnitInterval := (u : L2UnitInterval)
  change friedrichsTransform bc k X v ∈ (unperturbedOp bc k).domain
  rw [unperturbedOp_domain, mem_unperturbedOpDomain_iff]
  refine ⟨friedrichsTransform bc k X (unperturbedOp bc k u) +
    (X - diagTransform bc X) v, fun l ↦ ?_⟩
  exact (modeEigenvalue_mul_inner_friedrichsTransform bc hk X u l).symm

/-- Condition 3 (part 2) of Definition 7 / Lemma 9 (Eq. (4.1), lines 656–663):
for every $\mathcal{X} \in B(L^2(0, 1))$ and $u \in \mathfrak{D}(\mathcal{A})$,
$\mathcal{A}(\Gamma\mathcal{X}) u - (\Gamma\mathcal{X})\mathcal{A} u =
(\mathcal{X} - J\mathcal{X}) u$. -/
theorem unperturbedOp_friedrichsTransform_comm (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (u : (unperturbedOp bc k).domain) :
    unperturbedOp bc k ⟨friedrichsTransform bc k X (u : L2UnitInterval),
      friedrichsTransform_mem_unperturbedOpDomain bc hk X u⟩ -
      friedrichsTransform bc k X (unperturbedOp bc k u) =
      (X - diagTransform bc X) (u : L2UnitInterval) := by
  rw [sub_eq_iff_eq_add', unperturbedOp_eq_iff]
  intro l
  exact (modeEigenvalue_mul_inner_friedrichsTransform bc hk X u l).symm

/-- Uniqueness of the off-diagonal commutator solution (Definition 7 Property 3, lines 530–535):
if $Y \in B(L^2(0, 1))$ maps $\mathfrak{D}(\mathcal{A})$ into $\mathfrak{D}(\mathcal{A})$, satisfies
$\mathcal{A} Y u - Y \mathcal{A} u = (X - J X) u$ on $\mathfrak{D}(\mathcal{A})$, and has $J Y = 0$,
then $Y = \Gamma X$. -/
theorem eq_friedrichsTransform_of_comm (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    (X Y : L2UnitInterval →L[ℂ] L2UnitInterval)
    (hdom : ∀ u : (unperturbedOp bc k).domain, Y (u : L2UnitInterval) ∈ (unperturbedOp bc k).domain)
    (hcomm : ∀ u : (unperturbedOp bc k).domain,
      unperturbedOp bc k ⟨Y (u : L2UnitInterval), hdom u⟩ - Y (unperturbedOp bc k u) =
        (X - diagTransform bc X) (u : L2UnitInterval))
    (hJY : diagTransform bc Y = 0) :
    Y = friedrichsTransform bc k X := by
  have hmodeMem : ∀ j : ℕ, modeEigenLp bc j ∈ (unperturbedOp bc k).domain := fun j ↦ by
    rw [unperturbedOp_domain, mem_unperturbedOpDomain_iff]
    refine ⟨(modeEigenvalue bc k j : ℂ) • modeEigenLp bc j, fun m ↦ ?_⟩
    rw [inner_smul_right]
    by_cases hmj : m = j
    · subst hmj; rfl
    · rw [inner_modeEigenLp_of_ne bc hmj, mul_zero, mul_zero]
  have hmodeOp : ∀ j : ℕ, unperturbedOp bc k ⟨modeEigenLp bc j, hmodeMem j⟩ =
      (modeEigenvalue bc k j : ℂ) • modeEigenLp bc j := fun j ↦ by
    rw [unperturbedOp_eq_iff]
    intro m
    rw [inner_smul_right]
    by_cases hmj : m = j
    · subst hmj; rfl
    · rw [inner_modeEigenLp_of_ne bc hmj, mul_zero, mul_zero]
  have hentry : ∀ l j : ℕ, ⟪modeEigenLp bc l, Y (modeEigenLp bc j)⟫_ℂ =
      ⟪modeEigenLp bc l, friedrichsTransform bc k X (modeEigenLp bc j)⟫_ℂ := fun l j ↦ by
    rw [inner_modeEigenLp_friedrichsTransform]
    by_cases hlj : l = j
    · subst hlj
      simp only [↓reduceIte]
      have h0 := congrArg (fun T : L2UnitInterval →L[ℂ] L2UnitInterval ↦
        ⟪modeEigenLp bc l, T (modeEigenLp bc l)⟫_ℂ) hJY
      simpa [inner_smul_right, norm_modeEigenLp] using h0
    · simp only [hlj, ↓reduceIte]
      have hc := congrArg (fun v ↦ ⟪modeEigenLp bc l, v⟫_ℂ)
        (hcomm ⟨modeEigenLp bc j, hmodeMem j⟩)
      simp only [inner_sub_right, inner_modeEigenLp_unperturbedOp, hmodeOp j, map_smul,
        inner_smul_right, sub_apply, inner_modeEigenLp_diagTransform, hlj, ↓reduceIte,
        sub_zero] at hc
      have hne : (modeEigenvalue bc k l : ℂ) - (modeEigenvalue bc k j : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero, sub_ne_zero]
        exact (modeEigenvalue_strictMono bc hk).injective.ne hlj
      rw [eq_div_iff hne]
      calc ⟪modeEigenLp bc l, Y (modeEigenLp bc j)⟫_ℂ *
            ((modeEigenvalue bc k l : ℂ) - (modeEigenvalue bc k j : ℂ))
          = (modeEigenvalue bc k l : ℂ) * ⟪modeEigenLp bc l, Y (modeEigenLp bc j)⟫_ℂ -
              (modeEigenvalue bc k j : ℂ) * ⟪modeEigenLp bc l, Y (modeEigenLp bc j)⟫_ℂ := by ring
        _ = ⟪modeEigenLp bc l, X (modeEigenLp bc j)⟫_ℂ := hc
  have hadj : ∀ l : ℕ, Y.adjoint (modeEigenLp bc l) =
      (friedrichsTransform bc k X).adjoint (modeEigenLp bc l) := fun l ↦ by
    refine unique_of_forall_inner_modeEigenLp_eq' bc fun j ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm (Y (modeEigenLp bc j)),
      ← inner_conj_symm (friedrichsTransform bc k X (modeEigenLp bc j)), hentry l j]
  refine ContinuousLinearMap.ext fun u ↦ unique_of_forall_inner_modeEigenLp_eq' bc fun l ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left, hadj l]

/-- When $\|\Gamma\mathcal{X}\| < 1$, the similarity transform $I + \Gamma\mathcal{X}$ is an
invertible unit in $B(L^2(0, 1))$. -/
theorem isUnit_one_add_friedrichsTransform (bc : BoundaryType) (k : ℕ)
    {X : L2UnitInterval →L[ℂ] L2UnitInterval} (hX : ‖friedrichsTransform bc k X‖ < 1) :
    IsUnit (1 + friedrichsTransform bc k X) := by
  have heq : 1 + friedrichsTransform bc k X = 1 - (-friedrichsTransform bc k X) :=
    (sub_neg_eq_add _ _).symm
  rw [heq]
  exact isUnit_one_sub_of_norm_lt_one (by simpa only [norm_neg] using hX)

private lemma neg_friedrichsTransform_pow_mem_unperturbedOpDomain (bc : BoundaryType) {k : ℕ}
    (hk : 0 < k) (X : L2UnitInterval →L[ℂ] L2UnitInterval)
    {y : L2UnitInterval} (hy : y ∈ (unperturbedOp bc k).domain) (m : ℕ) :
    ((-friedrichsTransform bc k X) ^ m) y ∈ (unperturbedOp bc k).domain := by
  induction m with
  | zero =>
    simpa [one_apply_eq_self] using hy
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, neg_apply]
    exact (unperturbedOp bc k).domain.neg_mem
      (friedrichsTransform_mem_unperturbedOpDomain bc hk X ⟨_, ih⟩)

private lemma norm_neg_friedrichsTransform_pow_apply_le (bc : BoundaryType) (k : ℕ)
    (X : L2UnitInterval →L[ℂ] L2UnitInterval) (y : L2UnitInterval) (m : ℕ) :
    ‖((-friedrichsTransform bc k X) ^ m) y‖ ≤ ‖friedrichsTransform bc k X‖ ^ m * ‖y‖ := by
  induction m with
  | zero =>
    simp [one_apply_eq_self]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, neg_apply, norm_neg, pow_succ', mul_assoc]
    exact ((friedrichsTransform bc k X).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

private lemma unperturbedOp_neg (bc : BoundaryType) (k : ℕ) (v : (unperturbedOp bc k).domain) :
    unperturbedOp bc k (-v) = -unperturbedOp bc k v :=
  (unperturbedOp bc k).map_neg v

private lemma norm_unperturbedOp_neg_friedrichsTransform_pow_le (bc : BoundaryType) {k : ℕ}
    (hk : 0 < k) (X : L2UnitInterval →L[ℂ] L2UnitInterval)
    {y : L2UnitInterval} (hy : y ∈ (unperturbedOp bc k).domain)
    {q : ℝ} (hrq : ‖friedrichsTransform bc k X‖ < q) (m : ℕ) :
    ‖unperturbedOp bc k ⟨((-friedrichsTransform bc k X) ^ m) y,
      neg_friedrichsTransform_pow_mem_unperturbedOpDomain bc hk X hy m⟩‖ ≤
      (‖unperturbedOp bc k ⟨y, hy⟩‖ +
        ‖X - diagTransform bc X‖ * ‖y‖ / (q - ‖friedrichsTransform bc k X‖)) * q ^ m := by
  let r := ‖friedrichsTransform bc k X‖
  let C := ‖unperturbedOp bc k ⟨y, hy⟩‖ + ‖X - diagTransform bc X‖ * ‖y‖ / (q - r)
  have hqr : 0 < q - r := sub_pos.mpr hrq
  have hr0 : 0 ≤ r := norm_nonneg _
  have hq0 : 0 ≤ q := hr0.trans hrq.le
  induction m with
  | zero =>
    have hdom0 : (⟨((-friedrichsTransform bc k X) ^ 0) y,
        neg_friedrichsTransform_pow_mem_unperturbedOpDomain bc hk X hy 0⟩ :
        (unperturbedOp bc k).domain) = ⟨y, hy⟩ := by
      ext
      simp [one_apply_eq_self]
    rw [hdom0, pow_zero, mul_one]
    have hpos : 0 ≤ ‖X - diagTransform bc X‖ * ‖y‖ / (q - r) := by positivity
    linarith
  | succ m ih =>
    let vm : (unperturbedOp bc k).domain :=
      ⟨((-friedrichsTransform bc k X) ^ m) y,
        neg_friedrichsTransform_pow_mem_unperturbedOpDomain bc hk X hy m⟩
    have hstep : unperturbedOp bc k
        ⟨((-friedrichsTransform bc k X) ^ (m + 1)) y,
          neg_friedrichsTransform_pow_mem_unperturbedOpDomain bc hk X hy (m + 1)⟩ =
        -(friedrichsTransform bc k X (unperturbedOp bc k vm) +
          (X - diagTransform bc X) (vm : L2UnitInterval)) := by
      have hcomm := sub_eq_iff_eq_add.mp (unperturbedOp_friedrichsTransform_comm bc hk X vm)
      have hneg := unperturbedOp_neg bc k
        ⟨friedrichsTransform bc k X (vm : L2UnitInterval),
          friedrichsTransform_mem_unperturbedOpDomain bc hk X vm⟩
      have hdom_eq : (⟨((-friedrichsTransform bc k X) ^ (m + 1)) y,
          neg_friedrichsTransform_pow_mem_unperturbedOpDomain bc hk X hy (m + 1)⟩ :
          (unperturbedOp bc k).domain) =
        -⟨friedrichsTransform bc k X (vm : L2UnitInterval),
          friedrichsTransform_mem_unperturbedOpDomain bc hk X vm⟩ := by
        ext
        simp [vm, pow_succ', mul_apply_eq_comp]
      rw [hdom_eq, hneg, hcomm, add_comm]
    rw [hstep, norm_neg]
    have hvm_norm : ‖(vm : L2UnitInterval)‖ ≤ q ^ m * ‖y‖ :=
      (norm_neg_friedrichsTransform_pow_apply_le bc k X y m).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hrq.le m) (norm_nonneg y))
    have hC_sub : ‖X - diagTransform bc X‖ * ‖y‖ ≤ (q - r) * C := by
      have h1 : ‖X - diagTransform bc X‖ * ‖y‖ =
          (q - r) * (‖X - diagTransform bc X‖ * ‖y‖ / (q - r)) :=
        (mul_div_cancel₀ _ hqr.ne').symm
      have h2 : 0 ≤ (q - r) * ‖unperturbedOp bc k ⟨y, hy⟩‖ := by positivity
      dsimp only [C]
      linarith
    calc ‖friedrichsTransform bc k X (unperturbedOp bc k vm) +
            (X - diagTransform bc X) (vm : L2UnitInterval)‖
        ≤ ‖friedrichsTransform bc k X (unperturbedOp bc k vm)‖ +
            ‖(X - diagTransform bc X) (vm : L2UnitInterval)‖ := norm_add_le _ _
      _ ≤ r * ‖unperturbedOp bc k vm‖ + ‖X - diagTransform bc X‖ * ‖(vm : L2UnitInterval)‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ r * (C * q ^ m) + ‖X - diagTransform bc X‖ * (q ^ m * ‖y‖) :=
          add_le_add (mul_le_mul_of_nonneg_left ih hr0)
            (mul_le_mul_of_nonneg_left hvm_norm (norm_nonneg _))
      _ = r * C * q ^ m + (‖X - diagTransform bc X‖ * ‖y‖) * q ^ m := by ring
      _ ≤ r * C * q ^ m + ((q - r) * C) * q ^ m :=
          add_le_add_right (mul_le_mul_of_nonneg_right hC_sub (by positivity)) (r * C * q ^ m)
      _ = C * q ^ (m + 1) := by ring

private lemma hasSum_neg_friedrichsTransform_pow_apply (bc : BoundaryType) (k : ℕ)
    {X : L2UnitInterval →L[ℂ] L2UnitInterval} (hX : ‖friedrichsTransform bc k X‖ < 1)
    (u : L2UnitInterval) :
    HasSum (fun m : ℕ ↦ ((-friedrichsTransform bc k X) ^ m)
      ((1 + friedrichsTransform bc k X) u)) u := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · have htele : ∀ N : ℕ, ∑ m ∈ Finset.range N,
        ((-friedrichsTransform bc k X) ^ m) ((1 + friedrichsTransform bc k X) u) =
        u - ((-friedrichsTransform bc k X) ^ N) u := fun N ↦ by
      have hterm : ∀ m : ℕ, ((-friedrichsTransform bc k X) ^ m)
          ((1 + friedrichsTransform bc k X) u) =
          ((-friedrichsTransform bc k X) ^ m) u -
            ((-friedrichsTransform bc k X) ^ (m + 1)) u := fun m ↦ by
        rw [pow_succ, mul_apply_eq_comp, add_apply, one_apply_eq_self, map_add,
          neg_apply, map_neg]
        abel
      simp_rw [hterm]
      simpa [one_apply_eq_self] using Finset.sum_range_sub'
        (fun m : ℕ ↦ ((-friedrichsTransform bc k X) ^ m) u) N
    simp_rw [htele]
    have htend : Tendsto (fun N : ℕ ↦ ((-friedrichsTransform bc k X) ^ N) u) atTop (𝓝 0) := by
      refine squeeze_zero_norm
        (fun N ↦ norm_neg_friedrichsTransform_pow_apply_le bc k X u N) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hX).mul_const ‖u‖
    simpa using tendsto_const_nhds.sub htend
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ norm_neg_friedrichsTransform_pow_apply_le bc k X
        ((1 + friedrichsTransform bc k X) u) m) ?_
    exact (summable_geometric_of_lt_one (norm_nonneg _) hX).mul_right _

/-- Two-way domain preservation under $I + \Gamma\mathcal{X}$ when $\|\Gamma\mathcal{X}\| < 1$
(Lemma 9 and Section 5 lines 670–682):
$u \in \mathfrak{D}(\mathcal{A}) \iff (I + \Gamma\mathcal{X}) u \in \mathfrak{D}(\mathcal{A})$. -/
theorem mem_unperturbedOpDomain_iff_one_add_friedrichsTransform (bc : BoundaryType) {k : ℕ}
    (hk : 0 < k) {X : L2UnitInterval →L[ℂ] L2UnitInterval}
    (hX : ‖friedrichsTransform bc k X‖ < 1) (u : L2UnitInterval) :
    u ∈ unperturbedOpDomain bc k ↔
      (1 + friedrichsTransform bc k X) u ∈ unperturbedOpDomain bc k := by
  rw [← unperturbedOp_domain bc k]
  constructor
  · intro hu
    rw [add_apply, one_apply_eq_self]
    exact (unperturbedOp bc k).domain.add_mem hu
      (friedrichsTransform_mem_unperturbedOpDomain bc hk X ⟨u, hu⟩)
  · intro hy
    let y := (1 + friedrichsTransform bc k X) u
    have hy' : y ∈ (unperturbedOp bc k).domain := hy
    let q : ℝ := (‖friedrichsTransform bc k X‖ + 1) / 2
    have hrq : ‖friedrichsTransform bc k X‖ < q := by dsimp [q]; linarith
    have hq1 : q < 1 := by dsimp [q]; linarith
    have hq0 : 0 ≤ q := (norm_nonneg _).trans hrq.le
    let f : ℕ → L2UnitInterval := fun m ↦
      unperturbedOp bc k ⟨((-friedrichsTransform bc k X) ^ m) y,
        neg_friedrichsTransform_pow_mem_unperturbedOpDomain bc hk X hy' m⟩
    have hf_summ : Summable f := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun m ↦ norm_unperturbedOp_neg_friedrichsTransform_pow_le bc hk X hy' hrq m) ?_
      exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
    rw [unperturbedOp_domain, mem_unperturbedOpDomain_iff]
    refine ⟨∑' m : ℕ, f m, fun l ↦ ?_⟩
    have hinner_f : HasSum (fun m : ℕ ↦ ⟪modeEigenLp bc l, f m⟫_ℂ)
        ⟪modeEigenLp bc l, ∑' m : ℕ, f m⟫_ℂ :=
      (innerSL ℂ (modeEigenLp bc l)).hasSum hf_summ.hasSum
    have hinner_u : HasSum (fun m : ℕ ↦ (modeEigenvalue bc k l : ℂ) *
        ⟪modeEigenLp bc l, ((-friedrichsTransform bc k X) ^ m) y⟫_ℂ)
        ((modeEigenvalue bc k l : ℂ) * ⟪modeEigenLp bc l, u⟫_ℂ) :=
      ((innerSL ℂ (modeEigenLp bc l)).hasSum
        (hasSum_neg_friedrichsTransform_pow_apply bc k hX u)).const_smul
        (modeEigenvalue bc k l : ℂ)
    have hcongr : (fun m : ℕ ↦ ⟪modeEigenLp bc l, f m⟫_ℂ) =
        fun m : ℕ ↦ (modeEigenvalue bc k l : ℂ) *
          ⟪modeEigenLp bc l, ((-friedrichsTransform bc k X) ^ m) y⟫_ℂ := by
      ext m
      exact inner_modeEigenLp_unperturbedOp bc k _ l
    rw [hcongr] at hinner_f
    exact hinner_f.unique hinner_u

/-- Section 5 line 718 estimate: under the potential bound
$\|V\|_{L^\infty(0, 1)} \le c_0\sqrt{\alpha}$,
$\|J\| \cdot \|\mathcal{B}(\alpha)\| \cdot \|\Gamma\| \le
2 c_0 / \mathrm{basisMinGap}(bc, k) \le 2 c_0$. -/
theorem norm_diagTransform_mul_perturbationOp_mul_friedrichsTransform_le
    (bc : BoundaryType) {k : ℕ} (hk : 0 < k) {V : ℝ → ℂ} {α c₀ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀) :
    ‖diagTransform bc‖ * ‖perturbationOp V α‖ * ‖friedrichsTransform bc k‖ ≤
      2 * c₀ / basisMinGap bc k ∧
      2 * c₀ / basisMinGap bc k ≤ 2 * c₀ := by
  have hc0 : 0 ≤ c₀ := (norm_nonneg (perturbationOp V α)).trans (norm_perturbationOp_le hα hV)
  have h1 : ‖diagTransform bc‖ * ‖perturbationOp V α‖ * ‖friedrichsTransform bc k‖ ≤
      2 * c₀ / basisMinGap bc k := by
    rw [norm_diagTransform_eq_one, one_mul]
    calc ‖perturbationOp V α‖ * ‖friedrichsTransform bc k‖
        ≤ c₀ * (2 / basisMinGap bc k) :=
          mul_le_mul (norm_perturbationOp_le hα hV) (norm_friedrichsTransform_le bc k)
            (norm_nonneg _) hc0
      _ = 2 * c₀ / basisMinGap bc k := by ring
  refine ⟨h1, ?_⟩
  exact div_le_self (by positivity) (one_le_basisMinGap bc hk)

end Papers.arxiv_2606_21263
