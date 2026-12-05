module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Korbelář, Jiří Tolar, "Structure
   of Clifford groups of composite finite quantum systems", arXiv:2606.08215 (v1),
   https://arxiv.org/abs/2606.08215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08215.BipartiteObstruction
public import Papers.arxiv_2606_08215.OddOrderSplitting
public import Papers.arxiv_2606_08215.TwoModFour

/-!
# Errata Counterexamples and Sharp Sign Characterizations for Section 4

This module formalizes counterexamples and sharp sign-agreement characterizations for two sign
errata in Section 4 of `arXiv:2606.08215v1`:
* On line 532, the generator summary displays $J_2 = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$
  instead of Definition 2.3's $J_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ (line 315)
  used in Lemma 4.1 (`\label{first_form}`, lines 560–561 and 570–571).
* On line 835, from $Q_n P_n = \omega_n P_n Q_n$ the paper writes
  $P_n^{-1} Q_n^{-1} = \omega_n Q_n^{-1} P_n^{-1}$, whereas the true inverse commutation is
  $P_n^{-1} Q_n^{-1} = \omega_n^{-1} Q_n^{-1} P_n^{-1}$ (`pauliP_inv_mul_pauliQ_inv`).
* Consequently, Lemma 4.5(i) (`\label{lemma 2.3}`, line 813) prints
  $\mu_2 \mu_1^{-1} = \lambda_2^2 \omega_n$ instead of $\lambda_2^2 \omega_n^{-1}$, and
  Lemma 4.8(iii) (`\label{lemma 3.4}`, line 974) prints
  $\nu_4^2 = \lambda_2^{2a} \omega_{\gcd(n, m)}$ instead of
  $\lambda_2^{2a} \omega_{\gcd(n, m)}^{-1}$.

We verify joint non-vacuity of all Section 4 and Lemma 4.1 (`BipartiteParams`) hypotheses at
$(n, m) = (3, 2)$, $(3, 3)$, and $(2, 3)$, refute the literal printed `:532` $J_2$ matrix and its
induced Lemma 4.1 action at $(3, 2)$ and $(2, 3)$, refute the literal printed forms of
Lemma 4.5(i) at $(3, 2)$ and Lemma 4.8(iii) at $(3, 3)$, and prove the exact equivalence thresholds
$n \le 2$, $m \le 2$, and $\gcd(n, m) \le 2$ under which the printed identities agree with the
true ones.

All results are proved unconditionally under standard Lean axioms.

## Source correspondence

* `arXiv:2606.08215v1`, Section 4: Lemma 4.5(i) (`\label{lemma 2.3}`, lines 813 and 835) and
  Lemma 4.8(iii) (`\label{lemma 3.4}`, line 974).
-/

public section

namespace Papers.arxiv_2606_08215

/-! ### Private arithmetic and root-of-unity helpers -/

private lemma omega_inv_eq_omega_iff (k : ℕ) [NeZero k] : (omega k)⁻¹ = omega k ↔ k ≤ 2 := by
  have hne : omega k ≠ 0 := omega_ne_zero k
  have hsq : (omega k)⁻¹ = omega k ↔ (omega k) ^ (2 : ℤ) = 1 := by
    constructor
    · intro h
      calc
        (omega k) ^ (2 : ℤ) = omega k * omega k := by rw [zpow_two]
        _ = (omega k)⁻¹ * omega k := by rw [h]
        _ = 1 := inv_mul_cancel₀ hne
    · intro h
      have h2 : omega k * omega k = 1 := by rwa [zpow_two] at h
      exact inv_eq_of_mul_eq_one_right h2
  rw [hsq, omega_zpow_eq_one_iff]
  have hk_pos : 0 < k := NeZero.pos k
  constructor
  · intro hdvd
    exact Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hdvd)
  · intro hle
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩

private lemma unitary_coe_ne_zero (z : unitary ℂ) : z.1 ≠ 0 :=
  right_ne_zero_of_mul_eq_one (Unitary.coe_star_mul_self z)

private lemma unitary_coe_inv_val (z : unitary ℂ) : (z⁻¹).1 = z.1⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one])

/-! ### Non-vacuity under all Section 4 and Lemma 4.1 hypotheses -/

/-- Joint non-vacuity at $(n, m) = (3, 2)$: the total dimension $6 \equiv 2 \pmod{4}$ yields a
splitting `Ω` of `projCliffordExtension ![3, 2]` and extracted `BipartiteParams Ω`. -/
theorem exists_bipartiteParams_3_2 :
    ∃ (Ω : (projCliffordExtension ![3, 2]).Splitting), Nonempty (BipartiteParams Ω) := by
  have hmod : (∏ i : Fin 2, (![3, 2] : Fin 2 → ℕ) i) % 4 = 2 := by
    rw [Fin.prod_univ_two]
    decide
  obtain ⟨Ω⟩ := two_mod_four_nonempty_projCliffordSplitting ![3, 2] hmod
  exact ⟨Ω, ⟨extractBipartitePhases Ω⟩⟩

/-- Joint non-vacuity at $(n, m) = (3, 3)$: the odd total dimension $9$ yields a splitting `Ω`
of `projCliffordExtension ![3, 3]` and extracted `BipartiteParams Ω`. -/
theorem exists_bipartiteParams_3_3 :
    ∃ (Ω : (projCliffordExtension ![3, 3]).Splitting), Nonempty (BipartiteParams Ω) := by
  have hodd : Odd (∏ i : Fin 2, (![3, 3] : Fin 2 → ℕ) i) := by
    rw [Fin.prod_univ_two]
    decide
  obtain ⟨Ω⟩ := oddOrderProjClifford_nonempty_splitting ![3, 3] hodd
  exact ⟨Ω, ⟨extractBipartitePhases Ω⟩⟩

/-- Joint non-vacuity at $(n, m) = (2, 3)$: the total dimension $6 \equiv 2 \pmod{4}$ yields a
splitting `Ω` of `projCliffordExtension ![2, 3]` and extracted `BipartiteParams Ω`. -/
theorem exists_bipartiteParams_2_3 :
    ∃ (Ω : (projCliffordExtension ![2, 3]).Splitting), Nonempty (BipartiteParams Ω) := by
  have hmod : (∏ i : Fin 2, (![2, 3] : Fin 2 → ℕ) i) % 4 = 2 := by
    rw [Fin.prod_univ_two]
    decide
  obtain ⟨Ω⟩ := two_mod_four_nonempty_projCliffordSplitting ![2, 3] hmod
  exact ⟨Ω, ⟨extractBipartitePhases Ω⟩⟩

/-! ### Algebraic root cause on line 835 -/

/-- Exact sign-agreement criterion for the inverse Weyl commutation written on line 835:
$P_n^{-1} Q_n^{-1} = \omega_n Q_n^{-1} P_n^{-1}$ holds if and only if $n \le 2$. -/
theorem line_835_inv_weyl_comm_iff_le_two (n : ℕ) [NeZero n] :
    (pauliP n)⁻¹ * (pauliQ n)⁻¹ = omegaUnit n * ((pauliQ n)⁻¹ * (pauliP n)⁻¹) ↔ n ≤ 2 := by
  rw [pauliP_inv_mul_pauliQ_inv, mul_left_inj]
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  rw [omegaUnit_def, scalarUnit_inv]
  constructor
  · intro h
    have hinj : (⟨omega n, omega_mem_unitary n⟩ : unitary ℂ)⁻¹ =
        ⟨omega n, omega_mem_unitary n⟩ :=
      scalarUnit_injective (Fin n) h
    have hval : (omega n)⁻¹ = omega n := by
      simpa [unitary_coe_inv_val] using congrArg Subtype.val hinj
    exact (omega_inv_eq_omega_iff n).mp hval
  · intro hle
    have hval : (omega n)⁻¹ = omega n := (omega_inv_eq_omega_iff n).mpr hle
    congr 1
    exact Subtype.ext (by simpa [unitary_coe_inv_val] using hval)

/-- Disproof of the literal inverse Weyl commutation on line 835 for general $n \ge 2$,
witnessed at $n = 3$. -/
theorem not_line_835_inv_weyl_comm :
    ¬ (∀ (n : ℕ) [NeZero n], 2 ≤ n →
      (pauliP n)⁻¹ * (pauliQ n)⁻¹ = omegaUnit n * ((pauliQ n)⁻¹ * (pauliP n)⁻¹)) := by
  intro h
  have h3 := (line_835_inv_weyl_comm_iff_le_two 3).mp (h 3 (by decide))
  omega

/-! ### Sharp sign-agreement characterizations for Lemma 4.5(i) and Lemma 4.8(iii) -/

/-- Sharp characterization of when the literal printed relation of Lemma 4.5(i) holds:
$\mu_2 \mu_1^{-1} = \lambda_2^2 \omega_n$ holds if and only if $n \le 2$. -/
theorem literal_lemma_4_5_i_iff_le_two {n m : ℕ} [NeZero n] [NeZero m]
    {Ω : (projCliffordExtension ![n, m]).Splitting} (p : BipartiteParams Ω) :
    p.mu2.1 * p.mu1.1⁻¹ = p.lam2.1 ^ 2 * omega n ↔ n ≤ 2 := by
  rw [(bipartite_phase_relations p).1.2]
  have hpow_ne : p.lam2.1 ^ 2 ≠ 0 := pow_ne_zero 2 (unitary_coe_ne_zero p.lam2)
  rw [mul_right_inj' hpow_ne, omega_inv_eq_omega_iff n]

/-- Sharp characterization of when the literal printed relation of Lemma 4.8(iii) holds:
$\nu_4^2 = \lambda_2^{2a} \omega_{\gcd(n, m)}$ holds if and only if $\gcd(n, m) \le 2$. -/
theorem literal_lemma_4_8_iii_iff_gcd_le_two {n m : ℕ} [NeZero n] [NeZero m]
    {Ω : (projCliffordExtension ![n, m]).Splitting} (p : BipartiteParams Ω) :
    p.nu4.1 ^ 2 = p.lam2.1 ^ (2 * (n / Nat.gcd n m)) * omega (Nat.gcd n m) ↔
      Nat.gcd n m ≤ 2 := by
  rw [(bipartite_simplified_phase_relations p).2.2]
  have hpow_ne : p.lam2.1 ^ (2 * (n / Nat.gcd n m)) ≠ 0 :=
    pow_ne_zero _ (unitary_coe_ne_zero p.lam2)
  have hd_nz : NeZero (Nat.gcd n m) := ⟨Nat.gcd_ne_zero_left (NeZero.ne n)⟩
  rw [mul_right_inj' hpow_ne]
  exact @omega_inv_eq_omega_iff (Nat.gcd n m) hd_nz

/-! ### Counterexample disproofs under standard Lean axioms -/

/-- Pointwise refutation of the literal printed Lemma 4.5(i) at $(n, m) = (3, 2)$: for every
splitting `Ω` of `projCliffordExtension ![3, 2]` and `p : BipartiteParams Ω`,
$\mu_2 \mu_1^{-1} \ne \lambda_2^2 \omega_3$. -/
theorem refute_literal_lemma_4_5_i_at_3_2
    (Ω : (projCliffordExtension ![3, 2]).Splitting) (p : BipartiteParams Ω) :
    p.mu2.1 * p.mu1.1⁻¹ ≠ p.lam2.1 ^ 2 * omega 3 := by
  intro h
  have hle := (literal_lemma_4_5_i_iff_le_two p).mp h
  omega

/-- Refutation of the universal literal statement of Lemma 4.5(i) (`\label{lemma 2.3}`,
line 813) under all standing Section 4 hypotheses $n, m \ge 2$, witnessed at $(n, m) = (3, 2)$. -/
theorem not_literal_lemma_4_5_i :
    ¬ (∀ {n m : ℕ} [NeZero n] [NeZero m], 2 ≤ n → 2 ≤ m →
      ∀ (Ω : (projCliffordExtension ![n, m]).Splitting) (p : BipartiteParams Ω),
        p.mu2.1 * p.mu1.1⁻¹ = p.lam2.1 ^ 2 * omega n) := by
  intro h
  obtain ⟨Ω, ⟨p⟩⟩ := exists_bipartiteParams_3_2
  exact refute_literal_lemma_4_5_i_at_3_2 Ω p (h (n := 3) (m := 2) (by decide) (by decide) Ω p)

/-- Pointwise refutation of the literal printed Lemma 4.8(iii) at $(n, m) = (3, 3)$: for every
splitting `Ω` of `projCliffordExtension ![3, 3]` and `p : BipartiteParams Ω`,
$\nu_4^2 \ne \lambda_2^{2(3 / \gcd(3, 3))} \omega_{\gcd(3, 3)}$. -/
theorem refute_literal_lemma_4_8_iii_at_3_3
    (Ω : (projCliffordExtension ![3, 3]).Splitting) (p : BipartiteParams Ω) :
    p.nu4.1 ^ 2 ≠ p.lam2.1 ^ (2 * (3 / Nat.gcd 3 3)) * omega (Nat.gcd 3 3) := by
  intro h
  have hle := (literal_lemma_4_8_iii_iff_gcd_le_two p).mp h
  have hgcd : Nat.gcd 3 3 = 3 := by decide
  omega

/-- Refutation of the universal literal statement of Lemma 4.8(iii) (`\label{lemma 3.4}`,
line 974) under all standing Section 4 hypotheses $n, m \ge 2$, witnessed at $(n, m) = (3, 3)$. -/
theorem not_literal_lemma_4_8_iii :
    ¬ (∀ {n m : ℕ} [NeZero n] [NeZero m], 2 ≤ n → 2 ≤ m →
      ∀ (Ω : (projCliffordExtension ![n, m]).Splitting) (p : BipartiteParams Ω),
        p.nu4.1 ^ 2 = p.lam2.1 ^ (2 * (n / Nat.gcd n m)) * omega (Nat.gcd n m)) := by
  intro h
  obtain ⟨Ω, ⟨p⟩⟩ := exists_bipartiteParams_3_3
  exact refute_literal_lemma_4_8_iii_at_3_3 Ω p (h (n := 3) (m := 3) (by decide) (by decide) Ω p)

/-! ### Boundary cases where the literal printed identities hold -/

/-- At $(n, m) = (2, 3)$, $n = 2 \le 2$ and $\gcd(2, 3) = 1 \le 2$, so both literal printed
relations agree with the corrected identities. -/
theorem literal_lemmas_hold_at_2_3
    (Ω : (projCliffordExtension ![2, 3]).Splitting) (p : BipartiteParams Ω) :
    p.mu2.1 * p.mu1.1⁻¹ = p.lam2.1 ^ 2 * omega 2 ∧
      p.nu4.1 ^ 2 = p.lam2.1 ^ (2 * (2 / Nat.gcd 2 3)) * omega (Nat.gcd 2 3) :=
  ⟨(literal_lemma_4_5_i_iff_le_two p).mpr (by decide),
    (literal_lemma_4_8_iii_iff_gcd_le_two p).mpr (by decide)⟩

/-- At $(n, m) = (3, 2)$, $\gcd(3, 2) = 1 \le 2$, so literal Lemma 4.8(iii) still holds even
though literal Lemma 4.5(i) fails. -/
theorem literal_lemma_4_8_iii_holds_at_3_2
    (Ω : (projCliffordExtension ![3, 2]).Splitting) (p : BipartiteParams Ω) :
    p.nu4.1 ^ 2 = p.lam2.1 ^ (2 * (3 / Nat.gcd 3 2)) * omega (Nat.gcd 3 2) :=
  (literal_lemma_4_8_iii_iff_gcd_le_two p).mpr (by decide)

/-! ### Line 532 $J_2$ matrix discrepancy and failure of Lemma 4.1 -/

/-- Literal $2 \times 2$ matrix printed on line 532 of `semidirect-composite_12.1.tex`:
$\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$, which is `-J2` relative to Definition 2.3. -/
def J2_line532 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![0, -1], ![1, 0]]

@[simp] theorem J2_line532_zero_zero : J2_line532 0 0 = 0 := by rfl
@[simp] theorem J2_line532_zero_one : J2_line532 0 1 = -1 := by rfl
@[simp] theorem J2_line532_one_zero : J2_line532 1 0 = 1 := by rfl
@[simp] theorem J2_line532_one_one : J2_line532 1 1 = 0 := by rfl

/-- The literal line 532 matrix `J2_line532` equals `-J2`. -/
theorem J2_line532_eq_neg : J2_line532 = -J2 := by
  ext α β
  fin_cases α <;> fin_cases β <;> simp

/-- Disproof that the literal line 532 matrix equals Definition 2.3's `J2`. -/
theorem J2_line532_ne_J2 : J2_line532 ≠ J2 := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp at h01

private lemma J2_line532_symp : J2_line532.transpose * J2 * J2_line532 = J2 := by
  ext α β
  fin_cases α <;> fin_cases β <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Bipartite `SMat` representative for $\beta$ built with the literal line 532 `J2_line532`. -/
def smatBeta_line532 (n m : ℕ) : SMat ![n, m] where
  blk i j := if i = 0 ∧ j = 0 then J2_line532 else if i = j then 1 else 0

/-- Bipartite `SMat` representative for $\beta'$ built with the literal line 532 `J2_line532`. -/
def smatBeta'_line532 (n m : ℕ) : SMat ![n, m] where
  blk i j := if i = 1 ∧ j = 1 then J2_line532 else if i = j then 1 else 0

@[simp] theorem smatBeta_line532_blk (n m : ℕ) (i j : Fin 2) :
    (smatBeta_line532 n m).blk i j =
      if i = 0 ∧ j = 0 then J2_line532 else if i = j then 1 else 0 := by rfl

@[simp] theorem smatBeta'_line532_blk (n m : ℕ) (i j : Fin 2) :
    (smatBeta'_line532 n m).blk i j =
      if i = 1 ∧ j = 1 then J2_line532 else if i = j then 1 else 0 := by rfl

private lemma smatBeta_line532_symp (n m : ℕ) [NeZero n] [NeZero m] :
    ((smatBeta_line532 n m).adjoint * SMat.J ![n, m] *
      smatBeta_line532 n m).Congruent (SMat.J ![n, m]) := by
  have heq : (smatBeta_line532 n m).adjoint * SMat.J ![n, m] * smatBeta_line532 n m =
      SMat.J ![n, m] := SMat.ext fun i l ↦ by
    fin_cases i <;> fin_cases l <;> simp [Fin.sum_univ_two, J2_line532_symp]
  rw [heq]
  exact SMat.congruent_refl _

private lemma smatBeta'_line532_symp (n m : ℕ) [NeZero n] [NeZero m] :
    ((smatBeta'_line532 n m).adjoint * SMat.J ![n, m] *
      smatBeta'_line532 n m).Congruent (SMat.J ![n, m]) := by
  have heq : (smatBeta'_line532 n m).adjoint * SMat.J ![n, m] * smatBeta'_line532 n m =
      SMat.J ![n, m] := SMat.ext fun i l ↦ by
    fin_cases i <;> fin_cases l <;> simp [Fin.sum_univ_two, J2_line532_symp]
  rw [heq]
  exact SMat.congruent_refl _

/-- Symplectic element $\beta$ constructed using the literal line 532 `J2_line532`. -/
def spBeta_line532 (n m : ℕ) [NeZero n] [NeZero m] : Sp ![n, m] :=
  Sp.mkOfSMat (smatBeta_line532 n m) (smatBeta_line532_symp n m)

/-- Symplectic element $\beta'$ constructed using the literal line 532 `J2_line532`. -/
def spBeta'_line532 (n m : ℕ) [NeZero n] [NeZero m] : Sp ![n, m] :=
  Sp.mkOfSMat (smatBeta'_line532 n m) (smatBeta'_line532_symp n m)

private lemma int_dvd_two_iff (k : ℕ) [NeZero k] : (k : ℤ) ∣ 2 ↔ k ≤ 2 := by
  have hk_pos : 0 < k := NeZero.pos k
  constructor
  · intro h
    exact Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h)
  · intro hle
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩

/-- Exact equality criterion in `Sp ![n, m]`: `spBeta_line532 n m = spBeta n m` iff `n ≤ 2`. -/
theorem spBeta_line532_eq_spBeta_iff (n m : ℕ) [NeZero n] [NeZero m] :
    spBeta_line532 n m = spBeta n m ↔ n ≤ 2 := by
  rw [spBeta_line532, spBeta_def, Sp.mkOfSMat_eq_iff, SMat.congruent_iff_gcd]
  constructor
  · intro h
    have h01 := h 0 0 0 1
    simp only [smatBeta_line532_blk, smatBeta_blk, Nat.gcd_self,
      and_self, ↓reduceIte, J2_line532_zero_one, J2_zero_one] at h01
    have h2 : (n : ℤ) ∣ 2 := by
      have : (-1 : ℤ) - 1 = -2 := by norm_num
      rw [this] at h01
      exact dvd_neg.mp h01
    exact (int_dvd_two_iff n).mp h2
  · intro hn i j α β
    have h2 : (n : ℤ) ∣ 2 := (int_dvd_two_iff n).mpr hn
    fin_cases i <;> fin_cases j <;> fin_cases α <;> fin_cases β <;>
      first
      | (simp [smatBeta_line532_blk, smatBeta_blk]; done)
      | simpa [smatBeta_line532_blk, smatBeta_blk] using h2

/-- Exact equality criterion in `Sp ![n, m]`: `spBeta'_line532 n m = spBeta' n m` iff `m ≤ 2`. -/
theorem spBeta'_line532_eq_spBeta'_iff (n m : ℕ) [NeZero n] [NeZero m] :
    spBeta'_line532 n m = spBeta' n m ↔ m ≤ 2 := by
  rw [spBeta'_line532, spBeta'_def, Sp.mkOfSMat_eq_iff, SMat.congruent_iff_gcd]
  constructor
  · intro h
    have h01 := h 1 1 0 1
    simp only [smatBeta'_line532_blk, smatBeta'_blk,
      Nat.gcd_self, and_self, ↓reduceIte, J2_line532_zero_one, J2_zero_one] at h01
    have h2 : (m : ℤ) ∣ 2 := by
      have : (-1 : ℤ) - 1 = -2 := by norm_num
      rw [this] at h01
      exact dvd_neg.mp h01
    exact (int_dvd_two_iff m).mp h2
  · intro hm i j α β
    have h2 : (m : ℤ) ∣ 2 := (int_dvd_two_iff m).mpr hm
    fin_cases i <;> fin_cases j <;> fin_cases α <;> fin_cases β <;>
      first
      | (simp [smatBeta'_line532_blk, smatBeta'_blk]; done)
      | simpa [smatBeta'_line532_blk, smatBeta'_blk] using h2

private lemma ediv_self_z (k : ℕ) [NeZero k] : (k : ℤ) / (k : ℤ) = 1 :=
  Int.ediv_self (Nat.cast_ne_zero.mpr (NeZero.ne k))

private lemma smatBeta_line532_act_P1 (n m : ℕ) [NeZero n] [NeZero m] :
    (smatBeta_line532 n m).actFst ![1, 0] ![0, 0] = ![0, 0] ∧
      (smatBeta_line532 n m).actSnd ![1, 0] ![0, 0] = ![1, 0] :=
  ⟨by ext i; fin_cases i <;> simp [SMat.actFst_apply, Fin.sum_univ_two, ediv_self_z],
   by ext i; fin_cases i <;> simp [SMat.actSnd_apply, Fin.sum_univ_two, ediv_self_z]⟩

private lemma smatBeta'_line532_act_P2 (n m : ℕ) [NeZero n] [NeZero m] :
    (smatBeta'_line532 n m).actFst ![0, 1] ![0, 0] = ![0, 0] ∧
      (smatBeta'_line532 n m).actSnd ![0, 1] ![0, 0] = ![0, 1] :=
  ⟨by ext i; fin_cases i <;> simp [SMat.actFst_apply, Fin.sum_univ_two, ediv_self_z],
   by ext i; fin_cases i <;> simp [SMat.actSnd_apply, Fin.sum_univ_two, ediv_self_z]⟩

/-- Sharp characterization of when `Ω (spBeta_line532 n m)` satisfies the Lemma 4.1
(`first_form`, line 560) action on $P_n \otimes I_m$: it holds if and only if $n \le 2$. -/
theorem line532_beta_first_form_iff_le_two {n m : ℕ} [NeZero n] [NeZero m]
    (Ω : (projCliffordExtension ![n, m]).Splitting) :
    (∃ μ₁ : unitary ℂ, (Ω (spBeta_line532 n m)).1 (genP1 n m).1 =
      μ₁.1 • ((genQ1 n m)⁻¹).1) ↔ n ≤ 2 := by
  constructor
  · rintro ⟨μ₁, hμ⟩
    have hs : IsSympAction ![n, m] (Ω (spBeta_line532 n m)).1 (spBeta_line532 n m) := by
      have hr := Ω.rightHom_splitting (spBeta_line532 n m)
      rw [projCliffordExtension_rightHom] at hr
      exact (projCliffordToSp_eq_iff ![n, m] _ _).mp hr
    rw [isSympAction_def] at hs
    obtain ⟨z, hz⟩ := hs (smatBeta_line532 n m)
      (Sp.mkOfSMat_val (smatBeta_line532 n m) (smatBeta_line532_symp n m)).symm
      ![1, 0] ![0, 0]
    have hact := smatBeta_line532_act_P1 n m
    rw [hact.1, hact.2, ← genP1_def, ← genQ1_def] at hz
    have hunit : scalarUnit (MultiIdx ![n, m]) z * genQ1 n m =
        scalarUnit (MultiIdx ![n, m]) μ₁ * (genQ1 n m)⁻¹ := by
      apply Subtype.ext
      rw [scalarUnit_mul_val, scalarUnit_mul_val, ← hμ]
      simpa [scalarUnit_mul_val] using hz.symm
    rw [genQ1_inv, genQ1_def, scalarUnit_mul_weylOp_eq_iff] at hunit
    have h1 : ((1 : ℤ) : ZMod n) = ((-1 : ℤ) : ZMod n) := (hunit.2 0).2
    have hdvd : (n : ℤ) ∣ 2 := by
      have hsub : (((1 : ℤ) - (-1 : ℤ) : ℤ) : ZMod n) = 0 := by
        rw [Int.cast_sub, sub_eq_zero]
        exact h1
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
      simpa using hsub
    exact (int_dvd_two_iff n).mp hdvd
  · intro hn
    have hsp : spBeta_line532 n m = spBeta n m := (spBeta_line532_eq_spBeta_iff n m).mpr hn
    let p := extractBipartitePhases Ω
    refine ⟨p.mu1, ?_⟩
    rw [hsp]
    exact p.beta_P1

/-- Sharp characterization of when `Ω (spBeta'_line532 n m)` satisfies the Lemma 4.1
(`first_form`, line 570) action on $I_n \otimes P_m$: it holds if and only if $m \le 2$. -/
theorem line532_beta'_first_form_iff_le_two {n m : ℕ} [NeZero n] [NeZero m]
    (Ω : (projCliffordExtension ![n, m]).Splitting) :
    (∃ μ'₃ : unitary ℂ, (Ω (spBeta'_line532 n m)).1 (genP2 n m).1 =
      μ'₃.1 • ((genQ2 n m)⁻¹).1) ↔ m ≤ 2 := by
  constructor
  · rintro ⟨μ'₃, hμ⟩
    have hs : IsSympAction ![n, m] (Ω (spBeta'_line532 n m)).1 (spBeta'_line532 n m) := by
      have hr := Ω.rightHom_splitting (spBeta'_line532 n m)
      rw [projCliffordExtension_rightHom] at hr
      exact (projCliffordToSp_eq_iff ![n, m] _ _).mp hr
    rw [isSympAction_def] at hs
    obtain ⟨z, hz⟩ := hs (smatBeta'_line532 n m)
      (Sp.mkOfSMat_val (smatBeta'_line532 n m) (smatBeta'_line532_symp n m)).symm
      ![0, 1] ![0, 0]
    have hact := smatBeta'_line532_act_P2 n m
    rw [hact.1, hact.2, ← genP2_def, ← genQ2_def] at hz
    have hunit : scalarUnit (MultiIdx ![n, m]) z * genQ2 n m =
        scalarUnit (MultiIdx ![n, m]) μ'₃ * (genQ2 n m)⁻¹ := by
      apply Subtype.ext
      rw [scalarUnit_mul_val, scalarUnit_mul_val, ← hμ]
      simpa [scalarUnit_mul_val] using hz.symm
    rw [genQ2_inv, genQ2_def, scalarUnit_mul_weylOp_eq_iff] at hunit
    have h1 : ((1 : ℤ) : ZMod m) = ((-1 : ℤ) : ZMod m) := (hunit.2 1).2
    have hdvd : (m : ℤ) ∣ 2 := by
      have hsub : (((1 : ℤ) - (-1 : ℤ) : ℤ) : ZMod m) = 0 := by
        rw [Int.cast_sub, sub_eq_zero]
        exact h1
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
      simpa using hsub
    exact (int_dvd_two_iff m).mp hdvd
  · intro hm
    have hsp : spBeta'_line532 n m = spBeta' n m := (spBeta'_line532_eq_spBeta'_iff n m).mpr hm
    let p := extractBipartitePhases Ω
    refine ⟨p.mu'3, ?_⟩
    rw [hsp]
    exact p.beta'_P2

/-- Pointwise refutation of the literal line 532 `J2_line532` in Lemma 4.1 (`:560`) at
$(n, m) = (3, 2)$. -/
theorem refute_line532_beta_first_form_at_3_2
    (Ω : (projCliffordExtension ![3, 2]).Splitting) :
    ¬ ∃ μ₁ : unitary ℂ, (Ω (spBeta_line532 3 2)).1 (genP1 3 2).1 =
      μ₁.1 • ((genQ1 3 2)⁻¹).1 := by
  intro h
  have hle := (line532_beta_first_form_iff_le_two Ω).mp h
  omega

/-- Universal refutation of Lemma 4.1 (`:560`) under the literal line 532 matrix `J2_line532`
and all standing hypotheses $n, m \ge 2$, witnessed at $(n, m) = (3, 2)$ using
`exists_bipartiteParams_3_2`. -/
theorem not_line532_beta_first_form :
    ¬ (∀ {n m : ℕ} [NeZero n] [NeZero m], 2 ≤ n → 2 ≤ m →
      ∀ (Ω : (projCliffordExtension ![n, m]).Splitting),
        ∃ μ₁ : unitary ℂ, (Ω (spBeta_line532 n m)).1 (genP1 n m).1 =
          μ₁.1 • ((genQ1 n m)⁻¹).1) := by
  intro h
  obtain ⟨Ω, _⟩ := exists_bipartiteParams_3_2
  exact refute_line532_beta_first_form_at_3_2 Ω (h (n := 3) (m := 2) (by decide) (by decide) Ω)

/-- Universal refutation of Lemma 4.1 (`:570`) under the literal line 532 matrix `J2_line532`
and all standing hypotheses $n, m \ge 2$, witnessed at $(n, m) = (2, 3)$ using
`exists_bipartiteParams_2_3`. -/
theorem not_line532_beta'_first_form :
    ¬ (∀ {n m : ℕ} [NeZero n] [NeZero m], 2 ≤ n → 2 ≤ m →
      ∀ (Ω : (projCliffordExtension ![n, m]).Splitting),
        ∃ μ'₃ : unitary ℂ, (Ω (spBeta'_line532 n m)).1 (genP2 n m).1 =
          μ'₃.1 • ((genQ2 n m)⁻¹).1) := by
  intro h
  obtain ⟨Ω, _⟩ := exists_bipartiteParams_2_3
  have hle := (line532_beta'_first_form_iff_le_two Ω).mp
    (h (n := 2) (m := 3) (by decide) (by decide) Ω)
  omega

end Papers.arxiv_2606_08215
