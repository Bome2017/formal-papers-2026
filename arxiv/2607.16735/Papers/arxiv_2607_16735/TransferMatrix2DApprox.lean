module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16735.Approx2DFreeEnergy
public import Papers.arxiv_2607_16735.TransferMatrix2DExact

/-!
# Small-Angle Approximate 2D Ising Transfer Matrix and Appendix A Identities

Appendix A hyperbolic identities relating $\omega_a$ and $\eta$, prefactor reductions, and the
small-angle approximate transfer matrix $\mathcal{T}_a$ together with its exponential form,
Pauli-polynomial form, spin-flip commutation, and $Y^{\otimes n}$-conjugation
(`arXiv:2607.16735v1`, `manuscript_v6.0.tex`).

## Source correspondence
In `manuscript_v6.0.tex` (`arXiv:2607.16735v1`):
- Section III.B (`lines 241–288`): `omega2DApprox`, `transfer2DApprox`,
  `transfer2DApprox_eq_exp_form`, `transfer2DApprox_eq_pauli_form`,
  `commute_spinFlipOp_transfer2DApprox`,
  `prod_pauliYSite_mul_transfer2DApprox_mul_prod_pauliYSite`.
- Appendix A (`\label{app:omega_eta}`, `lines 439–468`): `omega2DApprox_eq_half_log` through
  `two_mul_cosh_two_omega2DApprox_mul_cosh_two_eta2D`, `kappa2D_eq_two_div_cosh_mul_cosh`,
  and prefactor identities `prefactor_omega2DApprox_eq_sqrt`, `prefactor_eta2D_eq_sqrt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16735

open ProbabilityTheory QuantumInformation Matrix Complex
open scoped Matrix BigOperators ComplexOrder

private lemma exp2ab_sq (a b : ℝ) : Real.exp (2 * a * b) ^ 2 = Real.exp (4 * a * b) := by
  rw [sq, ← Real.exp_add]; congr 1; ring

private lemma list_smul_prod_approx {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (c : ℂ)
    (f : Fin n → Matrix α α ℂ) :
    (List.ofFn fun k ↦ c • f k).prod = c ^ n • (List.ofFn f).prod := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, pow_succ', smul_mul_smul_comm, List.ofFn_succ,
      List.prod_cons]

/-! ### Appendix A identities and approximate transfer matrix $\mathcal{T}_a$ -/
section SmallAngleApproximation

/-- Approximate transfer angle $\omega_a(\beta, J, H) = \mathrm{artanh}(1 / (\cosh(2\beta H)
e^{2\beta J}))$. -/
noncomputable def omega2DApprox (β J H : ℝ) : ℝ :=
  Real.artanh (1 / (Real.cosh (2 * β * H) * Real.exp (2 * β * J)))

/-- Definitional equation for `omega2DApprox`. -/
theorem omega2DApprox_def (β J H : ℝ) :
    omega2DApprox β J H = Real.artanh (1 / (Real.cosh (2 * β * H) * Real.exp (2 * β * J))) := by
  rfl

private lemma omega2DApprox_Ioo {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    1 / (Real.cosh (2 * β * H) * Real.exp (2 * β * J)) ∈ Set.Ioo 0 1 :=
  have h1 : 1 < Real.cosh (2 * β * H) * Real.exp (2 * β * J) :=
    one_lt_mul_of_le_of_lt (Real.one_le_cosh _) (Real.one_lt_exp_iff.mpr (by linarith))
  ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr h1⟩

private lemma ce4_sub_one_pos {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    0 < Real.cosh (2 * β * H) ^ 2 * Real.exp (4 * β * J) - 1 := by
  have h1 : 1 ≤ Real.cosh (2 * β * H) ^ 2 := one_le_pow₀ (Real.one_le_cosh (2 * β * H))
  have h2 : 1 < Real.exp (4 * β * J) := Real.one_lt_exp_iff.mpr (by linarith); nlinarith

/-- Positivity of `omega2DApprox` for $0 < \beta J$. -/
theorem omega2DApprox_pos {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) : 0 < omega2DApprox β J H := by
  rw [omega2DApprox_def]; exact Real.artanh_pos (omega2DApprox_Ioo hβJ H)

/-- Hyperbolic tangent of `omega2DApprox` for $0 < \beta J$. -/
theorem tanh_omega2DApprox {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    Real.tanh (omega2DApprox β J H) = 1 / (Real.cosh (2 * β * H) * Real.exp (2 * β * J)) := by
  rw [omega2DApprox_def]
  exact Real.tanh_artanh (Set.Ioo_subset_Ioo_left (by norm_num) (omega2DApprox_Ioo hβJ H))

/-- Hyperbolic cotangent of $\omega_a$ for $0 < \beta J$. -/
theorem coth_omega2DApprox {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    Real.coth (omega2DApprox β J H) = Real.cosh (2 * β * H) * Real.exp (2 * β * J) := by
  rw [Real.coth_eq_inv_tanh, tanh_omega2DApprox hβJ, one_div, inv_inv]

/-- Logarithmic form of $\omega_a$ for $0 < \beta J$. -/
theorem omega2DApprox_eq_half_log {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    omega2DApprox β J H = (1 / 2) * Real.log
      ((Real.cosh (2 * β * H) * Real.exp (2 * β * J) + 1) /
        (Real.cosh (2 * β * H) * Real.exp (2 * β * J) - 1)) := by
  have hx := Set.Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0) (omega2DApprox_Ioo hβJ H)
  have h1 : 1 < Real.cosh (2 * β * H) * Real.exp (2 * β * J) :=
    (div_lt_one (by positivity)).mp hx.2
  rw [omega2DApprox_def, Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩]
  congr 2
  have hne1 : Real.cosh (2 * β * H) * Real.exp (2 * β * J) ≠ 0 := by positivity
  have hne2 : Real.cosh (2 * β * H) * Real.exp (2 * β * J) - 1 ≠ 0 := (sub_pos.mpr h1).ne'
  field_simp [hne1, hne2]

/-- Hyperbolic sine of $\omega_a$ for $0 < \beta J$. -/
theorem sinh_omega2DApprox {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    Real.sinh (omega2DApprox β J H) =
      1 / √(Real.cosh (2 * β * H) ^ 2 * Real.exp (4 * β * J) - 1) := by
  have hx := Set.Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0) (omega2DApprox_Ioo hβJ H)
  have hr := ce4_sub_one_pos hβJ H
  have hs : 1 - (1 / (Real.cosh (2 * β * H) * Real.exp (2 * β * J))) ^ 2 =
      (Real.cosh (2 * β * H) ^ 2 * Real.exp (4 * β * J) - 1) /
        (Real.cosh (2 * β * H) * Real.exp (2 * β * J)) ^ 2 := by
    rw [mul_pow, ← exp2ab_sq]; field_simp [(Real.cosh_pos _).ne', (Real.exp_pos _).ne']
  rw [omega2DApprox_def, Real.sinh_artanh hx, hs, Real.sqrt_div hr.le, Real.sqrt_sq (by positivity)]
  field_simp [(Real.cosh_pos _).ne', (Real.exp_pos _).ne', (Real.sqrt_pos.2 hr).ne']

/-- Hyperbolic cosine of $\omega_a$ for $0 < \beta J$. -/
theorem cosh_omega2DApprox {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    Real.cosh (omega2DApprox β J H) = Real.cosh (2 * β * H) * Real.exp (2 * β * J) /
      √(Real.cosh (2 * β * H) ^ 2 * Real.exp (4 * β * J) - 1) := by
  have hc := coth_omega2DApprox hβJ H
  rw [Real.coth_def, div_eq_iff (Real.sinh_ne_zero.mpr (omega2DApprox_pos hβJ H).ne'),
    sinh_omega2DApprox hβJ] at hc; rw [hc]; ring

/-- Double-angle hyperbolic sine $\sinh(2\omega_a)$ for $0 < \beta J$. -/
theorem sinh_two_omega2DApprox {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    Real.sinh (2 * omega2DApprox β J H) = 2 * Real.cosh (2 * β * H) * Real.exp (2 * β * J) /
      (Real.cosh (2 * β * H) ^ 2 * Real.exp (4 * β * J) - 1) := by
  rw [Real.sinh_two_mul, sinh_omega2DApprox hβJ, cosh_omega2DApprox hβJ, mul_assoc,
    div_mul_div_comm, ← sq, Real.sq_sqrt (ce4_sub_one_pos hβJ H).le]; ring

/-- Double-angle hyperbolic cosine $\cosh(2\omega_a)$ for $0 < \beta J$. -/
theorem cosh_two_omega2DApprox {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    Real.cosh (2 * omega2DApprox β J H) = (Real.cosh (2 * β * H) ^ 2 * Real.exp (4 * β * J) + 1) /
      (Real.cosh (2 * β * H) ^ 2 * Real.exp (4 * β * J) - 1) := by
  rw [Real.cosh_two_mul, sinh_omega2DApprox hβJ, cosh_omega2DApprox hβJ, div_pow, div_pow,
    Real.sq_sqrt (ce4_sub_one_pos hβJ H).le, ← add_div, mul_pow, exp2ab_sq, one_pow]

/-- Inverse hyperbolic tangent representation of `eta2D`. -/
theorem eta2D_eq_artanh (β J H : ℝ) : eta2D β J H = Real.artanh
    ((Real.cosh (2 * β * H) * Real.exp (2 * β * J) - 1) /
      (Real.cosh (2 * β * H) * Real.exp (2 * β * J) + 1)) := by
  set A := Real.cosh (2 * β * H) * Real.exp (2 * β * J); have hA : 0 < A := by positivity
  rw [Real.artanh_eq_half_log ⟨by rw [le_div_iff₀ (by linarith)]; linarith,
    by rw [div_le_one (by linarith)]; linarith⟩, eta2D_def]
  congr 2; field_simp [(by linarith : A + 1 ≠ 0)]; ring

private lemma signed_half_exp_eta2D (β J H s : ℝ) :
    (Real.exp (eta2D β J H) + s * Real.exp (-eta2D β J H)) / 2 =
      (Real.cosh (2 * β * H) * Real.exp (β * J) + s * Real.exp (-(β * J))) /
        (2 * √(Real.cosh (2 * β * H))) := by
  have hexp : Real.exp (eta2D β J H) = √(Real.cosh (2 * β * H)) * Real.exp (β * J) := by
    refine (sq_eq_sq₀ (Real.exp_pos _).le (by positivity)).mp ?_
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, show 2 * eta2D β J H =
        Real.log (Real.cosh (2 * β * H) * Real.exp (2 * β * J)) by rw [eta2D_def]; ring,
      Real.exp_log (by positivity), mul_pow, Real.sq_sqrt (Real.cosh_pos _).le, ← Real.exp_nat_mul]
    ring_nf
  rw [Real.exp_neg, hexp, Real.exp_neg]
  field_simp [(Real.sqrt_pos.2 (Real.cosh_pos _)).ne', (Real.exp_pos _).ne']
  rw [Real.sq_sqrt (Real.cosh_pos _).le]; ring

private lemma signed_half_exp_two_eta2D (β J H s : ℝ) :
    (Real.exp (2 * eta2D β J H) + s * Real.exp (-(2 * eta2D β J H))) / 2 =
      (Real.cosh (2 * β * H) ^ 2 * Real.exp (4 * β * J) + s) /
        (2 * Real.exp (2 * β * J) * Real.cosh (2 * β * H)) := by
  rw [Real.exp_neg, show 2 * eta2D β J H = Real.log (Real.cosh (2 * β * H) * Real.exp (2 * β * J))
    by rw [eta2D_def]; ring, Real.exp_log (by positivity), ← exp2ab_sq]
  field_simp [(Real.cosh_pos _).ne', (Real.exp_pos _).ne']

/-- Hyperbolic sine of `eta2D`. -/
theorem sinh_eta2D (β J H : ℝ) : Real.sinh (eta2D β J H) =
    (Real.cosh (2 * β * H) * Real.exp (β * J) - Real.exp (-(β * J))) /
      (2 * √(Real.cosh (2 * β * H))) := by
  rw [Real.sinh_eq, sub_eq_add_neg, ← neg_one_mul (Real.exp _), signed_half_exp_eta2D, neg_one_mul,
    ← sub_eq_add_neg]

/-- Hyperbolic cosine of `eta2D`. -/
theorem cosh_eta2D (β J H : ℝ) : Real.cosh (eta2D β J H) =
    (Real.cosh (2 * β * H) * Real.exp (β * J) + Real.exp (-(β * J))) /
      (2 * √(Real.cosh (2 * β * H))) := by
  rw [Real.cosh_eq, ← one_mul (Real.exp (-eta2D β J H)), signed_half_exp_eta2D, one_mul]

/-- Double-angle hyperbolic sine $\sinh(2\eta)$. -/
theorem sinh_two_eta2D (β J H : ℝ) : Real.sinh (2 * eta2D β J H) =
    (Real.cosh (2 * β * H) ^ 2 * Real.exp (4 * β * J) - 1) /
      (2 * Real.exp (2 * β * J) * Real.cosh (2 * β * H)) := by
  rw [Real.sinh_eq, sub_eq_add_neg, ← neg_one_mul (Real.exp _), signed_half_exp_two_eta2D,
    ← sub_eq_add_neg]

/-- Double-angle hyperbolic cosine $\cosh(2\eta)$. -/
theorem cosh_two_eta2D (β J H : ℝ) : Real.cosh (2 * eta2D β J H) =
    (Real.cosh (2 * β * H) ^ 2 * Real.exp (4 * β * J) + 1) /
      (2 * Real.exp (2 * β * J) * Real.cosh (2 * β * H)) := by
  rw [Real.cosh_eq, ← one_mul (Real.exp (-(2 * eta2D β J H))), signed_half_exp_two_eta2D]

/-- Duality identity $\tanh\eta = e^{-2\omega_a}$ for $0 < \beta J$. -/
theorem tanh_eta2D_eq_exp_neg_two_omega2DApprox {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    Real.tanh (eta2D β J H) = Real.exp (-2 * omega2DApprox β J H) := by
  set A := Real.cosh (2 * β * H) * Real.exp (2 * β * J)
  have hgt : 1 < A := (div_lt_one (by positivity)).mp (omega2DApprox_Ioo hβJ H).2
  have hAp : 0 < A + 1 := by positivity
  have h1 : Real.cosh (2 * omega2DApprox β J H) + Real.sinh (2 * omega2DApprox β J H) =
      (A + 1) / (A - 1) := by
    rw [cosh_two_omega2DApprox hβJ, sinh_two_omega2DApprox hβJ, ← exp2ab_sq,
      show Real.cosh (2 * β * H) ^ 2 * Real.exp (2 * β * J) ^ 2 = A ^ 2 by dsimp [A]; ring,
      show 2 * Real.cosh (2 * β * H) * Real.exp (2 * β * J) = 2 * A by dsimp [A]; ring]
    field_simp [(by nlinarith : A ^ 2 - 1 ≠ 0), (by linarith : A - 1 ≠ 0)]; ring
  rw [show -2 * omega2DApprox β J H = -(2 * omega2DApprox β J H) by ring, Real.exp_neg,
    ← Real.cosh_add_sinh, h1, inv_div, eta2D_eq_artanh]
  simpa [A] using
    Real.tanh_artanh ⟨(lt_div_iff₀ hAp).mpr (by linarith), (div_lt_one hAp).mpr (by linarith)⟩

/-- Duality identity $\sinh(2\omega_a)\sinh(2\eta) = 1$ for $0 < \beta J$. -/
theorem sinh_two_omega2DApprox_mul_sinh_two_eta2D {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    Real.sinh (2 * omega2DApprox β J H) * Real.sinh (2 * eta2D β J H) = 1 := by
  rw [sinh_two_omega2DApprox hβJ, sinh_two_eta2D, div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero (ce4_sub_one_pos hβJ H).ne' (by positivity))]; ring

/-- Duality identity $\cosh(2\omega_a)\tanh(2\eta) = 1$ for $0 < \beta J$. -/
theorem cosh_two_omega2DApprox_mul_tanh_two_eta2D {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    Real.cosh (2 * omega2DApprox β J H) * Real.tanh (2 * eta2D β J H) = 1 := by
  rw [cosh_two_omega2DApprox hβJ, Real.tanh_eq_sinh_div_cosh, sinh_two_eta2D, cosh_two_eta2D,
    div_div_div_cancel_right₀ (by positivity), div_mul_div_comm]
  convert div_self (mul_ne_zero (ce4_sub_one_pos hβJ H).ne'
    (by positivity : Real.cosh (2 * β * H) ^ 2 * Real.exp (4 * β * J) + 1 ≠ 0)) using 2; ring

/-- Reduction $2\cosh(2\omega_a)\cosh(2\eta) = 4/\kappa(\eta)$ for $0 < \beta J$. -/
theorem two_mul_cosh_two_omega2DApprox_mul_cosh_two_eta2D {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    2 * Real.cosh (2 * omega2DApprox β J H) * Real.cosh (2 * eta2D β J H) =
      4 / kappa2D (eta2D β J H) := by
  have h := cosh_two_omega2DApprox_mul_tanh_two_eta2D hβJ H
  have hsh : Real.sinh (2 * eta2D β J H) ≠ 0 :=
    right_ne_zero_of_mul_eq_one (sinh_two_omega2DApprox_mul_sinh_two_eta2D hβJ H)
  have hc : Real.cosh (2 * omega2DApprox β J H) =
      Real.cosh (2 * eta2D β J H) / Real.sinh (2 * eta2D β J H) := by
    rw [Real.tanh_eq_sinh_div_cosh] at h; field_simp [hsh, (Real.cosh_pos _).ne'] at h ⊢
    linear_combination h
  rw [hc, kappa2D_def]; field_simp [hsh, (Real.cosh_pos _).ne']; ring

/-- Equivalent form $\kappa(\eta) = 2 / (\cosh(2\omega_a)\cosh(2\eta))$ for $0 < \beta J$. -/
theorem kappa2D_eq_two_div_cosh_mul_cosh {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    kappa2D (eta2D β J H) =
      2 / (Real.cosh (2 * omega2DApprox β J H) * Real.cosh (2 * eta2D β J H)) := by
  have h := two_mul_cosh_two_omega2DApprox_mul_cosh_two_eta2D hβJ H
  have hsh : Real.sinh (2 * eta2D β J H) ≠ 0 :=
    right_ne_zero_of_mul_eq_one (sinh_two_omega2DApprox_mul_sinh_two_eta2D hβJ H)
  have hk : kappa2D (eta2D β J H) ≠ 0 := by
    rw [kappa2D_def]
    exact div_ne_zero (mul_ne_zero two_ne_zero hsh) (pow_ne_zero 2 (Real.cosh_pos _).ne')
  have hden : Real.cosh (2 * omega2DApprox β J H) * Real.cosh (2 * eta2D β J H) ≠ 0 :=
    mul_ne_zero (Real.cosh_pos _).ne' (Real.cosh_pos _).ne'
  field_simp [hk, hden] at h ⊢
  linarith

/-- First small-angle prefactor identity for $0 < \beta J$. -/
theorem prefactor_omega2DApprox_eq_sqrt {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    Real.cosh (2 * β * H) * Real.exp (β * J) / Real.cosh (omega2DApprox β J H) =
        Real.exp (-(β * J)) * √(Real.cosh (2 * β * H) ^ 2 * Real.exp (4 * β * J) - 1) ∧
      Real.exp (-(β * J)) * √(Real.cosh (2 * β * H) ^ 2 * Real.exp (4 * β * J) - 1) =
        √(2 * Real.sinh (2 * eta2D β J H) * Real.cosh (2 * β * H)) := by
  have h1 : Real.cosh (2 * β * H) * Real.exp (β * J) / Real.cosh (omega2DApprox β J H) =
      Real.exp (-(β * J)) * √(Real.cosh (2 * β * H) ^ 2 * Real.exp (4 * β * J) - 1) := by
    rw [cosh_omega2DApprox hβJ, Real.exp_neg, show 2 * β * J = β * J + β * J by ring, Real.exp_add]
    field_simp [(Real.cosh_pos _).ne', (Real.exp_pos _).ne']
  refine ⟨h1, ?_⟩
  have hnum : 2 * ((Real.cosh (2 * β * H) ^ 2 * Real.exp (4 * β * J) - 1) /
      (2 * (Real.exp (β * J) * Real.exp (β * J)) * Real.cosh (2 * β * H))) *
        Real.cosh (2 * β * H) =
      (Real.cosh (2 * β * H) ^ 2 * Real.exp (4 * β * J) - 1) / Real.exp (β * J) ^ 2 := by
    field_simp [(Real.cosh_pos _).ne', (Real.exp_pos _).ne']
  rw [sinh_two_eta2D, Real.exp_neg, show 2 * β * J = β * J + β * J by ring, Real.exp_add, hnum,
    Real.sqrt_div (ce4_sub_one_pos hβJ H).le, Real.sqrt_sq (Real.exp_pos _).le]; ring

/-- Second small-angle prefactor identity. -/
theorem prefactor_eta2D_eq_sqrt (β J H : ℝ) :
    (Real.cosh (2 * β * H) * Real.exp (β * J) + Real.exp (-(β * J))) /
      (2 * Real.cosh (eta2D β J H)) = √(Real.cosh (2 * β * H)) := by
  rw [cosh_eta2D]; field_simp [(Real.sqrt_pos.2 (Real.cosh_pos _)).ne',
    (add_pos (mul_pos (Real.cosh_pos _) (Real.exp_pos _)) (Real.exp_pos _)).ne']

/-- Small-angle approximate transfer matrix $\mathcal{T}_a$. -/
noncomputable def transfer2DApprox (β J H : ℝ) (n : ℕ) [NeZero n] :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((√(2 * Real.sinh (2 * eta2D β J H) * Real.cosh (2 * β * H) ^ 2) ^ n : ℝ) : ℂ) •
    ((List.ofFn fun k : Fin n ↦ NormedSpace.exp ((omega2DApprox β J H : ℂ) • pauliXSite k)).prod *
      (List.ofFn fun k : Fin n ↦
        NormedSpace.exp ((eta2D β J H : ℂ) • (pauliZSite k * pauliZSite (cyclicSucc n k)))).prod)

/-- Definitional equation for `transfer2DApprox`. -/
theorem transfer2DApprox_def (β J H : ℝ) (n : ℕ) [NeZero n] : transfer2DApprox β J H n =
    ((√(2 * Real.sinh (2 * eta2D β J H) * Real.cosh (2 * β * H) ^ 2) ^ n : ℝ) : ℂ) •
      ((List.ofFn fun k : Fin n ↦
          NormedSpace.exp ((omega2DApprox β J H : ℂ) • pauliXSite k)).prod *
        (List.ofFn fun k : Fin n ↦ NormedSpace.exp ((eta2D β J H : ℂ) •
          (pauliZSite k * pauliZSite (cyclicSucc n k)))).prod) := by rfl

/-- Exponential-factorized form of `transfer2DApprox` for $0 < \beta J$. -/
theorem transfer2DApprox_eq_exp_form {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) (n : ℕ) [NeZero n] :
    transfer2DApprox β J H n =
      (((Real.cosh (2 * β * H) * Real.exp (β * J) / Real.cosh (omega2DApprox β J H)) ^ n :
          ℝ) : ℂ) •
        ((((Real.cosh (2 * β * H) * Real.exp (β * J) + Real.exp (-(β * J))) /
            (2 * Real.cosh (eta2D β J H))) ^ n : ℝ) : ℂ) •
          ((List.ofFn fun k : Fin n ↦
              NormedSpace.exp ((omega2DApprox β J H : ℂ) • pauliXSite k)).prod *
            (List.ofFn fun k : Fin n ↦ NormedSpace.exp ((eta2D β J H : ℂ) •
              (pauliZSite k * pauliZSite (cyclicSucc n k)))).prod) := by
  have h1 := (prefactor_omega2DApprox_eq_sqrt hβJ H).1.trans
    (prefactor_omega2DApprox_eq_sqrt hβJ H).2
  have hnn : 0 ≤ 2 * Real.sinh (2 * eta2D β J H) * Real.cosh (2 * β * H) := by
    have := (ce4_sub_one_pos hβJ H).le; rw [sinh_two_eta2D]; positivity
  rw [transfer2DApprox_def, smul_smul, ← Complex.ofReal_mul, ← mul_pow, h1, prefactor_eta2D_eq_sqrt,
    ← Real.sqrt_mul hnn]; congr 4; ring

/-- Pauli-polynomial form of `transfer2DApprox` for $0 < \beta J$. -/
theorem transfer2DApprox_eq_pauli_form {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) (n : ℕ) [NeZero n] :
    transfer2DApprox β J H n =
      (((Real.cosh (2 * β * H) / (2 * Real.cosh (omega2DApprox β J H))) ^ n : ℝ) : ℂ) •
        ((List.ofFn fun k : Fin n ↦
            NormedSpace.exp ((omega2DApprox β J H : ℂ) • pauliXSite k)).prod *
          (List.ofFn fun k : Fin n ↦
            ((Real.cosh (2 * β * H) * Real.exp (2 * β * J) + 1 : ℝ) : ℂ) •
                (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
              ((Real.cosh (2 * β * H) * Real.exp (2 * β * J) - 1 : ℝ) : ℂ) •
                (pauliZSite k * pauliZSite (cyclicSucc n k))).prod) := by
  let A := Real.cosh (2 * β * H) * Real.exp (2 * β * J)
  have hgt : 1 < A := (div_lt_one (by positivity)).mp (omega2DApprox_Ioo hβJ H).2
  have hAp : 0 < A + 1 := by linarith
  have hfac (k : Fin n) :
      NormedSpace.exp ((eta2D β J H : ℂ) • (pauliZSite k * pauliZSite (cyclicSucc n k))) =
        ((Real.cosh (eta2D β J H) / (A + 1) : ℝ) : ℂ) •
          (((A + 1 : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
            ((A - 1 : ℝ) : ℂ) • (pauliZSite k * pauliZSite (cyclicSucc n k))) := by
    rw [matrix_exp_smul_of_sq_eq_one (pauliZSite_mul_pauliZSite_mul_self k _),
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    have ht : Real.tanh (eta2D β J H) = (A - 1) / (A + 1) := by
      rw [eta2D_eq_artanh]
      exact Real.tanh_artanh ⟨by rw [lt_div_iff₀ hAp]; linarith,
        by rw [div_lt_one hAp]; linarith⟩
    have hsh : Real.sinh (eta2D β J H) = Real.cosh (eta2D β J H) * ((A - 1) / (A + 1)) := by
      rw [← ht, Real.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ (Real.cosh_pos _).ne']
    rw [hsh, smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 2 <;> congr 1 <;> field_simp [hAp.ne']
  simp only [transfer2DApprox_eq_exp_form hβJ H n, hfac, list_smul_prod_approx, Complex.ofReal_pow,
    mul_smul_comm, smul_smul, ← Complex.ofReal_mul, ← mul_pow]
  refine congrArg (fun c : ℂ ↦ c • _) ?_
  dsimp only [A]; rw [show 2 * β * J = β * J + β * J by ring, Real.exp_add, Real.exp_neg]
  congr 2; field_simp [(Real.cosh_pos _).ne', (Real.exp_pos _).ne', hAp.ne']

/-- Global spin-flip `spinFlipOp n` commutes with `transfer2DApprox β J H n`. -/
theorem commute_spinFlipOp_transfer2DApprox (β J H : ℝ) (n : ℕ) [NeZero n] :
    Commute (spinFlipOp n) (transfer2DApprox β J H n) := by
  have hX (k : Fin n) : Commute (spinFlipOp n)
      (NormedSpace.exp ((omega2DApprox β J H : ℂ) • pauliXSite k)) := by
    rw [matrix_exp_smul_of_sq_eq_one (pauliXSite_mul_self k)]
    exact ((Commute.one_right _).smul_right _).add_right
      ((commute_spinFlipOp_pauliXSite k).smul_right _)
  have hZZ (k : Fin n) : Commute (spinFlipOp n) (NormedSpace.exp ((eta2D β J H : ℂ) •
      (pauliZSite k * pauliZSite (cyclicSucc n k)))) := by
    rw [matrix_exp_smul_of_sq_eq_one (pauliZSite_mul_pauliZSite_mul_self k _)]
    have hZ : Commute (spinFlipOp n) (pauliZSite k * pauliZSite (cyclicSucc n k)) := by
      have h1 := eq_neg_of_add_eq_zero_left (spinFlipOp_mul_pauliZSite_add k)
      have h2 := eq_neg_of_add_eq_zero_left (spinFlipOp_mul_pauliZSite_add (cyclicSucc n k))
      rw [Commute, SemiconjBy, ← Matrix.mul_assoc, h1, neg_mul, Matrix.mul_assoc, h2,
        mul_neg, neg_neg, Matrix.mul_assoc]
    exact ((Commute.one_right _).smul_right _).add_right (hZ.smul_right _)
  rw [transfer2DApprox_def]
  exact ((Commute.list_prod_right _ _ fun _ hm ↦ by
    obtain ⟨k, _, rfl⟩ := List.mem_ofFn.mp hm; exact hX k).mul_right
    (Commute.list_prod_right _ _ fun _ hm ↦ by
      obtain ⟨k, _, rfl⟩ := List.mem_ofFn.mp hm; exact hZZ k)).smul_right _

/-- Conjugating `transfer2DApprox` by `Y^{\otimes n}` negates `omega2DApprox` while preserving
`eta2D`. -/
theorem prod_pauliYSite_mul_transfer2DApprox_mul_prod_pauliYSite (β J H : ℝ) (n : ℕ) [NeZero n] :
    (List.ofFn fun k : Fin n ↦ pauliYSite k).prod * transfer2DApprox β J H n *
        (List.ofFn fun k : Fin n ↦ pauliYSite k).prod =
      ((√(2 * Real.sinh (2 * eta2D β J H) * Real.cosh (2 * β * H) ^ 2) ^ n : ℝ) : ℂ) •
        ((List.ofFn fun k : Fin n ↦
            NormedSpace.exp ((-(omega2DApprox β J H) : ℂ) • pauliXSite k)).prod *
          (List.ofFn fun k : Fin n ↦ NormedSpace.exp ((eta2D β J H : ℂ) •
            (pauliZSite k * pauliZSite (cyclicSucc n k)))).prod) := by
  let Y := (List.ofFn fun k : Fin n ↦ pauliYSite k).prod
  have hY : Y = kronSiteMatrix (fun _ : Fin n ↦ pauliBoolY) := by
    dsimp [Y]; simp_rw [pauliYSite_def]; exact prod_siteOpMatrix_eq_kronSiteMatrix _
  have hYY : Y * Y = 1 := by rw [hY, kronSiteMatrix_mul]; simp [kronSiteMatrix_one]
  have hsite (A : Matrix Bool Bool ℂ) (k : Fin n) :
      Y * siteOpMatrix A k * Y = siteOpMatrix (pauliBoolY * A * pauliBoolY) k := by
    rw [hY, siteOpMatrix_eq_kronSiteMatrix_update, kronSiteMatrix_mul, kronSiteMatrix_mul,
      siteOpMatrix_eq_kronSiteMatrix_update]
    exact congrArg kronSiteMatrix (funext fun j ↦ by by_cases hj : j = k <;> simp [hj])
  have hYX (k : Fin n) : Y * pauliXSite k * Y = -pauliXSite k := by
    rw [pauliXSite_def, hsite, ← pauliRotX_zero, pauliBoolY_mul_pauliRotX_mul_pauliBoolY,
      pauliRotX_zero, siteOpMatrix_neg]
  have hYZ (k : Fin n) : Y * pauliZSite k * Y = -pauliZSite k := by
    rw [pauliZSite_def, hsite, ← siteOpMatrix_neg]; congr 1
    rw [pauliBoolY_mul_pauliBoolZ, smul_mul_assoc, pauliBoolX_mul_pauliBoolY, smul_smul]; norm_num
  have hsp (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
      Y * (A * B) * Y = (Y * A * Y) * (Y * B * Y) := by
    calc Y * (A * B) * Y = Y * A * (Y * Y) * B * Y := by simp [hYY, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hconj (L : List (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) :
      Y * L.prod * Y = (L.map fun A ↦ Y * A * Y).prod := by
    induction L with | nil => simp [hYY] | cons A R ih => simp [← ih, hsp]
  have hexp (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hA : A * A = 1) (c : ℂ) :
      Y * NormedSpace.exp (c • A) * Y = NormedSpace.exp (c • (Y * A * Y)) := by
    have hYA : (Y * A * Y) * (Y * A * Y) = 1 := by rw [← hsp, hA, mul_one, hYY]
    rw [matrix_exp_smul_of_sq_eq_one hA, matrix_exp_smul_of_sq_eq_one hYA,
      mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one, hYY]
  rw [transfer2DApprox_def, mul_smul_comm, smul_mul_assoc, hsp]; congr 1; congr 1
  · rw [hconj, List.map_ofFn]; refine congrArg List.prod (congrArg List.ofFn (funext fun k ↦ ?_))
    dsimp; have := hexp (pauliXSite k) (pauliXSite_mul_self k) (omega2DApprox β J H : ℂ)
    rw [hYX k, smul_neg, ← neg_smul] at this; exact this
  · rw [hconj, List.map_ofFn]; refine congrArg List.prod (congrArg List.ofFn (funext fun k ↦ ?_))
    dsimp; have := hexp (pauliZSite k * pauliZSite (cyclicSucc n k))
      (pauliZSite_mul_pauliZSite_mul_self k _) (eta2D β J H : ℂ)
    rw [hsp, hYZ, hYZ, neg_mul_neg] at this; exact this

end SmallAngleApproximation

end Papers.arxiv_2607_16735
