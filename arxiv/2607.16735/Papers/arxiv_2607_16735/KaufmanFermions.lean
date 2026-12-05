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

public import Papers.arxiv_2607_16735.JordanWignerClifford
public import Papers.arxiv_2607_16735.LatticeHamiltonians

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Kaufman Jordan–Wigner Fourier Fermion Algebra

Real-space fermions `jwFermion`, sector angles `kaufmanAngle`, reflection `kaufmanRefl`, Fourier
modes `kaufmanMode`, occupations `kaufmanNum`, parity projectors `sectorProj`, and bond reductions
`kaufmanZBondSum` for Mathieu Gaudreault, *Approximate thermodynamics of the two-dimensional Ising
model in an external magnetic field* (`arXiv:2607.16735v1`, `manuscript_v6.0.tex`, Section III.B).

## Main declarations
`jwFermion`, `jwFermion_anticommute`, `jwFermion_adjoint_anticommute`,
`two_smul_jwFermion_num_sub_one`, `jwGamma_even_eq_jwFermion`, `jwGamma_odd_eq_jwFermion`,
`kaufmanAngle`, `kaufmanRefl`, `sum_exp_kaufmanAngle_site`, `sum_exp_kaufmanAngle_sub`,
`kaufmanMode`, `kaufmanNum`, `commute_kaufmanNum`, `sum_kaufmanNum_eq`, `sectorProj`,
`spinFlipOp_eq_prod_kaufmanNum`, `sum_pauliXSite_eq_kaufmanNum`, `kaufmanZBondSum`,
`sectorProj_mul_prod_exp_pauliZSite`, `kaufmanZBondSum_eq_fourier`.

## Source correspondence
In `manuscript_v6.0.tex`, Section III.B (`line 289`, following `\label{eq:tranfer_2d_10}`): Kaufman
Fourier diagonalization (`sectorProj`, `jwFermion`, `kaufmanAngle`, `kaufmanRefl`, `kaufmanMode`,
`kaufmanNum`, `kaufmanZBondSum`).

## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2607_16735
open Complex Matrix
open scoped Matrix BigOperators ComplexConjugate

private abbrev SpinMat (n : ℕ) := Matrix (Fin n → Bool) (Fin n → Bool) ℂ

/-! ### Real-space Jordan–Wigner complex fermions -/
section RealSpaceFermions
variable {n : ℕ}

private lemma eq_zero_of_add_self {M : Type*} [AddCommMonoid M] [Module ℂ M] {x : M}
    (h : x + x = 0) : x = 0 :=
  (smul_eq_zero.mp (show (2 : ℂ) • x = 0 by rw [two_smul ℂ]; exact h)).resolve_left two_ne_zero
private lemma commute_mul_of_anti {M : Type*} [Ring M] {x c d : M} (h1 : x * c = -(c * x))
    (h2 : x * d = -(d * x)) : Commute x (c * d) := by
  rw [Commute, SemiconjBy, ← mul_assoc, h1, neg_mul, mul_assoc, h2, mul_neg, neg_neg, mul_assoc]
private lemma commute_pair_of_anti {M : Type*} [Ring M] {a b c d : M} (hac : a * c = -(c * a))
    (had : a * d = -(d * a)) (hbc : b * c = -(c * b)) (hbd : b * d = -(d * b)) :
    Commute (a * b) (c * d) := (commute_mul_of_anti hac had).mul_left (commute_mul_of_anti hbc hbd)
private lemma jwGamma_anticommute_ne (n a b : ℕ) (ha : a < 2 * n) (hb : b < 2 * n) (h : a ≠ b) :
    jwGamma (n := n) ⟨a, ha⟩ * jwGamma ⟨b, hb⟩ = -(jwGamma (n := n) ⟨b, hb⟩ * jwGamma ⟨a, ha⟩) :=
  eq_neg_of_add_eq_zero_left
    (by rw [jwGamma_anticommute, ite_eq_right (fun heq ↦ h (congrArg Fin.val heq))])

/-- Real-space complex Jordan–Wigner fermion `c_t = (1/2) • (Γ_{2t} + i • Γ_{2t+1})`. -/
noncomputable def jwFermion (t : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    (jwGamma ⟨2 * t.val, by omega⟩ + Complex.I • jwGamma ⟨2 * t.val + 1, by omega⟩)
/-- Definitional formula for `jwFermion`. -/
lemma jwFermion_def (t : Fin n) : jwFermion t = ((1 / 2 : ℝ) : ℂ) •
    (jwGamma ⟨2 * t.val, by omega⟩ + Complex.I • jwGamma ⟨2 * t.val + 1, by omega⟩) := rfl
private lemma jwFermion_conjTranspose_eq (t : Fin n) : (jwFermion t)ᴴ = ((1 / 2 : ℝ) : ℂ) •
    (jwGamma ⟨2 * t.val, by omega⟩ - Complex.I • jwGamma ⟨2 * t.val + 1, by omega⟩) := by
  rw [jwFermion_def]; simp only [conjTranspose_smul, star_def, conj_ofReal, conjTranspose_add,
    conj_I, jwGamma_conjTranspose, neg_smul, sub_eq_add_neg]
private lemma jwFermion_combo_anticommute (t s : Fin n) (a b : ℂ) :
    (jwGamma ⟨2 * t.val, by omega⟩ + a • jwGamma ⟨2 * t.val + 1, by omega⟩) *
      (jwGamma ⟨2 * s.val, by omega⟩ + b • jwGamma ⟨2 * s.val + 1, by omega⟩) +
      (jwGamma ⟨2 * s.val, by omega⟩ + b • jwGamma ⟨2 * s.val + 1, by omega⟩) *
      (jwGamma ⟨2 * t.val, by omega⟩ + a • jwGamma ⟨2 * t.val + 1, by omega⟩) =
      if t = s then (2 + 2 * (a * b)) • (1 : SpinMat n) else 0 := by
  have h := jwGamma_anticommute_ne n; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  by_cases hts : t = s
  · subst hts; rw [ite_eq_left rfl, jwGamma_mul_self, jwGamma_mul_self, h _ _ (by omega) (by omega)
      (by omega), add_smul, mul_smul, two_smul ℂ, two_smul ℂ]; simp only [smul_add, smul_neg,
      smul_smul, mul_comm b a]; abel
  · have hne : t.val ≠ s.val := Fin.ext_iff.not.mp hts; rw [ite_eq_right hts,
      h (2 * s.val) _ _ _ (by omega), h (2 * s.val) _ _ _ (by omega), h (2 * s.val + 1) _ _ _
      (by omega), h (2 * s.val + 1) _ _ _ (by omega)]; simp only [smul_add, smul_neg, smul_smul,
      mul_comm b a]; abel
/-- Real-space Jordan–Wigner fermion operators pairwise anticommute: `{c_t, c_s} = 0`. -/
theorem jwFermion_anticommute (t s : Fin n) :
    jwFermion t * jwFermion s + jwFermion s * jwFermion t = 0 := by
  rw [jwFermion_def, jwFermion_def]; simp only [smul_mul_assoc, mul_smul_comm, ← smul_add,
    jwFermion_combo_anticommute]; split_ifs <;> simp
/-- Canonical anticommutation relations in real space: `{c_t†, c_s} = δ_{t,s} 1`. -/
theorem jwFermion_adjoint_anticommute (t s : Fin n) :
    (jwFermion t)ᴴ * jwFermion s + jwFermion s * (jwFermion t)ᴴ = if t = s then 1 else 0 := by
  rw [jwFermion_conjTranspose_eq, jwFermion_def, sub_eq_add_neg, ← neg_smul]; simp only
    [smul_mul_assoc, mul_smul_comm, ← smul_add, jwFermion_combo_anticommute t s (-I) I]
  split_ifs <;> [simp only [smul_smul]; simp only [smul_zero]]; norm_num
/-- Real-space Jordan–Wigner fermion operators are nilpotent: `c_t * c_t = 0`. -/
@[simp] theorem jwFermion_mul_self (t : Fin n) : jwFermion t * jwFermion t = 0 :=
  eq_zero_of_add_self (jwFermion_anticommute t t)
/-- Adjoints of real-space Jordan–Wigner fermion operators are nilpotent: `c_t† * c_t† = 0`. -/
@[simp] theorem jwFermion_adjoint_mul_self (t : Fin n) : (jwFermion t)ᴴ * (jwFermion t)ᴴ = 0 := by
  rw [← conjTranspose_mul, jwFermion_mul_self, conjTranspose_zero]
/-- Exact relation between real-space occupation and `pauliXSite`: `2 • (c_t† * c_t) - 1 = X_t`. -/
theorem two_smul_jwFermion_num_sub_one (t : Fin n) :
    (2 : ℂ) • ((jwFermion t)ᴴ * jwFermion t) - 1 = pauliXSite t := by
  have hg := jwGamma_anticommute_ne n (2 * t.val + 1) (2 * t.val) (by omega) (by omega) (by omega)
  rw [jwFermion_conjTranspose_eq, jwFermion_def, smul_mul_smul_comm]; simp only [sub_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, smul_smul, I_mul_I, jwGamma_mul_self, hg, pauliXSite_eq_jwGamma,
    smul_neg, smul_add, smul_sub]; norm_num; module
/-- Reconstruction of the even Majorana generator `Γ_{2t}` from `jwFermion t`. -/
theorem jwGamma_even_eq_jwFermion (t : Fin n) :
    jwGamma ⟨2 * t.val, by omega⟩ = jwFermion t + (jwFermion t)ᴴ := by
  rw [jwFermion_conjTranspose_eq, jwFermion_def, ← smul_add, add_add_sub_cancel, ← two_smul ℂ,
    smul_smul]; norm_num
/-- Reconstruction of the odd Majorana generator `Γ_{2t+1}` from `jwFermion t`. -/
theorem jwGamma_odd_eq_jwFermion (t : Fin n) :
    jwGamma ⟨2 * t.val + 1, by omega⟩ = (-Complex.I) • (jwFermion t - (jwFermion t)ᴴ) := by
  rw [jwFermion_conjTranspose_eq, jwFermion_def, ← smul_sub, smul_smul, add_sub_sub_cancel,
    ← two_smul ℂ, smul_smul, smul_smul, show (-I) * ((1 / 2 : ℝ) : ℂ) * 2 * I = 1 by
      push_cast; ring_nf; simp [I_sq], one_smul]
end RealSpaceFermions

/-! ### Sector angles, reflection involution, DFT orthogonality, and Kaufman modes -/
section KaufmanFourierModes

/-- Sector-dependent Fourier angle `θ_r`: `(2r + 1)π/n` (`σ = true`) or `2rπ/n` (`σ = false`). -/
noncomputable def kaufmanAngle (n : ℕ) (σ : Bool) (r : Fin n) : ℝ :=
  if σ then (2 * (r.val : ℝ) + 1) * Real.pi / n else (2 * (r.val : ℝ)) * Real.pi / n
/-- Definitional formula for `kaufmanAngle`. -/
lemma kaufmanAngle_def (n : ℕ) (σ : Bool) (r : Fin n) : kaufmanAngle n σ r =
    if σ then (2 * (r.val : ℝ) + 1) * Real.pi / n else (2 * (r.val : ℝ)) * Real.pi / n := rfl
/-- Momentum-reflection involution `r ↦ r'` pairing modes `(θ_r, θ_{r'})` in sector `σ`. -/
def kaufmanRefl (n : ℕ) [NeZero n] (σ : Bool) (r : Fin n) : Fin n := if σ then
  ⟨n - 1 - r.val, by omega⟩ else if hr : r.val = 0 then ⟨0, NeZero.pos n⟩ else ⟨n - r.val, by omega⟩
/-- Definitional formula for `kaufmanRefl`. -/
lemma kaufmanRefl_def (n : ℕ) [NeZero n] (σ : Bool) (r : Fin n) :
    kaufmanRefl n σ r = if σ then ⟨n - 1 - r.val, by omega⟩ else
      if hr : r.val = 0 then ⟨0, NeZero.pos n⟩ else ⟨n - r.val, by omega⟩ := rfl
/-- `kaufmanRefl n σ` is an involution on `Fin n`. -/
theorem kaufmanRefl_involutive (n : ℕ) [NeZero n] (σ : Bool) :
    Function.Involutive (kaufmanRefl n σ) := fun r ↦ by
  have := r.isLt; have := NeZero.pos n; cases σ <;> ext
  · by_cases hr : r.val = 0 <;> [simp [kaufmanRefl_def, hr];
      (simp [kaufmanRefl_def, hr, show n - r.val ≠ 0 by omega]; omega)]
  · simp [kaufmanRefl_def]; omega
@[simp] theorem kaufmanRefl_kaufmanRefl (n : ℕ) [NeZero n] (σ : Bool) (r : Fin n) :
    kaufmanRefl n σ (kaufmanRefl n σ r) = r := kaufmanRefl_involutive n σ r
private lemma kaufmanAngle_add_kaufmanRefl (n : ℕ) [NeZero n] (σ : Bool) (r : Fin n) :
    kaufmanAngle n σ r + kaufmanAngle n σ (kaufmanRefl n σ r) =
      if !σ ∧ r.val = 0 then 0 else 2 * Real.pi := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n); have := r.isLt; cases σ
  · by_cases hr : r.val = 0 <;> simp [kaufmanAngle_def, kaufmanRefl_def, hr]; field_simp [hn]; ring
  · simp [kaufmanAngle_def, kaufmanRefl_def, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub (by omega : r.val ≤ n - 1)]; field_simp [hn]; ring
/-- Cosine invariance under `kaufmanRefl`: `cos(θ_{r'}) = cos(θ_r)`. -/
theorem cos_kaufmanAngle_kaufmanRefl (n : ℕ) [NeZero n] (σ : Bool) (r : Fin n) :
    Real.cos (kaufmanAngle n σ (kaufmanRefl n σ r)) = Real.cos (kaufmanAngle n σ r) := by
  have h := kaufmanAngle_add_kaufmanRefl n σ r; split_ifs at h <;> [rw [eq_neg_of_add_eq_zero_right
    h, Real.cos_neg]; rw [eq_sub_of_add_eq' h, Real.cos_two_pi_sub]]
/-- Sine antisymmetry under `kaufmanRefl`: `sin(θ_{r'}) = -sin(θ_r)`. -/
theorem sin_kaufmanAngle_kaufmanRefl (n : ℕ) [NeZero n] (σ : Bool) (r : Fin n) :
    Real.sin (kaufmanAngle n σ (kaufmanRefl n σ r)) = -Real.sin (kaufmanAngle n σ r) := by
  have h := kaufmanAngle_add_kaufmanRefl n σ r; split_ifs at h <;> [rw [eq_neg_of_add_eq_zero_right
    h, Real.sin_neg]; rw [eq_sub_of_add_eq' h, Real.sin_two_pi_sub]]
/-- Exponential identity under `kaufmanRefl`: `exp(i(θ_r + θ_{r'})) = 1`. -/
theorem exp_I_add_kaufmanAngle_kaufmanRefl (n : ℕ) [NeZero n] (σ : Bool) (r : Fin n) :
    Complex.exp (Complex.I * ((kaufmanAngle n σ r : ℂ) +
      (kaufmanAngle n σ (kaufmanRefl n σ r) : ℂ))) = 1 := by
  have h := congrArg Complex.ofReal (kaufmanAngle_add_kaufmanRefl n σ r); push_cast at h
  rw [h]; split_ifs <;> simp [mul_comm I]

private noncomputable abbrev kaufExp (n : ℕ) (σ : Bool) (r : Fin n) (m : ℤ) : ℂ :=
  exp (I * (m : ℂ) * (kaufmanAngle n σ r : ℂ))
private lemma kaufExp_conj (n : ℕ) (σ : Bool) (r : Fin n) (m : ℤ) :
    star (kaufExp n σ r m) = kaufExp n σ r (-m) := by rw [star_def, ← exp_conj]; congr 1; simp
private lemma kaufExp_add (n : ℕ) (σ : Bool) (r : Fin n) (a b : ℤ) :
    kaufExp n σ r (a + b) = kaufExp n σ r a * kaufExp n σ r b := by
  dsimp only [kaufExp]; rw [← exp_add]; congr 1; push_cast; ring
private lemma eq_zero_of_dvd_of_abs_lt {n : ℕ} {m : ℤ} (hlo : -(n : ℤ) < m) (hhi : m < n)
    (hdvd : (n : ℤ) ∣ m) : m = 0 := by
  obtain ⟨k, rfl⟩ := hdvd; rcases lt_trichotomy k 0 with h | rfl | h <;> nlinarith
private lemma sum_exp_int_mul_kaufmanAngle (n : ℕ) [NeZero n] (σ : Bool) (m : ℤ) :
    ∑ r : Fin n, kaufExp n σ r m =
      if (n : ℤ) ∣ m then (if σ then (-1 : ℂ) ^ (m / (n : ℤ)) else 1) * (n : ℂ) else 0 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n); let τ : ℂ := 2 * Real.pi * I
  let w := exp (τ * m / n); let c := exp (if σ then I * m * Real.pi / n else 0)
  have hfac (r : Fin n) : kaufExp n σ r m = c * w ^ r.val := by
    dsimp [kaufExp, w, c, τ]; rw [← exp_nat_mul, ← exp_add]; congr 1
    cases σ <;> simp [kaufmanAngle_def] <;> ring
  simp_rw [hfac, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]; by_cases hdiv : (n : ℤ) ∣ m
  · obtain ⟨q, rfl⟩ := hdiv
    have hw : w = 1 := by dsimp [w]; rw [show τ * (((n : ℤ) * q : ℤ) : ℂ) / n = q * τ by
      push_cast; field_simp [hn], exp_int_mul_two_pi_mul_I]
    have hc : c = if σ then (-1 : ℂ) ^ q else 1 := by
      cases σ
      · simp [c]
      · simp only [c, ↓reduceIte]; push_cast; rw [show I * ((n : ℂ) * q) * Real.pi / n =
          q * (Real.pi * I) by field_simp [hn], exp_int_mul, exp_pi_mul_I]
    rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left q (by exact_mod_cast hn), hw, hc]
    simp [mul_comm]
  · have hw_ne : w ≠ 1 := fun hw ↦ by
      obtain ⟨q, hq⟩ := exp_eq_one_iff.mp hw; have hτ : τ ≠ 0 := by simp [τ, Real.pi_ne_zero]
      refine hdiv ⟨q, (@Int.cast_inj ℂ _ _).mp ?_⟩; push_cast
      rw [show (m : ℂ) = (τ * m / n) * n / τ by field_simp [hn, hτ], hq]; dsimp [τ]; field_simp [hτ]
    have hwn : w ^ n = 1 := by dsimp [w]; rw [← exp_nat_mul, show (n : ℂ) * (τ * m / n) = m * τ by
      field_simp [hn], exp_int_mul_two_pi_mul_I]
    rw [ite_eq_right hdiv, (mul_eq_zero.mp (show (∑ i ∈ Finset.range n, w ^ i) * (w - 1) = 0 by
      simpa [hwn] using geom_sum_mul w n)).resolve_right (sub_ne_zero.mpr hw_ne), mul_zero]
/-- Discrete Fourier orthogonality in real space: `∑_r exp(i (t - s) θ_r) = δ_{t,s} n`. -/
theorem sum_exp_kaufmanAngle_site (n : ℕ) [NeZero n] (σ : Bool) (t s : Fin n) :
    ∑ r : Fin n, Complex.exp (Complex.I * (((t.val : ℤ) - (s.val : ℤ) : ℤ) : ℂ) *
      (kaufmanAngle n σ r : ℂ)) = if t = s then (n : ℂ) else 0 := by
  change ∑ r : Fin n, kaufExp n σ r ((t.val : ℤ) - s.val) = _; rw [sum_exp_int_mul_kaufmanAngle]
  by_cases hts : t = s; · subst hts; simp
  · simp [hts, show ¬ (n : ℤ) ∣ (t.val : ℤ) - s.val from fun hd ↦ hts <| Fin.ext <| by
      have := eq_zero_of_dvd_of_abs_lt (by omega) (by omega) hd; omega]
/-- Discrete Fourier orthogonality in momentum space: `∑_t exp(i t (θ_r - θ_s)) = δ_{r,s} n`. -/
theorem sum_exp_kaufmanAngle_sub (n : ℕ) [NeZero n] (σ : Bool) (r s : Fin n) :
    ∑ t : Fin n, Complex.exp (Complex.I * (t.val : ℂ) *
      ((kaufmanAngle n σ r : ℂ) - (kaufmanAngle n σ s : ℂ))) = if r = s then (n : ℂ) else 0 := by
  simp_rw [show ∀ t : Fin n, exp (I * (t.val : ℂ) * ((kaufmanAngle n σ r : ℂ) -
      (kaufmanAngle n σ s : ℂ))) = kaufExp n false t ((r.val : ℤ) - s.val) from fun t ↦ by
    congr 1; cases σ <;> simp only [kaufmanAngle_def, ↓reduceIte, Bool.false_eq_true] <;>
      push_cast <;> ring]; exact sum_exp_kaufmanAngle_site n false r s

private noncomputable def fVec (n : ℕ) (σ : Bool) (r : Fin n) (c : ℂ)
    (A : Fin n → SpinMat n) : SpinMat n := ((1 / √(n : ℝ) : ℝ) : ℂ) •
  ∑ t : Fin n, exp (c * (t.val : ℂ) * (kaufmanAngle n σ r : ℂ)) • A t
/-- Fourier-space Kaufman fermion `ξ_r = n^{-1/2} ∑_t exp(-i t θ_r) c_t` in sector `σ`. -/
noncomputable def kaufmanMode (n : ℕ) (σ : Bool) (r : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ := ((1 / √(n : ℝ) : ℝ) : ℂ) •
  ∑ t : Fin n, Complex.exp (-Complex.I * (t.val : ℂ) * (kaufmanAngle n σ r : ℂ)) • jwFermion t
/-- Definitional formula for `kaufmanMode`. -/
lemma kaufmanMode_def (n : ℕ) (σ : Bool) (r : Fin n) : kaufmanMode n σ r =
    ((1 / √(n : ℝ) : ℝ) : ℂ) • ∑ t : Fin n, Complex.exp (-Complex.I * (t.val : ℂ) *
      (kaufmanAngle n σ r : ℂ)) • jwFermion t := rfl
/-- Fourier-space Kaufman fermion occupation number operator `N_r = ξ_r† * ξ_r`. -/
noncomputable def kaufmanNum (n : ℕ) (σ : Bool) (r : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (kaufmanMode n σ r)ᴴ * kaufmanMode n σ r
/-- Definitional formula for `kaufmanNum`. -/
lemma kaufmanNum_def (n : ℕ) (σ : Bool) (r : Fin n) :
    kaufmanNum n σ r = (kaufmanMode n σ r)ᴴ * kaufmanMode n σ r := rfl
private lemma kaufmanMode_conjTranspose_eq (n : ℕ) (σ : Bool) (r : Fin n) :
    (kaufmanMode n σ r)ᴴ = fVec n σ r I (fun t ↦ (jwFermion t)ᴴ) := by
  rw [kaufmanMode_def, fVec]; simp [conjTranspose_sum, ← exp_conj]
private lemma fVec_kaufmanRefl (n : ℕ) [NeZero n] (σ : Bool) (r : Fin n) (A : Fin n → SpinMat n) :
    fVec n σ (kaufmanRefl n σ r) (-I) A = fVec n σ r I A := by
  refine congrArg _ (Finset.sum_congr rfl fun t _ ↦ ?_); congr 1
  rw [← div_one (exp (I * (t.val : ℂ) * _)), ← one_pow t.val,
    ← exp_I_add_kaufmanAngle_kaufmanRefl n σ r, ← exp_nat_mul, ← exp_sub]; congr 1; ring
private lemma inv_sqrt_sq (n : ℕ) :
    ((1 / √(n : ℝ) : ℝ) : ℂ) * ((1 / √(n : ℝ) : ℝ) : ℂ) = (n : ℂ)⁻¹ := by
  rw [← ofReal_mul, ← ofReal_natCast, ← ofReal_inv, one_div, ← mul_inv,
    Real.mul_self_sqrt (by simp)]
private lemma fourier_pm_mul (n : ℕ) (σ : Bool) (r : Fin n) (A B : Fin n → SpinMat n) :
    fVec n σ r I A * fVec n σ r (-I) B =
      (n : ℂ)⁻¹ • ∑ t, ∑ s, kaufExp n σ r (t.val - s.val) • (A t * B s) := by
  rw [fVec, fVec, smul_mul_smul_comm, inv_sqrt_sq]; simp_rw [Finset.sum_mul, Finset.mul_sum,
    smul_mul_smul_comm, ← exp_add]; refine congrArg _ (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by congr 2; push_cast; ring)
private lemma fourier_mp_mul (n : ℕ) (σ : Bool) (r : Fin n) (A B : Fin n → SpinMat n) :
    fVec n σ r (-I) A * fVec n σ r I B =
      (n : ℂ)⁻¹ • ∑ t, ∑ s, kaufExp n σ r (t.val - s.val) • (A s * B t) := by
  rw [fVec, fVec, smul_mul_smul_comm, inv_sqrt_sq]; simp_rw [Finset.sum_mul, Finset.mul_sum,
    smul_mul_smul_comm]; rw [Finset.sum_comm]; refine congrArg _ (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm (exp _), ← exp_add]; congr 2; push_cast; ring)
private lemma sum_smul_anticommute {α M : Type*} [Fintype α] [Ring M] [Module ℂ M]
    [SMulCommClass ℂ M M] [IsScalarTower ℂ M M] (a b : α → ℂ) (A B : α → M) :
    (∑ t : α, a t • A t) * (∑ u : α, b u • B u) + (∑ u : α, b u • B u) * (∑ t : α, a t • A t) =
      ∑ t : α, ∑ u : α, (a t * b u) • (A t * B u + B u * A t) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun u t ↦ _ • (B u * A t))]
  simp_rw [← Finset.sum_add_distrib, mul_comm (b _) (a _), ← smul_add]
/-- Kaufman Fourier fermion annihilation operators pairwise anticommute: `{ξ_r, ξ_s} = 0`. -/
theorem kaufmanMode_anticommute (n : ℕ) (σ : Bool) (r s : Fin n) :
    kaufmanMode n σ r * kaufmanMode n σ s + kaufmanMode n σ s * kaufmanMode n σ r = 0 := by
  rw [kaufmanMode_def, kaufmanMode_def, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add,
    sum_smul_anticommute]; simp [jwFermion_anticommute]
/-- Canonical anticommutation relations for Kaufman Fourier modes: `{ξ_r†, ξ_s} = δ_{r,s} 1`. -/
theorem kaufmanMode_adjoint_anticommute (n : ℕ) [NeZero n] (σ : Bool) (r s : Fin n) :
    (kaufmanMode n σ r)ᴴ * kaufmanMode n σ s + kaufmanMode n σ s * (kaufmanMode n σ r)ᴴ =
      if r = s then 1 else 0 := by
  rw [kaufmanMode_conjTranspose_eq, fVec, kaufmanMode_def, smul_mul_smul_comm, smul_mul_smul_comm,
    ← smul_add, sum_smul_anticommute]; simp_rw [jwFermion_adjoint_anticommute, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← exp_add, show ∀ t : Fin n, I * (t.val : ℂ) *
      (kaufmanAngle n σ r : ℂ) + -I * (t.val : ℂ) * (kaufmanAngle n σ s : ℂ) = I * (t.val : ℂ) *
        ((kaufmanAngle n σ r : ℂ) - (kaufmanAngle n σ s : ℂ)) from fun _ ↦ by ring,
    ← Finset.sum_smul, sum_exp_kaufmanAngle_sub, smul_smul, inv_sqrt_sq]
  split_ifs <;> simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]
/-- Kaufman Fourier fermion operators are nilpotent: `ξ_r * ξ_r = 0`. -/
@[simp] theorem kaufmanMode_mul_self (n : ℕ) (σ : Bool) (r : Fin n) :
    kaufmanMode n σ r * kaufmanMode n σ r = 0 :=
  eq_zero_of_add_self (kaufmanMode_anticommute n σ r r)
/-- Adjoints of Kaufman Fourier fermion operators are nilpotent: `ξ_r† * ξ_r† = 0`. -/
@[simp] theorem kaufmanMode_adjoint_mul_self (n : ℕ) (σ : Bool) (r : Fin n) :
    (kaufmanMode n σ r)ᴴ * (kaufmanMode n σ r)ᴴ = 0 := by
  rw [← conjTranspose_mul, kaufmanMode_mul_self, conjTranspose_zero]
/-- Every Kaufman mode occupation operator `kaufmanNum n σ r` is Hermitian. -/
theorem kaufmanNum_isHermitian (n : ℕ) (σ : Bool) (r : Fin n) :
    (kaufmanNum n σ r).IsHermitian := isHermitian_conjTranspose_mul_self (kaufmanMode n σ r)
@[simp] lemma kaufmanNum_conjTranspose (n : ℕ) (σ : Bool) (r : Fin n) :
    (kaufmanNum n σ r)ᴴ = kaufmanNum n σ r := kaufmanNum_isHermitian n σ r
/-- Every Kaufman mode occupation operator `kaufmanNum n σ r` is idempotent: `N_r^2 = N_r`. -/
@[simp] theorem kaufmanNum_mul_self (n : ℕ) [NeZero n] (σ : Bool) (r : Fin n) :
    kaufmanNum n σ r * kaufmanNum n σ r = kaufmanNum n σ r := by
  have hcar : kaufmanMode n σ r * (kaufmanMode n σ r)ᴴ = 1 - kaufmanNum n σ r :=
    eq_sub_of_add_eq' <| by rw [kaufmanNum_def, kaufmanMode_adjoint_anticommute, ite_eq_left rfl]
  rw [kaufmanNum_def, Matrix.mul_assoc, ← Matrix.mul_assoc (kaufmanMode n σ r), hcar, sub_mul,
    one_mul, mul_sub]; simp [kaufmanNum_def, Matrix.mul_assoc]
/-- All Kaufman mode occupation operators pairwise commute: `Commute (N_r) (N_s)`. -/
theorem commute_kaufmanNum (n : ℕ) [NeZero n] (σ : Bool) (r s : Fin n) :
    Commute (kaufmanNum n σ r) (kaufmanNum n σ s) := by
  by_cases hrs : r = s; · subst hrs; exact Commute.refl _
  · rw [kaufmanNum_def, kaufmanNum_def]; exact commute_pair_of_anti
      (eq_neg_of_add_eq_zero_left <| by simpa only [conjTranspose_add, conjTranspose_mul,
        conjTranspose_zero] using congrArg conjTranspose (kaufmanMode_anticommute n σ s r))
      (eq_neg_of_add_eq_zero_left (by rw [kaufmanMode_adjoint_anticommute, ite_eq_right hrs]))
      (eq_neg_of_add_eq_zero_right (by rw [kaufmanMode_adjoint_anticommute, ite_eq_right
        (Ne.symm hrs)])) (eq_neg_of_add_eq_zero_left (kaufmanMode_anticommute n σ r s))
/-- Conservation of total fermion number: `∑_r ξ_r† * ξ_r = ∑_t c_t† * c_t`. -/
theorem sum_kaufmanNum_eq (n : ℕ) [NeZero n] (σ : Bool) :
    ∑ r : Fin n, kaufmanNum n σ r = ∑ t : Fin n, (jwFermion t)ᴴ * jwFermion t := by
  simp_rw [kaufmanNum_def, kaufmanMode_conjTranspose_eq, show ∀ r : Fin n, kaufmanMode n σ r =
    fVec n σ r (-I) jwFermion from fun _ ↦ rfl, fourier_pm_mul, ← Finset.smul_sum]
  rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun r s ↦ _ • ((jwFermion _)ᴴ * jwFermion s)), ← Finset.sum_smul,
    sum_exp_kaufmanAngle_site, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.smul_sum, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr (NeZero.ne n)), one_smul]
end KaufmanFourierModes

/-! ### Spin-flip parity projectors and sector Hamiltonian reductions -/
section SpinFlipAndSectorHamiltonians

/-- Parity sector projector `P_σ = (1/2)(1 ± U)` onto the `±1` eigenspace of `spinFlipOp n`. -/
noncomputable def sectorProj (n : ℕ) (σ : Bool) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (1 / 2 : ℂ) • (1 + (if σ then (1 : ℂ) else -1) • spinFlipOp n)
/-- Definitional formula for `sectorProj`. -/
lemma sectorProj_def (n : ℕ) (σ : Bool) :
    sectorProj n σ = (1 / 2 : ℂ) • (1 + (if σ then (1 : ℂ) else -1) • spinFlipOp n) := rfl
/-- `sectorProj n σ` is idempotent: `P_σ * P_σ = P_σ`. -/
@[simp] theorem sectorProj_mul_self (n : ℕ) (σ : Bool) :
    sectorProj n σ * sectorProj n σ = sectorProj n σ := by
  rw [sectorProj_def, smul_mul_smul_comm]; cases σ <;> simp [add_mul, mul_add, smul_add] <;> module
/-- Completeness of the two spin-flip parity projectors: `P_+ + P_- = 1`. -/
theorem sectorProj_add (n : ℕ) : sectorProj n true + sectorProj n false = 1 := by
  simp only [sectorProj_def, ↓reduceIte, Bool.false_eq_true, one_smul, neg_smul, smul_add]; module
/-- Eigenprojection identity: `P_σ * U = (±1) • P_σ`. -/
theorem sectorProj_mul_spinFlipOp (n : ℕ) (σ : Bool) :
    sectorProj n σ * spinFlipOp n = (if σ then (1 : ℂ) else -1) • sectorProj n σ := by
  rw [sectorProj_def]; cases σ <;> simp [add_mul, smul_add] <;> module

private lemma prod_ofFn_exp_eq_exp_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (f : Fin n → Matrix ι ι ℂ) (hcomm : ∀ i j, Commute (f i) (f j)) :
    (List.ofFn fun i : Fin n ↦ NormedSpace.exp (f i)).prod = NormedSpace.exp (∑ i, f i) := by
  induction n with | zero => simp [NormedSpace.exp_zero] | succ _ ih => rw [List.ofFn_succ,
    List.prod_cons, Fin.sum_univ_succ, ih (fun i ↦ f i.succ) (fun _ _ ↦ hcomm _ _),
    ← exp_add_of_commute _ _ (Commute.sum_right _ _ _ fun _ _ ↦ hcomm 0 _)]
private lemma exp_I_pi_smul_idem {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Matrix ι ι ℂ)
    (he : e * e = e) : NormedSpace.exp ((Complex.I * (Real.pi : ℂ)) • e) = 1 - (2 : ℂ) • e := by
  let A : Matrix ι ι ℂ := 1 - (2 : ℂ) • e; let z : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * I
  have hA : A * A = 1 := by simp [A, sub_mul, mul_sub, he]; module
  rw [show (I * (Real.pi : ℂ)) • e = z • 1 + (-z) • A by simp only [A, z]; push_cast; module,
    exp_add_of_commute _ _ ((Commute.one_left A).smul_left _ |>.smul_right _),
    matrix_exp_smul_of_sq_eq_one (one_mul _), matrix_exp_smul_of_sq_eq_one hA]
  simp [z, cosh_mul_I, sinh_mul_I, smul_smul, I_mul_I, A]
private lemma prod_ofFn_two_smul_sub_one_eq_exp {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : Fin n → Matrix ι ι ℂ) (he : ∀ i, e i * e i = e i) (hcomm : ∀ i j, Commute (e i) (e j)) :
    (List.ofFn fun i : Fin n ↦ (2 : ℂ) • e i - 1).prod =
      ((-1 : ℂ) ^ n) • NormedSpace.exp ((I * (Real.pi : ℂ)) • ∑ i : Fin n, e i) := by
  induction n with | zero => simp [NormedSpace.exp_zero] | succ _ ih => rw [List.ofFn_succ,
    List.prod_cons, Fin.sum_univ_succ, smul_add, exp_add_of_commute _ _ ((Commute.sum_right _ _ _
      fun _ _ ↦ hcomm 0 _).smul_left _ |>.smul_right _), ih _ (fun _ ↦ he _) (fun _ _ ↦ hcomm _ _),
    show (2 : ℂ) • e 0 - 1 = -NormedSpace.exp ((I * (Real.pi : ℂ)) • e 0) by
      rw [exp_I_pi_smul_idem _ (he 0), neg_sub], neg_mul, mul_smul_comm, ← neg_smul, pow_succ,
    mul_neg_one]

/-- Factorization of global spin-flip into Kaufman numbers: `spinFlipOp n = ∏_r (2 • N_r - 1)`. -/
theorem spinFlipOp_eq_prod_kaufmanNum (n : ℕ) [NeZero n] (σ : Bool) :
    spinFlipOp n = (List.ofFn fun r : Fin n ↦ (2 : ℂ) • kaufmanNum n σ r - 1).prod := by
  let eR : Fin n → SpinMat n := fun t ↦ (jwFermion t)ᴴ * jwFermion t
  have he (t : Fin n) : eR t = (1 / 2 : ℂ) • (1 + pauliXSite t) := by
    rw [← two_smul_jwFermion_num_sub_one t]; dsimp [eR]; module
  have hid (t : Fin n) : eR t * eR t = eR t := by
    rw [he t, smul_mul_smul_comm]; simp [add_mul, mul_add]; module
  have hcm (t s : Fin n) : Commute (eR t) (eR s) := by
    rw [he, he]; exact ((Commute.one_left _).add_left ((Commute.one_right _).add_right
      (commute_pauliXSite t s))).smul_left (1 / 2 : ℂ) |>.smul_right (1 / 2 : ℂ)
  rw [spinFlipOp_def, show (List.ofFn fun k : Fin n ↦ pauliXSite k) = List.ofFn fun t : Fin n ↦
    (2 : ℂ) • eR t - 1 from congrArg List.ofFn (funext fun t ↦ (two_smul_jwFermion_num_sub_one
    t).symm), prod_ofFn_two_smul_sub_one_eq_exp eR hid hcm, prod_ofFn_two_smul_sub_one_eq_exp
    (kaufmanNum n σ) (kaufmanNum_mul_self n σ) (commute_kaufmanNum n σ), sum_kaufmanNum_eq]
/-- Conservation of total magnetization: `∑_t X_t = ∑_r (2 • N_r - 1)`. -/
theorem sum_pauliXSite_eq_kaufmanNum (n : ℕ) [NeZero n] (σ : Bool) :
    ∑ t : Fin n, pauliXSite t = ∑ r : Fin n, ((2 : ℂ) • kaufmanNum n σ r - 1) := by
  simp_rw [← two_smul_jwFermion_num_sub_one, Finset.sum_sub_distrib, ← Finset.smul_sum,
    sum_kaufmanNum_eq]

/-- Sector-dependent Jordan–Wigner bond Hamiltonian
`∑_{t < n-1} i Γ_{2t+1} Γ_{2t+2} ± i Γ_{2n-1} Γ_0` (`-i` on `σ = true`, `+i` on `σ = false`). -/
noncomputable def kaufmanZBondSum (n : ℕ) [NeZero n] (σ : Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (∑ t ∈ Finset.filter (fun t : Fin n ↦ t.val + 1 < n)
  Finset.univ, Complex.I • (jwGamma ⟨2 * t.val + 1, by omega⟩ * jwGamma ⟨2 * (cyclicSucc n t).val,
  by omega⟩)) + (if σ then -Complex.I else Complex.I) • (jwGamma ⟨2 * n - 1, by
  have := NeZero.pos n; omega⟩ * jwGamma ⟨0, by have := NeZero.pos n; omega⟩)
/-- Definitional formula for `kaufmanZBondSum`. -/
lemma kaufmanZBondSum_def (n : ℕ) [NeZero n] (σ : Bool) : kaufmanZBondSum n σ = (∑ t ∈
    Finset.filter (fun t : Fin n ↦ t.val + 1 < n) Finset.univ, Complex.I • (jwGamma
    ⟨2 * t.val + 1, by omega⟩ * jwGamma ⟨2 * (cyclicSucc n t).val, by omega⟩)) + (if σ then
    -Complex.I else Complex.I) • (jwGamma ⟨2 * n - 1, by have := NeZero.pos n; omega⟩ * jwGamma
    ⟨0, by have := NeZero.pos n; omega⟩) := rfl
private noncomputable def kaufmanBondSign (n : ℕ) (σ : Bool) (t : Fin n) : ℂ :=
  if t.val + 1 < n then 1 else if σ then -1 else 1
private noncomputable def kaufmanBondTerm (n : ℕ) [NeZero n] (σ : Bool) (t : Fin n) : SpinMat n :=
  kaufmanBondSign n σ t • (I •
    (jwGamma ⟨2 * t.val + 1, by omega⟩ * jwGamma ⟨2 * (cyclicSucc n t).val, by omega⟩))
private lemma kaufmanZBondSum_eq_sum_bondTerm (n : ℕ) [NeZero n] (σ : Bool) :
    kaufmanZBondSum n σ = ∑ t : Fin n, kaufmanBondTerm n σ t := by
  have := NeZero.pos n; let tL : Fin n := ⟨n - 1, by omega⟩
  rw [kaufmanZBondSum_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun t : Fin n ↦ t.val + 1 < n) (kaufmanBondTerm n σ), show Finset.filter (fun t : Fin n ↦
    ¬ (t.val + 1 < n)) Finset.univ = {tL} by
      ext t; have := t.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        tL]; omega, Finset.sum_singleton]
  congr 1
  · exact (Finset.sum_congr rfl fun t ht ↦ by simp [kaufmanBondTerm, kaufmanBondSign,
      (Finset.mem_filter.mp ht).2]).symm
  · simp only [kaufmanBondTerm, kaufmanBondSign, ite_eq_right (show ¬ (tL.val + 1 < n) by
      dsimp [tL]; omega), show (⟨2 * tL.val + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * n - 1, by omega⟩
      from Fin.ext (by dsimp [tL]; omega), show (⟨2 * (cyclicSucc n tL).val, by omega⟩ :
      Fin (2 * n)) = ⟨0, by omega⟩ from Fin.ext (by simp [tL, show n - 1 + 1 = n by omega]),
      smul_smul]; cases σ <;> simp
private lemma kaufmanBondTerm_mul_self (n : ℕ) [NeZero n] (σ : Bool) (t : Fin n) :
    kaufmanBondTerm n σ t * kaufmanBondTerm n σ t = 1 := by
  let g1 : SpinMat n := jwGamma ⟨2 * t.val + 1, by omega⟩
  let g2 : SpinMat n := jwGamma ⟨2 * (cyclicSucc n t).val, by omega⟩
  have hε : kaufmanBondSign n σ t * kaufmanBondSign n σ t = 1 := by
    dsimp [kaufmanBondSign]; split_ifs <;> norm_num
  rw [kaufmanBondTerm, smul_mul_smul_comm, hε, one_smul, smul_mul_smul_comm, I_mul_I, neg_smul,
    one_smul]; change -(g1 * g2 * (g1 * g2)) = 1
  rw [Matrix.mul_assoc g1, ← Matrix.mul_assoc g2, jwGamma_anticommute_ne n _ _ (by omega)
    (by omega) (by omega), neg_mul, mul_neg, neg_neg, Matrix.mul_assoc g1]; dsimp [g1, g2]
  rw [jwGamma_mul_self, mul_one, jwGamma_mul_self]
private lemma commute_kaufmanBondTerm (n : ℕ) [NeZero n] (σ : Bool) (t s : Fin n) :
    Commute (kaufmanBondTerm n σ t) (kaufmanBondTerm n σ s) := by
  by_cases hts : t = s; · subst hts; exact Commute.refl _
  · have hcs_ne : (cyclicSucc n t).val ≠ (cyclicSucc n s).val :=
      Fin.ext_iff.not.mp fun h ↦ hts ((bijective_cyclicSucc n).injective h)
    have hts_ne : t.val ≠ s.val := Fin.ext_iff.not.mp hts; have h := jwGamma_anticommute_ne n
    exact ((commute_pair_of_anti (h _ _ _ _ (by omega)) (h _ _ _ _ (by omega)) (h _ _ _ _
      (by omega)) (h _ _ _ _ (by omega))).smul_left _ |>.smul_right _).smul_left _ |>.smul_right _
private lemma sectorProj_mul_bond (n : ℕ) [NeZero n] (σ : Bool) (t : Fin n) :
    sectorProj n σ * (pauliZSite t * pauliZSite (cyclicSucc n t)) =
      sectorProj n σ * kaufmanBondTerm n σ t := by
  by_cases hlt : t.val + 1 < n
  · have hc : cyclicSucc n t = ⟨t.val + 1, hlt⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt hlt])
    rw [hc, pauliZSite_mul_succ_eq_jwGamma t.val hlt, kaufmanBondTerm, kaufmanBondSign,
      ite_eq_left hlt, one_smul]; simp only [hc]
  · have hn := NeZero.pos n; have htLv : t.val = n - 1 := by omega
    have hc0v : (cyclicSucc n t).val = 0 := by simp [htLv, show n - 1 + 1 = n by omega]
    have htL : t = ⟨n - 1, by omega⟩ := Fin.ext htLv
    rw [show cyclicSucc n t = ⟨0, hn⟩ from Fin.ext hc0v, htL, pauliZSite_last_mul_zero_eq_jwGamma
        hn, mul_smul_comm, ← htL, kaufmanBondTerm, ← Matrix.mul_assoc (sectorProj n σ),
      ← Matrix.mul_assoc (sectorProj n σ), sectorProj_mul_spinFlipOp, smul_mul_assoc,
      smul_mul_assoc, Matrix.mul_assoc (sectorProj n σ), mul_smul_comm, mul_smul_comm]
    simp only [kaufmanBondSign, ite_eq_right (fun h ↦ absurd h hlt), smul_smul,
      show (⟨2 * t.val + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * n - 1, by omega⟩ from
        Fin.ext (by dsimp; omega), show (⟨2 * (cyclicSucc n t).val, by omega⟩ : Fin (2 * n)) =
        ⟨0, by omega⟩ from Fin.ext (by simp only [hc0v, mul_zero])]; congr 1; cases σ <;> norm_num

/-- Parity-projected periodic Ising bond exponential reduction:
`P_σ * ∏_t exp(η Z_t Z_{t+1}) = P_σ * exp(η • kaufmanZBondSum n σ)`. -/
theorem sectorProj_mul_prod_exp_pauliZSite (n : ℕ) [NeZero n] (σ : Bool) (η : ℝ) :
    sectorProj n σ * (List.ofFn fun t : Fin n ↦
        NormedSpace.exp ((η : ℂ) • (pauliZSite t * pauliZSite (cyclicSucc n t)))).prod =
      sectorProj n σ * NormedSpace.exp ((η : ℂ) • kaufmanZBondSum n σ) := by
  let E1 (t : Fin n) :=
    NormedSpace.exp (Complex.ofReal η • (pauliZSite t * pauliZSite (cyclicSucc n t)))
  let E2 (t : Fin n) := NormedSpace.exp (Complex.ofReal η • kaufmanBondTerm n σ t)
  have ha (a : Fin (2 * n)) := eq_neg_of_add_eq_zero_left (spinFlipOp_anticommute_jwGamma a)
  have hP (t : Fin n) : Commute (sectorProj n σ) (E2 t) := by
    have hE2 := matrix_exp_smul_of_sq_eq_one (b := (η : ℂ)) (kaufmanBondTerm_mul_self n σ t)
    rw [show E2 t = _ from hE2, sectorProj_def]
    exact ((Commute.one_right _).smul_right _).add_right (((((Commute.one_left _).add_left
      ((commute_mul_of_anti (ha _) (ha _)).smul_left _)).smul_left _).smul_right _
      |>.smul_right _).smul_right _)
  have hstep (t : Fin n) : sectorProj n σ * E1 t = sectorProj n σ * E2 t := by
    have hE1 := matrix_exp_smul_of_sq_eq_one (b := (η : ℂ))
      (pauliZSite_mul_pauliZSite_mul_self t (cyclicSucc n t))
    have hE2 := matrix_exp_smul_of_sq_eq_one (b := (η : ℂ)) (kaufmanBondTerm_mul_self n σ t)
    rw [show E1 t = _ from hE1, show E2 t = _ from hE2, mul_add, mul_add]
    simp_rw [mul_smul_comm]; rw [sectorProj_mul_bond]
  have hind (xs : List (Fin n)) :
      sectorProj n σ * (xs.map E1).prod = sectorProj n σ * (xs.map E2).prod := by
    induction xs with | nil => simp | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons]; rw [← Matrix.mul_assoc, hstep, (hP x).eq,
        Matrix.mul_assoc, ih, ← Matrix.mul_assoc, ← (hP x).eq, Matrix.mul_assoc]
  simp_rw [List.ofFn_eq_map]; rw [hind (List.finRange n), ← List.ofFn_eq_map,
    prod_ofFn_exp_eq_exp_sum _ fun t s ↦ (commute_kaufmanBondTerm n σ t s).smul_left _
      |>.smul_right _, ← Finset.smul_sum, ← kaufmanZBondSum_eq_sum_bondTerm]

private lemma sum_exp_kaufmanAngle_bond_plus (n : ℕ) [NeZero n] (σ : Bool) (t s : Fin n) :
    ∑ r : Fin n, kaufExp n σ r (t.val - s.val + 1) =
      if s = cyclicSucc n t then kaufmanBondSign n σ t * (n : ℂ) else 0 := by
  rw [sum_exp_int_mul_kaufmanAngle]; by_cases hc : s = cyclicSucc n t
  · subst hc; rw [ite_eq_left rfl, val_cyclicSucc]; by_cases hlt : t.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]; simp [kaufmanBondSign, hlt]
    · rw [show t.val + 1 = n by omega, Nat.mod_self, show (t.val : ℤ) - (0 : ℕ) + 1 = n by omega,
        ite_eq_left (dvd_refl _), Int.ediv_self (by exact_mod_cast NeZero.ne n)]
      simp [kaufmanBondSign, hlt]
  · simp [hc, show ¬ (n : ℤ) ∣ (t.val : ℤ) - s.val + 1 from fun hd ↦ hc <| Fin.ext <| by
      rw [val_cyclicSucc]; by_cases hm : (t.val : ℤ) - s.val + 1 = n
      · rw [show t.val + 1 = n by omega, Nat.mod_self]; omega
      · have := eq_zero_of_dvd_of_abs_lt (by omega) (by omega) hd
        rw [Nat.mod_eq_of_lt (by omega)]; omega]

private lemma sum_fourier_trig_bond (n : ℕ) [NeZero n] (σ : Bool) (a b : ℂ) (w : Fin n → ℂ)
    (hw : ∀ r, w r = a * kaufExp n σ r 1 + b * kaufExp n σ r (-1)) (F : Fin n → Fin n → SpinMat n) :
    (∑ r, w r • ((n : ℂ)⁻¹ • ∑ t, ∑ s, kaufExp n σ r (t.val - s.val) • F t s)) =
      ∑ t, kaufmanBondSign n σ t • (a • F t (cyclicSucc n t) + b • F (cyclicSucc n t) t) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hminus (t s : Fin n) : ∑ r : Fin n, kaufExp n σ r (t.val - s.val - 1) =
      if t = cyclicSucc n s then kaufmanBondSign n σ s * (n : ℂ) else 0 := by
    simp_rw [show ∀ r, kaufExp n σ r (t.val - s.val - 1) = star (kaufExp n σ r (s.val - t.val + 1))
      from fun r ↦ by rw [kaufExp_conj]; congr 2; ring, ← star_sum, sum_exp_kaufmanAngle_bond_plus]
    split_ifs <;> simp [kaufmanBondSign, apply_ite star]
  have hr (r : Fin n) : w r • ((n : ℂ)⁻¹ • ∑ t, ∑ s, kaufExp n σ r (t.val - s.val) • F t s) =
      (n : ℂ)⁻¹ • ∑ t, ∑ s, (a * kaufExp n σ r (t.val - s.val + 1) +
        b * kaufExp n σ r (t.val - s.val - 1)) • F t s := by
    rw [smul_comm (w r) (n : ℂ)⁻¹]; congr 1; simp_rw [Finset.smul_sum, smul_smul, hw r, add_mul,
      mul_assoc, ← kaufExp_add, add_comm (1 : ℤ) _, neg_add_eq_sub (1 : ℤ) _]
  simp_rw [hr, ← Finset.smul_sum]; rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun r s ↦ (_ + _) • F _ s),
    ← Finset.sum_smul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_exp_kaufmanAngle_bond_plus,
    hminus, add_smul, Finset.sum_add_distrib, mul_ite, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun t s ↦ if t = cyclicSucc n s then _ else _)]
  simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_add_distrib,
    Finset.smul_sum, smul_add, smul_smul, show ∀ t : Fin n, ∀ x : ℂ, (n : ℂ)⁻¹ * (x *
      (kaufmanBondSign n σ t * n)) = kaufmanBondSign n σ t * x from fun _ _ ↦ by field_simp [hn]]

/-- Exact Fourier diagonalization form of the sector bond sum `kaufmanZBondSum n σ`. -/
theorem kaufmanZBondSum_eq_fourier (n : ℕ) [NeZero n] (σ : Bool) :
    kaufmanZBondSum n σ =
      ∑ r : Fin n, ((-(Real.cos (kaufmanAngle n σ r) : ℂ)) • ((2 : ℂ) • kaufmanNum n σ r - 1) -
        (Complex.I * (Real.sin (kaufmanAngle n σ r) : ℂ)) •
          (kaufmanMode n σ r * kaufmanMode n σ (kaufmanRefl n σ r) +
            (kaufmanMode n σ r)ᴴ * (kaufmanMode n σ (kaufmanRefl n σ r))ᴴ)) := by
  have hcos (r : Fin n) : (Real.cos (kaufmanAngle n σ r) : ℂ) = (1 / 2 : ℂ) * kaufExp n σ r 1 +
      (1 / 2 : ℂ) * kaufExp n σ r (-1) := by
    dsimp only [kaufExp]; rw [ofReal_cos, Complex.cos]; push_cast; ring_nf
  have hsin (r : Fin n) : I * (Real.sin (kaufmanAngle n σ r) : ℂ) = (1 / 2 : ℂ) * kaufExp n σ r 1
      + -(1 / 2 : ℂ) * kaufExp n σ r (-1) := by
    dsimp only [kaufExp]; rw [ofReal_sin, Complex.sin]; push_cast
    field_simp [I_ne_zero]; simp only [I_sq]; ring
  have hnum (r : Fin n) : (2 : ℂ) • kaufmanNum n σ r - 1 = (n : ℂ)⁻¹ • ∑ t, ∑ s,
      kaufExp n σ r (t.val - s.val) •
        ((jwFermion t)ᴴ * jwFermion s - jwFermion s * (jwFermion t)ᴴ) := by
    have h1 := kaufmanMode_adjoint_anticommute n σ r r; rw [ite_eq_left rfl] at h1
    rw [show (2 : ℂ) • kaufmanNum n σ r - 1 = kaufmanNum n σ r - kaufmanMode n σ r *
        (kaufmanMode n σ r)ᴴ by rw [← h1, kaufmanNum_def, two_smul ℂ]; abel, kaufmanNum_def,
      kaufmanMode_conjTranspose_eq, show kaufmanMode n σ r = fVec n σ r (-I) jwFermion from rfl,
      fourier_pm_mul, fourier_mp_mul, ← smul_sub]; simp_rw [← Finset.sum_sub_distrib, ← smul_sub]
  have haa (r : Fin n) : kaufmanMode n σ r * kaufmanMode n σ (kaufmanRefl n σ r) = (n : ℂ)⁻¹ •
      ∑ t, ∑ s, kaufExp n σ r (t.val - s.val) • (jwFermion s * jwFermion t) :=
    (congrArg _ (fVec_kaufmanRefl n σ r jwFermion)).trans (fourier_mp_mul n σ r jwFermion jwFermion)
  have hcc (r : Fin n) : (kaufmanMode n σ r)ᴴ * (kaufmanMode n σ (kaufmanRefl n σ r))ᴴ = (n : ℂ)⁻¹ •
      ∑ t, ∑ s, kaufExp n σ r (t.val - s.val) • ((jwFermion t)ᴴ * (jwFermion s)ᴴ) := by
    rw [kaufmanMode_conjTranspose_eq, kaufmanMode_conjTranspose_eq, ← fVec_kaufmanRefl n σ
      (kaufmanRefl n σ r) _, kaufmanRefl_kaufmanRefl, fourier_pm_mul]
  rw [Finset.sum_sub_distrib]; simp_rw [neg_smul, Finset.sum_neg_distrib, smul_add,
    Finset.sum_add_distrib, hnum, haa, hcc, sum_fourier_trig_bond n σ _ _ _ hcos,
    sum_fourier_trig_bond n σ _ _ _ hsin, kaufmanZBondSum_eq_sum_bondTerm,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [neg_smul, ← smul_neg, ← smul_add (kaufmanBondSign n σ t),
    ← smul_sub (kaufmanBondSign n σ t), kaufmanBondTerm, jwGamma_odd_eq_jwFermion,
    jwGamma_even_eq_jwFermion, smul_mul_assoc, smul_smul, smul_smul, show
      kaufmanBondSign n σ t * I * -I = kaufmanBondSign n σ t by rw [mul_assoc]; norm_num]
  congr 1; have h1 := eq_neg_of_add_eq_zero_right (jwFermion_anticommute t (cyclicSucc n t))
  have h2 : (jwFermion (cyclicSucc n t))ᴴ * (jwFermion t)ᴴ = -((jwFermion t)ᴴ *
      (jwFermion (cyclicSucc n t))ᴴ) := eq_neg_of_add_eq_zero_left <| by
    simpa using congrArg conjTranspose (jwFermion_anticommute t (cyclicSucc n t))
  have h3 : (jwFermion (cyclicSucc n t))ᴴ * jwFermion t = (jwFermion t)ᴴ *
      jwFermion (cyclicSucc n t) + jwFermion (cyclicSucc n t) * (jwFermion t)ᴴ -
        jwFermion t * (jwFermion (cyclicSucc n t))ᴴ :=
    eq_sub_of_add_eq <| by simp only [jwFermion_adjoint_anticommute, eq_comm]
  rw [h1, h2, h3, sub_mul, mul_add, mul_add]; simp only [smul_sub, smul_add, smul_neg]; module

end SpinFlipAndSectorHamiltonians
end Papers.arxiv_2607_16735
