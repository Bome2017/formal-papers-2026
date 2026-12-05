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

public import Papers.arxiv_2607_16735.KroneckerSiteOps

/-!
# Global Spin-Flip Symmetry and Jordan–Wigner Clifford Matrices

This module develops the global spin-flip operator `spinFlipOp n = ∏_k X_k` and the `2n`
Jordan–Wigner Clifford matrices `jwGamma` (`Γ_p`) on `Fin n → Bool`, establishing the Clifford
anticommutation relations `{Γ_p, Γ_q} = 2 δ_{p,q} 1`, anticommutation with `spinFlipOp n`, and
exact spin-to-fermion bilinear identities for `X_t`, `Z_t Z_{t+1}`, `Z_{n-1} Z_0`, and
`spinFlipOp n`, supporting Mathieu Gaudreault, *Approximate thermodynamics of the two-dimensional
Ising model in an external magnetic field* (`arXiv:2607.16735v1`, `manuscript_v6.0.tex`).

## Main declarations

- `Papers.arxiv_2607_16735.spinFlipOp`, `Papers.arxiv_2607_16735.spinFlipOp_apply`,
  `Papers.arxiv_2607_16735.spinFlipOp_mul_self`,
  `Papers.arxiv_2607_16735.spinFlipOp_isHermitian`,
  `Papers.arxiv_2607_16735.commute_spinFlipOp_pauliXSite`,
  `Papers.arxiv_2607_16735.spinFlipOp_mul_pauliZSite_add`,
  `Papers.arxiv_2607_16735.spinFlipOp_mul_pauliYSite_add`: global spin-flip operator and its
  involution, Hermiticity, bit-negation matrix entries, and Pauli commutation/anticommutation laws.
- `Papers.arxiv_2607_16735.jwGamma`, `Papers.arxiv_2607_16735.jwGamma_two_mul`,
  `Papers.arxiv_2607_16735.jwGamma_two_mul_add_one`,
  `Papers.arxiv_2607_16735.jwGamma_isHermitian`,
  `Papers.arxiv_2607_16735.jwGamma_mul_self`,
  `Papers.arxiv_2607_16735.jwGamma_anticommute`,
  `Papers.arxiv_2607_16735.spinFlipOp_anticommute_jwGamma`,
  `Papers.arxiv_2607_16735.pauliXSite_eq_jwGamma`,
  `Papers.arxiv_2607_16735.pauliZSite_mul_succ_eq_jwGamma`,
  `Papers.arxiv_2607_16735.pauliZSite_last_mul_zero_eq_jwGamma`,
  `Papers.arxiv_2607_16735.spinFlipOp_eq_prod_jwGamma`: Jordan–Wigner Clifford generators, CAR
  relations, spin-flip parity anticommutation, and Ising spin-bilinear identities.

## Source correspondence

In `manuscript_v6.0.tex`:
- Section III.B (`line 289`): `spinFlipOp`, `spinFlipOp_apply`, `spinFlipOp_mul_self`, `jwGamma`,
  `jwGamma_two_mul`, `jwGamma_two_mul_add_one`, `jwGamma_isHermitian`, `jwGamma_mul_self`,
  `jwGamma_anticommute`, `spinFlipOp_anticommute_jwGamma`, `pauliXSite_eq_jwGamma`,
  `pauliZSite_mul_succ_eq_jwGamma`, `pauliZSite_last_mul_zero_eq_jwGamma`,
  `spinFlipOp_eq_prod_jwGamma`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16735

open QuantumInformation Matrix Complex
open scoped Matrix BigOperators Kronecker ComplexConjugate

section SpinFlipOperator

/-- Global spin-flip operator `U = ∏_{k=0}^{n-1} X_k` on `n` qubits. -/
def spinFlipOp (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (List.ofFn fun k : Fin n ↦ pauliXSite k).prod

/-- Definitional formula for `spinFlipOp`. -/
lemma spinFlipOp_def (n : ℕ) : spinFlipOp n = (List.ofFn fun k : Fin n ↦ pauliXSite k).prod := rfl

/-- `spinFlipOp n` equals the `n`-fold Kronecker tensor power of `pauliBoolX`. -/
lemma spinFlipOp_eq_kronSiteMatrix (n : ℕ) :
    spinFlipOp n = kronSiteMatrix (fun _ : Fin n ↦ pauliBoolX) := by
  rw [spinFlipOp_def]
  simp_rw [pauliXSite_def]
  exact prod_siteOpMatrix_eq_kronSiteMatrix (fun _ : Fin n ↦ pauliBoolX)

/-- Matrix elements of `spinFlipOp n`: `(spinFlipOp n) σ τ = 1` if `σ` is the bitwise negation of
`τ`, and `0` otherwise. -/
@[simp, grind =]
theorem spinFlipOp_apply (n : ℕ) (σ τ : Fin n → Bool) :
    spinFlipOp n σ τ = if (∀ k : Fin n, σ k = !τ k) then 1 else 0 := by
  rw [spinFlipOp_eq_kronSiteMatrix, kronSiteMatrix_apply]
  simp [pauliBoolX_apply, Finset.prod_boole]

/-- Global spin-flip is an involution: `spinFlipOp n * spinFlipOp n = 1`. -/
@[simp] theorem spinFlipOp_mul_self (n : ℕ) : spinFlipOp n * spinFlipOp n = 1 := by
  rw [spinFlipOp_eq_kronSiteMatrix, kronSiteMatrix_mul]
  simp [pauliBoolX_mul_self, kronSiteMatrix_one]

lemma spinFlipOp_sq (n : ℕ) : spinFlipOp n ^ 2 = 1 := by rw [sq, spinFlipOp_mul_self]

/-- Global spin-flip is Hermitian. -/
theorem spinFlipOp_isHermitian (n : ℕ) : (spinFlipOp n).IsHermitian := by
  rw [spinFlipOp_eq_kronSiteMatrix]
  exact kronSiteMatrix_isHermitian fun _ ↦ pauliBoolX_isHermitian

@[simp] lemma spinFlipOp_conjTranspose (n : ℕ) : (spinFlipOp n)ᴴ = spinFlipOp n :=
  spinFlipOp_isHermitian n

/-- Global spin-flip commutes with every single-site `pauliXSite k`. -/
theorem commute_spinFlipOp_pauliXSite {n : ℕ} (k : Fin n) :
    Commute (spinFlipOp n) (pauliXSite k) := by
  rw [Commute, SemiconjBy, spinFlipOp_eq_kronSiteMatrix, pauliXSite_def,
    siteOpMatrix_eq_kronSiteMatrix_update, kronSiteMatrix_mul, kronSiteMatrix_mul]
  refine congrArg kronSiteMatrix (funext fun j ↦ ?_)
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

private lemma spinFlipOp_anticommute_siteOpMatrix {n : ℕ} {A : Matrix Bool Bool ℂ}
    (hA : pauliBoolX * A + A * pauliBoolX = 0) (k : Fin n) :
    spinFlipOp n * siteOpMatrix A k + siteOpMatrix A k * spinFlipOp n = 0 := by
  rw [spinFlipOp_eq_kronSiteMatrix, siteOpMatrix_eq_kronSiteMatrix_update, kronSiteMatrix_mul,
    kronSiteMatrix_mul]
  have h1 : (fun j : Fin n ↦ pauliBoolX *
      Function.update (fun _ : Fin n ↦ (1 : Matrix Bool Bool ℂ)) k A j) =
      Function.update (fun _ : Fin n ↦ pauliBoolX) k (pauliBoolX * A) := by
    funext j; by_cases hj : j = k <;> simp [hj]
  have h2 : (fun j : Fin n ↦
      Function.update (fun _ : Fin n ↦ (1 : Matrix Bool Bool ℂ)) k A j * pauliBoolX) =
      Function.update (fun _ : Fin n ↦ pauliBoolX) k (A * pauliBoolX) := by
    funext j; by_cases hj : j = k <;> simp [hj]
  rw [h1, h2, ← kronSiteMatrix_update_add, hA, kronSiteMatrix_update_zero]

/-- Global spin-flip anticommutes with every single-site `pauliZSite k`. -/
@[simp] theorem spinFlipOp_mul_pauliZSite_add {n : ℕ} (k : Fin n) :
    spinFlipOp n * pauliZSite k + pauliZSite k * spinFlipOp n = 0 := by
  rw [pauliZSite_def]
  exact spinFlipOp_anticommute_siteOpMatrix
    pauliBoolX_mul_pauliBoolZ_add_pauliBoolZ_mul_pauliBoolX k

/-- Global spin-flip anticommutes with every single-site `pauliYSite k`. -/
@[simp] theorem spinFlipOp_mul_pauliYSite_add {n : ℕ} (k : Fin n) :
    spinFlipOp n * pauliYSite k + pauliYSite k * spinFlipOp n = 0 := by
  rw [pauliYSite_def]
  exact spinFlipOp_anticommute_siteOpMatrix
    pauliBoolX_mul_pauliBoolY_add_pauliBoolY_mul_pauliBoolX k

end SpinFlipOperator

section JordanWignerClifford

variable {n : ℕ}

private noncomputable def jwFactor (p : Fin (2 * n)) (j : Fin n) : Matrix Bool Bool ℂ :=
  if j.val < p.val / 2 then pauliBoolX
  else if j.val = p.val / 2 then (if p.val % 2 = 0 then pauliBoolZ else pauliBoolY)
  else 1

private lemma jwFactor_of_lt {p : Fin (2 * n)} {j : Fin n} (h : j.val < p.val / 2) :
    jwFactor p j = pauliBoolX := ite_eq_left h

private lemma jwFactor_of_gt {p : Fin (2 * n)} {j : Fin n} (h : p.val / 2 < j.val) :
    jwFactor p j = 1 := by
  rw [jwFactor, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma jwFactor_eq_even {p : Fin (2 * n)} {j : Fin n}
    (hj : j.val = p.val / 2) (hp : p.val % 2 = 0) :
    jwFactor p j = pauliBoolZ := by
  rw [jwFactor, ite_eq_right (by omega), ite_eq_left hj, ite_eq_left hp]

private lemma jwFactor_eq_odd {p : Fin (2 * n)} {j : Fin n}
    (hj : j.val = p.val / 2) (hp : p.val % 2 ≠ 0) :
    jwFactor p j = pauliBoolY := by
  rw [jwFactor, ite_eq_right (by omega), ite_eq_left hj, ite_eq_right hp]

private lemma jwFactor_mk_lt {a : ℕ} (ha : a < 2 * n) {j : Fin n} (h : j.val < a / 2) :
    jwFactor ⟨a, ha⟩ j = pauliBoolX := jwFactor_of_lt h

private lemma jwFactor_mk_gt {a : ℕ} (ha : a < 2 * n) {j : Fin n} (h : a / 2 < j.val) :
    jwFactor ⟨a, ha⟩ j = 1 := jwFactor_of_gt h

private lemma jwFactor_mk_even {a : ℕ} (ha : a < 2 * n) {j : Fin n}
    (hj : j.val = a / 2) (hp : a % 2 = 0) :
    jwFactor ⟨a, ha⟩ j = pauliBoolZ := jwFactor_eq_even hj hp

private lemma jwFactor_mk_odd {a : ℕ} (ha : a < 2 * n) {j : Fin n}
    (hj : j.val = a / 2) (hp : a % 2 ≠ 0) :
    jwFactor ⟨a, ha⟩ j = pauliBoolY := jwFactor_eq_odd hj hp

/-- The `2n` Jordan–Wigner Clifford matrices `Γ_p` (`p : Fin (2 * n)`) on `n` qubits:
`Γ_{2t} = (∏_{s < t} X_s) Z_t` and `Γ_{2t+1} = (∏_{s < t} X_s) Y_t`. -/
noncomputable def jwGamma (p : Fin (2 * n)) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (List.ofFn fun s : Fin (p.val / 2) ↦ pauliXSite ⟨s.val, by omega⟩).prod *
    if p.val % 2 = 0 then pauliZSite ⟨p.val / 2, by omega⟩
    else pauliYSite ⟨p.val / 2, by omega⟩

/-- Definitional formula for `jwGamma`. -/
lemma jwGamma_def (p : Fin (2 * n)) :
    jwGamma p =
      (List.ofFn fun s : Fin (p.val / 2) ↦ pauliXSite ⟨s.val, by omega⟩).prod *
        if p.val % 2 = 0 then pauliZSite ⟨p.val / 2, by omega⟩
        else pauliYSite ⟨p.val / 2, by omega⟩ := rfl

private lemma list_ofFn_congr_len {M : Type*} {a b : ℕ} (hab : a = b) (f : ∀ k < b, M) :
    (List.ofFn fun s : Fin a ↦ f s.val (by omega)) =
      (List.ofFn fun s : Fin b ↦ f s.val s.isLt) := by
  subst hab; rfl

/-- Explicit Jordan–Wigner string formula at even index `2 * t`:
`jwGamma ⟨2 * t, ht⟩ = (∏_{s < t} X_s) * Z_t`. -/
@[simp] theorem jwGamma_two_mul (t : ℕ) (ht : 2 * t < 2 * n) :
    jwGamma ⟨2 * t, ht⟩ =
      (List.ofFn fun s : Fin t ↦ pauliXSite ⟨s.val, by omega⟩).prod *
        pauliZSite ⟨t, by omega⟩ := by
  rw [jwGamma_def]
  have hdiv : (2 * t) / 2 = t := by omega
  have hmod : (2 * t) % 2 = 0 := by omega
  simp only [hmod, ↓reduceIte]
  congr 1
  · exact congrArg List.prod
      (list_ofFn_congr_len hdiv fun k hk ↦ pauliXSite (n := n) ⟨k, Nat.lt_trans hk (by omega)⟩)
  · exact congrArg pauliZSite (Fin.ext hdiv)

/-- Explicit Jordan–Wigner string formula at odd index `2 * t + 1`:
`jwGamma ⟨2 * t + 1, ht⟩ = (∏_{s < t} X_s) * Y_t`. -/
@[simp] theorem jwGamma_two_mul_add_one (t : ℕ) (ht : 2 * t + 1 < 2 * n) :
    jwGamma ⟨2 * t + 1, ht⟩ =
      (List.ofFn fun s : Fin t ↦ pauliXSite ⟨s.val, by omega⟩).prod *
        pauliYSite ⟨t, by omega⟩ := by
  rw [jwGamma_def]
  have hdiv : (2 * t + 1) / 2 = t := by omega
  have hmod : (2 * t + 1) % 2 ≠ 0 := by omega
  simp only [hmod, ↓reduceIte]
  congr 1
  · exact congrArg List.prod
      (list_ofFn_congr_len hdiv fun k hk ↦ pauliXSite (n := n) ⟨k, Nat.lt_trans hk (by omega)⟩)
  · exact congrArg pauliYSite (Fin.ext hdiv)

private lemma jwGamma_eq_kronSiteMatrix (p : Fin (2 * n)) :
    jwGamma p = kronSiteMatrix (jwFactor p) := by
  rw [jwGamma_def]
  have hle : p.val / 2 ≤ n := by omega
  let kp : Fin n := ⟨p.val / 2, by omega⟩
  have hstring :
      (List.ofFn fun s : Fin (p.val / 2) ↦ pauliXSite (n := n) ⟨s.val, by omega⟩).prod =
        kronSiteMatrix (fun j : Fin n ↦ if j.val < p.val / 2 then pauliBoolX else 1) := by
    simp_rw [pauliXSite_def]
    exact partial_prod_siteOpMatrix (fun _ : Fin n ↦ pauliBoolX) (p.val / 2) hle
  let tailMat : Matrix Bool Bool ℂ := if p.val % 2 = 0 then pauliBoolZ else pauliBoolY
  have htail :
      (if p.val % 2 = 0 then pauliZSite kp else pauliYSite kp) = siteOpMatrix tailMat kp := by
    by_cases hp : p.val % 2 = 0 <;> simp [tailMat, hp, pauliZSite_def, pauliYSite_def]
  rw [hstring, htail, siteOpMatrix_eq_kronSiteMatrix_update, kronSiteMatrix_mul]
  refine congrArg kronSiteMatrix (funext fun j ↦ ?_)
  rcases lt_trichotomy j.val (p.val / 2) with hlt | heq | hgt
  · have hne : j ≠ kp := fun h ↦ by have hv : j.val = p.val / 2 := congrArg Fin.val h; omega
    rw [ite_eq_left hlt, Function.update_of_ne hne, mul_one, jwFactor_of_lt hlt]
  · have hj : j = kp := Fin.ext heq
    rw [ite_eq_right (by omega : ¬ j.val < p.val / 2), one_mul]
    by_cases hp : p.val % 2 = 0
    · rw [jwFactor_eq_even heq hp, hj, Function.update_self]; exact ite_eq_left hp
    · rw [jwFactor_eq_odd heq hp, hj, Function.update_self]; exact ite_eq_right hp
  · have hne : j ≠ kp := fun h ↦ by have hv : j.val = p.val / 2 := congrArg Fin.val h; omega
    rw [ite_eq_right (by omega : ¬ j.val < p.val / 2), Function.update_of_ne hne, one_mul,
      jwFactor_of_gt hgt]

/-- Every Jordan–Wigner matrix `jwGamma p` is Hermitian. -/
theorem jwGamma_isHermitian (p : Fin (2 * n)) : (jwGamma p).IsHermitian := by
  rw [jwGamma_eq_kronSiteMatrix]
  refine kronSiteMatrix_isHermitian fun j ↦ ?_
  simp only [jwFactor]
  split_ifs
  · exact pauliBoolX_isHermitian
  · exact pauliBoolZ_isHermitian
  · exact pauliBoolY_isHermitian
  · exact Matrix.isHermitian_one

@[simp] lemma jwGamma_conjTranspose (p : Fin (2 * n)) : (jwGamma p)ᴴ = jwGamma p :=
  jwGamma_isHermitian p

/-- Every Jordan–Wigner matrix `jwGamma p` squares to the identity matrix: `Γ_p * Γ_p = 1`. -/
@[simp] theorem jwGamma_mul_self (p : Fin (2 * n)) : jwGamma p * jwGamma p = 1 := by
  rw [jwGamma_eq_kronSiteMatrix, kronSiteMatrix_mul]
  have h1 : (fun k : Fin n ↦ jwFactor p k * jwFactor p k) = fun _ ↦ 1 := by
    funext j; simp only [jwFactor]; split_ifs <;> simp
  rw [h1, kronSiteMatrix_one]

lemma jwGamma_sq (p : Fin (2 * n)) : jwGamma p ^ 2 = 1 := by rw [sq, jwGamma_mul_self]

private lemma jwGamma_anticommute_of_lt {p q : Fin (2 * n)} (hpq : p < q) :
    jwGamma p * jwGamma q + jwGamma q * jwGamma p = 0 := by
  rw [jwGamma_eq_kronSiteMatrix p, jwGamma_eq_kronSiteMatrix q, kronSiteMatrix_mul,
    kronSiteMatrix_mul]
  let t₁ : Fin n := ⟨p.val / 2, by omega⟩
  have ht1 : t₁.val = p.val / 2 := rfl
  let base : Fin n → Matrix Bool Bool ℂ := fun j ↦ jwFactor p j * jwFactor q j
  have h1 : (fun j : Fin n ↦ jwFactor p j * jwFactor q j) =
      Function.update base t₁ (jwFactor p t₁ * jwFactor q t₁) :=
    (Function.update_eq_self t₁ base).symm
  have h2 : (fun j : Fin n ↦ jwFactor q j * jwFactor p j) =
      Function.update base t₁ (jwFactor q t₁ * jwFactor p t₁) := by
    funext j
    by_cases hjt : j = t₁
    · rw [hjt, Function.update_self]
    · rw [Function.update_of_ne hjt]
      have hjne : j.val ≠ p.val / 2 := fun h ↦ hjt (Fin.ext h)
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · simp only [base, jwFactor_of_lt hlt, jwFactor_of_lt (by omega : j.val < q.val / 2)]
      · simp only [base, jwFactor_of_gt hgt, mul_one, one_mul]
  have hanti_t1 : jwFactor p t₁ * jwFactor q t₁ + jwFactor q t₁ * jwFactor p t₁ = 0 := by
    by_cases hdiv : p.val / 2 = q.val / 2
    · rw [jwFactor_eq_even ht1 (by omega), jwFactor_eq_odd (ht1.trans hdiv) (by omega)]
      exact pauliBoolZ_mul_pauliBoolY_add_pauliBoolY_mul_pauliBoolZ
    · rw [jwFactor_of_lt (by omega : t₁.val < q.val / 2)]
      by_cases hpmod : p.val % 2 = 0
      · rw [jwFactor_eq_even ht1 hpmod]
        exact pauliBoolZ_mul_pauliBoolX_add_pauliBoolX_mul_pauliBoolZ
      · rw [jwFactor_eq_odd ht1 hpmod]
        exact pauliBoolY_mul_pauliBoolX_add_pauliBoolX_mul_pauliBoolY
  rw [h1, h2, ← kronSiteMatrix_update_add, hanti_t1, kronSiteMatrix_update_zero]

/-- **Jordan–Wigner Clifford Anticommutation Relation**: for all `p, q : Fin (2 * n)`,
`Γ_p * Γ_q + Γ_q * Γ_p = 2 δ_{p,q} • 1`. -/
theorem jwGamma_anticommute (p q : Fin (2 * n)) :
    jwGamma p * jwGamma q + jwGamma q * jwGamma p = if p = q then (2 : ℂ) • 1 else 0 := by
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · simp [ne_of_lt hpq, jwGamma_anticommute_of_lt hpq]
  · simp [jwGamma_mul_self, two_smul]
  · rw [add_comm]; simp [ne_of_gt hqp, jwGamma_anticommute_of_lt hqp]

/-- Global spin-flip anticommutes with every Jordan–Wigner Clifford matrix. -/
@[simp] theorem spinFlipOp_anticommute_jwGamma (p : Fin (2 * n)) :
    spinFlipOp n * jwGamma p + jwGamma p * spinFlipOp n = 0 := by
  rw [spinFlipOp_eq_kronSiteMatrix, jwGamma_eq_kronSiteMatrix, kronSiteMatrix_mul,
    kronSiteMatrix_mul]
  let t : Fin n := ⟨p.val / 2, by omega⟩
  have ht : t.val = p.val / 2 := rfl
  let base : Fin n → Matrix Bool Bool ℂ := fun j ↦ pauliBoolX * jwFactor p j
  have h1 : (fun j : Fin n ↦ pauliBoolX * jwFactor p j) =
      Function.update base t (pauliBoolX * jwFactor p t) :=
    (Function.update_eq_self t base).symm
  have h2 : (fun j : Fin n ↦ jwFactor p j * pauliBoolX) =
      Function.update base t (jwFactor p t * pauliBoolX) := by
    funext j
    by_cases hjt : j = t
    · rw [hjt, Function.update_self]
    · rw [Function.update_of_ne hjt]
      have hjne : j.val ≠ p.val / 2 := fun h ↦ hjt (Fin.ext h)
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · simp only [base, jwFactor_of_lt hlt]
      · simp only [base, jwFactor_of_gt hgt, mul_one, one_mul]
  have hanti : pauliBoolX * jwFactor p t + jwFactor p t * pauliBoolX = 0 := by
    by_cases hpmod : p.val % 2 = 0
    · rw [jwFactor_eq_even ht hpmod]
      exact pauliBoolX_mul_pauliBoolZ_add_pauliBoolZ_mul_pauliBoolX
    · rw [jwFactor_eq_odd ht hpmod]
      exact pauliBoolX_mul_pauliBoolY_add_pauliBoolY_mul_pauliBoolX
  rw [h1, h2, ← kronSiteMatrix_update_add, hanti, kronSiteMatrix_update_zero]

/-- **Single-Site Pauli-`X` via Jordan–Wigner Matrices**: for every site `t : Fin n`,
`X_t = i • (Γ_{2t} * Γ_{2t+1})`. -/
theorem pauliXSite_eq_jwGamma (t : Fin n) :
    pauliXSite t =
      Complex.I • (jwGamma ⟨2 * t.val, by omega⟩ * jwGamma ⟨2 * t.val + 1, by omega⟩) := by
  rw [jwGamma_eq_kronSiteMatrix, jwGamma_eq_kronSiteMatrix, kronSiteMatrix_mul]
  have hprod :
      (fun j : Fin n ↦
          jwFactor ⟨2 * t.val, by omega⟩ j * jwFactor ⟨2 * t.val + 1, by omega⟩ j) =
        Function.update (fun _ : Fin n ↦ (1 : Matrix Bool Bool ℂ)) t
          ((-Complex.I) • pauliBoolX) := by
    funext j
    rcases lt_trichotomy j.val t.val with hlt | heq | hgt
    · have hne : j ≠ t := fun h ↦ by have hv := congrArg Fin.val h; omega
      rw [Function.update_of_ne hne, jwFactor_mk_lt _ (by omega), jwFactor_mk_lt _ (by omega),
        pauliBoolX_mul_self]
    · rw [jwFactor_mk_even _ (by omega) (by omega), jwFactor_mk_odd _ (by omega) (by omega),
        pauliBoolZ_mul_pauliBoolY, Fin.ext heq, Function.update_self]
    · have hne : j ≠ t := fun h ↦ by have hv := congrArg Fin.val h; omega
      rw [Function.update_of_ne hne, jwFactor_mk_gt _ (by omega), jwFactor_mk_gt _ (by omega),
        mul_one]
  rw [hprod, ← siteOpMatrix_eq_kronSiteMatrix_update, siteOpMatrix_smul, smul_smul,
    pauliXSite_def]
  norm_num

/-- **Nearest-Neighbor Bulk Ising Bond via Jordan–Wigner Matrices**: for `t + 1 < n`,
`Z_t * Z_{t+1} = i • (Γ_{2t+1} * Γ_{2(t+1)})`. -/
theorem pauliZSite_mul_succ_eq_jwGamma (t : ℕ) (ht : t + 1 < n) :
    pauliZSite ⟨t, by omega⟩ * pauliZSite ⟨t + 1, ht⟩ =
      Complex.I • (jwGamma ⟨2 * t + 1, by omega⟩ * jwGamma ⟨2 * (t + 1), by omega⟩) := by
  let k₀ : Fin n := ⟨t, by omega⟩
  let k₁ : Fin n := ⟨t + 1, ht⟩
  have hk01 : k₀ ≠ k₁ := fun h ↦ by have hv : t = t + 1 := congrArg Fin.val h; omega
  have hI : Complex.I * -Complex.I = 1 := by norm_num
  rw [jwGamma_eq_kronSiteMatrix, jwGamma_eq_kronSiteMatrix, kronSiteMatrix_mul,
    smul_kronSiteMatrix _ _ k₀, pauliZSite_def, pauliZSite_def,
    siteOpMatrix_eq_kronSiteMatrix_update pauliBoolZ k₀,
    siteOpMatrix_eq_kronSiteMatrix_update pauliBoolZ k₁, kronSiteMatrix_mul]
  refine congrArg kronSiteMatrix (funext fun j ↦ ?_)
  rcases lt_trichotomy j.val t with hlt | heq | hgt
  · have hj0 : j ≠ k₀ := fun h ↦ by have hv : j.val = t := congrArg Fin.val h; omega
    have hj1 : j ≠ k₁ := fun h ↦ by have hv : j.val = t + 1 := congrArg Fin.val h; omega
    rw [Function.update_of_ne hj0, Function.update_of_ne hj1, Function.update_of_ne hj0,
      jwFactor_mk_lt _ (by omega), jwFactor_mk_lt _ (by omega), pauliBoolX_mul_self, mul_one]
  · have hj0 : j = k₀ := Fin.ext heq
    have hk₀_eq : k₀.val = t := rfl
    rw [hj0, Function.update_self, Function.update_of_ne hk01, Function.update_self,
      jwFactor_mk_odd _ (by omega) (by omega), jwFactor_mk_lt _ (by omega),
      pauliBoolY_mul_pauliBoolX, smul_smul, hI, one_smul, mul_one]
  · rcases lt_trichotomy j.val (t + 1) with hlt1 | heq1 | hgt1
    · omega
    · have hj1 : j = k₁ := Fin.ext heq1
      have hj0 : j ≠ k₀ := hj1 ▸ hk01.symm
      rw [Function.update_of_ne hj0, Function.update_of_ne hj0,
        jwFactor_mk_gt _ (by omega), jwFactor_mk_even _ (by omega) (by omega),
        hj1, Function.update_self]
    · have hj0 : j ≠ k₀ := fun h ↦ by have hv : j.val = t := congrArg Fin.val h; omega
      have hj1 : j ≠ k₁ := fun h ↦ by have hv : j.val = t + 1 := congrArg Fin.val h; omega
      rw [Function.update_of_ne hj0, Function.update_of_ne hj1, Function.update_of_ne hj0,
        jwFactor_mk_gt _ (by omega), jwFactor_mk_gt _ (by omega), one_mul]

/-- **Periodic Boundary Ising Bond via Jordan–Wigner Matrices**: for `1 ≤ n`,
`Z_{n-1} * Z_0 = (-i) • (spinFlipOp n * Γ_{2n-1} * Γ_0)`. -/
theorem pauliZSite_last_mul_zero_eq_jwGamma (hn : 1 ≤ n) :
    pauliZSite ⟨n - 1, by omega⟩ * pauliZSite ⟨0, by omega⟩ =
      (-Complex.I) •
        (spinFlipOp n * jwGamma ⟨2 * n - 1, by omega⟩ * jwGamma ⟨0, by omega⟩) := by
  have hI : -Complex.I * Complex.I = 1 := by norm_num
  rw [spinFlipOp_eq_kronSiteMatrix, jwGamma_eq_kronSiteMatrix, jwGamma_eq_kronSiteMatrix,
    kronSiteMatrix_mul, kronSiteMatrix_mul]
  by_cases hn1 : n = 1
  · subst hn1
    let k0 : Fin 1 := ⟨0, by decide⟩
    have h00 : (⟨1 - 1, by omega⟩ : Fin 1) = k0 := rfl
    rw [h00, pauliZSite_mul_self, smul_kronSiteMatrix _ _ k0, ← kronSiteMatrix_one]
    refine congrArg kronSiteMatrix (funext fun j ↦ ?_)
    have hjk0 : j = k0 := Subsingleton.elim j k0
    have hk0_val : k0.val = 0 := rfl
    rw [hjk0, Function.update_self, jwFactor_mk_odd _ (by omega) (by decide),
      jwFactor_mk_even _ (by omega) (by decide), pauliBoolX_mul_pauliBoolY, smul_mul_assoc,
      pauliBoolZ_mul_self, smul_smul, hI, one_smul]
  · have hn2 : 2 ≤ n := by omega
    let kL : Fin n := ⟨n - 1, by omega⟩
    let k0 : Fin n := ⟨0, by omega⟩
    have hkL0 : kL ≠ k0 := fun h ↦ by have hv : n - 1 = 0 := congrArg Fin.val h; omega
    rw [smul_kronSiteMatrix _ _ kL, pauliZSite_def, pauliZSite_def,
      siteOpMatrix_eq_kronSiteMatrix_update pauliBoolZ kL,
      siteOpMatrix_eq_kronSiteMatrix_update pauliBoolZ k0, kronSiteMatrix_mul]
    refine congrArg kronSiteMatrix (funext fun j ↦ ?_)
    have hjlt : j.val < n := j.isLt
    rcases eq_or_ne j.val 0 with hj0 | hj0
    · have hjk0 : j = k0 := Fin.ext hj0
      have hneL : j ≠ kL := hjk0 ▸ hkL0.symm
      rw [Function.update_of_ne hneL, Function.update_of_ne hneL,
        jwFactor_mk_lt _ (by omega), jwFactor_mk_even _ (by omega) (by omega),
        pauliBoolX_mul_self, hjk0, Function.update_self]
    · rcases eq_or_ne j.val (n - 1) with hjL | hjL
      · have hjkL : j = kL := Fin.ext hjL
        have hkL_val : kL.val = n - 1 := rfl
        rw [hjkL, Function.update_self, Function.update_of_ne hkL0, Function.update_self,
          jwFactor_mk_odd _ (by omega) (by omega), jwFactor_mk_gt _ (by omega),
          pauliBoolX_mul_pauliBoolY, mul_one, mul_one, smul_smul, hI, one_smul]
      · have hne0 : j ≠ k0 := fun h ↦ hj0 (congrArg Fin.val h)
        have hneL : j ≠ kL := fun h ↦ hjL (congrArg Fin.val h)
        rw [Function.update_of_ne hneL, Function.update_of_ne hne0, Function.update_of_ne hneL,
          jwFactor_mk_lt _ (by omega), jwFactor_mk_gt _ (by omega), pauliBoolX_mul_self,
          mul_one]

/-- **Global Spin-Flip Factorization into Jordan–Wigner Pairs**:
`spinFlipOp n = ∏_{t=0}^{n-1} (i • (Γ_{2t} * Γ_{2t+1}))`. -/
theorem spinFlipOp_eq_prod_jwGamma (n : ℕ) :
    spinFlipOp n =
      (List.ofFn fun t : Fin n ↦
        Complex.I • (jwGamma ⟨2 * t.val, by omega⟩ * jwGamma ⟨2 * t.val + 1, by omega⟩)).prod := by
  rw [spinFlipOp_def]
  exact congrArg List.prod (congrArg List.ofFn (funext fun t ↦ pauliXSite_eq_jwGamma t))

end JordanWignerClifford

end Papers.arxiv_2607_16735
