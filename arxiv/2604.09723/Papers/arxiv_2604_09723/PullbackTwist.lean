module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Order-3 pi-formulas,
   Apery-like kernels, and Clausen functoriality for Conservative Matrix Fields",
   arXiv:2604.09723, https://arxiv.org/abs/2604.09723. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09723.DombPullback

/-!
# Pullback–Twist Functoriality for Conservative Matrix Fields

This module formalizes Section 4.8 of Alex Shvets, *Order-3 $\pi$-formulas,
Apéry-like kernels, and Clausen functoriality for Conservative Matrix Fields* (`arXiv:2604.09723`):

1. **Nonconstant rational maps and rational composition (`IsNonconstantRatFunc`, `ratFuncComp`)**:
   transcendence of nonconstant $\phi \in F(x)$ over $F$, the concrete composition endomorphism
   $f(z) \mapsto f(\phi(x))$ on `RatFunc F`, its chain rule `ratFuncDeriv_ratFuncComp` for
   `ratFuncDeriv`, and the Euler chain rule `ratFuncTheta_ratFuncComp` for
   $\theta = X \frac{\mathrm{d}}{\mathrm{d}X}$.
2. **Pullback–twist transport of shift and differential matrices**:
   `pullback_twist_shift_matrix`, `pullback_twist_diff_matrix` (derived directly from
   $\theta_z(B) = B M_{\theta_z}$ via `ratFuncComp`), and `sym2_commutes_with_pullback_twist`.
3. **CMF-level functoriality (`ConservativeMatrixField.pullbackTwist`, `mvRatPullback`)**:
   `mvRatComp`, `ConservativeMatrixField.pullbackTwist`,
   `ConservativeMatrixField.pullbackTwist_fixed`, `ConservativeMatrixField.sym2_pullbackTwist`,
   `mvRatPullback`, and `pullback_twist_cmf_cocycle`.

## Main declarations

- `IsNonconstantRatFunc`, `dombBelyiMap_isNonconstant`, `aeval_ne_zero_of_isNonconstantRatFunc`.
- `ratFuncComp`, `ratFuncDeriv_ratFuncComp`, `ratFuncTheta`, `ratFuncTheta_ratFuncComp`.
- `pullback_twist_shift_matrix`, `pullback_twist_diff_matrix`,
  `sym2_commutes_with_pullback_twist`.
- `mvRatComp`, `ConservativeMatrixField.pullbackTwist`,
  `ConservativeMatrixField.pullbackTwist_fixed`, `ConservativeMatrixField.sym2_pullbackTwist`,
  `mvRatPullback`, `pullback_twist_cmf_cocycle`.

## Source correspondence

- `\label{thm:pullback-cmf}`: `IsNonconstantRatFunc`, `ratFuncComp`,
  `ratFuncDeriv_ratFuncComp`, `ratFuncTheta_ratFuncComp`, `pullback_twist_shift_matrix`,
  `pullback_twist_diff_matrix`, `sym2_commutes_with_pullback_twist`,
  `ConservativeMatrixField.pullbackTwist`, `ConservativeMatrixField.sym2_pullbackTwist`,
  `mvRatPullback`, `pullback_twist_cmf_cocycle`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_09723

noncomputable section

open Finset Polynomial
open scoped nonZeroDivisors

section PullbackTwistCMF

/-- A univariate rational function $\phi \in F(X)$ is **nonconstant** if it does not lie in the
image of `algebraMap F (RatFunc F)`. -/
def IsNonconstantRatFunc {F : Type*} [Field F] (φ : RatFunc F) : Prop :=
  ∀ c : F, φ ≠ algebraMap F (RatFunc F) c

/-- Definitional expansion of `IsNonconstantRatFunc`. -/
theorem isNonconstantRatFunc_def {F : Type*} [Field F] (φ : RatFunc F) :
    IsNonconstantRatFunc φ = ∀ c : F, φ ≠ algebraMap F (RatFunc F) c := rfl

@[simp] theorem isNonconstantRatFunc_iff {F : Type*} [Field F] {φ : RatFunc F} :
    IsNonconstantRatFunc φ ↔ ∀ c : F, φ ≠ algebraMap F (RatFunc F) c := Iff.rfl

/-- Every nonconstant rational function is nonzero. -/
theorem IsNonconstantRatFunc.ne_zero {F : Type*} [Field F] {φ : RatFunc F}
    (hφ : IsNonconstantRatFunc φ) : φ ≠ 0 := by
  simpa using hφ 0

private theorem ratFunc_algebraMap_eq_C {F : Type*} [Field F] (c : F) :
    algebraMap F (RatFunc F) c = algebraMap F[X] (RatFunc F) (Polynomial.C c) := by
  rw [RatFunc.algebraMap_apply, map_one, div_one, Polynomial.algebraMap_eq]

/-- The degree-$3$ Domb Belyi map $\phi(x) = 108 x^2 / (1 - 4x)^3$ is nonconstant. -/
theorem dombBelyiMap_isNonconstant : IsNonconstantRatFunc dombBelyiMap := by
  intro c hc
  have hd : ratFuncDeriv dombBelyiMap = 0 := by rw [hc, ratFuncDeriv_algebraMap]
  rw [dombBelyiMap_deriv, RatFunc.mk_eq_div, div_eq_zero_iff] at hd
  rcases hd with hnum | hden
  · have h := congrArg (Polynomial.eval 1)
      (RatFunc.algebraMap_injective ℚ (hnum.trans (map_zero _).symm))
    norm_num at h
  · have h := congrArg (Polynomial.eval 0)
      (RatFunc.algebraMap_injective ℚ (hden.trans (map_zero _).symm))
    norm_num at h

/-- Any nonconstant rational function $\phi \in F(X)$ is transcendental over $F$: evaluating any
nonzero polynomial $P \in F[X]$ at $\phi$ yields a nonzero rational function. -/
theorem aeval_ne_zero_of_isNonconstantRatFunc {F : Type*} [Field F] {φ : RatFunc F}
    (hφ : IsNonconstantRatFunc φ) {P : F[X]} (hP : P ≠ 0) :
    Polynomial.aeval φ P ≠ 0 := by
  intro heval
  set n := P.natDegree
  by_cases hn0 : n = 0
  · have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn0
    have hc0 : P.coeff 0 ≠ 0 := fun h ↦ hP (by rw [hPC, h, map_zero])
    rw [hPC, Polynomial.aeval_C] at heval
    exact hc0 (RingHom.injective (algebraMap F (RatFunc F)) (heval.trans (map_zero _).symm))
  · set p := φ.num
    set q := φ.denom
    have hq0 : q ≠ 0 := RatFunc.denom_ne_zero φ
    have hq_rat : algebraMap F[X] (RatFunc F) q ≠ 0 := RatFunc.algebraMap_ne_zero hq0
    have hpq : φ = algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q :=
      (RatFunc.num_div_denom φ).symm
    have hP_sum : P = ∑ i ∈ range (n + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ i := by
      ext k
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hk : k < n + 1
      · rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hk)]
      · rw [Finset.sum_ite_eq, ite_eq_right (by simpa using hk)]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hhomog : ∑ i ∈ range (n + 1), Polynomial.C (P.coeff i) * p ^ i * q ^ (n - i) = 0 := by
      apply RatFunc.algebraMap_injective F
      rw [map_zero, map_sum]
      have hmul : (∑ i ∈ range (n + 1),
          Polynomial.aeval φ (Polynomial.C (P.coeff i) * Polynomial.X ^ i)) *
            (algebraMap F[X] (RatFunc F) q) ^ n = 0 := by
        rw [← map_sum, ← hP_sum, heval, zero_mul]
      rw [← hmul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsplit : (algebraMap F[X] (RatFunc F) q) ^ n =
          (algebraMap F[X] (RatFunc F) q) ^ i * (algebraMap F[X] (RatFunc F) q) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_of_le hin]
      have hqi : (algebraMap F[X] (RatFunc F) q) ^ i ≠ 0 := pow_ne_zero i hq_rat
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, ratFunc_algebraMap_eq_C]
      rw [hpq, div_pow, hsplit]
      calc algebraMap F[X] (RatFunc F) (Polynomial.C (P.coeff i)) *
            algebraMap F[X] (RatFunc F) p ^ i * algebraMap F[X] (RatFunc F) q ^ (n - i)
          = algebraMap F[X] (RatFunc F) (Polynomial.C (P.coeff i)) *
              (algebraMap F[X] (RatFunc F) p ^ i / algebraMap F[X] (RatFunc F) q ^ i *
                algebraMap F[X] (RatFunc F) q ^ i) *
              algebraMap F[X] (RatFunc F) q ^ (n - i) := by rw [div_mul_cancel₀ _ hqi]
        _ = _ := by ring
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hhomog
    have htail : ∑ i ∈ range n, Polynomial.C (P.coeff i) * p ^ i * q ^ (n - i) =
        q * ∑ i ∈ range n, Polynomial.C (P.coeff i) * p ^ i * q ^ (n - 1 - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hilt : i < n := Finset.mem_range.mp hi
      have hexp : n - i = (n - 1 - i) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [htail] at hhomog
    have hlead_ne : P.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have hdvd : q ∣ p ^ n := by
      refine ⟨-Polynomial.C (P.coeff n)⁻¹ *
        ∑ i ∈ range n, Polynomial.C (P.coeff i) * p ^ i * q ^ (n - 1 - i), ?_⟩
      have h1 : Polynomial.C (P.coeff n)⁻¹ * Polynomial.C (P.coeff n) * p ^ n = p ^ n := by
        rw [← map_mul, inv_mul_cancel₀ hlead_ne, map_one, one_mul]
      linear_combination -h1 + Polynomial.C (P.coeff n)⁻¹ * hhomog
    rcases (RatFunc.isCoprime_num_denom φ).pow_left with ⟨a, b, hab⟩
    rcases hdvd with ⟨k, hk⟩
    have hq_unit_eq : q * (a * k + b) = 1 := by linear_combination hab - a * hk
    have hakb_ne : a * k + b ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hq_unit_eq, h0, mul_zero])
    have hdeg0 : q.natDegree + (a * k + b).natDegree = 0 := by
      rw [← Polynomial.natDegree_mul hq0 hakb_ne, hq_unit_eq, Polynomial.natDegree_one]
    have hq_deg : q.natDegree = 0 := by omega
    have hq_eq1 : q = 1 := by
      have hqC := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
      have hm : q.coeff 0 = 1 := by
        rw [← hq_deg]; exact (RatFunc.monic_denom φ).leadingCoeff
      rw [hqC, hm, map_one]
    rw [hq_eq1, map_one, div_one] at hpq
    have haeval_p : Polynomial.aeval φ P = algebraMap F[X] (RatFunc F) (P.comp p) := by
      rw [hpq, Polynomial.comp_eq_aeval]
      exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom F F[X] (RatFunc F)) p P
    rw [haeval_p] at heval
    have hPcomp0 : P.comp p = 0 :=
      RatFunc.algebraMap_injective F (heval.trans (map_zero _).symm)
    by_cases hp_deg : p.natDegree = 0
    · have hpC := Polynomial.eq_C_of_natDegree_eq_zero hp_deg
      rw [hpC, ← ratFunc_algebraMap_eq_C] at hpq
      exact hφ (p.coeff 0) hpq
    · have hdeg_comp : (P.comp p).natDegree = n * p.natDegree := Polynomial.natDegree_comp
      rw [hPcomp0, Polynomial.natDegree_zero] at hdeg_comp
      exact mul_ne_zero hn0 hp_deg hdeg_comp.symm

/-- Rational-function pullback endomorphism $f(z) \mapsto f(\phi(x))$ on `RatFunc F` for a
nonconstant rational map $\phi \in F(x)$. -/
@[no_expose]
def ratFuncComp {F : Type*} [Field F] (φ : RatFunc F) (hφ : IsNonconstantRatFunc φ) :
    RatFunc F →+* RatFunc F :=
  (RatFunc.liftAlgHom (Polynomial.aeval φ) fun q hq ↦ by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact aeval_ne_zero_of_isNonconstantRatFunc hφ
      (mem_nonZeroDivisors_iff_ne_zero.mp hq)).toRingHom

@[simp] theorem ratFuncComp_algebraMap_poly {F : Type*} [Field F]
    (φ : RatFunc F) (hφ : IsNonconstantRatFunc φ) (p : F[X]) :
    ratFuncComp φ hφ (algebraMap F[X] (RatFunc F) p) = Polynomial.aeval φ p := by
  rw [ratFuncComp]
  exact RatFunc.liftRingHom_algebraMap _ _ p

theorem ratFuncComp_X {F : Type*} [Field F]
    (φ : RatFunc F) (hφ : IsNonconstantRatFunc φ) :
    ratFuncComp φ hφ (algebraMap F[X] (RatFunc F) Polynomial.X) = φ := by
  simp

theorem ratFuncComp_algebraMap {F : Type*} [Field F]
    (φ : RatFunc F) (hφ : IsNonconstantRatFunc φ) (c : F) :
    ratFuncComp φ hφ (algebraMap F (RatFunc F) c) = algebraMap F (RatFunc F) c := by
  rw [ratFunc_algebraMap_eq_C, ratFuncComp_algebraMap_poly, Polynomial.aeval_C]
  exact ratFunc_algebraMap_eq_C c

/-- Evaluation of `ratFuncComp φ hφ` on a formal quotient `RatFunc.mk p q`. -/
theorem ratFuncComp_mk {F : Type*} [Field F]
    (φ : RatFunc F) (hφ : IsNonconstantRatFunc φ) (p q : F[X]) :
    ratFuncComp φ hφ (RatFunc.mk p q) = Polynomial.aeval φ p / Polynomial.aeval φ q := by
  rw [ratFuncComp, RatFunc.mk_eq_div]
  exact RatFunc.liftAlgHom_apply_div _ _ p q

private theorem ratFuncDeriv_aeval {F : Type*} [Field F] (φ : RatFunc F) (p : F[X]) :
    ratFuncDeriv (Polynomial.aeval φ p) =
      Polynomial.aeval φ (Polynomial.derivative p) * ratFuncDeriv φ := by
  induction p using Polynomial.induction_on with
  | C a => simp [ratFuncDeriv_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n a _ =>
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, map_natCast]
    rw [ratFuncDeriv_mul, ratFuncDeriv_algebraMap, mul_zero, add_zero, ratFuncDeriv_pow,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

/-- **Chain rule for `ratFuncDeriv` under rational pullback**:
$(f \circ \phi)'(x) = f'(\phi(x)) \, \phi'(x)$ for every $f \in F(z)$ and nonconstant
$\phi \in F(x)$. -/
theorem ratFuncDeriv_ratFuncComp {F : Type*} [Field F]
    (φ : RatFunc F) (hφ : IsNonconstantRatFunc φ) (f : RatFunc F) :
    ratFuncDeriv (ratFuncComp φ hφ f) =
      ratFuncComp φ hφ (ratFuncDeriv f) * ratFuncDeriv φ := by
  induction f using RatFunc.induction_on' with
  | _pq p q hq =>
    have hq_ev : Polynomial.aeval φ q ≠ 0 := aeval_ne_zero_of_isNonconstantRatFunc hφ hq
    rw [ratFuncDeriv_mk, ratFuncComp_mk φ hφ p q, ratFuncComp_mk φ hφ _ (q ^ 2),
      ratFuncDeriv_div _ hq_ev, ratFuncDeriv_aeval, ratFuncDeriv_aeval]
    simp only [map_sub, map_mul, map_pow]
    field_simp [hq_ev]

/-- Formal Euler operator $\theta = X \frac{\mathrm{d}}{\mathrm{d}X}$ on `RatFunc F`. -/
def ratFuncTheta {F : Type*} [Field F] (f : RatFunc F) : RatFunc F :=
  algebraMap F[X] (RatFunc F) Polynomial.X * ratFuncDeriv f

/-- Leibniz product rule for `ratFuncTheta`. -/
theorem ratFuncTheta_mul {F : Type*} [Field F] (f g : RatFunc F) :
    ratFuncTheta (f * g) = f * ratFuncTheta g + g * ratFuncTheta f := by
  simp only [ratFuncTheta, ratFuncDeriv_mul]; ring

/-- **Euler chain rule for `ratFuncTheta` under rational pullback**:
$\theta_x(f(\phi(x))) = \frac{\theta_x(\phi)}{\phi} \, (\theta_z f)(\phi(x))$ for every
$f \in F(z)$ and nonconstant $\phi \in F(x)$. -/
theorem ratFuncTheta_ratFuncComp {F : Type*} [Field F]
    (φ : RatFunc F) (hφ : IsNonconstantRatFunc φ) (f : RatFunc F) :
    ratFuncTheta (ratFuncComp φ hφ f) =
      (ratFuncTheta φ / φ) * ratFuncComp φ hφ (ratFuncTheta f) := by
  have hφ0 : φ ≠ 0 := hφ.ne_zero
  simp only [ratFuncTheta, map_mul, ratFuncComp_X, ratFuncDeriv_ratFuncComp]
  field_simp [hφ0]

/-- **Theorem 4.11, shift transport**:
for a nonconstant rational map $\phi \in F(x)$, a parameter-shift endomorphism $\sigma$ commuting
with composition by $\phi$, a row basis $B$ satisfying $\sigma(B) = B M_v$, and $\rho \ne 0$, the
pulled-back twisted basis $\widetilde B = \rho \, (B \circ \phi)$ satisfies
$\sigma(\widetilde B) = \widetilde B \, \widetilde M_v$ with
$\widetilde M_v = \frac{\sigma(\rho)}{\rho} (M_v \circ \phi)$; when $\sigma(\rho) = \rho$,
$\widetilde M_v = M_v \circ \phi$. -/
theorem pullback_twist_shift_matrix {r : ℕ} {F : Type*} [Field F]
    (φ : RatFunc F) (hφ : IsNonconstantRatFunc φ)
    (σ : RatFunc F →+* RatFunc F)
    (hσ_comp : ∀ f : RatFunc F, σ (ratFuncComp φ hφ f) = ratFuncComp φ hφ (σ f))
    (ρ : RatFunc F) (hρ : ρ ≠ 0)
    (B : Matrix Unit (Fin r) (RatFunc F))
    (Mv : Matrix (Fin r) (Fin r) (RatFunc F))
    (hB : B.map σ = B * Mv) :
    let B_tilde := ρ • B.map (ratFuncComp φ hφ)
    (B_tilde.map σ = B_tilde * ((σ ρ / ρ) • Mv.map (ratFuncComp φ hφ))) ∧
      (σ ρ = ρ → B_tilde.map σ = B_tilde * Mv.map (ratFuncComp φ hφ)) := by
  intro B_tilde
  have hBφ : (B.map (ratFuncComp φ hφ)).map σ =
      B.map (ratFuncComp φ hφ) * Mv.map (ratFuncComp φ hφ) := by
    ext ⟨⟩ j
    have hj : σ (B () j) = ∑ k : Fin r, B () k * Mv k j := by
      simpa only [Matrix.map_apply, Matrix.mul_apply] using congrFun (congrFun hB ()) j
    simp only [Matrix.map_apply, hσ_comp, hj, Matrix.mul_apply, map_sum, map_mul]
  have h1 : B_tilde.map σ = B_tilde * ((σ ρ / ρ) • Mv.map (ratFuncComp φ hφ)) := by
    ext ⟨⟩ j
    have hj : σ (ratFuncComp φ hφ (B () j)) =
        ∑ k : Fin r, ratFuncComp φ hφ (B () k) * ratFuncComp φ hφ (Mv k j) := by
      simpa only [Matrix.map_apply, Matrix.mul_apply] using congrFun (congrFun hBφ ()) j
    simp only [B_tilde, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
      Matrix.mul_apply]
    rw [hj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc σ ρ * (ratFuncComp φ hφ (B () k) * ratFuncComp φ hφ (Mv k j))
        = (σ ρ / ρ * ρ) * (ratFuncComp φ hφ (B () k) * ratFuncComp φ hφ (Mv k j)) := by
          rw [div_mul_cancel₀ _ hρ]
      _ = ρ * ratFuncComp φ hφ (B () k) * (σ ρ / ρ * ratFuncComp φ hφ (Mv k j)) := by ring
  refine ⟨h1, fun hfix ↦ ?_⟩
  rw [h1, hfix, div_self hρ, one_smul]

/-- **Theorem 4.11, differential transport**:
if $B \in F(z)^{1 \times r}$ satisfies $\theta_z(B) = B M_{\theta_z}$, $\phi \in F(x)$ is a
nonconstant rational map, and $\rho \in F(x)^\times$, then the pulled-back twisted basis
$\widetilde B = \rho \, (B \circ \phi)$ satisfies
$\theta_x(\widetilde B) = \widetilde B \, \widetilde M_{\theta_x}$ where
$\widetilde M_{\theta_x} = \frac{x \rho'}{\rho} I_r + \frac{x \phi'}{\phi} (M_{\theta_z} \circ
\phi)$. -/
theorem pullback_twist_diff_matrix {r : ℕ} {F : Type*} [Field F]
    (φ : RatFunc F) (hφ : IsNonconstantRatFunc φ)
    (ρ : RatFunc F) (hρ : ρ ≠ 0)
    (B : Matrix Unit (Fin r) (RatFunc F))
    (Mθz : Matrix (Fin r) (Fin r) (RatFunc F))
    (hB : B.map ratFuncTheta = B * Mθz) :
    let B_tilde := ρ • B.map (ratFuncComp φ hφ)
    B_tilde.map ratFuncTheta =
      B_tilde *
        ((ratFuncTheta ρ / ρ) • (1 : Matrix (Fin r) (Fin r) (RatFunc F)) +
          (ratFuncTheta φ / φ) • Mθz.map (ratFuncComp φ hφ)) := by
  intro B_tilde
  have hBφ : (B.map (ratFuncComp φ hφ)).map ratFuncTheta =
      (ratFuncTheta φ / φ) • (B.map (ratFuncComp φ hφ) * Mθz.map (ratFuncComp φ hφ)) := by
    ext ⟨⟩ j
    have hj : ratFuncTheta (B () j) = ∑ k : Fin r, B () k * Mθz k j := by
      simpa only [Matrix.map_apply, Matrix.mul_apply] using congrFun (congrFun hB ()) j
    simp only [Matrix.map_apply, ratFuncTheta_ratFuncComp, hj, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, map_sum, map_mul]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
  dsimp only [B_tilde]
  rw [Matrix.smul_mul, smul_comm (ratFuncTheta φ / φ) ρ, ← hBφ]
  ext ⟨⟩ j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ratFuncTheta_mul]
  rw [← mul_assoc (ratFuncTheta ρ / ρ) ρ, div_mul_cancel₀ _ hρ,
    mul_comm (ratFuncTheta ρ), add_comm]

/-- **Theorem 4.11, $\Sym^2$ twist commutativity**:
for a rank-$2$ row basis $B$, nonconstant rational pullback $\phi$, and $\rho = \rho_{1/2}^2$,
$\Sym^2(\rho_{1/2} \, (B \circ \phi)) = \rho \, (\Sym^2(B) \circ \phi)$. -/
theorem sym2_commutes_with_pullback_twist {F : Type*} [Field F]
    (φ : RatFunc F) (hφ : IsNonconstantRatFunc φ)
    (ρ_half : RatFunc F) (B : Matrix Unit (Fin 2) (RatFunc F)) :
    sym2Row (ρ_half • B.map (ratFuncComp φ hφ)) =
      (ρ_half ^ 2) • (sym2Row B).map (ratFuncComp φ hφ) := by
  rw [sym2Row_smul, sym2Row_map]

private def glScalarUnitsAux {r : ℕ} {R : Type*} [CommRing R] (u : Rˣ) :
    Matrix.GeneralLinearGroup (Fin r) R where
  val := (u : R) • (1 : Matrix (Fin r) (Fin r) R)
  inv := (↑u⁻¹ : R) • (1 : Matrix (Fin r) (Fin r) R)
  val_inv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, Units.mul_inv, one_smul]
  inv_val := by
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, Units.inv_mul, one_smul]

@[simp] private theorem val_glScalarUnitsAux {r : ℕ} {R : Type*} [CommRing R] (u : Rˣ) :
    ((glScalarUnitsAux u : Matrix.GeneralLinearGroup (Fin r) R) : Matrix (Fin r) (Fin r) R) =
      (u : R) • (1 : Matrix (Fin r) (Fin r) R) := rfl

/-- Scalar unit matrix homomorphism $u \mapsto u \, I_r \in \mathrm{GL}_r(R)$ for $u \in R^\times$.
-/
@[no_expose]
def glScalarUnits {r : ℕ} {R : Type*} [CommRing R] :
    Rˣ →* Matrix.GeneralLinearGroup (Fin r) R where
  toFun := glScalarUnitsAux
  map_one' := Units.ext (by simp)
  map_mul' u v := Units.ext (by
    rw [Units.val_mul, val_glScalarUnitsAux, val_glScalarUnitsAux, val_glScalarUnitsAux,
      Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, Units.val_mul])

@[simp] theorem val_glScalarUnits {r : ℕ} {R : Type*} [CommRing R] (u : Rˣ) :
    ((glScalarUnits u : Matrix.GeneralLinearGroup (Fin r) R) : Matrix (Fin r) (Fin r) R) =
      (u : R) • (1 : Matrix (Fin r) (Fin r) R) := by
  rw [glScalarUnits]
  rfl

private theorem coe_glScalarUnits_mul {r : ℕ} {R : Type*} [CommRing R] (u : Rˣ)
    (g : Matrix.GeneralLinearGroup (Fin r) R) :
    ((glScalarUnits u * g : Matrix.GeneralLinearGroup (Fin r) R) : Matrix (Fin r) (Fin r) R) =
      (u : R) • (g : Matrix (Fin r) (Fin r) R) := by
  rw [Units.val_mul, val_glScalarUnits, Matrix.smul_mul, one_mul]

private theorem glScalarUnits_comm {r : ℕ} {R : Type*} [CommRing R]
    (u : Rˣ) (g : Matrix.GeneralLinearGroup (Fin r) R) :
    glScalarUnits u * g = g * glScalarUnits u := by
  apply Units.ext
  rw [coe_glScalarUnits_mul, Units.val_mul, val_glScalarUnits, Matrix.mul_smul, mul_one]

private theorem map_glScalarUnits {r : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u : Rˣ) :
    Matrix.GeneralLinearGroup.map f (glScalarUnits (r := r) u) =
      glScalarUnits (r := r) (Units.map f.toMonoidHom u) := by
  apply Units.ext
  ext i j
  change f ((glScalarUnits (r := r) u : Matrix (Fin r) (Fin r) R) i j) =
    ((glScalarUnits (r := r) (Units.map f.toMonoidHom u) : Matrix (Fin r) (Fin r) S)) i j
  rw [val_glScalarUnits, val_glScalarUnits]
  have hcoe : ((Units.map f.toMonoidHom u : Sˣ) : S) = f (u : R) := rfl
  rw [hcoe]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem map_glMap_comm {r : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : R →+* R) (g' : S →+* S) (hcomm : ∀ x : R, g' (f x) = f (g x))
    (A : Matrix.GeneralLinearGroup (Fin r) R) :
    Matrix.GeneralLinearGroup.map g' (Matrix.GeneralLinearGroup.map f A) =
      Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.map g A) := by
  ext i j
  exact hcomm ((A : Matrix (Fin r) (Fin r) R) i j)

private theorem sym2GL_glScalarUnits_mul_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u : Sˣ) (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    sym2GL (glScalarUnits u * Matrix.GeneralLinearGroup.map f g) =
      glScalarUnits (u ^ 2) * Matrix.GeneralLinearGroup.map f (sym2GL g) := by
  apply Units.ext
  rw [val_sym2GL, coe_glScalarUnits_mul, sym2Matrix_smul, coe_glScalarUnits_mul]
  have hmap2 : ((Matrix.GeneralLinearGroup.map f g : Matrix.GeneralLinearGroup (Fin 2) S) :
      Matrix (Fin 2) (Fin 2) S) = (g : Matrix (Fin 2) (Fin 2) R).map f := rfl
  have hmap3 : ((Matrix.GeneralLinearGroup.map f (sym2GL g) :
      Matrix.GeneralLinearGroup (Fin 3) S) : Matrix (Fin 3) (Fin 3) S) =
      (sym2Matrix (g : Matrix (Fin 2) (Fin 2) R)).map f := rfl
  rw [hmap2, ← sym2Matrix_map, hmap3, Units.val_pow_eq_pow_val]

private theorem units_map_comp_apply {M : Type*} [Monoid M] (f g : M →* M) (u : Mˣ) :
    Units.map (f.comp g) u = Units.map f (Units.map g u) := rfl

private theorem units_map_eq_self {M : Type*} [Monoid M] (f : M →* M) (u : Mˣ)
    (h : f (u : M) = u) : Units.map f u = u :=
  Units.ext h

/-- Twist cocycle factor $\sigma_v(\rho) \, \rho^{-1} \in K(\mathbf{x})^\times$ for a unit
$\rho \in K(\mathbf{x})^\times$. -/
@[no_expose]
def mvRatShiftRatio {d : ℕ} {K : Type*} [Field K] (v : Fin d → ℤ)
    (ρ : (FractionRing (MvPolynomial (Fin d) K))ˣ) :
    (FractionRing (MvPolynomial (Fin d) K))ˣ :=
  Units.map (mvRatShift v).toMonoidHom ρ * ρ⁻¹

theorem mvRatShiftRatio_def {d : ℕ} {K : Type*} [Field K] (v : Fin d → ℤ)
    (ρ : (FractionRing (MvPolynomial (Fin d) K))ˣ) :
    mvRatShiftRatio v ρ = Units.map (mvRatShift v).toMonoidHom ρ * ρ⁻¹ := by
  rw [mvRatShiftRatio]

theorem mvRatShiftRatio_add {d : ℕ} {K : Type*} [Field K] (v w : Fin d → ℤ)
    (ρ : (FractionRing (MvPolynomial (Fin d) K))ˣ) :
    mvRatShiftRatio (v + w) ρ =
      mvRatShiftRatio v ρ * Units.map (mvRatShift v).toMonoidHom (mvRatShiftRatio w ρ) := by
  have hfg : (mvRatShift (K := K) (v + w)).toMonoidHom =
      (mvRatShift (K := K) v).toMonoidHom.comp (mvRatShift (K := K) w).toMonoidHom :=
    MonoidHom.ext (mvRatShift_add_apply v w)
  rw [mvRatShiftRatio_def, mvRatShiftRatio_def, mvRatShiftRatio_def, hfg,
    units_map_comp_apply, map_mul, map_inv]
  set a := Units.map (mvRatShift v).toMonoidHom ρ
  set c := Units.map (mvRatShift v).toMonoidHom (Units.map (mvRatShift w).toMonoidHom ρ)
  rw [mul_comm a ρ⁻¹, mul_assoc, ← mul_assoc a c, mul_comm a c, mul_assoc c a,
    mul_inv_cancel, mul_one, mul_comm]

theorem mvRatShiftRatio_eq_one {d : ℕ} {K : Type*} [Field K] {v : Fin d → ℤ}
    {ρ : (FractionRing (MvPolynomial (Fin d) K))ˣ}
    (hfix : mvRatShift v (ρ : FractionRing (MvPolynomial (Fin d) K)) = ρ) :
    mvRatShiftRatio v ρ = 1 := by
  have hu : Units.map (mvRatShift v).toMonoidHom ρ = ρ :=
    units_map_eq_self (mvRatShift v).toMonoidHom ρ hfix
  rw [mvRatShiftRatio_def, hu, mul_inv_cancel]

theorem mvRatShiftRatio_pow {d : ℕ} {K : Type*} [Field K] (v : Fin d → ℤ)
    (ρ : (FractionRing (MvPolynomial (Fin d) K))ˣ) (n : ℕ) :
    mvRatShiftRatio v (ρ ^ n) = (mvRatShiftRatio v ρ) ^ n := by
  rw [mvRatShiftRatio_def, mvRatShiftRatio_def, map_pow, mul_pow, inv_pow]

/-- Lift of `ratFuncComp φ hφ` to the parameter-rational-function field
`FractionRing (MvPolynomial (Fin d) (RatFunc K))` acting coefficientwise on $K(z)$ while fixing
the $d$ parameters $\boldsymbol{\lambda}$. -/
@[no_expose]
def mvRatComp {d : ℕ} {K : Type*} [Field K] (φ : RatFunc K) (hφ : IsNonconstantRatFunc φ) :
    FractionRing (MvPolynomial (Fin d) (RatFunc K)) →+*
      FractionRing (MvPolynomial (Fin d) (RatFunc K)) :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial (Fin d) (RatFunc K))
    (FractionRing (MvPolynomial (Fin d) (RatFunc K)))).comp (MvPolynomial.map (ratFuncComp φ hφ)))
    ((IsFractionRing.injective (MvPolynomial (Fin d) (RatFunc K))
      (FractionRing (MvPolynomial (Fin d) (RatFunc K)))).comp
      (MvPolynomial.map_injective (ratFuncComp φ hφ) (RingHom.injective (ratFuncComp φ hφ))))

@[simp] theorem mvRatComp_algebraMap {d : ℕ} {K : Type*} [Field K]
    (φ : RatFunc K) (hφ : IsNonconstantRatFunc φ)
    (p : MvPolynomial (Fin d) (RatFunc K)) :
    mvRatComp φ hφ
        (algebraMap (MvPolynomial (Fin d) (RatFunc K))
          (FractionRing (MvPolynomial (Fin d) (RatFunc K))) p) =
      algebraMap (MvPolynomial (Fin d) (RatFunc K))
        (FractionRing (MvPolynomial (Fin d) (RatFunc K)))
        (MvPolynomial.map (ratFuncComp φ hφ) p) := by
  rw [mvRatComp, IsFractionRing.lift_algebraMap]
  rfl

/-- `mvRatComp φ hφ` commutes with every parameter shift `mvRatShift v` ($v \in \mathbb{Z}^d$). -/
theorem mvRatComp_mvRatShift {d : ℕ} {K : Type*} [Field K]
    (φ : RatFunc K) (hφ : IsNonconstantRatFunc φ) (v : Fin d → ℤ)
    (f : FractionRing (MvPolynomial (Fin d) (RatFunc K))) :
    mvRatShift v (mvRatComp φ hφ f) = mvRatComp φ hφ (mvRatShift v f) := by
  have hhom : (mvRatShift v).toRingHom.comp (mvRatComp φ hφ) =
      (mvRatComp φ hφ).comp (mvRatShift v).toRingHom := by
    apply IsFractionRing.injective_comp_algebraMap (A := MvPolynomial (Fin d) (RatFunc K))
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · simp [RingHom.comp_apply, mvRatComp_algebraMap, MvPolynomial.map_C]
    · simp [RingHom.comp_apply, mvRatComp_algebraMap, mvRatShift_algebraMap]
  exact RingHom.congr_fun hhom f

end PullbackTwistCMF

namespace ConservativeMatrixField

/-- **Theorem 4.11, Concrete Pullback–Twist Functor on CMFs**:
given a Conservative Matrix Field $M$ of rank $r$ in $d$ parameters over `RatFunc K`, a
nonconstant rational pullback $\phi \in K(x)$, and a rational twist
$\rho \in K(x)(\boldsymbol{\lambda})^\times$, the matrices
$\widetilde M_v = \sigma_v(\rho)\rho^{-1} \, \iota_\phi(M_v)$ form a Conservative Matrix Field
`M.pullbackTwist φ hφ ρ` on $\mathbb{Z}^d$. -/
@[no_expose]
def pullbackTwist {d r : ℕ} {K : Type*} [Field K]
    (M : ConservativeMatrixField d r (RatFunc K))
    (φ : RatFunc K) (hφ : IsNonconstantRatFunc φ)
    (ρ : (FractionRing (MvPolynomial (Fin d) (RatFunc K)))ˣ) :
    ConservativeMatrixField d r (RatFunc K) where
  matrix v :=
    glScalarUnits (mvRatShiftRatio v ρ) *
      Matrix.GeneralLinearGroup.map (mvRatComp φ hφ) (M.matrix v)
  cocycle v w := by
    have hshift_scalar :
        glMvRatShift v (glScalarUnits (r := r) (mvRatShiftRatio w ρ)) =
          glScalarUnits (Units.map (mvRatShift v).toMonoidHom (mvRatShiftRatio w ρ)) := by
      rw [glMvRatShift_def]
      exact map_glScalarUnits (mvRatShift v).toRingHom _
    have hshift_map :
        glMvRatShift v (Matrix.GeneralLinearGroup.map (mvRatComp φ hφ) (M.matrix w)) =
          Matrix.GeneralLinearGroup.map (mvRatComp φ hφ) (glMvRatShift v (M.matrix w)) := by
      rw [glMvRatShift_def]
      exact map_glMap_comm (mvRatComp φ hφ) (mvRatShift v).toRingHom (mvRatShift v).toRingHom
        (mvRatComp_mvRatShift φ hφ v) (M.matrix w)
    rw [mvRatShiftRatio_add, map_mul, M.cocycle v w, map_mul, map_mul,
      hshift_scalar, hshift_map]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc, glScalarUnits_comm, mul_assoc]

/-- Matrix evaluation formula for `ConservativeMatrixField.pullbackTwist`. -/
theorem pullbackTwist_matrix {d r : ℕ} {K : Type*} [Field K]
    (M : ConservativeMatrixField d r (RatFunc K))
    (φ : RatFunc K) (hφ : IsNonconstantRatFunc φ)
    (ρ : (FractionRing (MvPolynomial (Fin d) (RatFunc K)))ˣ) (v : Fin d → ℤ) :
    (M.pullbackTwist φ hφ ρ).matrix v =
      glScalarUnits (mvRatShiftRatio v ρ) *
        Matrix.GeneralLinearGroup.map (mvRatComp φ hφ) (M.matrix v) := by
  rw [pullbackTwist]

/-- When $\rho$ is invariant under the parameter shift $v$ ($\sigma_v(\rho) = \rho$),
`(M.pullbackTwist φ hφ ρ).matrix v` reduces to simple rational composition with $\phi$. -/
theorem pullbackTwist_fixed {d r : ℕ} {K : Type*} [Field K]
    (M : ConservativeMatrixField d r (RatFunc K))
    (φ : RatFunc K) (hφ : IsNonconstantRatFunc φ)
    (ρ : (FractionRing (MvPolynomial (Fin d) (RatFunc K)))ˣ)
    (v : Fin d → ℤ)
    (hfix : mvRatShift v (ρ : FractionRing (MvPolynomial (Fin d) (RatFunc K))) = ρ) :
    (M.pullbackTwist φ hφ ρ).matrix v =
      Matrix.GeneralLinearGroup.map (mvRatComp φ hφ) (M.matrix v) := by
  rw [pullbackTwist_matrix, mvRatShiftRatio_eq_one hfix, map_one, one_mul]

/-- **Theorem 4.11, CMF-level commutativity of $\Sym^2$ with `pullbackTwist`**:
for a rank-$2$ CMF $M$, nonconstant rational pullback $\phi$, and twist $\rho_{1/2}$,
$\Sym^2(M.\mathrm{pullbackTwist}(\phi, \rho_{1/2})) =
(\Sym^2 M).\mathrm{pullbackTwist}(\phi, \rho_{1/2}^2)$. -/
theorem sym2_pullbackTwist {d : ℕ} {K : Type*} [Field K]
    (M : ConservativeMatrixField d 2 (RatFunc K))
    (φ : RatFunc K) (hφ : IsNonconstantRatFunc φ)
    (ρ_half : (FractionRing (MvPolynomial (Fin d) (RatFunc K)))ˣ) :
    (M.pullbackTwist φ hφ ρ_half).sym2 =
      M.sym2.pullbackTwist φ hφ (ρ_half ^ 2) := by
  ext v : 2
  change sym2GL ((M.pullbackTwist φ hφ ρ_half).matrix v) =
    (M.sym2.pullbackTwist φ hφ (ρ_half ^ 2)).matrix v
  rw [pullbackTwist_matrix, pullbackTwist_matrix, sym2GL_glScalarUnits_mul_map,
    mvRatShiftRatio_pow, matrix_sym2]

end ConservativeMatrixField

section MvRatPullback

/-- Parameter shift lifting
$v \in \mathbb{Z}^d \mapsto (0, v_0, \dots, v_{d-1}) \in \mathbb{Z}^{d+1}$ fixing coordinate $0$
(the evaluation variable $x$). -/
def liftParamShift {d : ℕ} (v : Fin d → ℤ) : Fin (d + 1) → ℤ := Fin.cons 0 v

/-- Embedding of `RatFunc K` into `FractionRing (MvPolynomial (Fin (d + 1)) K)` as rational
functions in coordinate $0$ ($x = X_0$). -/
@[no_expose]
def ratFuncToMvRat {d : ℕ} {K : Type*} [Field K] :
    RatFunc K →+* FractionRing (MvPolynomial (Fin (d + 1)) K) :=
  (RatFunc.liftAlgHom
    ((IsScalarTower.toAlgHom K (MvPolynomial (Fin (d + 1)) K)
      (FractionRing (MvPolynomial (Fin (d + 1)) K))).comp
        (Polynomial.aeval (MvPolynomial.X 0)))
    fun q hq ↦ by
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
      intro h0
      have hp0 : Polynomial.aeval (MvPolynomial.X (0 : Fin (d + 1))) q = 0 :=
        IsFractionRing.injective (MvPolynomial (Fin (d + 1)) K) _ (h0.trans (map_zero _).symm)
      have hproj : (MvPolynomial.aeval (fun i : Fin (d + 1) ↦
          if i = 0 then (Polynomial.X : K[X]) else 0)).comp
            (Polynomial.aeval (MvPolynomial.X (0 : Fin (d + 1)))) = AlgHom.id K K[X] := by
        ext; simp
      exact hq0 (by simpa using (AlgHom.congr_fun hproj q).symm.trans (by simp [hp0]))).toRingHom

@[simp] theorem ratFuncToMvRat_algebraMap_poly {d : ℕ} {K : Type*} [Field K] (p : K[X]) :
    ratFuncToMvRat (d := d) (algebraMap K[X] (RatFunc K) p) =
      algebraMap (MvPolynomial (Fin (d + 1)) K) (FractionRing (MvPolynomial (Fin (d + 1)) K))
        (Polynomial.aeval (MvPolynomial.X 0) p) := by
  rw [ratFuncToMvRat]
  exact RatFunc.liftRingHom_algebraMap _ _ p

theorem ratFuncToMvRat_algebraMap {d : ℕ} {K : Type*} [Field K] (c : K) :
    ratFuncToMvRat (d := d) (algebraMap K (RatFunc K) c) =
      algebraMap K (FractionRing (MvPolynomial (Fin (d + 1)) K)) c := by
  rw [ratFunc_algebraMap_eq_C, ratFuncToMvRat_algebraMap_poly, Polynomial.aeval_C,
    ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (d + 1)) K)
      (FractionRing (MvPolynomial (Fin (d + 1)) K))]

private def mvRatPullbackPolyHom {d : ℕ} {K : Type*} [Field K] (φ : RatFunc K) :
    MvPolynomial (Fin (d + 1)) K →ₐ[K] FractionRing (MvPolynomial (Fin (d + 1)) K) :=
  MvPolynomial.aeval (Fin.cons (ratFuncToMvRat (d := d) φ) fun i : Fin d ↦
    algebraMap (MvPolynomial (Fin (d + 1)) K)
      (FractionRing (MvPolynomial (Fin (d + 1)) K)) (MvPolynomial.X i.succ))

private theorem mvRatPullbackPolyHom_injective {d : ℕ} {K : Type*} [Field K]
    (φ : RatFunc K) (hφ : IsNonconstantRatFunc φ) :
    Function.Injective (mvRatPullbackPolyHom (d := d) φ).toRingHom := by
  intro P₁ P₂ h12
  rw [← sub_eq_zero]
  have hzero : (mvRatPullbackPolyHom (d := d) φ).toRingHom (P₁ - P₂) = 0 := by
    rw [map_sub, h12, sub_self]
  set P := P₁ - P₂
  let eFwd : MvPolynomial (Fin (d + 1)) K →+* MvPolynomial (Fin d) (RatFunc K) :=
    (MvPolynomial.aeval (Fin.cons
      (MvPolynomial.C (algebraMap K[X] (RatFunc K) Polynomial.X))
      fun i : Fin d ↦ (MvPolynomial.X i : MvPolynomial (Fin d) (RatFunc K)))).toRingHom
  let eBwd : MvPolynomial (Fin d) (RatFunc K) →+*
      FractionRing (MvPolynomial (Fin (d + 1)) K) :=
    MvPolynomial.eval₂Hom (ratFuncToMvRat (d := d)) fun i : Fin d ↦
      algebraMap (MvPolynomial (Fin (d + 1)) K)
        (FractionRing (MvPolynomial (Fin (d + 1)) K)) (MvPolynomial.X i.succ)
  have hBwd_Fwd : eBwd.comp eFwd =
      algebraMap (MvPolynomial (Fin (d + 1)) K)
        (FractionRing (MvPolynomial (Fin (d + 1)) K)) := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun j ↦ ?_)
    · simp [eFwd, eBwd, ratFuncToMvRat_algebraMap,
        IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (d + 1)) K)
          (FractionRing (MvPolynomial (Fin (d + 1)) K))]
    · refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp [eFwd, eBwd]
      · simp [eFwd, eBwd]
  have hFactor : (mvRatPullbackPolyHom (d := d) φ).toRingHom =
      eBwd.comp ((MvPolynomial.map (ratFuncComp φ hφ)).comp eFwd) := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun j ↦ ?_)
    · simp [mvRatPullbackPolyHom, eFwd, eBwd, ratFuncComp_algebraMap, ratFuncToMvRat_algebraMap]
    · refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [mvRatPullbackPolyHom, eFwd, eBwd]
  let Q : MvPolynomial (Fin d) (RatFunc K) := MvPolynomial.map (ratFuncComp φ hφ) (eFwd P)
  have heBwdQ : eBwd Q = 0 := by
    have hF := RingHom.congr_fun hFactor P
    dsimp only [RingHom.comp_apply] at hF
    exact hF.symm.trans hzero
  classical
  let D : K[X] := ∏ m ∈ Q.support, (Q.coeff m).denom
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ RatFunc.denom_ne_zero _
  let r : (Fin d →₀ ℕ) → K[X] := fun m ↦
    if hm : m ∈ Q.support then
      (Q.coeff m).num * Classical.choose
        (Finset.dvd_prod_of_mem (fun x ↦ (Q.coeff x).denom) hm)
    else 0
  have hr : ∀ m : Fin d →₀ ℕ,
      algebraMap K[X] (RatFunc K) (r m) = algebraMap K[X] (RatFunc K) D * Q.coeff m := by
    intro m
    by_cases hm : m ∈ Q.support
    · have hdvd_spec : D = (Q.coeff m).denom *
          Classical.choose (Finset.dvd_prod_of_mem (fun x ↦ (Q.coeff x).denom) hm) :=
        Classical.choose_spec (Finset.dvd_prod_of_mem (fun x ↦ (Q.coeff x).denom) hm)
      simp only [r, hm, ↓reduceDIte, map_mul]
      conv_rhs => rw [← RatFunc.num_div_denom (Q.coeff m), hdvd_spec, map_mul]
      have hdm : algebraMap K[X] (RatFunc K) (Q.coeff m).denom ≠ 0 :=
        RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
      field_simp [hdm]
    · have hQm : Q.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
      simp [r, hQm]
  let P₀ : MvPolynomial (Fin (d + 1)) K :=
    ∑ m ∈ Q.support, Polynomial.aeval (MvPolynomial.X 0) (r m) *
      ∏ i ∈ m.support, (MvPolynomial.X i.succ) ^ (m i)
  have heFwd_P₀ : eFwd P₀ = MvPolynomial.C (algebraMap K[X] (RatFunc K) D) * Q := by
    have heFwd_poly : ∀ s : K[X],
        eFwd (Polynomial.aeval (MvPolynomial.X 0) s) =
          MvPolynomial.C (algebraMap K[X] (RatFunc K) s) := fun s ↦ by
      have hh : eFwd.comp (Polynomial.aeval (MvPolynomial.X 0)).toRingHom =
          MvPolynomial.C.comp (algebraMap K[X] (RatFunc K)) :=
        Polynomial.ringHom_ext (fun c ↦ by simp [eFwd, ratFunc_algebraMap_eq_C]) (by simp [eFwd])
      exact RingHom.congr_fun hh s
    have heFwd_mon : ∀ m : Fin d →₀ ℕ,
        eFwd (∏ i ∈ m.support,
          (MvPolynomial.X i.succ : MvPolynomial (Fin (d + 1)) K) ^ (m i)) =
          MvPolynomial.monomial m (1 : RatFunc K) := fun m ↦ by
      rw [map_prod, ← MvPolynomial.prod_X_pow_eq_monomial]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [eFwd]
    calc eFwd P₀
        = ∑ m ∈ Q.support,
            MvPolynomial.C (algebraMap K[X] (RatFunc K) (r m)) * MvPolynomial.monomial m 1 := by
          simp only [P₀, map_sum, map_mul, heFwd_poly, heFwd_mon]
      _ = MvPolynomial.C (algebraMap K[X] (RatFunc K) D) *
            ∑ m ∈ Q.support, MvPolynomial.monomial m (Q.coeff m) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [hr m, map_mul, mul_assoc, MvPolynomial.C_mul_monomial, mul_one]
      _ = MvPolynomial.C (algebraMap K[X] (RatFunc K) D) * Q := by
          have hQ_sum : ∑ m ∈ Q.support, MvPolynomial.monomial m (Q.coeff m) = Q := by
            ext m
            simp
          rw [hQ_sum]
  have hP₀_map0 : algebraMap (MvPolynomial (Fin (d + 1)) K)
      (FractionRing (MvPolynomial (Fin (d + 1)) K)) P₀ = 0 := by
    rw [← RingHom.congr_fun hBwd_Fwd P₀, RingHom.comp_apply, heFwd_P₀, map_mul, heBwdQ, mul_zero]
  have hP₀_0 : P₀ = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin (d + 1)) K) _ (hP₀_map0.trans (map_zero _).symm)
  have hCD_ne : algebraMap K[X] (RatFunc K) D ≠ 0 := RatFunc.algebraMap_ne_zero hD
  have hmul0 : MvPolynomial.C (algebraMap K[X] (RatFunc K) D) * Q = 0 := by
    rw [← heFwd_P₀, hP₀_0, map_zero]
  have hQ0 : Q = 0 := (mul_eq_zero.mp hmul0).resolve_left (MvPolynomial.C_ne_zero.mpr hCD_ne)
  have heFwdP0 : eFwd P = 0 :=
    MvPolynomial.map_injective (ratFuncComp φ hφ) (RingHom.injective (ratFuncComp φ hφ))
      (hQ0.trans (map_zero _).symm)
  have hP_map0 : algebraMap (MvPolynomial (Fin (d + 1)) K)
      (FractionRing (MvPolynomial (Fin (d + 1)) K)) P = 0 := by
    rw [← RingHom.congr_fun hBwd_Fwd P, RingHom.comp_apply, heFwdP0, map_zero]
  exact IsFractionRing.injective (MvPolynomial (Fin (d + 1)) K) _
    (hP_map0.trans (map_zero _).symm)

/-- Concrete multivariate rational pullback endomorphism $\iota_\phi$ on
`FractionRing (MvPolynomial (Fin (d + 1)) K)` substituting $X_0 \mapsto \phi(X_0)$ for a
nonconstant $\phi \in K(X)$ and fixing $X_1, \dots, X_d$. -/
@[no_expose]
def mvRatPullback {d : ℕ} {K : Type*} [Field K] (φ : RatFunc K) (hφ : IsNonconstantRatFunc φ) :
    FractionRing (MvPolynomial (Fin (d + 1)) K) →+*
      FractionRing (MvPolynomial (Fin (d + 1)) K) :=
  IsFractionRing.lift (mvRatPullbackPolyHom_injective φ hφ)

@[simp] theorem mvRatPullback_algebraMap {d : ℕ} {K : Type*} [Field K]
    (φ : RatFunc K) (hφ : IsNonconstantRatFunc φ)
    (P : MvPolynomial (Fin (d + 1)) K) :
    mvRatPullback φ hφ
        (algebraMap (MvPolynomial (Fin (d + 1)) K)
          (FractionRing (MvPolynomial (Fin (d + 1)) K)) P) =
      MvPolynomial.aeval (Fin.cons (ratFuncToMvRat (d := d) φ) fun i : Fin d ↦
        algebraMap (MvPolynomial (Fin (d + 1)) K)
          (FractionRing (MvPolynomial (Fin (d + 1)) K)) (MvPolynomial.X i.succ)) P := by
  rw [mvRatPullback, IsFractionRing.lift_algebraMap]
  rfl

/-- The concrete rational pullback endomorphism `mvRatPullback φ hφ` commutes with every lifted
parameter shift `mvRatShift (liftParamShift v)`. -/
theorem mvRatPullback_liftParamShift {d : ℕ} {K : Type*} [Field K]
    (φ : RatFunc K) (hφ : IsNonconstantRatFunc φ) (v : Fin d → ℤ)
    (f : FractionRing (MvPolynomial (Fin (d + 1)) K)) :
    mvRatShift (liftParamShift v) (mvRatPullback φ hφ f) =
      mvRatPullback φ hφ (mvRatShift (liftParamShift v) f) := by
  have hfix0 : ∀ g : RatFunc K,
      mvRatShift (liftParamShift v) (ratFuncToMvRat g) = ratFuncToMvRat g := fun g ↦ by
    have hh : (mvRatShift (liftParamShift v)).toRingHom.comp (ratFuncToMvRat (d := d) (K := K)) =
        ratFuncToMvRat (d := d) (K := K) := by
      apply IsFractionRing.injective_comp_algebraMap (A := K[X])
      refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
      · simp [RingHom.comp_apply]
      · simp [RingHom.comp_apply, liftParamShift]
    exact RingHom.congr_fun hh g
  have hhom : (mvRatShift (liftParamShift v)).toRingHom.comp (mvRatPullback φ hφ) =
      (mvRatPullback φ hφ).comp (mvRatShift (liftParamShift v)).toRingHom := by
    apply IsFractionRing.injective_comp_algebraMap (A := MvPolynomial (Fin (d + 1)) K)
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun j ↦ ?_)
    · simp [RingHom.comp_apply]
    · refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp only [RingHom.comp_apply, mvRatPullback_algebraMap, MvPolynomial.aeval_X,
          Fin.cons_zero]
        change mvRatShift (liftParamShift v) (ratFuncToMvRat φ) = _
        rw [hfix0]
        simp [liftParamShift]
      · simp [RingHom.comp_apply, liftParamShift]
  exact RingHom.congr_fun hhom f

/-- **Theorem 4.11, CMF cocycle under concrete rational pullback and twist**:
given $M : \mathrm{ConservativeMatrixField}\ (d + 1)\ r\ K$, a nonconstant rational map
$\phi \in K(x)$, and $\rho \in K(x, \boldsymbol{\lambda})^\times$, the matrices
$\widetilde M_v = \sigma_v(\rho)\rho^{-1} \, \iota_\phi(M_v)$ formed via `mvRatPullback φ hφ`
satisfy the $\mathbb{Z}^d$-cocycle identity
$\widetilde M_{v + w} = \widetilde M_v \, \sigma_v(\widetilde M_w)$, reducing to $\iota_\phi(M_v)$
whenever $\sigma_v(\rho) = \rho$. -/
theorem pullback_twist_cmf_cocycle {d r : ℕ} {K : Type*} [Field K]
    (M : ConservativeMatrixField (d + 1) r K)
    (φ : RatFunc K) (hφ : IsNonconstantRatFunc φ)
    (ρ : (FractionRing (MvPolynomial (Fin (d + 1)) K))ˣ) :
    let ι := mvRatPullback φ hφ
    let M' : (Fin d → ℤ) →
        Matrix.GeneralLinearGroup (Fin r) (FractionRing (MvPolynomial (Fin (d + 1)) K)) :=
      fun v ↦
        glScalarUnits (mvRatShiftRatio (liftParamShift v) ρ) *
          Matrix.GeneralLinearGroup.map ι (M.matrix (liftParamShift v))
    (∀ v w : Fin d → ℤ, M' (v + w) = M' v * glMvRatShift (liftParamShift v) (M' w)) ∧
      (∀ v : Fin d → ℤ,
        mvRatShift (liftParamShift v) (ρ : FractionRing (MvPolynomial (Fin (d + 1)) K)) = ρ →
          M' v = Matrix.GeneralLinearGroup.map ι (M.matrix (liftParamShift v))) := by
  intro ι M'
  refine ⟨fun v w ↦ ?_, fun v hfix ↦ ?_⟩
  · have hvw : liftParamShift (v + w) = liftParamShift v + liftParamShift w := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp [liftParamShift]
    have hshift_scalar :
        glMvRatShift (liftParamShift v)
            (glScalarUnits (r := r) (mvRatShiftRatio (liftParamShift w) ρ)) =
          glScalarUnits (Units.map (mvRatShift (liftParamShift v)).toMonoidHom
            (mvRatShiftRatio (liftParamShift w) ρ)) := by
      rw [glMvRatShift_def]
      exact map_glScalarUnits (mvRatShift (liftParamShift v)).toRingHom _
    have hshift_map :
        glMvRatShift (liftParamShift v)
            (Matrix.GeneralLinearGroup.map ι (M.matrix (liftParamShift w))) =
          Matrix.GeneralLinearGroup.map ι
            (glMvRatShift (liftParamShift v) (M.matrix (liftParamShift w))) := by
      rw [glMvRatShift_def]
      exact map_glMap_comm ι (mvRatShift (liftParamShift v)).toRingHom
        (mvRatShift (liftParamShift v)).toRingHom
        (mvRatPullback_liftParamShift φ hφ v) (M.matrix (liftParamShift w))
    dsimp only [M']
    rw [hvw, mvRatShiftRatio_add, map_mul,
      M.cocycle (liftParamShift v) (liftParamShift w),
      map_mul, map_mul, hshift_scalar, hshift_map]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc, glScalarUnits_comm, mul_assoc]
  · dsimp only [M']
    rw [mvRatShiftRatio_eq_one hfix, map_one, one_mul]

end MvRatPullback

end
end Papers.arxiv_2604_09723
