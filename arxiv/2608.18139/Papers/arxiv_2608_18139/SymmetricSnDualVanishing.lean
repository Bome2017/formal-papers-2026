module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Kafando, Jean Kaboré, Ibrahim
   Nonkané, "Differential Operators on $G(r,n)$-Invariant Functions", arXiv:2608.18139,
   https://arxiv.org/abs/2608.18139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18139.SymmetricSnBasic
public import Papers.arxiv_2608_18139.SymmetricSnDual
public import Papers.arxiv_2608_18139.SymmetricSnOperators
public import Papers.arxiv_2608_18139.TransferPrinciple

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Chain Rule, Total Diagonal Vanishing, and Leading Derivatives for $u_k$

This module formalizes the dual-coordinate chain rule, total-diagonal vanishing, and leading
pure derivatives for $u_k$ from Section 3.1 of `arXiv:2608.18139`: $D_d(\psi \circ u) =
\partial_{u_d}\psi$, shift-invariance of $u_k$ ($2 \le k \le n$), values of $u_k$ on the total
diagonal, the algebraic characterization of the total diagonal by $u_2 = \dots = u_n = 0$,
vanishing of mixed partial derivatives of order $d \neq k$ on the total diagonal, and
$\partial_{y_i}^k u_k = (-1)^{k-1}(k-1)!/n^k$.

## Main declarations

- `fact_J_symmDiffOpY_comp_dualSymmY`: chain rule $D_d \eta = \partial_{u_d} \psi$.
- `symmDiffOpY_one`, `sum_pderiv_dualSymmY_eq_zero`, `eval_shift_dualSymmY`:
  $D_1 = \sum_i \partial_{y_i}$ and shift-invariance of $u_k$ ($2 \le k \le n$).
- `fact_L_dualSymmY_const`, `fact_L_totalDiag_iff`: values on the total diagonal and algebraic
  characterization.
- `pderivSeq`, `iterPartialDeriv`, `iterPartialDeriv_eval`: iterated coordinate derivatives.
- `fact_K_pderivSeq_dualSymmY_totalDiag`, `fact_K_iteratedPartialDeriv_dualSymmY_totalDiag`:
  vanishing of order-$d$ ($d \neq k$) derivatives on the total diagonal.
- `fact_L_pderiv_pow_dualSymmY`, `fact_L_eval_pderiv_pow_dualSymmY`,
  `fact_L_partialDeriv_pow_dualSymmY`: leading pure derivative $\partial_{y_i}^k u_k$.

## Source correspondence

- `manuscript.tex` (`arXiv:2608.18139`, Section 3.1):
  - `\label{fact:J}`: `fact_J_symmDiffOpY_comp_dualSymmY`.
  - `\label{fact:K}`: `fact_K_pderivSeq_dualSymmY_totalDiag`,
    `fact_K_iteratedPartialDeriv_dualSymmY_totalDiag`.
  - `\label{fact:L}`: `fact_L_dualSymmY_const`, `fact_L_totalDiag_iff`,
    `fact_L_pderiv_pow_dualSymmY`, `fact_L_eval_pderiv_pow_dualSymmY`,
    `fact_L_partialDeriv_pow_dualSymmY`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_18139

section FactJ

private lemma partialDeriv_comp {n m : ℕ} (i : Fin n) {u : (Fin n → ℂ) → (Fin m → ℂ)}
    {ψ : (Fin m → ℂ) → ℂ} {y₀ : Fin n → ℂ}
    (hu : ∀ j : Fin m, DifferentiableAt ℂ (fun y ↦ u y j) y₀)
    (hψ : DifferentiableAt ℂ ψ (u y₀)) :
    partialDeriv i (fun y ↦ ψ (u y)) y₀ =
      ∑ j : Fin m, partialDeriv j ψ (u y₀) * partialDeriv i (fun y ↦ u y j) y₀ := by
  classical
  have hu_fderiv := hasFDerivAt_pi.mpr fun j ↦ (hu j).hasFDerivAt
  have hcomp := hψ.hasFDerivAt.comp y₀ hu_fderiv
  change partialDeriv i (ψ ∘ u) y₀ = _
  rw [partialDeriv_eq_fderiv i hcomp.differentiableAt, hcomp.fderiv,
    ContinuousLinearMap.comp_apply]
  let v : Fin m → ℂ := ContinuousLinearMap.pi (fun j ↦ fderiv ℂ (fun y ↦ u y j) y₀)
    (Pi.single i 1)
  have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : ℂ) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  change fderiv ℂ ψ (u y₀) v = _
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, partialDeriv_eq_fderiv j hψ,
    partialDeriv_eq_fderiv i (hu j)]
  simp [v]

/-- Dual-coordinate chain rule: if $\eta(y) = \psi(u_1(y), \dots, u_n(y))$ on a neighborhood
of an injective point $y_0 \in \mathbb{C}^n$ with $\psi$ differentiable at $u(y_0)$, then for
every $1 \le d \le n$, $D_d \eta(y_0) = \partial_{u_d} \psi(u(y_0))$. -/
theorem fact_J_symmDiffOpY_comp_dualSymmY {n : ℕ} (d : Fin n) {η ψ : (Fin n → ℂ) → ℂ}
    {y₀ : Fin n → ℂ} (hy₀ : Function.Injective y₀)
    (hψ : DifferentiableAt ℂ ψ (fun j : Fin n ↦ MvPolynomial.eval y₀ (dualSymmY n (j.1 + 1) ℂ)))
    (hη : η =ᶠ[nhds y₀]
      fun y ↦ ψ (fun j : Fin n ↦ MvPolynomial.eval y (dualSymmY n (j.1 + 1) ℂ))) :
    symmDiffOpY (d.1 + 1) η y₀ =
      partialDeriv d ψ (fun j : Fin n ↦ MvPolynomial.eval y₀ (dualSymmY n (j.1 + 1) ℂ)) := by
  let u : (Fin n → ℂ) → (Fin n → ℂ) := fun y j ↦ MvPolynomial.eval y (dualSymmY n (j.1 + 1) ℂ)
  have hu : ∀ j : Fin n, DifferentiableAt ℂ (fun y ↦ u y j) y₀ := fun j ↦
    (MvPolynomial.hasFDerivAt_eval (dualSymmY n (j.1 + 1) ℂ) y₀).differentiableAt
  have hpd : ∀ i : Fin n, partialDeriv i η y₀ =
      ∑ j : Fin n, partialDeriv j ψ (u y₀) * partialDeriv i (fun y ↦ u y j) y₀ := fun i ↦ by
    rw [partialDeriv_congr_nhds i hη, partialDeriv_comp i hu hψ]
  have hswap : ∀ I : Finset (Fin n),
      (∑ i ∈ I, (∑ j : Fin n, partialDeriv j ψ (u y₀) * partialDeriv i (fun y ↦ u y j) y₀) /
          ∏ l ∈ I.erase i, (y₀ l - y₀ i)) =
        ∑ j : Fin n, partialDeriv j ψ (u y₀) *
          (∑ i ∈ I, partialDeriv i (fun y ↦ u y j) y₀ / ∏ l ∈ I.erase i, (y₀ l - y₀ i)) := by
    intro I; simp_rw [Finset.sum_div, mul_div_assoc]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  rw [symmDiffOpY_def]; simp_rw [diffOpY_def, hpd, hswap]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hfact : ∀ j : Fin n,
      ((d.1 + 1).factorial : ℂ) * ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (d.1 + 1),
        partialDeriv j ψ (u y₀) *
          (∑ i ∈ I, partialDeriv i (fun y ↦ u y j) y₀ / ∏ l ∈ I.erase i, (y₀ l - y₀ i)) =
        partialDeriv j ψ (u y₀) *
          symmDiffOpY (d.1 + 1) (fun y ↦ MvPolynomial.eval y (dualSymmY n (j.1 + 1) ℂ)) y₀ := by
    intro j; rw [← Finset.mul_sum, mul_left_comm, symmDiffOpY_def]; simp only [diffOpY_def, u]
  simp_rw [hfact, fun j : Fin n ↦
    fact_I_symmDiffOpY_dualSymmY (Nat.succ_pos j.1) j.isLt (Nat.succ_pos d.1) hy₀]
  rw [Finset.sum_eq_single d]
  · simp [u]
  · intro j _ hjd; simp [Fin.val_ne_of_ne hjd.symm]
  · intro hmiss; exact absurd (Finset.mem_univ d) hmiss

end FactJ

section FactKAndL

/-- For $d = 1$, $D_1 = \sum_{i=1}^n \partial_{y_i}$. -/
theorem symmDiffOpY_one {n : ℕ} (η : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) :
    symmDiffOpY 1 η y = ∑ i : Fin n, partialDeriv i η y := by
  rw [symmDiffOpY_def, Nat.factorial_one, Nat.cast_one, one_mul, Finset.powersetCard_one,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [diffOpY_def]

/-- For $2 \le k \le n$, $\sum_{i=1}^n \partial_{y_i} u_k = 0$. -/
theorem sum_pderiv_dualSymmY_eq_zero {n k : ℕ} (R : Type*) [Field R] [CharZero R]
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∑ i : Fin n, MvPolynomial.pderiv i (dualSymmY n k R) = 0 := by
  have hc : ∑ i : Fin n, MvPolynomial.pderiv i (dualSymmY n k ℂ) = 0 := by
    refine mvPolynomial_eq_of_eval_injOn fun y hy ↦ ?_
    rw [map_zero, MvPolynomial.eval_sum]
    have hpd : ∑ i : Fin n, MvPolynomial.eval y (MvPolynomial.pderiv i (dualSymmY n k ℂ)) =
        symmDiffOpY 1 (fun z ↦ MvPolynomial.eval z (dualSymmY n k ℂ)) y := by
      rw [symmDiffOpY_one]
      refine Finset.sum_congr rfl fun i _ ↦ (partialDeriv_eval i _ y).symm
    rw [hpd, fact_I_symmDiffOpY_dualSymmY (by omega) hkn le_rfl hy]
    simp [show (1 : ℕ) ≠ k by omega]
  have hq : ∑ i : Fin n, MvPolynomial.pderiv i (dualSymmY n k ℚ) = 0 := by
    refine MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective ?_
    rw [map_zero, map_sum]
    simp_rw [← MvPolynomial.pderiv_map, map_dualSymmY]
    exact hc
  have hr := congrArg (MvPolynomial.map (algebraMap ℚ R)) hq
  rw [map_zero, map_sum] at hr
  simp_rw [← MvPolynomial.pderiv_map, map_dualSymmY] at hr
  exact hr

private lemma derivative_aeval_mvPolynomial {n : ℕ} {R : Type*} [CommRing R]
    (f : Fin n → Polynomial R) (p : MvPolynomial (Fin n) R) :
    Polynomial.derivative (MvPolynomial.aeval f p) =
      ∑ i : Fin n,
        MvPolynomial.aeval f (MvPolynomial.pderiv i p) * Polynomial.derivative (f i) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add a b ha hb => simp [ha, hb, add_mul, Finset.sum_add_distrib]
  | mul_X a j ha =>
    rw [map_mul, MvPolynomial.aeval_X, Polynomial.derivative_mul, ha, Finset.sum_mul]
    simp_rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, MvPolynomial.aeval_X,
      Pi.single_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij.symm]
      · intro hmiss; exact absurd (Finset.mem_univ j) hmiss

private lemma eval_shift_eq_of_sum_pderiv_eq_zero {n : ℕ} {R : Type*} [Field R] [CharZero R]
    {p : MvPolynomial (Fin n) R} (hp : ∑ i : Fin n, MvPolynomial.pderiv i p = 0)
    (z : Fin n → R) (b : R) :
    MvPolynomial.eval (fun i ↦ z i + b) p = MvPolynomial.eval z p := by
  let f : Fin n → Polynomial R := fun i ↦ Polynomial.C (z i) + Polynomial.X
  let P : Polynomial R := MvPolynomial.aeval f p
  have hder : Polynomial.derivative P = 0 := by
    rw [show P = MvPolynomial.aeval f p from rfl, derivative_aeval_mvPolynomial]
    have hfder : ∀ i : Fin n, Polynomial.derivative (f i) = 1 := fun i ↦ by simp [f]
    simp_rw [hfder, mul_one, ← map_sum, hp, map_zero]
  have hP := Polynomial.eq_C_of_derivative_eq_zero hder
  have heval_pt : ∀ c : R, Polynomial.eval c P = MvPolynomial.eval (fun i ↦ z i + c) p := fun c ↦ by
    have hcomp : (Polynomial.evalRingHom c).comp (MvPolynomial.aeval f).toRingHom =
        (MvPolynomial.eval (fun i ↦ z i + c) : MvPolynomial (Fin n) R →+* R) := by
      apply MvPolynomial.ringHom_ext <;> intro x <;> simp [f]
    exact congrArg (fun g : MvPolynomial (Fin n) R →+* R ↦ g p) hcomp
  have h0 : Polynomial.eval b P = Polynomial.eval 0 P := by
    conv_lhs => rw [hP, Polynomial.eval_C]
    conv_rhs => rw [hP, Polynomial.eval_C]
  simpa [heval_pt b, heval_pt 0] using h0

/-- Shift invariance: for $2 \le k \le n$, $u_k(z_1 + b, \dots, z_n + b) = u_k(z_1, \dots, z_n)$.
-/
theorem eval_shift_dualSymmY {n k : ℕ} (R : Type*) [Field R] [CharZero R]
    (hk : 2 ≤ k) (hkn : k ≤ n) (z : Fin n → R) (b : R) :
    MvPolynomial.eval (fun i ↦ z i + b) (dualSymmY n k R) =
      MvPolynomial.eval z (dualSymmY n k R) :=
  eval_shift_eq_of_sum_pderiv_eq_zero (sum_pderiv_dualSymmY_eq_zero R hk hkn) z b

private lemma eval_zero_of_isHomogeneous {n m : ℕ} {R : Type*} [CommRing R] (hm : 1 ≤ m)
    {p : MvPolynomial (Fin n) R} (hp : p.IsHomogeneous m) :
    MvPolynomial.eval (0 : Fin n → R) p = 0 := by
  rw [p.as_sum, map_sum]; refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hdeg : d.degree = m := by
    rw [Finsupp.degree_eq_weight_one]; exact hp (MvPolynomial.mem_support_iff.mp hd)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (fun h ↦ by simp [h] at hdeg; omega : d ≠ 0)
  rw [MvPolynomial.eval_monomial, Finsupp.prod,
    Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi), mul_zero]

private lemma eval_aeval_mvPolynomial {n m : ℕ} {R : Type*} [CommSemiring R]
    (z : Fin n → R) (g : Fin m → MvPolynomial (Fin n) R) (Q : MvPolynomial (Fin m) R) :
    MvPolynomial.eval z (MvPolynomial.aeval g Q) =
      MvPolynomial.eval (fun j ↦ MvPolynomial.eval z (g j)) Q := by
  have hcomp : (MvPolynomial.eval z).comp (MvPolynomial.aeval g).toRingHom =
      MvPolynomial.eval (fun j ↦ MvPolynomial.eval z (g j)) := by
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  exact congrArg (fun φ : MvPolynomial (Fin m) R →+* R ↦ φ Q) hcomp

/-- Evaluation on the total diagonal $(b, \dots, b)$: $u_1(b, \dots, b) = b$ and
$u_k(b, \dots, b) = 0$ for $2 \le k \le n$. -/
theorem fact_L_dualSymmY_const {n k : ℕ} (R : Type*) [Field R] [CharZero R]
    (hk : 1 ≤ k) (hkn : k ≤ n) (b : R) :
    MvPolynomial.eval (fun _ ↦ b) (dualSymmY n k R) = if k = 1 then b else 0 := by
  split_ifs with hk1
  · subst hk1
    rw [dualSymmY_one R hkn, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_sum]
    simp only [MvPolynomial.eval_X, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  · have hshift := eval_shift_dualSymmY R (by omega : 2 ≤ k) hkn 0 b
    have hz : (fun i : Fin n ↦ (0 : Fin n → R) i + b) = fun _ ↦ b := by ext; simp
    rw [hz] at hshift; rw [hshift]
    exact eval_zero_of_isHomogeneous (by omega) (isHomogeneous_dualSymmY n k R)

/-- Total-diagonal characterization: a point $y \in R^n$ ($1 \le n$) lies on the total diagonal
$y_1 = \dots = y_n$ if and only if $u_k(y) = 0$ for all $2 \le k \le n$. -/
theorem fact_L_totalDiag_iff {n : ℕ} {R : Type*} [Field R] [CharZero R] (hn : 1 ≤ n)
    (y : Fin n → R) :
    (∀ k : ℕ, 2 ≤ k → k ≤ n → MvPolynomial.eval y (dualSymmY n k R) = 0) ↔
      ∀ i j : Fin n, y i = y j := by
  constructor
  · intro hvan
    let b : R := MvPolynomial.eval y (dualSymmY n 1 R)
    let y' : Fin n → R := fun _ ↦ b
    have hu_eq : ∀ k : ℕ, 1 ≤ k → k ≤ n →
        MvPolynomial.eval y (dualSymmY n k R) = MvPolynomial.eval y' (dualSymmY n k R) := by
      intro k hk hkn; dsimp only [y']
      by_cases hk1 : k = 1
      · subst hk1; rw [fact_L_dualSymmY_const R le_rfl hkn b]; simp [b]
      · rw [hvan k (by omega) hkn, fact_L_dualSymmY_const R hk hkn b]; simp [hk1]
    have he_norm : ∀ k : ℕ, 1 ≤ k → k ≤ n →
        MvPolynomial.eval y (normEsymm n R k) = MvPolynomial.eval y' (normEsymm n R k) := by
      intro k hk hkn
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        have hmem := dualSymmY_triangular n k R hk
        rw [Algebra.adjoin_range_eq_range_aeval] at hmem; rcases hmem with ⟨Q, hQ⟩
        change MvPolynomial.aeval (fun j : Fin (k - 1) ↦ normEsymm n R (j.1 + 1)) Q =
          dualSymmY n k R - normEsymm n R k at hQ
        have hsub : MvPolynomial.eval y (dualSymmY n k R - normEsymm n R k) =
            MvPolynomial.eval y' (dualSymmY n k R - normEsymm n R k) := by
          have hfn : (fun j : Fin (k - 1) ↦ MvPolynomial.eval y (normEsymm n R (j.1 + 1))) =
              fun j : Fin (k - 1) ↦ MvPolynomial.eval y' (normEsymm n R (j.1 + 1)) :=
            funext fun j ↦ ih (j.1 + 1) (by omega) (Nat.succ_pos j.1) (by omega)
          rw [← hQ, eval_aeval_mvPolynomial, eval_aeval_mvPolynomial, hfn]
        rw [map_sub, map_sub, hu_eq k hk hkn] at hsub
        exact sub_right_inj.mp hsub
    have he_eq : ∀ k : ℕ, k ≤ n →
        MvPolynomial.eval y (MvPolynomial.esymm (Fin n) R k) =
          MvPolynomial.eval y' (MvPolynomial.esymm (Fin n) R k) := fun k hkn ↦ by
      cases k with
      | zero => simp
      | succ k' =>
        have h := he_norm (k' + 1) (Nat.succ_pos k') hkn
        simp only [normEsymm_of_le n R hkn, MvPolynomial.smul_eq_C_mul, map_mul,
          MvPolynomial.eval_C] at h
        exact mul_left_cancel₀ (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) h
    let s : Multiset R := Finset.univ.val.map y
    let s' : Multiset R := Finset.univ.val.map y'
    have hpoly : (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
        (s'.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      ext m
      by_cases hm : m ≤ n
      · have hcs : s.card = n := by simp [s]
        have hcs' : s'.card = n := by simp [s']
        rw [Multiset.prod_X_sub_C_coeff s (by omega),
          Multiset.prod_X_sub_C_coeff s' (by omega), hcs, hcs']
        congr 1
        have hy_es := MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) R (n - m) y
        have hy'_es := MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) R (n - m) y'
        simp only [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id]
          at hy_es hy'_es
        have he_sub := he_eq (n - m) (Nat.sub_le n m)
        rw [hy_es, hy'_es] at he_sub; exact he_sub
      · have hdeg1 : (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod.natDegree < m := by
          rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; simp [s]; omega
        have hdeg2 : (s'.map fun a ↦ Polynomial.X - Polynomial.C a).prod.natDegree < m := by
          rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; simp [s']; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg1,
          Polynomial.coeff_eq_zero_of_natDegree_lt hdeg2]
    have hy_val : ∀ i : Fin n, y i = b := fun i ↦ by
      have hev := congrArg (Polynomial.eval (y i)) hpoly
      have hlhs : Polynomial.eval (y i) (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod = 0 := by
        rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map]
        exact ⟨Polynomial.X - Polynomial.C (y i), Multiset.mem_map.mpr
          ⟨y i, Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩, by simp⟩
      rw [hlhs, Polynomial.eval_multiset_prod] at hev
      rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hev.symm) with ⟨p, hp, hp0⟩
      rcases Multiset.mem_map.mp hp with ⟨a, ha, rfl⟩
      rcases Multiset.mem_map.mp ha with ⟨j, _, rfl⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hp0
      exact hp0
    intro i j; rw [hy_val i, hy_val j]
  · intro hdiag k hk hkn
    have hy_eq : y = fun _ ↦ y ⟨0, hn⟩ := funext fun i ↦ hdiag i ⟨0, hn⟩
    rw [hy_eq, fact_L_dualSymmY_const R (by omega) hkn (y ⟨0, hn⟩)]; simp [show k ≠ 1 by omega]

/-- Iterated formal partial derivative along a list of coordinate indices. -/
noncomputable def pderivSeq {n : ℕ} (R : Type*) [CommSemiring R] (seq : List (Fin n))
    (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  seq.foldr (fun i q ↦ MvPolynomial.pderiv i q) p

theorem pderivSeq_def {n : ℕ} (R : Type*) [CommSemiring R] (seq : List (Fin n))
    (p : MvPolynomial (Fin n) R) :
    pderivSeq R seq p = seq.foldr (fun i q ↦ MvPolynomial.pderiv i q) p := rfl

@[simp]
theorem pderivSeq_nil {n : ℕ} (R : Type*) [CommSemiring R] (p : MvPolynomial (Fin n) R) :
    pderivSeq R [] p = p := rfl

@[simp]
theorem pderivSeq_cons {n : ℕ} (R : Type*) [CommSemiring R] (i : Fin n) (seq : List (Fin n))
    (p : MvPolynomial (Fin n) R) :
    pderivSeq R (i :: seq) p = MvPolynomial.pderiv i (pderivSeq R seq p) := rfl

/-- Iterated analytic partial derivative along a list of coordinate indices. -/
noncomputable def iterPartialDeriv {n : ℕ} (seq : List (Fin n)) (f : (Fin n → ℂ) → ℂ) :
    (Fin n → ℂ) → ℂ :=
  seq.foldr partialDeriv f

theorem iterPartialDeriv_def {n : ℕ} (seq : List (Fin n)) (f : (Fin n → ℂ) → ℂ) :
    iterPartialDeriv seq f = seq.foldr partialDeriv f := rfl

@[simp]
theorem iterPartialDeriv_nil {n : ℕ} (f : (Fin n → ℂ) → ℂ) :
    iterPartialDeriv [] f = f := rfl

@[simp]
theorem iterPartialDeriv_cons {n : ℕ} (i : Fin n) (seq : List (Fin n))
    (f : (Fin n → ℂ) → ℂ) :
    iterPartialDeriv (i :: seq) f = partialDeriv i (iterPartialDeriv seq f) := rfl

theorem iterPartialDeriv_eval {n : ℕ} (seq : List (Fin n)) (p : MvPolynomial (Fin n) ℂ)
    (y : Fin n → ℂ) :
    iterPartialDeriv seq (fun z ↦ MvPolynomial.eval z p) y =
      MvPolynomial.eval y (pderivSeq ℂ seq p) := by
  induction seq generalizing y with
  | nil => simp
  | cons i seq ih =>
    simp only [iterPartialDeriv_cons, pderivSeq_cons]
    have hfn : iterPartialDeriv seq (fun z ↦ MvPolynomial.eval z p) =
        fun z ↦ MvPolynomial.eval z (pderivSeq ℂ seq p) := funext ih
    rw [hfn, partialDeriv_eval]

private lemma pderivSeq_isHomogeneous {n : ℕ} (R : Type*) [CommSemiring R] :
    ∀ (seq : List (Fin n)) (m : ℕ) (p : MvPolynomial (Fin n) R),
      p.IsHomogeneous m → (pderivSeq R seq p).IsHomogeneous (m - seq.length) := by
  intro seq
  induction seq with
  | nil => intro m p hp; simpa using hp
  | cons i seq ih =>
    intro m p hp
    simp only [pderivSeq_cons, List.length_cons]
    rw [show m - (seq.length + 1) = (m - seq.length) - 1 by omega]
    exact (ih m p hp).pderiv

private lemma pderivSeq_eq_zero_of_lt_length {n : ℕ} (R : Type*) [CommSemiring R] :
    ∀ (seq : List (Fin n)) (m : ℕ) (p : MvPolynomial (Fin n) R),
      p.IsHomogeneous m → m < seq.length → pderivSeq R seq p = 0 := by
  intro seq
  induction seq with
  | nil => intro m _ _ hlt; simp at hlt
  | cons i seq ih =>
    intro m p hp hlt
    simp only [pderivSeq_cons]
    simp only [List.length_cons] at hlt
    by_cases hle : m < seq.length
    · rw [ih m p hp hle, map_zero]
    · have heq : m = seq.length := by omega
      have h0 : (pderivSeq R seq p).IsHomogeneous 0 := by
        simpa [heq] using pderivSeq_isHomogeneous R seq m p hp
      rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
        MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
      rw [h0, MvPolynomial.pderiv_C]

private lemma sum_pderiv_pderivSeq_eq_zero {n : ℕ} (R : Type*) [CommRing R]
    {p : MvPolynomial (Fin n) R} (hp : ∑ j : Fin n, MvPolynomial.pderiv j p = 0)
    (seq : List (Fin n)) :
    ∑ j : Fin n, MvPolynomial.pderiv j (pderivSeq R seq p) = 0 := by
  induction seq with
  | nil => simpa using hp
  | cons i seq ih =>
    simp only [pderivSeq_cons]
    have hcomm : ∑ j : Fin n, MvPolynomial.pderiv j (MvPolynomial.pderiv i (pderivSeq R seq p)) =
        MvPolynomial.pderiv i (∑ j : Fin n, MvPolynomial.pderiv j (pderivSeq R seq p)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ MvPolynomial.pderiv_comm j i _
    rw [hcomm, ih, map_zero]

/-- Polynomial form of total-diagonal vanishing: for $1 \le k \le n$, every iterated formal
partial derivative of $u_k$ of order $d \ge 1$ with $d \neq k$ vanishes at every point
$(b, \dots, b)$ of the total diagonal. -/
theorem fact_K_pderivSeq_dualSymmY_totalDiag {n k : ℕ} (R : Type*) [Field R] [CharZero R]
    (hk : 1 ≤ k) (hkn : k ≤ n) (seq : List (Fin n))
    (hseq_pos : 1 ≤ seq.length) (hseq_ne : seq.length ≠ k) (b : R) :
    MvPolynomial.eval (fun _ ↦ b) (pderivSeq R seq (dualSymmY n k R)) = 0 := by
  rcases lt_or_gt_of_ne hseq_ne with hlt | hgt
  · have hk2 : 2 ≤ k := by omega
    have hsum := sum_pderiv_pderivSeq_eq_zero R (sum_pderiv_dualSymmY_eq_zero R hk2 hkn) seq
    have hshift := eval_shift_eq_of_sum_pderiv_eq_zero hsum 0 b
    have hz : (fun i : Fin n ↦ (0 : Fin n → R) i + b) = fun _ ↦ b := by ext; simp
    rw [hz] at hshift
    rw [hshift]
    exact eval_zero_of_isHomogeneous (by omega)
      (pderivSeq_isHomogeneous R seq k (dualSymmY n k R) (isHomogeneous_dualSymmY n k R))
  · rw [pderivSeq_eq_zero_of_lt_length R seq k (dualSymmY n k R)
      (isHomogeneous_dualSymmY n k R) hgt, map_zero]

/-- Analytic form of total-diagonal vanishing: every iterated coordinate partial derivative of
$u_k$ of order $d \ge 1$ with $d \neq k$ vanishes at every point $(b, \dots, b)$ of the total
diagonal. -/
theorem fact_K_iteratedPartialDeriv_dualSymmY_totalDiag {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (seq : List (Fin n))
    (hseq_pos : 1 ≤ seq.length) (hseq_ne : seq.length ≠ k) (b : ℂ) :
    iterPartialDeriv seq (fun z ↦ MvPolynomial.eval z (dualSymmY n k ℂ)) (fun _ ↦ b) = 0 := by
  rw [iterPartialDeriv_eval]
  exact fact_K_pderivSeq_dualSymmY_totalDiag ℂ hk hkn seq hseq_pos hseq_ne b

private lemma iterate_pderiv_coeff_zero {n : ℕ} (R : Type*) [CommRing R] (i : Fin n) (d : ℕ) :
    ∀ q : MvPolynomial (Fin n) R,
      ((MvPolynomial.pderiv i)^[d] q).coeff 0 =
        (d.factorial : R) * q.coeff (Finsupp.single i d) := by
  induction d with
  | zero => intro q; simp
  | succ d ih =>
    intro q
    rw [Function.iterate_succ_apply, ih (MvPolynomial.pderiv i q), MvPolynomial.coeff_pderiv,
      Nat.factorial_succ, Finsupp.single_eq_same, Nat.cast_mul, ← Finsupp.single_add,
      add_comm d 1, Nat.cast_add, Nat.cast_one]
    ring

private lemma eval_piSingle_one_of_isHomogeneous {n k : ℕ} (R : Type*) [CommRing R] (i : Fin n)
    {p : MvPolynomial (Fin n) R} (hp : p.IsHomogeneous k) :
    MvPolynomial.eval (Pi.single i (1 : R)) p = p.coeff (Finsupp.single i k) := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  have hterm : ∀ m ∈ p.support,
      MvPolynomial.eval (Pi.single i (1 : R)) (MvPolynomial.monomial m (p.coeff m)) =
        if m = Finsupp.single i k then p.coeff m else 0 := fun m hm ↦ by
    have hdeg : m.degree = k := by
      rw [Finsupp.degree_eq_weight_one]; exact hp (MvPolynomial.mem_support_iff.mp hm)
    rw [MvPolynomial.eval_monomial]
    by_cases heq : m = Finsupp.single i k
    · subst heq; simp only [↓reduceIte]
      rw [Finsupp.prod, Finset.prod_eq_one fun j hj ↦ by
        have hji : j = i := by
          by_contra hne; have hnz := Finsupp.mem_support_iff.mp hj
          simp [Finsupp.single_eq_of_ne hne] at hnz
        subst hji; simp, mul_one]
    · simp only [heq, ↓reduceIte]
      have hex : ∃ j : Fin n, j ≠ i ∧ m j ≠ 0 := by
        by_contra hall; push Not at hall; apply heq; ext j
        by_cases hji : j = i
        · subst hji
          have hmi : m.degree = m j := by
            rw [Finsupp.degree_apply]; change ∑ l ∈ m.support, m l = m j
            rw [Finset.sum_eq_single j (fun l _ hlj ↦ hall l hlj)
              (fun hmiss ↦ by simp [Finsupp.notMem_support_iff.mp hmiss])]
          rw [← hmi, hdeg, Finsupp.single_eq_same]
        · rw [hall j hji, Finsupp.single_eq_of_ne hji]
      rcases hex with ⟨j, hji, hmj⟩
      rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hmj)
        (by simp [Pi.single_eq_of_ne hji, hmj]), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem <;> [rfl; exact (Finsupp.notMem_support_iff.mp hmem).symm]

private def partitionOnes (k : ℕ) : k.Partition where
  parts := Multiset.replicate k 1
  parts_pos := fun {p} hp ↦ by rw [Multiset.mem_replicate] at hp; omega
  parts_sum := by simp

private lemma eval_piSingle_one_esymm {n h : ℕ} (R : Type*) [CommRing R] (i : Fin n)
    (hh : 2 ≤ h) :
    MvPolynomial.eval (Pi.single i (1 : R)) (MvPolynomial.esymm (Fin n) R h) = 0 := by
  classical
  rw [MvPolynomial.esymm, map_sum]; refine Finset.sum_eq_zero fun t ht ↦ ?_
  have hcard : t.card = h := (Finset.mem_powersetCard.mp ht).2
  have her : 1 ≤ (t.erase i).card := by
    by_cases hi : i ∈ t
    · have := Finset.card_erase_add_one hi; omega
    · rw [Finset.erase_eq_of_notMem hi]; omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp her
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_of_mem_erase hj)
    (by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)])

/-- Polynomial form of the leading pure derivative: for $1 \le k \le n$ and $i \in
\mathbb{N}_n$, $\partial_{y_i}^k u_k = \frac{(-1)^{k-1}(k-1)!}{n^k}$ identically on $R^n$. -/
theorem fact_L_pderiv_pow_dualSymmY {n k : ℕ} (R : Type*) [Field R] [CharZero R]
    (hk : 1 ≤ k) (hkn : k ≤ n) (i : Fin n) :
    (MvPolynomial.pderiv i)^[k] (dualSymmY n k R) =
      MvPolynomial.C ((-1 : R) ^ (k - 1) * ((k - 1).factorial : R) / (n : R) ^ k) := by
  classical
  have hhom_iter : ∀ (d m : ℕ) (q : MvPolynomial (Fin n) R),
      q.IsHomogeneous m → ((MvPolynomial.pderiv i)^[d] q).IsHomogeneous (m - d) := fun d ↦ by
    induction d with
    | zero => intro m q hq; simpa using hq
    | succ d ih =>
      intro m q hq; rw [Function.iterate_succ_apply', show m - (d + 1) = (m - d) - 1 by omega]
      exact (ih m q hq).pderiv
  have h0 : ((MvPolynomial.pderiv i)^[k] (dualSymmY n k R)).IsHomogeneous 0 := by
    simpa [Nat.sub_self] using hhom_iter k k (dualSymmY n k R) (isHomogeneous_dualSymmY n k R)
  rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
    MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0, iterate_pderiv_coeff_zero R i k (dualSymmY n k R),
    ← eval_piSingle_one_of_isHomogeneous R i (isHomogeneous_dualSymmY n k R)]
  congr 1; rw [dualSymmY_def, map_sum]
  have hev_one : MvPolynomial.eval (Pi.single i (1 : R)) (normEsymm n R 1) = (n : R)⁻¹ := by
    rw [normEsymm_of_le n R (hk.trans hkn), MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.eval_C, MvPolynomial.esymm_one, map_sum]
    rw [show ∑ j : Fin n, MvPolynomial.eval (Pi.single i (1 : R)) (MvPolynomial.X j) = 1 by
      simp [MvPolynomial.eval_X], mul_one, ← Nat.mul_factorial_pred (by omega : n ≠ 0),
      Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  have hev_ge2 : ∀ h : ℕ, 2 ≤ h → MvPolynomial.eval (Pi.single i (1 : R)) (normEsymm n R h) = 0 :=
    fun h hh ↦ by
      by_cases hhn : h ≤ n
      · rw [normEsymm_of_le n R hhn, MvPolynomial.smul_eq_C_mul, map_mul,
          eval_piSingle_one_esymm R i hh, mul_zero]
      · rw [normEsymm_of_gt n R (Nat.lt_of_not_ge hhn), map_zero]
  rw [Finset.sum_eq_single (partitionOnes k)]
  · have hcoeff1 : dualCoeff k R (partitionOnes k) =
        (-1 : R) ^ (k - 1) * (((k - 1).factorial : R) / (k.factorial : R)) := by
      rw [dualCoeff_def]
      have hprod :
          ∏ h ∈ Finset.Icc 1 k, ((partitionOnes k).parts.count h).factorial = k.factorial := by
        rw [← Finset.mul_prod_erase (Finset.Icc 1 k) _ (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)]
        have h1 : ((partitionOnes k).parts.count 1).factorial = k.factorial := by
          simp [partitionOnes]
        have hrest : ∏ h ∈ (Finset.Icc 1 k).erase 1,
            ((partitionOnes k).parts.count h).factorial = 1 := Finset.prod_eq_one fun h hh ↦ by
          simp [partitionOnes, Multiset.count_replicate, (Finset.ne_of_mem_erase hh).symm]
        rw [h1, hrest, mul_one]
      have hprodR : ∏ h ∈ Finset.Icc 1 k, (((partitionOnes k).parts.count h).factorial : R) =
          (k.factorial : R) := by exact_mod_cast hprod
      rw [show (partitionOnes k).parts.card = k by simp [partitionOnes], hprodR]
    have hnorm1 : MvPolynomial.eval (Pi.single i (1 : R)) (normEsymmPart n R (partitionOnes k)) =
        ((n : R)⁻¹) ^ k := by
      rw [normEsymmPart_def, map_multiset_prod]
      change (((Multiset.replicate k 1).map (normEsymm n R)).map
        (MvPolynomial.eval (Pi.single i (1 : R)))).prod = _
      rw [Multiset.map_map, Multiset.map_replicate, Function.comp_apply, hev_one,
        Multiset.prod_replicate]
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, hcoeff1, hnorm1, inv_pow,
      ← mul_assoc]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  · intro lam _ hne
    have hex : ∃ p ∈ lam.parts, 2 ≤ p := by
      by_contra hall; push Not at hall; apply hne
      have hrep : lam.parts = Multiset.replicate lam.parts.card 1 :=
        Multiset.eq_replicate_card.mpr fun p hp ↦ by
          have := lam.parts_pos hp; have := hall p hp; omega
      have hcard : lam.parts.card = k := by
        have hs := congrArg Multiset.sum hrep
        rw [lam.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs; exact hs.symm
      ext q; rw [hrep, hcard]; rfl
    rcases hex with ⟨p, hp_mem, hp2⟩
    rw [MvPolynomial.smul_eq_C_mul, map_mul, normEsymmPart_def, map_multiset_prod,
      Multiset.prod_eq_zero, mul_zero]
    exact Multiset.mem_map.mpr ⟨normEsymm n R p, Multiset.mem_map.mpr ⟨p, hp_mem, rfl⟩,
      hev_ge2 p hp2⟩
  · intro hmiss; exact absurd (Finset.mem_univ (partitionOnes k)) hmiss

/-- Evaluated polynomial form of the leading pure derivative: at any $y \in R^n$,
$\partial_{y_i}^k u_k(y) = \frac{(-1)^{k-1}(k-1)!}{n^k}$. -/
theorem fact_L_eval_pderiv_pow_dualSymmY {n k : ℕ} (R : Type*) [Field R] [CharZero R]
    (hk : 1 ≤ k) (hkn : k ≤ n) (i : Fin n) (y : Fin n → R) :
    MvPolynomial.eval y ((MvPolynomial.pderiv i)^[k] (dualSymmY n k R)) =
      (-1 : R) ^ (k - 1) * ((k - 1).factorial : R) / (n : R) ^ k := by
  rw [fact_L_pderiv_pow_dualSymmY R hk hkn i, MvPolynomial.eval_C]

/-- Analytic form of the leading pure derivative: for $1 \le k \le n$ and $i \in \mathbb{N}_n$,
$\partial_{y_i}^k u_k(y) = \frac{(-1)^{k-1}(k-1)!}{n^k}$ for every $y \in \mathbb{C}^n$. -/
theorem fact_L_partialDeriv_pow_dualSymmY {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (i : Fin n)
    (y : Fin n → ℂ) :
    (partialDeriv i)^[k] (fun z ↦ MvPolynomial.eval z (dualSymmY n k ℂ)) y =
      (-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) / (n : ℂ) ^ k := by
  have hiter : ∀ (d : ℕ) (p : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ),
      (partialDeriv i)^[d] (fun w ↦ MvPolynomial.eval w p) z =
        MvPolynomial.eval z ((MvPolynomial.pderiv i)^[d] p) := fun d ↦ by
    induction d with
    | zero => intro p z; rfl
    | succ d ih =>
      intro p z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [show (partialDeriv i)^[d] (fun w ↦ MvPolynomial.eval w p) =
        fun w ↦ MvPolynomial.eval w ((MvPolynomial.pderiv i)^[d] p) from funext (ih p),
        partialDeriv_eval]
  rw [hiter k (dualSymmY n k ℂ) y, fact_L_eval_pderiv_pow_dualSymmY ℂ hk hkn i y]

end FactKAndL

end Papers.arxiv_2608_18139

end
