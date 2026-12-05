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

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Papers.arxiv_2609_17742.MultConnection
public import Papers.arxiv_2609_17742.WeightFunction

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import all Papers.arxiv_2609_17742.MultConnection

/-!
# Laurent-Polynomial Master Function, Weight Expansion, and Root-of-Unity Projection

This module formalizes Section 6.1 and the Laurent-polynomial algebraic machinery of Section 6.2
of Tarasov--Varchenko (`arXiv:2609.17742v2`):

1. **Primitive-root logarithms, `qPochG`, and the master function (Sec. 6.1, L2013--2048)**:
   `rootExp`, `cBar`, `exists_laurentMasterParams`, `qPochG`, `laurentMasterFun`, and the
   canonical `AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ))` polynomial `laurentMasterPoly` with
   ring-homomorphism evaluation `evalLaurentTZ`.
2. **Master function shift lemma (Sec. 6.1, Lemma L2032--2048)**:
   multiplicative and ratio shift identities `laurentMasterFun_shift_t_mul`,
   `laurentMasterFun_shift_t`, `laurentMasterFun_shift_z_mul`, and `laurentMasterFun_shift_z`.
3. **Laurent-polynomiality of `F(t; z) • W(t; z)` (Sec. 6.2, L2056--2061)**:
   denominator-free `weightMasterPoly`, `WeightSpace`-valued coefficients `laurentSectionCoeff`
   (each coordinate in `AddMonoidAlgebra ℂ (Fin n → ℤ)`), and
   `laurentMasterFun_smul_weightVec_eq_sum`.
4. **Root-of-unity projection identity (Sec. 6.2, L2080--2095)**:
   `sum_primitiveRoot_zpow`, `laurentPeriodicSum`, `laurentDivSupport`, and
   `laurentPeriodicSum_eq_sum_laurentSectionCoeff`.

Coefficient uniqueness, Theorem `\ref{thm Lau}` (flatness and monodromy eigenvector property of
`Q_{kl}`), and the Section 6.2 Example are formalized in `LaurentFlatSections.lean`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2609_17742

public section

open scoped BigOperators
open TauCeti.UqSl2.VermaModule (vec)

/-! ### Part 1: Primitive-Root Logarithms, `qPochG`, and the Master Function -/

section RootLogAndQPoch

/-- Existence of `m < k` with `p ^ m = c` when `p` is a primitive `k`-th root of unity and
`c ^ k = 1`. -/
theorem exists_pow_eq_of_pow_eq_one {p c : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k)
    (hk : 0 < k) (hc : c ^ k = 1) : ∃ m < k, p ^ m = c :=
  @IsPrimitiveRoot.eq_pow_of_pow_eq_one ℂ _ _ k (NeZero.of_pos hk) p c hp hc

/-- Discrete logarithm `rootExp p k c < k` with `p ^ (rootExp p k c) = c` when `c ^ k = 1`. -/
noncomputable def rootExp (p : ℂ) (k : ℕ) (c : ℂ) : ℕ :=
  if h : ∃ m < k, p ^ m = c then Classical.choose h else 0
theorem rootExp_def (p : ℂ) (k : ℕ) (c : ℂ) :
    rootExp p k c = if h : ∃ m < k, p ^ m = c then Classical.choose h else 0 := by rfl

theorem rootExp_lt {p c : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k) (hk : 0 < k) (hc : c ^ k = 1) :
    rootExp p k c < k := by
  have h := exists_pow_eq_of_pow_eq_one hp hk hc
  simpa only [rootExp, h, ↓reduceDIte] using (Classical.choose_spec h).1

theorem pow_rootExp {p c : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k) (hk : 0 < k) (hc : c ^ k = 1) :
    p ^ rootExp p k c = c := by
  have h := exists_pow_eq_of_pow_eq_one hp hk hc
  simpa only [rootExp, h, ↓reduceDIte] using (Classical.choose_spec h).2

theorem rootExp_unique {p c : ℂ} {k m : ℕ} (hp : IsPrimitiveRoot p k) (hm : m < k)
    (hpm : p ^ m = c) : rootExp p k c = m := by
  have h : ∃ a < k, p ^ a = c := ⟨m, hm, hpm⟩
  rw [rootExp_def]; simp only [h, ↓reduceDIte]
  exact hp.pow_inj (Classical.choose_spec h).1 hm ((Classical.choose_spec h).2.trans hpm.symm)

/-- Existence of `m < k` with `p ^ (m + 1) = c` when `p` is a primitive `k`-th root of unity and
`c ^ k = 1`. -/
theorem exists_pow_succ_eq_of_pow_eq_one {p c : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k)
    (hk : 0 < k) (hc : c ^ k = 1) : ∃ m < k, p ^ (m + 1) = c := by
  have hp0 : p ≠ 0 := hp.ne_zero hk.ne'
  have hcp : (c * p⁻¹) ^ k = 1 := by
    rw [mul_pow, hc, inv_pow, hp.pow_eq_one, inv_one, mul_one]
  obtain ⟨m, hmk, hpm⟩ := exists_pow_eq_of_pow_eq_one hp hk hcp
  exact ⟨m, hmk, by rw [pow_succ, hpm, mul_assoc, inv_mul_cancel₀ hp0, mul_one]⟩

/-- Shifted discrete logarithm `\bar c ∈ {0, ..., k - 1}` with `p ^ (\bar c + 1) = c`
(Sec. 6.1, L2013--2014). -/
noncomputable def cBar (p : ℂ) (k : ℕ) (c : ℂ) : ℕ :=
  if h : ∃ m < k, p ^ (m + 1) = c then Classical.choose h else 0
theorem cBar_def (p : ℂ) (k : ℕ) (c : ℂ) :
    cBar p k c = if h : ∃ m < k, p ^ (m + 1) = c then Classical.choose h else 0 := by rfl

theorem cBar_lt {p c : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k) (hk : 0 < k) (hc : c ^ k = 1) :
    cBar p k c < k := by
  have h := exists_pow_succ_eq_of_pow_eq_one hp hk hc
  simpa only [cBar, h, ↓reduceDIte] using (Classical.choose_spec h).1

theorem pow_cBar_succ {p c : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k) (hk : 0 < k) (hc : c ^ k = 1) :
    p ^ (cBar p k c + 1) = c := by
  have h := exists_pow_succ_eq_of_pow_eq_one hp hk hc
  simpa only [cBar, h, ↓reduceDIte] using (Classical.choose_spec h).2

theorem cBar_unique {p c : ℂ} {k m : ℕ} (hp : IsPrimitiveRoot p k) (hk : 0 < k) (hm : m < k)
    (hpm : p ^ (m + 1) = c) : cBar p k c = m := by
  have h : ∃ a < k, p ^ (a + 1) = c := ⟨m, hm, hpm⟩
  rw [cBar_def]; simp only [h, ↓reduceDIte]
  have heq : p ^ Classical.choose h = p ^ m := mul_right_cancel₀ (hp.ne_zero hk.ne')
    (by rw [← pow_succ, ← pow_succ, (Classical.choose_spec h).2, hpm])
  exact hp.pow_inj (Classical.choose_spec h).1 hm heq

theorem cBar_pow_of_pos_lt {p : ℂ} {k m : ℕ} (hp : IsPrimitiveRoot p k) (hk : 0 < k)
    (hm1 : 1 ≤ m) (hmk : m < k) : cBar p k (p ^ m) = m - 1 :=
  cBar_unique hp hk (by omega) (by rw [Nat.sub_add_cancel hm1])

private theorem zpow_pow_eq_one {q : ℂ} {k : ℕ} (hqk : q ^ k = 1) (d : ℤ) : (q ^ d) ^ k = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hqk, one_zpow]

private theorem ne_zero_of_pow_eq_one {c : ℂ} {k : ℕ} (hk : 0 < k) (hc : c ^ k = 1) : c ≠ 0 := by
  intro h0; subst h0; rw [zero_pow hk.ne'] at hc; exact zero_ne_one hc

/-- Existence of exponents `κHat : Fin r → ℕ` (`κHat l < k`) and `Λ' : Fin n → ℕ` (`Λ' m < k`)
for the Section 6.1 master function under assumptions `\eqref{sc1}` (L2025--2030). -/
theorem exists_laurentMasterParams {p q κ : ℂ} {k n r : ℕ} (hp : IsPrimitiveRoot p k)
    (hk : 0 < k) (hqk : q ^ k = 1) (hκk : κ ^ k = 1) (Λ : Fin n → ℤ) :
    ∃ (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ),
      (∀ l, κHat l < k) ∧ (∀ m, Λ' m < k) ∧
      (∀ l : Fin r,
        p ^ κHat l = κ * q ^ (4 * (l.1 : ℤ) + 2 - 2 * (r : ℤ) - ∑ m : Fin n, Λ m)) ∧
      ∀ m : Fin n, p ^ Λ' m = q ^ ((r : ℤ) * Λ m) := by
  have h1 : ∀ l : Fin r,
      (κ * q ^ (4 * (l.1 : ℤ) + 2 - 2 * (r : ℤ) - ∑ m : Fin n, Λ m)) ^ k = 1 := fun l ↦ by
    rw [mul_pow, hκk, one_mul, zpow_pow_eq_one hqk]
  have h3 : ∀ m : Fin n, (q ^ ((r : ℤ) * Λ m)) ^ k = 1 := fun m ↦ zpow_pow_eq_one hqk _
  exact ⟨fun l ↦ rootExp p k (κ * q ^ (4 * (l.1 : ℤ) + 2 - 2 * (r : ℤ) - ∑ m : Fin n, Λ m)),
    fun m ↦ rootExp p k (q ^ ((r : ℤ) * Λ m)),
    fun l ↦ rootExp_lt hp hk (h1 l), fun m ↦ rootExp_lt hp hk (h3 m),
    fun l ↦ pow_rootExp hp hk (h1 l), fun m ↦ pow_rootExp hp hk (h3 m)⟩

/-- Finite `p`-Pochhammer factor `g(t; c) = (p t; p)_m = ∏_{a=0}^{m-1} (1 - p^{a+1} t)`
(Sec. 6.1, L2015--2017). -/
def qPochG (p t : ℂ) (m : ℕ) : ℂ := ∏ a ∈ Finset.range m, (1 - p ^ (a + 1) * t)
theorem qPochG_def (p t : ℂ) (m : ℕ) :
    qPochG p t m = ∏ a ∈ Finset.range m, (1 - p ^ (a + 1) * t) := by rfl
@[simp] theorem qPochG_zero (p t : ℂ) : qPochG p t 0 = 1 := by simp [qPochG]
theorem qPochG_succ (p t : ℂ) (m : ℕ) :
    qPochG p t (m + 1) = qPochG p t m * (1 - p ^ (m + 1) * t) := by
  simp [qPochG, Finset.prod_range_succ]

/-- Unconditional cleared-denominator `p`-shift identity for `qPochG`. -/
theorem qPochG_shift_mul (p t : ℂ) (m : ℕ) :
    (1 - p * t) * qPochG p (p * t) m = (1 - p ^ (m + 1) * t) * qPochG p t m := by
  have h1 : (1 - p * t) * qPochG p (p * t) m = qPochG p t (m + 1) := by
    rw [qPochG_def, qPochG_def, Finset.prod_range_succ']
    simp only [Nat.zero_add, pow_one, mul_comm (1 - p * t)]
    congr 1; exact Finset.prod_congr rfl fun a _ ↦ by rw [pow_succ]; ring
  rw [h1, qPochG_succ, mul_comm]

/-- Multiplicative `p`-shift identity for `qPochG` (eq. L2019--2021, cleared of `qPochG`
denominator). -/
theorem qPochG_shift_eq_mul {p t c : ℂ} {m : ℕ} (hc : c = p ^ (m + 1)) (hpt : 1 - p * t ≠ 0) :
    qPochG p (p * t) m = ((1 - c * t) / (1 - p * t)) * qPochG p t m :=
  mul_left_cancel₀ hpt (by rw [qPochG_shift_mul, hc, ← mul_assoc, mul_div_cancel₀ _ hpt])

/-- Ratio `p`-shift identity `g(p t; c) / g(t; c) = (1 - c t) / (1 - p t)` (eq. L2019--2021). -/
theorem qPochG_shift {p t c : ℂ} {m : ℕ} (hc : c = p ^ (m + 1)) (hpt : 1 - p * t ≠ 0)
    (hg : qPochG p t m ≠ 0) :
    qPochG p (p * t) m / qPochG p t m = (1 - c * t) / (1 - p * t) :=
  div_eq_of_eq_mul hg (qPochG_shift_eq_mul hc hpt)

/-- Inverse `p`-shift identity `g(p⁻¹ t; c) = ((1 - t) / (1 - c p⁻¹ t)) * g(t; c)`. -/
theorem qPochG_inv_shift_eq_mul {p t c : ℂ} {m : ℕ} (hp0 : p ≠ 0) (hc : c = p ^ (m + 1))
    (hden : 1 - c * (p⁻¹ * t) ≠ 0) :
    qPochG p (p⁻¹ * t) m = ((1 - t) / (1 - c * (p⁻¹ * t))) * qPochG p t m := by
  have h := qPochG_shift_mul p (p⁻¹ * t) m
  rw [show p * (p⁻¹ * t) = t by rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul], ← hc] at h
  exact mul_left_cancel₀ hden (by rw [← h, ← mul_assoc, mul_div_cancel₀ _ hden])

/-- Laurent-polynomial master function `F(t; z)` of Section 6.1 (L2035--2039). -/
noncomputable def laurentMasterFun (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) (t : Fin r → ℂ) (z : Fin n → ℂ) : ℂ :=
  (∏ l : Fin r, (t l) ^ κHat l) * (∏ m : Fin n, (z m) ^ Λ' m) *
  (∏ m : Fin n, ∏ l : Fin r, qPochG p (q ^ (-Λ m) * (t l / z m)) (cBar p k (q ^ (2 * Λ m)))) *
  (∏ l : Fin r, ∏ i ∈ Finset.univ.filter (· < l),
    ((1 - t l / t i) * qPochG p (q ^ 2 * (t l / t i)) (cBar p k (q ^ (-4 : ℤ)))))

theorem laurentMasterFun_def (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    laurentMasterFun p k q Λ κHat Λ' t z =
      (∏ l : Fin r, (t l) ^ κHat l) * (∏ m : Fin n, (z m) ^ Λ' m) *
      (∏ m : Fin n, ∏ l : Fin r, qPochG p (q ^ (-Λ m) * (t l / z m)) (cBar p k (q ^ (2 * Λ m)))) *
      (∏ l : Fin r, ∏ i ∈ Finset.univ.filter (· < l),
        ((1 - t l / t i) * qPochG p (q ^ 2 * (t l / t i)) (cBar p k (q ^ (-4 : ℤ))))) := by rfl

end RootLogAndQPoch

/-! ### Part 2: Multivariate Laurent Polynomial Ring and `laurentMasterPoly` -/

section LaurentRingAndPoly

/-- Ring-homomorphism evaluation of `AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ))` at nonzero
`(t, z)`. -/
noncomputable def evalLaurentTZ {r n : ℕ} {t : Fin r → ℂ} {z : Fin n → ℂ}
    (ht : ∀ l, t l ≠ 0) (hz : ∀ m, z m ≠ 0) :
    AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ)) →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℂ)
    { toFun := fun e ↦
        let v := Multiplicative.toAdd e
        (∏ l : Fin r, t l ^ v.1 l) * (∏ m : Fin n, z m ^ v.2 m)
      map_one' := by simp
      map_mul' := fun e₁ e₂ ↦ by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Pi.add_apply]
        have h1 : (∏ l : Fin r, t l ^ ((Multiplicative.toAdd e₁).1 l +
              (Multiplicative.toAdd e₂).1 l)) =
            (∏ l : Fin r, t l ^ (Multiplicative.toAdd e₁).1 l) *
              (∏ l : Fin r, t l ^ (Multiplicative.toAdd e₂).1 l) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun l _ ↦ zpow_add₀ (ht l) _ _
        have h2 : (∏ m : Fin n, z m ^ ((Multiplicative.toAdd e₁).2 m +
              (Multiplicative.toAdd e₂).2 m)) =
            (∏ m : Fin n, z m ^ (Multiplicative.toAdd e₁).2 m) *
              (∏ m : Fin n, z m ^ (Multiplicative.toAdd e₂).2 m) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun m _ ↦ zpow_add₀ (hz m) _ _
        rw [h1, h2]; ring }
    (fun _ _ ↦ Commute.all _ _)

@[simp]
theorem evalLaurentTZ_single {r n : ℕ} {t : Fin r → ℂ} {z : Fin n → ℂ}
    (ht : ∀ l, t l ≠ 0) (hz : ∀ m, z m ≠ 0) (v : (Fin r → ℤ) × (Fin n → ℤ)) (c : ℂ) :
    evalLaurentTZ ht hz (AddMonoidAlgebra.single v c) =
      c * ((∏ l : Fin r, t l ^ v.1 l) * (∏ m : Fin n, z m ^ v.2 m)) := by
  simp [evalLaurentTZ]

/-- Ring-homomorphism evaluation of `AddMonoidAlgebra ℂ (Fin n → ℤ)` at nonzero `z`. -/
noncomputable def evalLaurentZ {n : ℕ} {z : Fin n → ℂ} (hz : ∀ m, z m ≠ 0) :
    AddMonoidAlgebra ℂ (Fin n → ℤ) →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℂ)
    { toFun := fun e ↦ ∏ m : Fin n, z m ^ (Multiplicative.toAdd e) m
      map_one' := by simp
      map_mul' := fun e₁ e₂ ↦ by
        simp only [toAdd_mul, Pi.add_apply, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun m _ ↦ zpow_add₀ (hz m) _ _ }
    (fun _ _ ↦ Commute.all _ _)

@[simp]
theorem evalLaurentZ_single {n : ℕ} {z : Fin n → ℂ} (hz : ∀ m, z m ≠ 0)
    (v : Fin n → ℤ) (c : ℂ) :
    evalLaurentZ hz (AddMonoidAlgebra.single v c) = c * ∏ m : Fin n, z m ^ v m := by
  simp [evalLaurentZ]

/-- Additive evaluation of `AddMonoidAlgebra ℂ (Fin n → ℤ)` at arbitrary `z : Fin n → ℂ`. -/
noncomputable def evalLaurentZAdd {n : ℕ} (z : Fin n → ℂ) :
    AddMonoidAlgebra ℂ (Fin n → ℤ) →+ ℂ :=
  AddMonoidAlgebra.liftNC (AddMonoidHom.id ℂ) fun (e : Multiplicative (Fin n → ℤ)) ↦
    ∏ m : Fin n, z m ^ (Multiplicative.toAdd e) m
theorem evalLaurentZAdd_def {n : ℕ} (z : Fin n → ℂ) :
    evalLaurentZAdd z =
      AddMonoidAlgebra.liftNC (AddMonoidHom.id ℂ) fun (e : Multiplicative (Fin n → ℤ)) ↦
        ∏ m : Fin n, z m ^ (Multiplicative.toAdd e) m := by rfl

@[simp]
theorem evalLaurentZAdd_single {n : ℕ} (z : Fin n → ℂ) (v : Fin n → ℤ) (c : ℂ) :
    evalLaurentZAdd z (AddMonoidAlgebra.single v c) = c * ∏ m : Fin n, z m ^ v m := by
  simp [evalLaurentZAdd]

theorem evalLaurentZAdd_eq_evalLaurentZ {n : ℕ} {z : Fin n → ℂ} (hz : ∀ m, z m ≠ 0)
    (P : AddMonoidAlgebra ℂ (Fin n → ℤ)) : evalLaurentZAdd z P = evalLaurentZ hz P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h1 h2 => simp [h1, h2]
  | single v c => simp

/-- Constant Laurent polynomial `c` in `AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ))`. -/
noncomputable def laurentConst {r n : ℕ} (c : ℂ) :
    AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ)) :=
  AddMonoidAlgebra.single ((0 : Fin r → ℤ), (0 : Fin n → ℤ)) c

theorem laurentConst_def {r n : ℕ} (c : ℂ) :
    laurentConst (r := r) (n := n) c =
      AddMonoidAlgebra.single ((0 : Fin r → ℤ), (0 : Fin n → ℤ)) c := by rfl

theorem laurentConst_one {r n : ℕ} :
    laurentConst (r := r) (n := n) (1 : ℂ) = 1 := by rfl

/-- Coordinate monomial `t_l ^ d` in `AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ))`. -/
noncomputable def laurentT {r n : ℕ} (l : Fin r) (d : ℤ) :
    AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ)) :=
  AddMonoidAlgebra.single (Pi.single l d, 0) 1

theorem laurentT_def {r n : ℕ} (l : Fin r) (d : ℤ) :
    laurentT (r := r) (n := n) l d = AddMonoidAlgebra.single (Pi.single l d, 0) 1 := by rfl

/-- Coordinate monomial `z_m ^ d` in `AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ))`. -/
noncomputable def laurentZ {r n : ℕ} (m : Fin n) (d : ℤ) :
    AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ)) :=
  AddMonoidAlgebra.single (0, Pi.single m d) 1

theorem laurentZ_def {r n : ℕ} (m : Fin n) (d : ℤ) :
    laurentZ (r := r) (n := n) m d = AddMonoidAlgebra.single (0, Pi.single m d) 1 := by rfl

/-- Laurent-polynomial `p`-Pochhammer factor `∏_{a=0}^{M-1} (1 - p^{a+1} u)`. -/
noncomputable def qPochGPoly {r n : ℕ} (p : ℂ)
    (u : AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ))) (M : ℕ) :
    AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ)) :=
  ∏ a ∈ Finset.range M, (1 - laurentConst (p ^ (a + 1)) * u)

theorem qPochGPoly_def {r n : ℕ} (p : ℂ)
    (u : AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ))) (M : ℕ) :
    qPochGPoly p u M = ∏ a ∈ Finset.range M, (1 - laurentConst (p ^ (a + 1)) * u) := by rfl

@[simp] theorem evalLaurentTZ_laurentConst {r n : ℕ} {t : Fin r → ℂ} {z : Fin n → ℂ}
    (ht : ∀ l, t l ≠ 0) (hz : ∀ m, z m ≠ 0) (c : ℂ) :
    evalLaurentTZ ht hz (laurentConst c) = c := by simp [laurentConst]

@[simp] theorem evalLaurentTZ_laurentT {r n : ℕ} {t : Fin r → ℂ} {z : Fin n → ℂ}
    (ht : ∀ l, t l ≠ 0) (hz : ∀ m, z m ≠ 0) (l : Fin r) (d : ℤ) :
    evalLaurentTZ ht hz (laurentT l d) = t l ^ d := by
  simp only [laurentT, evalLaurentTZ_single, Pi.zero_apply, zpow_zero, Finset.prod_const_one,
    mul_one, one_mul]
  rw [Finset.prod_eq_single l (fun j _ hjl ↦ by simp [Pi.single_eq_of_ne hjl])
    (fun h ↦ absurd (Finset.mem_univ l) h)]
  simp

@[simp] theorem evalLaurentTZ_laurentZ {r n : ℕ} {t : Fin r → ℂ} {z : Fin n → ℂ}
    (ht : ∀ l, t l ≠ 0) (hz : ∀ m, z m ≠ 0) (m : Fin n) (d : ℤ) :
    evalLaurentTZ ht hz (laurentZ m d) = z m ^ d := by
  simp only [laurentZ, evalLaurentTZ_single, Pi.zero_apply, zpow_zero, Finset.prod_const_one,
    one_mul]
  rw [Finset.prod_eq_single m (fun j _ hjm ↦ by simp [Pi.single_eq_of_ne hjm])
    (fun h ↦ absurd (Finset.mem_univ m) h)]
  simp

@[simp] theorem evalLaurentTZ_qPochGPoly {r n : ℕ} {t : Fin r → ℂ} {z : Fin n → ℂ}
    (ht : ∀ l, t l ≠ 0) (hz : ∀ m, z m ≠ 0) (p : ℂ)
    (u : AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ))) (M : ℕ) :
    evalLaurentTZ ht hz (qPochGPoly p u M) = qPochG p (evalLaurentTZ ht hz u) M := by
  simp [qPochGPoly, qPochG, map_prod]

/-- Core factor of `laurentMasterPoly` omitting the factors `1 - t_l / t_i`. -/
noncomputable def laurentMasterPolyCore (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) : AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ)) :=
  (∏ l : Fin r, (laurentT l 1) ^ κHat l) *
  (∏ m : Fin n, (laurentZ m 1) ^ Λ' m) *
  (∏ m : Fin n, ∏ l : Fin r,
    qPochGPoly p (laurentConst (q ^ (-Λ m)) * (laurentT l 1 * laurentZ m (-1)))
      (cBar p k (q ^ (2 * Λ m)))) *
  (∏ l : Fin r, ∏ i ∈ Finset.univ.filter (· < l),
    qPochGPoly p (laurentConst (q ^ 2) * (laurentT l 1 * laurentT i (-1)))
      (cBar p k (q ^ (-4 : ℤ))))

theorem laurentMasterPolyCore_def (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) :
    laurentMasterPolyCore p k q Λ κHat Λ' =
      (∏ l : Fin r, (laurentT l 1) ^ κHat l) *
      (∏ m : Fin n, (laurentZ m 1) ^ Λ' m) *
      (∏ m : Fin n, ∏ l : Fin r,
        qPochGPoly p (laurentConst (q ^ (-Λ m)) * (laurentT l 1 * laurentZ m (-1)))
          (cBar p k (q ^ (2 * Λ m)))) *
      (∏ l : Fin r, ∏ i ∈ Finset.univ.filter (· < l),
        qPochGPoly p (laurentConst (q ^ 2) * (laurentT l 1 * laurentT i (-1)))
          (cBar p k (q ^ (-4 : ℤ)))) := by rfl

/-- Multivariate Laurent polynomial `F(t; z)` in `AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ))`
(Sec. 6.1, Lemma L2032--2048). -/
noncomputable def laurentMasterPoly (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) : AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ)) :=
  laurentMasterPolyCore p k q Λ κHat Λ' *
    ∏ l : Fin r, ∏ i ∈ Finset.univ.filter (· < l), (1 - laurentT l 1 * laurentT i (-1))

theorem laurentMasterPoly_def (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) :
    laurentMasterPoly p k q Λ κHat Λ' =
      laurentMasterPolyCore p k q Λ κHat Λ' *
        ∏ l : Fin r, ∏ i ∈ Finset.univ.filter (· < l), (1 - laurentT l 1 * laurentT i (-1)) := by
  rfl

/-- Evaluating `laurentMasterPoly` at nonzero `(t, z)` recovers `laurentMasterFun`. -/
theorem evalLaurentTZ_laurentMasterPoly (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) {t : Fin r → ℂ} {z : Fin n → ℂ}
    (ht : ∀ l, t l ≠ 0) (hz : ∀ m, z m ≠ 0) :
    evalLaurentTZ ht hz (laurentMasterPoly p k q Λ κHat Λ') =
      laurentMasterFun p k q Λ κHat Λ' t z := by
  simp only [laurentMasterPoly, laurentMasterPolyCore, laurentMasterFun, map_mul, map_prod,
    map_pow, map_sub, map_one, evalLaurentTZ_laurentT, evalLaurentTZ_laurentZ,
    evalLaurentTZ_qPochGPoly, evalLaurentTZ_laurentConst, zpow_one, zpow_neg_one,
    ← div_eq_mul_inv]
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by ring

end LaurentRingAndPoly

/-! ### Part 3: Section 6.1 Master Function Shift Lemma -/

section MasterShiftLemma

private theorem master_pair_shift_mul {p q x : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k)
    (hk : 0 < k) (hqk : q ^ k = 1) (hx1 : 1 - x ≠ 0) (hx2 : 1 - p * q ^ 2 * x ≠ 0) :
    (1 - p * x) * qPochG p (q ^ 2 * (p * x)) (cBar p k (q ^ (-4 : ℤ))) =
      (q ^ (-2 : ℤ) * (((1 - p * x) * (q ^ 2 - x)) / ((1 - x) * (1 - p * q ^ 2 * x)))) *
        ((1 - x) * qPochG p (q ^ 2 * x) (cBar p k (q ^ (-4 : ℤ)))) := by
  have hq0 : q ≠ 0 := ne_zero_of_pow_eq_one hk hqk
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hc : q ^ (-4 : ℤ) = p ^ (cBar p k (q ^ (-4 : ℤ)) + 1) :=
    (pow_cBar_succ hp hk (zpow_pow_eq_one hqk (-4 : ℤ))).symm
  have hden : 1 - p * (q ^ 2 * x) ≠ 0 := by convert hx2 using 1; ring
  have hg := qPochG_shift_eq_mul (t := q ^ 2 * x) hc hden
  rw [show p * (q ^ 2 * x) = q ^ 2 * (p * x) by ring] at hg
  have hq4 : q ^ (-4 : ℤ) * (q ^ 2 * x) = (q ^ 2)⁻¹ * x := by
    have h1 : q ^ (-4 : ℤ) * q ^ (2 : ℤ) = (q ^ 2)⁻¹ := by
      rw [← zpow_add₀ hq0]; norm_num
    calc q ^ (-4 : ℤ) * (q ^ 2 * x) = (q ^ (-4 : ℤ) * q ^ (2 : ℤ)) * x := by norm_cast; ring
      _ = (q ^ 2)⁻¹ * x := by rw [h1]
  have hqm2 : q ^ (-2 : ℤ) = (q ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  rw [hg, hq4, hqm2, show 1 - q ^ 2 * (p * x) = 1 - p * q ^ 2 * x by ring]
  field_simp [hx1, hx2, hq20]

private theorem master_pair_shift_div {p q x : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k)
    (hk : 0 < k) (hqk : q ^ k = 1) (hx0 : x ≠ 0) (hx1 : 1 - x ≠ 0) (hx2 : 1 - p * q ^ 2 * x ≠ 0) :
    (1 - p⁻¹ * x⁻¹) * qPochG p (q ^ 2 * (p⁻¹ * x⁻¹)) (cBar p k (q ^ (-4 : ℤ))) =
      (q ^ (2 : ℤ) * (((1 - p * x) * (q ^ 2 - x)) / ((1 - x) * (1 - p * q ^ 2 * x)))) *
        ((1 - x⁻¹) * qPochG p (q ^ 2 * x⁻¹) (cBar p k (q ^ (-4 : ℤ)))) := by
  have hp0 : p ≠ 0 := hp.ne_zero hk.ne'
  have hq0 : q ≠ 0 := ne_zero_of_pow_eq_one hk hqk
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hc : q ^ (-4 : ℤ) = p ^ (cBar p k (q ^ (-4 : ℤ)) + 1) :=
    (pow_cBar_succ hp hk (zpow_pow_eq_one hqk (-4 : ℤ))).symm
  have hq4 : q ^ (-4 : ℤ) * (p⁻¹ * (q ^ 2 * x⁻¹)) = p⁻¹ * (q ^ 2)⁻¹ * x⁻¹ := by
    have h1 : q ^ (-4 : ℤ) * q ^ (2 : ℤ) = (q ^ 2)⁻¹ := by
      rw [← zpow_add₀ hq0]; norm_num
    calc q ^ (-4 : ℤ) * (p⁻¹ * (q ^ 2 * x⁻¹))
        = p⁻¹ * (q ^ (-4 : ℤ) * q ^ (2 : ℤ)) * x⁻¹ := by norm_cast; ring
      _ = p⁻¹ * (q ^ 2)⁻¹ * x⁻¹ := by rw [h1]
  have hden_eq : 1 - p⁻¹ * (q ^ 2)⁻¹ * x⁻¹ = -(1 - p * q ^ 2 * x) / (p * q ^ 2 * x) := by
    field_simp [hp0, hq20, hx0]; ring
  have hden' : 1 - p⁻¹ * (q ^ 2)⁻¹ * x⁻¹ ≠ 0 := by
    rw [hden_eq]; exact div_ne_zero (neg_ne_zero.mpr hx2) (mul_ne_zero (mul_ne_zero hp0 hq20) hx0)
  have hden : 1 - q ^ (-4 : ℤ) * (p⁻¹ * (q ^ 2 * x⁻¹)) ≠ 0 := by rwa [hq4]
  have hg := qPochG_inv_shift_eq_mul (t := q ^ 2 * x⁻¹) hp0 hc hden
  rw [hq4, hden_eq, show p⁻¹ * (q ^ 2 * x⁻¹) = q ^ 2 * (p⁻¹ * x⁻¹) by ring] at hg
  rw [hg, show (q ^ (2 : ℤ) : ℂ) = q ^ 2 by norm_cast]
  field_simp [hp0, hq20, hx0, hx1, hx2]
  ring

private theorem prod_gt_split_at {r : ℕ} (f : Fin r → Fin r → ℂ) (l : Fin r) :
    (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (· < a), f a b) =
      (∏ b ∈ Finset.univ.filter (· < l), f l b) *
      (∏ a ∈ Finset.univ.filter (l < ·), f a l) *
      (∏ a ∈ Finset.univ.erase l, ∏ b ∈ (Finset.univ.filter (· < a)).erase l, f a b) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ ∏ b ∈ Finset.univ.filter (· < a), f a b)
    (Finset.mem_univ l)]
  have hinner : ∀ a ∈ Finset.univ.erase l,
      (∏ b ∈ Finset.univ.filter (· < a), f a b) =
        (if l < a then f a l else 1) *
          ∏ b ∈ (Finset.univ.filter (· < a)).erase l, f a b := fun a _ ↦ by
    by_cases hla : l < a
    · simp only [hla, ↓reduceIte]; exact (Finset.mul_prod_erase _ _ (by simp [hla])).symm
    · simp only [hla, ↓reduceIte, one_mul]; rw [Finset.erase_eq_of_notMem (by simp [hla])]
  rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib, ← mul_assoc]
  congr 1; congr 1; rw [← Finset.prod_filter]
  refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
  ext a; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_gt h, h⟩⟩

private theorem prod_erase_eq_prod_lt_mul_prod_gt {r : ℕ} (g : Fin r → ℂ) (l : Fin r) :
    ∏ j ∈ Finset.univ.erase l, g j =
      (∏ j ∈ Finset.univ.filter (l < ·), g j) * (∏ j ∈ Finset.univ.filter (· < l), g j) := by
  rw [← Finset.prod_union (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ lt_asymm h1 h2)]
  refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
  ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
    Finset.mem_filter, true_and]
  exact ⟨fun h ↦ lt_or_gt_of_ne h.symm, fun h ↦ h.elim ne_of_gt ne_of_lt⟩

/-- Cleared-denominator `t`-shift identity `F(p t_l; z) = \Phi_l(t; z) * F(t; z)` on
`masterDomain` (Sec. 6.1, Lemma L2032--2048). -/
theorem laurentMasterFun_shift_t_mul {p q κ : ℂ} {k n r : ℕ}
    {Λ : Fin n → ℤ} {κHat : Fin r → ℕ} {Λ' : Fin n → ℕ} {t : Fin r → ℂ} {z : Fin n → ℂ}
    (hp : IsPrimitiveRoot p k) (hk : 0 < k) (hqk : q ^ k = 1)
    (hκHat : ∀ a : Fin r,
      p ^ κHat a = κ * q ^ (4 * (a.1 : ℤ) + 2 - 2 * (r : ℤ) - ∑ m : Fin n, Λ m))
    (htz : (t, z) ∈ masterDomain q (fun m ↦ q ^ Λ m) p) (l : Fin r) :
    laurentMasterFun p k q Λ κHat Λ' (mulShift t l p) z =
      masterPhi q (fun m ↦ q ^ Λ m) κ p l t z * laurentMasterFun p k q Λ κHat Λ' t z := by
  have hq0 : q ≠ 0 := ne_zero_of_pow_eq_one hk hqk
  rcases htz with ⟨ht, _, htzDom, httDom⟩
  have hA : (∏ i : Fin r, (mulShift t l p i) ^ κHat i) =
      p ^ κHat l * ∏ i : Fin r, (t i) ^ κHat i := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (mulShift t l p i) ^ κHat i)
        (Finset.mem_univ l),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ (t i) ^ κHat i) (Finset.mem_univ l),
      mulShift_same, mul_pow, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun i hi ↦ by rw [mulShift_ne t (Finset.mem_erase.mp hi).1]
  have hB : (∏ m : Fin n, ∏ i : Fin r,
        qPochG p (q ^ (-Λ m) * (mulShift t l p i / z m)) (cBar p k (q ^ (2 * Λ m)))) =
      (∏ m : Fin n, q ^ Λ m * ((1 - q ^ Λ m * (t l / z m)) / (q ^ Λ m - p * (t l / z m)))) *
        (∏ m : Fin n, ∏ i : Fin r,
          qPochG p (q ^ (-Λ m) * (t i / z m)) (cBar p k (q ^ (2 * Λ m)))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ
        (fun i ↦ qPochG p (q ^ (-Λ m) * (mulShift t l p i / z m)) (cBar p k (q ^ (2 * Λ m))))
        (Finset.mem_univ l),
      ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ qPochG p (q ^ (-Λ m) * (t i / z m)) (cBar p k (q ^ (2 * Λ m))))
        (Finset.mem_univ l),
      Finset.prod_congr rfl (fun i hi ↦ by rw [mulShift_ne t (Finset.mem_erase.mp hi).1]),
      mulShift_same, ← mul_assoc]
    congr 1
    have hden0 : q ^ Λ m - p * (t l / z m) ≠ 0 := by simpa using (htzDom l m 1).2
    have hmulq : q ^ Λ m * q ^ (-Λ m) = 1 := by rw [← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
    have h2 : q ^ Λ m * (1 - p * (q ^ (-Λ m) * (t l / z m))) = q ^ Λ m - p * (t l / z m) := by
      linear_combination -p * (t l / z m) * hmulq
    have hden1 : 1 - p * (q ^ (-Λ m) * (t l / z m)) ≠ 0 := fun h0 ↦
      hden0 (by rw [← h2, h0, mul_zero])
    have hc : q ^ (2 * Λ m) = p ^ (cBar p k (q ^ (2 * Λ m)) + 1) :=
      (pow_cBar_succ hp hk (zpow_pow_eq_one hqk (2 * Λ m))).symm
    have hg := qPochG_shift_eq_mul (t := q ^ (-Λ m) * (t l / z m)) hc hden1
    rw [show q ^ (-Λ m) * (p * t l / z m) = p * (q ^ (-Λ m) * (t l / z m)) by ring, hg]
    congr 1
    rw [show q ^ (2 * Λ m) * (q ^ (-Λ m) * (t l / z m)) = q ^ Λ m * (t l / z m) by
      rw [← mul_assoc, ← zpow_add₀ hq0, show 2 * Λ m + -Λ m = Λ m by ring], ← h2]
    field_simp [hden1, zpow_ne_zero (Λ m) hq0]
  let H : ℂ → ℂ := fun u ↦ (1 - u) * qPochG p (q ^ 2 * u) (cBar p k (q ^ (-4 : ℤ)))
  let Φpair : Fin r → ℂ := fun j ↦
    ((1 - p * (t l / t j)) * (q ^ 2 - t l / t j)) /
      ((1 - t l / t j) * (1 - p * q ^ 2 * (t l / t j)))
  let bCard : ℕ := (Finset.univ.filter (l < ·)).card
  have hcard_lt : (Finset.univ.filter (· < l)).card = l.1 := by
    rw [← Finset.card_range l.1]
    refine Finset.card_bij (fun (b : Fin r) _ ↦ b.1)
      (fun b hb ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hb).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ⟨⟨a, lt_trans (Finset.mem_range.mp ha) l.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
  have hcard_gt : (bCard : ℤ) = (r : ℤ) - 1 - (l.1 : ℤ) := by
    have hunion :
        Finset.univ.filter (l < ·) ∪ Finset.univ.filter (· < l) = Finset.univ.erase l := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ lt_or_gt_of_ne h.symm⟩
    have hdisj : Disjoint (Finset.univ.filter (l < ·)) (Finset.univ.filter (· < l)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin,
      hcard_lt] at hsum
    have hr : 0 < r := Nat.zero_lt_of_lt l.2
    change r - 1 = bCard + l.1 at hsum
    omega
  have hC : (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (· < a),
        H (mulShift t l p a / mulShift t l p b)) =
      (q ^ ((-2 : ℤ) * (l.1 : ℤ)) * q ^ ((2 : ℤ) * (bCard : ℤ))) *
        (∏ j ∈ Finset.univ.erase l, Φpair j) *
        (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (· < a), H (t a / t b)) := by
    rw [prod_gt_split_at (fun a b ↦ H (mulShift t l p a / mulShift t l p b)) l,
      prod_gt_split_at (fun a b ↦ H (t a / t b)) l, prod_erase_eq_prod_lt_mul_prod_gt Φpair l]
    have hlt : (∏ b ∈ Finset.univ.filter (· < l), H (mulShift t l p l / mulShift t l p b)) =
        q ^ ((-2 : ℤ) * (l.1 : ℤ)) * (∏ b ∈ Finset.univ.filter (· < l), Φpair b) *
          (∏ b ∈ Finset.univ.filter (· < l), H (t l / t b)) := by
      have hterm : ∀ b ∈ Finset.univ.filter (· < l),
          H (mulShift t l p l / mulShift t l p b) = (q ^ (-2 : ℤ) * Φpair b) * H (t l / t b) := by
        intro b hb
        have hbl : b < l := (Finset.mem_filter.mp hb).2
        rw [mulShift_same, mulShift_ne t hbl.ne, mul_div_assoc]
        exact master_pair_shift_mul hp hk hqk (by simpa using (httDom l b hbl.ne' 0).1)
          (by simpa [zpow_one, mul_assoc, mul_left_comm] using (httDom l b hbl.ne' 1).2.2)
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, hcard_lt, ← zpow_natCast (q ^ (-2 : ℤ)) l.1, ← zpow_mul]
    have hgt : (∏ a ∈ Finset.univ.filter (l < ·), H (mulShift t l p a / mulShift t l p l)) =
        q ^ ((2 : ℤ) * (bCard : ℤ)) * (∏ a ∈ Finset.univ.filter (l < ·), Φpair a) *
          (∏ a ∈ Finset.univ.filter (l < ·), H (t a / t l)) := by
      have hterm : ∀ a ∈ Finset.univ.filter (l < ·),
          H (mulShift t l p a / mulShift t l p l) = (q ^ (2 : ℤ) * Φpair a) * H (t a / t l) := by
        intro a ha
        have hla : l < a := (Finset.mem_filter.mp ha).2
        rw [mulShift_same, mulShift_ne t hla.ne',
          show t a / (p * t l) = p⁻¹ * (t l / t a)⁻¹ by
            rw [inv_div, div_mul_eq_div_div_swap, div_eq_inv_mul],
          show t a / t l = (t l / t a)⁻¹ from (inv_div (t l) (t a)).symm]
        exact master_pair_shift_div hp hk hqk (div_ne_zero (ht l) (ht a))
          (by simpa using (httDom l a hla.ne 0).1)
          (by simpa [zpow_one, mul_assoc, mul_left_comm] using (httDom l a hla.ne 1).2.2)
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, show (Finset.univ.filter (l < ·)).card = bCard from rfl,
        ← zpow_natCast (q ^ (2 : ℤ)) bCard, ← zpow_mul]
    have hrest : (∏ a ∈ Finset.univ.erase l, ∏ b ∈ (Finset.univ.filter (· < a)).erase l,
          H (mulShift t l p a / mulShift t l p b)) =
        ∏ a ∈ Finset.univ.erase l, ∏ b ∈ (Finset.univ.filter (· < a)).erase l, H (t a / t b) :=
      Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun b hb ↦ by
        rw [mulShift_ne t (Finset.mem_erase.mp ha).1, mulShift_ne t (Finset.mem_erase.mp hb).1]
    rw [hlt, hgt, hrest]; ring
  have hprodq : (∏ m : Fin n, q ^ Λ m) = q ^ (∑ m : Fin n, Λ m) := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hq0, ih]
  have hcancel : q ^ (4 * (l.1 : ℤ) + 2 - 2 * (r : ℤ) - ∑ m : Fin n, Λ m) *
      (∏ m : Fin n, q ^ Λ m) *
      (q ^ ((-2 : ℤ) * (l.1 : ℤ)) * q ^ ((2 : ℤ) * (bCard : ℤ))) = 1 := by
    rw [hprodq, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    have hexp : (4 * (l.1 : ℤ) + 2 - 2 * (r : ℤ) - ∑ m : Fin n, Λ m) + (∑ m : Fin n, Λ m) +
        ((-2 : ℤ) * (l.1 : ℤ) + (2 : ℤ) * (bCard : ℤ)) = 0 := by
      rw [hcard_gt]; ring
    rw [hexp, zpow_zero]
  rw [laurentMasterFun_def, laurentMasterFun_def, masterPhi_def, hA, hB,
    Finset.prod_mul_distrib, hκHat l]
  change (κ * q ^ (4 * (l.1 : ℤ) + 2 - 2 * (r : ℤ) - ∑ m : Fin n, Λ m) *
        ∏ i : Fin r, t i ^ κHat i) * (∏ m : Fin n, z m ^ Λ' m) *
      ((∏ m : Fin n, q ^ Λ m) *
        (∏ m : Fin n, (1 - q ^ Λ m * (t l / z m)) / (q ^ Λ m - p * (t l / z m))) *
        ∏ m : Fin n, ∏ i : Fin r,
          qPochG p (q ^ (-Λ m) * (t i / z m)) (cBar p k (q ^ (2 * Λ m)))) *
      (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (· < a),
        H (mulShift t l p a / mulShift t l p b)) = _
  rw [hC]
  set PT := ∏ i : Fin r, t i ^ κHat i; set PZ := ∏ m : Fin n, z m ^ Λ' m
  set PG := ∏ m : Fin n, ∏ i : Fin r,
    qPochG p (q ^ (-Λ m) * (t i / z m)) (cBar p k (q ^ (2 * Λ m)))
  set PH := ∏ a : Fin r, ∏ b ∈ Finset.univ.filter (· < a), H (t a / t b)
  set ΦZ := ∏ m : Fin n, (1 - q ^ Λ m * (t l / z m)) / (q ^ Λ m - p * (t l / z m))
  set ΦP := ∏ j ∈ Finset.univ.erase l, Φpair j
  set PQ := q ^ (4 * (l.1 : ℤ) + 2 - 2 * (r : ℤ) - ∑ m : Fin n, Λ m)
  set PQL := q ^ ((-2 : ℤ) * (l.1 : ℤ)) * q ^ ((2 : ℤ) * (bCard : ℤ))
  calc (κ * PQ * PT) * PZ * ((∏ m : Fin n, q ^ Λ m) * ΦZ * PG) * (PQL * ΦP * PH)
      = (PQ * (∏ m : Fin n, q ^ Λ m) * PQL) * (κ * ΦZ * ΦP * (PT * PZ * PG * PH)) := by ring
    _ = κ * ΦZ * ΦP * (PT * PZ * PG * PH) := by rw [hcancel, one_mul]

/-- Ratio `t`-shift identity `F(p t_l; z) / F(t; z) = \Phi_l(t; z)` (Sec. 6.1, eq. L2043--2046). -/
theorem laurentMasterFun_shift_t {p q κ : ℂ} {k n r : ℕ}
    {Λ : Fin n → ℤ} {κHat : Fin r → ℕ} {Λ' : Fin n → ℕ} {t : Fin r → ℂ} {z : Fin n → ℂ}
    (hp : IsPrimitiveRoot p k) (hk : 0 < k) (hqk : q ^ k = 1)
    (hκHat : ∀ a : Fin r,
      p ^ κHat a = κ * q ^ (4 * (a.1 : ℤ) + 2 - 2 * (r : ℤ) - ∑ m : Fin n, Λ m))
    (htz : (t, z) ∈ masterDomain q (fun m ↦ q ^ Λ m) p) (l : Fin r)
    (hF : laurentMasterFun p k q Λ κHat Λ' t z ≠ 0) :
    laurentMasterFun p k q Λ κHat Λ' (mulShift t l p) z /
      laurentMasterFun p k q Λ κHat Λ' t z = masterPhi q (fun m ↦ q ^ Λ m) κ p l t z :=
  div_eq_of_eq_mul hF (laurentMasterFun_shift_t_mul hp hk hqk hκHat htz l)

/-- Cleared-denominator `z`-shift identity `F(t; p z_m) = \Psi_m(t; z) * F(t; z)` on
`masterDomain` (Sec. 6.1, Lemma L2032--2048). -/
theorem laurentMasterFun_shift_z_mul {p q : ℂ} {k n r : ℕ}
    {Λ : Fin n → ℤ} {κHat : Fin r → ℕ} {Λ' : Fin n → ℕ} {t : Fin r → ℂ} {z : Fin n → ℂ}
    (hp : IsPrimitiveRoot p k) (hk : 0 < k) (hqk : q ^ k = 1)
    (hΛ' : ∀ i : Fin n, p ^ Λ' i = q ^ ((r : ℤ) * Λ i))
    (htz : (t, z) ∈ masterDomain q (fun i ↦ q ^ Λ i) p) (m : Fin n) :
    laurentMasterFun p k q Λ κHat Λ' t (mulShift z m p) =
      masterPsi (fun i ↦ q ^ Λ i) p m t z * laurentMasterFun p k q Λ κHat Λ' t z := by
  have hp0 : p ≠ 0 := hp.ne_zero hk.ne'
  have hq0 : q ≠ 0 := ne_zero_of_pow_eq_one hk hqk
  rcases htz with ⟨_, hz, htzDom, _⟩
  have hzm : z m ≠ 0 := hz m
  have hZ : (∏ i : Fin n, (mulShift z m p i) ^ Λ' i) = p ^ Λ' m * ∏ i : Fin n, (z i) ^ Λ' i := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (mulShift z m p i) ^ Λ' i) (Finset.mem_univ m),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ (z i) ^ Λ' i) (Finset.mem_univ m),
      mulShift_same, mul_pow, mul_assoc]
    congr 2; exact Finset.prod_congr rfl fun i hi ↦ by rw [mulShift_ne z (Finset.mem_erase.mp hi).1]
  have hG : (∏ i : Fin n, ∏ l : Fin r,
        qPochG p (q ^ (-Λ i) * (t l / mulShift z m p i)) (cBar p k (q ^ (2 * Λ i)))) =
      (∏ l : Fin r, (1 - q ^ (-Λ m) * (t l / z m)) / (1 - q ^ Λ m * t l / (p * z m))) *
        (∏ i : Fin n, ∏ l : Fin r,
          qPochG p (q ^ (-Λ i) * (t l / z i)) (cBar p k (q ^ (2 * Λ i)))) := by
    rw [← Finset.mul_prod_erase Finset.univ
        (fun i ↦ ∏ l : Fin r,
          qPochG p (q ^ (-Λ i) * (t l / mulShift z m p i)) (cBar p k (q ^ (2 * Λ i))))
        (Finset.mem_univ m),
      ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ ∏ l : Fin r, qPochG p (q ^ (-Λ i) * (t l / z i)) (cBar p k (q ^ (2 * Λ i))))
        (Finset.mem_univ m),
      Finset.prod_congr rfl (fun i hi ↦ Finset.prod_congr rfl fun l _ ↦ by
        rw [mulShift_ne z (Finset.mem_erase.mp hi).1]),
      mulShift_same, ← mul_assoc]
    congr 1; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hc : q ^ (2 * Λ m) = p ^ (cBar p k (q ^ (2 * Λ m)) + 1) :=
      (pow_cBar_succ hp hk (zpow_pow_eq_one hqk (2 * Λ m))).symm
    have hsimp : q ^ (2 * Λ m) * (p⁻¹ * (q ^ (-Λ m) * (t l / z m))) =
        q ^ Λ m * t l / (p * z m) := by
      have h1 : q ^ (2 * Λ m) * q ^ (-Λ m) = q ^ Λ m := by
        rw [← zpow_add₀ hq0, show 2 * Λ m + -Λ m = Λ m by ring]
      calc q ^ (2 * Λ m) * (p⁻¹ * (q ^ (-Λ m) * (t l / z m)))
          = (q ^ (2 * Λ m) * q ^ (-Λ m)) * (p⁻¹ * (t l / z m)) := by ring
        _ = q ^ Λ m * t l / (p * z m) := by rw [h1]; field_simp [hp0, hzm]
    have hden : 1 - q ^ (2 * Λ m) * (p⁻¹ * (q ^ (-Λ m) * (t l / z m))) ≠ 0 := by
      rw [hsimp]; have h := (htzDom l m (-1)).1; rw [zpow_neg_one] at h
      convert h using 1; field_simp [hp0, hzm]
    have hg := qPochG_inv_shift_eq_mul (t := q ^ (-Λ m) * (t l / z m)) hp0 hc hden
    rw [hsimp] at hg
    rw [show q ^ (-Λ m) * (t l / (p * z m)) = p⁻¹ * (q ^ (-Λ m) * (t l / z m)) by
      field_simp [hp0, hzm], hg]
  have hcombine : p ^ Λ' m *
        (∏ l : Fin r, (1 - q ^ (-Λ m) * (t l / z m)) / (1 - q ^ Λ m * t l / (p * z m))) =
      masterPsi (fun i ↦ q ^ Λ i) p m t z := by
    rw [hΛ' m, masterPsi_def,
      show q ^ ((r : ℤ) * Λ m) = ∏ _l : Fin r, q ^ Λ m by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← zpow_natCast, ← zpow_mul,
          mul_comm],
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [mul_div_assoc']; congr 1
    rw [mul_sub, mul_one, ← mul_assoc, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero, one_mul]
  rw [laurentMasterFun_def, laurentMasterFun_def, hZ, hG]
  set PT := ∏ l : Fin r, t l ^ κHat l; set PZ := ∏ i : Fin n, z i ^ Λ' i
  set PG := ∏ i : Fin n, ∏ l : Fin r,
    qPochG p (q ^ (-Λ i) * (t l / z i)) (cBar p k (q ^ (2 * Λ i)))
  set PH := ∏ l : Fin r, ∏ i ∈ Finset.univ.filter (· < l),
    (1 - t l / t i) * qPochG p (q ^ 2 * (t l / t i)) (cBar p k (q ^ (-4 : ℤ)))
  set R := ∏ l : Fin r, (1 - q ^ (-Λ m) * (t l / z m)) / (1 - q ^ Λ m * t l / (p * z m))
  calc PT * (p ^ Λ' m * PZ) * (R * PG) * PH = (p ^ Λ' m * R) * (PT * PZ * PG * PH) := by ring
    _ = masterPsi (fun i ↦ q ^ Λ i) p m t z * (PT * PZ * PG * PH) := by rw [hcombine]

/-- Ratio `z`-shift identity `F(t; p z_m) / F(t; z) = \Psi_m(t; z)` (Sec. 6.1, eq. L2043--2046). -/
theorem laurentMasterFun_shift_z {p q : ℂ} {k n r : ℕ}
    {Λ : Fin n → ℤ} {κHat : Fin r → ℕ} {Λ' : Fin n → ℕ} {t : Fin r → ℂ} {z : Fin n → ℂ}
    (hp : IsPrimitiveRoot p k) (hk : 0 < k) (hqk : q ^ k = 1)
    (hΛ' : ∀ i : Fin n, p ^ Λ' i = q ^ ((r : ℤ) * Λ i))
    (htz : (t, z) ∈ masterDomain q (fun i ↦ q ^ Λ i) p) (m : Fin n)
    (hF : laurentMasterFun p k q Λ κHat Λ' t z ≠ 0) :
    laurentMasterFun p k q Λ κHat Λ' t (mulShift z m p) /
      laurentMasterFun p k q Λ κHat Λ' t z = masterPsi (fun i ↦ q ^ Λ i) p m t z :=
  div_eq_of_eq_mul hF (laurentMasterFun_shift_z_mul hp hk hqk hΛ' htz m)

end MasterShiftLemma

/-! ### Part 4: Laurent-Polynomiality of `F(t; z) • W(t; z)` and Coefficient Extraction -/

section WeightMasterPolyAndCoeffs

/-- Laurent polynomial representing `weightSiteFactor μ i (t j) z`. -/
noncomputable def weightSiteFactorPoly {n r : ℕ} (μ : Fin n → ℂ) (i : Fin n) (j : Fin r) :
    AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ)) :=
  (laurentT j 1 * laurentZ i (-1)) *
    (∏ i' ∈ Finset.univ.filter (· < i),
      (1 - laurentConst (μ i') * (laurentT j 1 * laurentZ i' (-1)))) *
    (∏ i'' ∈ Finset.univ.filter (i < ·),
      (laurentConst (μ i'') - laurentT j 1 * laurentZ i'' (-1)))

theorem weightSiteFactorPoly_def {n r : ℕ} (μ : Fin n → ℂ) (i : Fin n) (j : Fin r) :
    weightSiteFactorPoly μ i j =
      (laurentT j 1 * laurentZ i (-1)) *
        (∏ i' ∈ Finset.univ.filter (· < i),
          (1 - laurentConst (μ i') * (laurentT j 1 * laurentZ i' (-1)))) *
        (∏ i'' ∈ Finset.univ.filter (i < ·),
          (laurentConst (μ i'') - laurentT j 1 * laurentZ i'' (-1))) := by rfl

theorem evalLaurentTZ_weightSiteFactorPoly {n r : ℕ} (μ : Fin n → ℂ) (i : Fin n) (j : Fin r)
    {t : Fin r → ℂ} {z : Fin n → ℂ} (ht : ∀ l, t l ≠ 0) (hz : ∀ m, z m ≠ 0) :
    evalLaurentTZ ht hz (weightSiteFactorPoly μ i j) = weightSiteFactor μ i (t j) z := by
  simp [weightSiteFactorPoly, weightSiteFactor_def, map_mul, map_prod, map_sub, div_eq_mul_inv]

/-- Explicit denominator-free Laurent polynomial representing `F(t; z) * W_{idx}(t; z)` in
`AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ))` (Sec. 6.2, L2056--2061). -/
noncomputable def weightMasterPoly (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) (idx : WeightIdx n r) :
    AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ)) :=
  laurentMasterPolyCore p k q Λ κHat Λ' *
    laurentConst (∏ i : Fin n, q ^ (idx.1 i * (idx.1 i - 1))) *
    ∑ f : WeightAssign idx,
      (∏ j : Fin r, weightSiteFactorPoly (fun m ↦ q ^ Λ m) (f.1 j) j) *
        ∏ l : Fin r, ∏ i ∈ Finset.univ.filter (· < l),
          if f.1 l < f.1 i then 1 - laurentConst (q ^ 2) * (laurentT l 1 * laurentT i (-1))
          else if f.1 i < f.1 l then laurentConst (q ^ 2) - laurentT l 1 * laurentT i (-1)
          else 1 - laurentT l 1 * laurentT i (-1)

theorem weightMasterPoly_def (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) (idx : WeightIdx n r) :
    weightMasterPoly p k q Λ κHat Λ' idx =
      laurentMasterPolyCore p k q Λ κHat Λ' *
        laurentConst (∏ i : Fin n, q ^ (idx.1 i * (idx.1 i - 1))) *
        ∑ f : WeightAssign idx,
          (∏ j : Fin r, weightSiteFactorPoly (fun m ↦ q ^ Λ m) (f.1 j) j) *
            ∏ l : Fin r, ∏ i ∈ Finset.univ.filter (· < l),
              if f.1 l < f.1 i then 1 - laurentConst (q ^ 2) * (laurentT l 1 * laurentT i (-1))
              else if f.1 i < f.1 l then laurentConst (q ^ 2) - laurentT l 1 * laurentT i (-1)
              else 1 - laurentT l 1 * laurentT i (-1) := by rfl

private theorem prod_assign_lt_eq_unordered {n r : ℕ} (f : Fin r → Fin n) (G : Fin r → Fin r → ℂ) :
    (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ f a < f b), G a b) =
      ∏ l : Fin r, ∏ i ∈ Finset.univ.filter (· < l),
        if f l < f i then G l i else if f i < f l then G i l else 1 := by
  have h1 : ∀ a : Fin r, (∏ b ∈ Finset.univ.filter (fun b ↦ f a < f b), G a b) =
      (∏ b ∈ Finset.univ.filter (fun b ↦ b < a ∧ f a < f b), G a b) *
      (∏ b ∈ Finset.univ.filter (fun b ↦ a < b ∧ f a < f b), G a b) := fun a ↦ by
    rw [← Finset.prod_union (Finset.disjoint_filter.mpr fun b _ h1 h2 ↦ lt_asymm h1.1 h2.1)]
    refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun hfab ↦ (lt_or_gt_of_ne (fun h ↦ by subst h; exact lt_irrefl _ hfab)).imp
      (⟨·, hfab⟩) (⟨·, hfab⟩), fun h ↦ h.elim And.right And.right⟩
  simp_rw [h1, Finset.prod_mul_distrib]
  have hswap : (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b ∧ f a < f b), G a b) =
      ∏ l : Fin r, ∏ i ∈ Finset.univ.filter (fun i ↦ i < l ∧ f i < f l), G i l := by
    simp_rw [Finset.prod_filter]; rw [Finset.prod_comm]
  rw [hswap, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  simp_rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hil : i < l
  · by_cases h1 : f l < f i
    · simp [hil, h1, not_lt.mpr (le_of_lt h1)]
    · by_cases h2 : f i < f l <;> simp [hil, h1, h2]
  · simp [hil]

private theorem vandermonde_mul_weightPair (q : ℂ) {n r : ℕ} (f : Fin r → Fin n)
    {t : Fin r → ℂ} (ht : ∀ l, t l ≠ 0) (hinj : Function.Injective t) :
    (∏ l : Fin r, ∏ i ∈ Finset.univ.filter (· < l), (1 - t l / t i)) *
        (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ f a < f b),
          (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b)) =
      ∏ l : Fin r, ∏ i ∈ Finset.univ.filter (· < l),
        if f l < f i then 1 - q ^ 2 * (t l / t i)
        else if f i < f l then q ^ 2 - t l / t i else 1 - t l / t i := by
  conv_lhs => arg 2; rw [prod_assign_lt_eq_unordered]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have htli : t l ≠ t i := hinj.ne (Finset.mem_filter.mp hi).2.ne'
  have htl0 : t l ≠ 0 := ht l; have hti0 : t i ≠ 0 := ht i
  have h1li : 1 - t l / t i ≠ 0 := fun h0 ↦ htli ((div_eq_one_iff_eq hti0).mp
    (eq_of_sub_eq_zero h0).symm)
  have h1il : 1 - t i / t l ≠ 0 := fun h0 ↦ htli ((div_eq_one_iff_eq htl0).mp
    (eq_of_sub_eq_zero h0).symm).symm
  split_ifs with h1 h2
  · exact mul_div_cancel₀ _ h1li
  · field_simp [htl0, hti0, h1il]; ring
  · rw [mul_one]

/-- Evaluating `weightMasterPoly` at nonzero injective `t` and nonzero `z` gives
`laurentMasterFun ... t z * weightCoeffPart ... idx t z` (Sec. 6.2, L2056--2061). -/
theorem evalLaurentTZ_weightMasterPoly (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) (idx : WeightIdx n r) {t : Fin r → ℂ} {z : Fin n → ℂ}
    (ht : ∀ l, t l ≠ 0) (hinj : Function.Injective t) (hz : ∀ m, z m ≠ 0) :
    evalLaurentTZ ht hz (weightMasterPoly p k q Λ κHat Λ' idx) =
      laurentMasterFun p k q Λ κHat Λ' t z * weightCoeffPart q (fun m ↦ q ^ Λ m) idx t z := by
  rw [← evalLaurentTZ_laurentMasterPoly p k q Λ κHat Λ' ht hz, laurentMasterPoly_def,
    map_mul, weightMasterPoly_def, weightCoeffPart_def, map_mul, map_mul,
    evalLaurentTZ_laurentConst, map_sum]
  set C := evalLaurentTZ ht hz (laurentMasterPolyCore p k q Λ κHat Λ')
  set V := evalLaurentTZ ht hz
    (∏ l : Fin r, ∏ i ∈ Finset.univ.filter (· < l), (1 - laurentT l 1 * laurentT i (-1)))
  set Q := ∏ i : Fin n, q ^ (idx.1 i * (idx.1 i - 1))
  have hV : V = ∏ l : Fin r, ∏ i ∈ Finset.univ.filter (· < l), (1 - t l / t i) := by
    simp [V, map_prod, map_sub, div_eq_mul_inv]
  have hpull : C * V * (Q * ∑ f : WeightAssign idx,
        (∏ j : Fin r, weightSiteFactor (fun m ↦ q ^ Λ m) (f.1 j) (t j) z) *
          ∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ f.1 a < f.1 b),
            (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b)) =
      C * Q * ∑ f : WeightAssign idx,
        (∏ j : Fin r, weightSiteFactor (fun m ↦ q ^ Λ m) (f.1 j) (t j) z) *
          (V * ∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ f.1 a < f.1 b),
            (1 - q ^ 2 * (t a / t b)) / (1 - t a / t b)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ ↦ by ring
  rw [hpull]; congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [map_mul, map_prod, Finset.prod_congr rfl (fun j _ ↦
    evalLaurentTZ_weightSiteFactorPoly (fun m ↦ q ^ Λ m) (f.1 j) j ht hz)]
  congr 1; rw [hV, vandermonde_mul_weightPair q f.1 ht hinj, map_prod]
  refine Finset.prod_congr rfl fun l _ ↦ ?_; rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; split_ifs <;> simp [div_eq_mul_inv]

/-- Coefficient of `t ^ i` in `P : AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ))` as an element
of `AddMonoidAlgebra ℂ (Fin n → ℤ)`. -/
noncomputable def laurentCoeffT {r n : ℕ}
    (P : AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ))) (i : Fin r → ℤ) :
    AddMonoidAlgebra ℂ (Fin n → ℤ) :=
  ∑ e ∈ P.coeff.support.filter (fun e ↦ e.1 = i), AddMonoidAlgebra.single e.2 (P.coeff e)

theorem laurentCoeffT_def {r n : ℕ}
    (P : AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ))) (i : Fin r → ℤ) :
    laurentCoeffT P i =
      ∑ e ∈ P.coeff.support.filter (fun e ↦ e.1 = i), AddMonoidAlgebra.single e.2 (P.coeff e) := by
  rfl

theorem laurentCoeffT_coeff {r n : ℕ}
    (P : AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ))) (i : Fin r → ℤ) (j : Fin n → ℤ) :
    (laurentCoeffT P i).coeff j = P.coeff (i, j) := by
  rw [laurentCoeffT_def, show (∑ e ∈ P.coeff.support.filter (fun e ↦ e.1 = i),
      AddMonoidAlgebra.single e.2 (P.coeff e)).coeff =
      ∑ e ∈ P.coeff.support.filter (fun e ↦ e.1 = i),
        (AddMonoidAlgebra.single e.2 (P.coeff e)).coeff from
    map_sum AddMonoidAlgebra.coeffAddEquiv .., Finset.sum_apply']
  by_cases hmem : (i, j) ∈ P.coeff.support
  · rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro e he hne
      have he2 : e.2 ≠ j := fun h2 ↦ hne (Prod.ext (Finset.mem_filter.mp he).2 h2)
      simp [AddMonoidAlgebra.coeff_single, he2]
    · intro hnot; simp [hmem] at hnot
  · rw [Finsupp.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have he2 : e.2 ≠ j := fun h2 ↦ by
      have hpe : e = (i, j) := Prod.ext (Finset.mem_filter.mp he).2 h2
      exact hmem (hpe ▸ (Finset.mem_filter.mp he).1)
    simp [AddMonoidAlgebra.coeff_single, he2]

theorem laurentCoeffT_eq_zero_of_notMem {r n : ℕ}
    (P : AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ))) {i : Fin r → ℤ}
    (hi : i ∉ P.coeff.support.image Prod.fst) : laurentCoeffT P i = 0 := by
  ext j; rw [laurentCoeffT_coeff]
  change P.coeff (i, j) = 0
  by_contra hne
  exact hi (Finset.mem_image.mpr ⟨(i, j), Finsupp.mem_support_iff.mpr hne, rfl⟩)

theorem evalLaurentTZ_eq_sum_laurentCoeffT {r n : ℕ}
    (P : AddMonoidAlgebra ℂ ((Fin r → ℤ) × (Fin n → ℤ)))
    {S : Finset (Fin r → ℤ)} (hS : P.coeff.support.image Prod.fst ⊆ S)
    {t : Fin r → ℂ} {z : Fin n → ℂ} (ht : ∀ l, t l ≠ 0) (hz : ∀ m, z m ≠ 0) :
    evalLaurentTZ ht hz P =
      ∑ i ∈ S, (∏ l : Fin r, t l ^ i l) * evalLaurentZ hz (laurentCoeffT P i) := by
  have hP : P = ∑ e ∈ P.coeff.support, AddMonoidAlgebra.single e (P.coeff e) :=
    (AddMonoidAlgebra.sum_coeff_single P).symm
  conv_lhs => rw [hP]
  rw [map_sum, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := S)
    (fun e he ↦ hS (Finset.mem_image_of_mem Prod.fst he))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [laurentCoeffT_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  simp only [evalLaurentTZ_single, evalLaurentZ_single, (Finset.mem_filter.mp he).2]; ring

/-- The `idx`-th coordinate of `Q_i(z)` as a Laurent polynomial in `z`
(`AddMonoidAlgebra ℂ (Fin n → ℤ)`). -/
noncomputable def laurentSectionCoeffPoly (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) (i : Fin r → ℤ) (idx : WeightIdx n r) :
    AddMonoidAlgebra ℂ (Fin n → ℤ) :=
  laurentCoeffT (weightMasterPoly p k q Λ κHat Λ' idx) i
theorem laurentSectionCoeffPoly_def (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) (i : Fin r → ℤ) (idx : WeightIdx n r) :
    laurentSectionCoeffPoly p k q Λ κHat Λ' i idx =
      laurentCoeffT (weightMasterPoly p k q Λ κHat Λ' idx) i := by rfl

/-- Finite support of `t`-exponents occurring in `F(t; z) • W(t; z)`. -/
noncomputable def laurentSectionSupport (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) : Finset (Fin r → ℤ) :=
  Finset.univ.biUnion fun idx : WeightIdx n r ↦
    (weightMasterPoly p k q Λ κHat Λ' idx).coeff.support.image Prod.fst
theorem laurentSectionSupport_def (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) :
    laurentSectionSupport p k q Λ κHat Λ' =
      Finset.univ.biUnion fun idx : WeightIdx n r ↦
        (weightMasterPoly p k q Λ κHat Λ' idx).coeff.support.image Prod.fst := by rfl

/-- The `WeightSpace`-valued coefficient `Q_{i_1, ..., i_r}(z)` in the Laurent expansion of
`F(t; z) • W(t; z)` (Sec. 6.2, eq. L2058--2061). -/
noncomputable def laurentSectionCoeff (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) (i : Fin r → ℤ) (z : Fin n → ℂ) :
    WeightSpace q (fun m ↦ q ^ Λ m) r :=
  ∑ idx : WeightIdx n r,
    evalLaurentZAdd z (laurentSectionCoeffPoly p k q Λ κHat Λ' i idx) •
      (⟨vermaTensorVec q (fun m ↦ q ^ Λ m) idx.1, vermaTensorVec_mem_weightSpace idx.2⟩ :
        WeightSpace q (fun m ↦ q ^ Λ m) r)

theorem laurentSectionCoeff_def (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) (i : Fin r → ℤ) (z : Fin n → ℂ) :
    laurentSectionCoeff p k q Λ κHat Λ' i z =
      ∑ idx : WeightIdx n r,
        evalLaurentZAdd z (laurentSectionCoeffPoly p k q Λ κHat Λ' i idx) •
          (⟨vermaTensorVec q (fun m ↦ q ^ Λ m) idx.1, vermaTensorVec_mem_weightSpace idx.2⟩ :
            WeightSpace q (fun m ↦ q ^ Λ m) r) := by rfl

theorem weightSpaceBasis_repr_laurentSectionCoeff {p q : ℂ} {k n r : ℕ} {Λ : Fin n → ℤ}
    (hq : q ≠ 0) (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) (i : Fin r → ℤ) {z : Fin n → ℂ}
    (hz : ∀ m, z m ≠ 0) (idx : WeightIdx n r) :
    (weightSpaceBasis hq (fun m ↦ zpow_ne_zero (Λ m) hq) r).repr
        (laurentSectionCoeff p k q Λ κHat Λ' i z) idx =
      evalLaurentZ hz (laurentSectionCoeffPoly p k q Λ κHat Λ' i idx) := by
  have hv : laurentSectionCoeff p k q Λ κHat Λ' i z =
      ∑ j : WeightIdx n r,
        evalLaurentZAdd z (laurentSectionCoeffPoly p k q Λ κHat Λ' i j) •
          weightSpaceBasis hq (fun m ↦ zpow_ne_zero (Λ m) hq) r j :=
    Finset.sum_congr rfl fun j _ ↦ by congr 1; apply Subtype.ext; simp
  rw [hv, map_sum, Finset.sum_apply', Finset.sum_eq_single idx]
  · simp [evalLaurentZAdd_eq_evalLaurentZ hz]
  · intro j _ hji; simp [hji]
  · intro h; exact absurd (Finset.mem_univ idx) h

theorem laurentSectionCoeff_eq_zero_of_notMem (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) {i : Fin r → ℤ}
    (hi : i ∉ laurentSectionSupport p k q Λ κHat Λ') (z : Fin n → ℂ) :
    laurentSectionCoeff p k q Λ κHat Λ' i z = 0 := by
  rw [laurentSectionCoeff_def]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  have hnot : i ∉ (weightMasterPoly p k q Λ κHat Λ' idx).coeff.support.image Prod.fst :=
    fun h ↦ hi (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, h⟩)
  rw [laurentSectionCoeffPoly_def, laurentCoeffT_eq_zero_of_notMem _ hnot, map_zero, zero_smul]

/-- Finite Laurent expansion `F(t; z) • W(t; z) = ∑_i (∏_l t_l^{i_l}) • Q_i(z)`
(Sec. 6.2, eq. L2058--2061). -/
theorem laurentMasterFun_smul_weightVec_eq_sum (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) {t : Fin r → ℂ} {z : Fin n → ℂ}
    (ht : ∀ l, t l ≠ 0) (hinj : Function.Injective t) (hz : ∀ m, z m ≠ 0) :
    laurentMasterFun p k q Λ κHat Λ' t z • weightVec q (fun m ↦ q ^ Λ m) t z =
      ∑ i ∈ laurentSectionSupport p k q Λ κHat Λ',
        (∏ l : Fin r, t l ^ i l) • laurentSectionCoeff p k q Λ κHat Λ' i z := by
  rw [weightVec_def, Finset.smul_sum]; simp_rw [laurentSectionCoeff_def, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [smul_smul, ← evalLaurentTZ_weightMasterPoly p k q Λ κHat Λ' idx ht hinj hz,
    evalLaurentTZ_eq_sum_laurentCoeffT (weightMasterPoly p k q Λ κHat Λ' idx)
      (Finset.subset_biUnion_of_mem
        (fun j : WeightIdx n r ↦ (weightMasterPoly p k q Λ κHat Λ' j).coeff.support.image
          Prod.fst)
        (Finset.mem_univ idx)) ht hz, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, laurentSectionCoeffPoly_def, evalLaurentZAdd_eq_evalLaurentZ hz]

end WeightMasterPolyAndCoeffs

/-! ### Part 5: Root-of-Unity Projection Identity and Laurent Coefficient Uniqueness -/

section RootOfUnityProjection

/-- Periodic sum `J(t; z) = ∑_{j ∈ (Fin k)^r} F(p^{j_1} t_1, ..., p^{j_r} t_r; z) • W(...)`
(Sec. 6.2, eq. L2081--2084). -/
noncomputable def laurentPeriodicSum (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    WeightSpace q (fun m ↦ q ^ Λ m) r :=
  ∑ j : Fin r → Fin k,
    laurentMasterFun p k q Λ κHat Λ' (fun l ↦ p ^ (j l).1 * t l) z •
      weightVec q (fun m ↦ q ^ Λ m) (fun l ↦ p ^ (j l).1 * t l) z
theorem laurentPeriodicSum_def (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) (t : Fin r → ℂ) (z : Fin n → ℂ) :
    laurentPeriodicSum p k q Λ κHat Λ' t z =
      ∑ j : Fin r → Fin k,
        laurentMasterFun p k q Λ κHat Λ' (fun l ↦ p ^ (j l).1 * t l) z •
          weightVec q (fun m ↦ q ^ Λ m) (fun l ↦ p ^ (j l).1 * t l) z := by rfl

/-- Orthogonality of powers of a primitive `k`-th root of unity (eq. L2086--2089). -/
theorem sum_primitiveRoot_zpow {p : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k) (m : ℤ) :
    ∑ j ∈ Finset.range k, p ^ ((j : ℤ) * m) = if (k : ℤ) ∣ m then (k : ℂ) else 0 := by
  have hterm : ∀ j : ℕ, p ^ ((j : ℤ) * m) = (p ^ m) ^ j := fun j ↦ by
    rw [← zpow_natCast (p ^ m) j, ← zpow_mul, mul_comm]
  simp_rw [hterm]
  split_ifs with hdvd
  · simp [(hp.zpow_eq_one_iff_dvd m).mpr hdvd]
  · have hpm : p ^ m ≠ 1 := fun h ↦ hdvd ((hp.zpow_eq_one_iff_dvd m).mp h)
    have hgeom := geom_sum_mul (p ^ m) k
    rw [zpow_pow_eq_one hp.pow_eq_one m, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hpm)

/-- `Fin k`-indexed version of `sum_primitiveRoot_zpow`. -/
theorem sum_fin_primitiveRoot_zpow {p : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k) (m : ℤ) :
    ∑ j : Fin k, p ^ ((j.1 : ℤ) * m) = if (k : ℤ) ∣ m then (k : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ p ^ ((j : ℤ) * m)), sum_primitiveRoot_zpow hp m]

/-- Support of `l : Fin r → ℤ` such that `k • l` lies in `laurentSectionSupport`. -/
noncomputable def laurentDivSupport (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) : Finset (Fin r → ℤ) :=
  ((laurentSectionSupport p k q Λ κHat Λ').filter (fun i ↦ ∀ a : Fin r, (k : ℤ) ∣ i a)).image
    (fun i a ↦ i a / (k : ℤ))
theorem laurentDivSupport_def (p : ℂ) (k : ℕ) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ) :
    laurentDivSupport p k q Λ κHat Λ' =
      ((laurentSectionSupport p k q Λ κHat Λ').filter
        (fun i ↦ ∀ a : Fin r, (k : ℤ) ∣ i a)).image (fun i a ↦ i a / (k : ℤ)) := by rfl

/-- Root-of-unity projection identity (Sec. 6.2, eq. L2091--2095, with exact `k ^ r` factor):
`J(t; z) = k ^ r • ∑_{l ∈ laurentDivSupport} (∏_a t_a^{k l_a}) • Q_{k l}(z)`. -/
theorem laurentPeriodicSum_eq_sum_laurentSectionCoeff {p : ℂ} {k : ℕ} (hp : IsPrimitiveRoot p k)
    (hk : 0 < k) (q : ℂ) {n r : ℕ} (Λ : Fin n → ℤ) (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ)
    {t : Fin r → ℂ} {z : Fin n → ℂ} (ht : ∀ l, t l ≠ 0)
    (hsep : ∀ a b : Fin r, a ≠ b → ∀ c : ℤ, p ^ c * t a ≠ t b) (hz : ∀ m, z m ≠ 0) :
    laurentPeriodicSum p k q Λ κHat Λ' t z =
      ((k : ℂ) ^ r) • ∑ l ∈ laurentDivSupport p k q Λ κHat Λ',
        (∏ a : Fin r, t a ^ ((k : ℤ) * l a)) •
          laurentSectionCoeff p k q Λ κHat Λ' (fun a ↦ (k : ℤ) * l a) z := by
  have hp0 : p ≠ 0 := hp.ne_zero hk.ne'
  have hshift_ne : ∀ j : Fin r → Fin k, ∀ a : Fin r, p ^ (j a).1 * t a ≠ 0 := fun j a ↦
    mul_ne_zero (pow_ne_zero _ hp0) (ht a)
  have hshift_inj : ∀ j : Fin r → Fin k, Function.Injective (fun a ↦ p ^ (j a).1 * t a) := by
    intro j a b hab; by_contra hne
    apply hsep a b hne (((j a).1 : ℤ) - ((j b).1 : ℤ))
    rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast, div_mul_eq_mul_div,
      div_eq_iff (pow_ne_zero _ hp0), mul_comm (t b)]
    exact hab
  rw [laurentPeriodicSum_def]
  simp_rw [fun j : Fin r → Fin k ↦ laurentMasterFun_smul_weightVec_eq_sum p k q Λ κHat Λ'
    (hshift_ne j) (hshift_inj j) hz]
  rw [Finset.sum_comm]
  have hterm : ∀ i ∈ laurentSectionSupport p k q Λ κHat Λ',
      (∑ j : Fin r → Fin k, (∏ a : Fin r, (p ^ (j a).1 * t a) ^ i a) •
        laurentSectionCoeff p k q Λ κHat Λ' i z) =
      if ∀ a : Fin r, (k : ℤ) ∣ i a then
        ((k : ℂ) ^ r * ∏ a : Fin r, t a ^ i a) •
          laurentSectionCoeff p k q Λ κHat Λ' i z
      else 0 := fun i _ ↦ by
    rw [← Finset.sum_smul]
    have hsum : (∑ j : Fin r → Fin k, ∏ a : Fin r, (p ^ (j a).1 * t a) ^ i a) =
        (∏ a : Fin r, ∑ c : Fin k, p ^ ((c.1 : ℤ) * i a)) * (∏ a : Fin r, t a ^ i a) := by
      have hmul : ∀ j : Fin r → Fin k,
          (∏ a : Fin r, (p ^ (j a).1 * t a) ^ i a) =
            (∏ a : Fin r, p ^ (((j a).1 : ℤ) * i a)) * (∏ a : Fin r, t a ^ i a) := fun j ↦ by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ ↦ by rw [mul_zpow, ← zpow_natCast, ← zpow_mul]
      simp_rw [hmul, ← Finset.sum_mul, Fintype.prod_sum]
    rw [hsum]; simp_rw [sum_fin_primitiveRoot_zpow hp]
    split_ifs with hall
    · rw [Finset.prod_congr rfl (fun a _ ↦ show (if (k : ℤ) ∣ i a then (k : ℂ) else 0) = (k : ℂ)
        by simp [hall a]), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · push Not at hall; obtain ⟨a₀, ha₀⟩ := hall
      rw [Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀]), zero_mul, zero_smul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.smul_sum]
  refine Finset.sum_bij (fun i _ ↦ fun a ↦ i a / (k : ℤ))
    (fun i hi ↦ Finset.mem_image_of_mem _ hi) ?_ ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ heq; funext a
    rw [← Int.mul_ediv_cancel' ((Finset.mem_filter.mp hi₁).2 a),
      ← Int.mul_ediv_cancel' ((Finset.mem_filter.mp hi₂).2 a), congrFun heq a]
  · intro l hl; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl; exact ⟨i, hi, rfl⟩
  · intro i hi
    have heq : ∀ a : Fin r, (k : ℤ) * (i a / (k : ℤ)) = i a :=
      fun a ↦ Int.mul_ediv_cancel' ((Finset.mem_filter.mp hi).2 a)
    simp_rw [smul_smul, heq]

end RootOfUnityProjection

end

end Papers.arxiv_2609_17742
