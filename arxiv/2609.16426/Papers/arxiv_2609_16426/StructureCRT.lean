module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Słomian, "Sharp bounds in
   Ionescu--Wainger multiplier theorem for canonical fractions", arXiv:2609.16426,
   https://arxiv.org/abs/2609.16426. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_2609_16426.Defs
public import Papers.arxiv_2609_16426.ZModOperators

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.PrimeCounting

/-!
# CRT Tensor Factorization and Prime-Block Asymptotics for $P_N^{(Q)}$

Formalizes Section 4 (`sec:structure`) and the convolution kernel of Section 2 (`eq:kernel
operator`) of Wojciech Słomian, *Sharp bounds in Ionescu--Wainger multiplier theorem for
canonical fractions* (`arXiv:2609.16426`).

## Main declarations

- `projCanonicalZModLM_pred_eq_sub`, `zmodLpOpNorm_projPrimitive_sub_one_le_projCanonical`:
  $P_{Q-1}^{(Q)} = I - D_Q$ and its operator norm lower bound.
- `projPrimitiveZMod_zmodChar`, `primitiveKernel`, `projPrimitiveZMod_eq_conv_primitiveKernel`:
  Character eigenvalues and convolution kernel $h_Q$ of $D_Q$.
- `crtTensorProd`, `zmodLpNorm_crtTensorProd`, `projPrimitiveZMod_crtTensorProd`,
  `prod_subAvgZModOpNorm_le_projPrimitive`: CRT factorization $D_Q = \bigotimes_i (I - E_{q_i})$.
- `shiftedPrimeSeq`, `primeBlockProd`, `primeBlockCutoff`,
  `pow_sub_one_le_projCanonical_primeBlock`, `log_primeBlockProd_eq_theta_sub`,
  `log_primeBlockProd_isTheta`, `blockCount_isTheta_log_div_log_log`,
  `exists_exp_rate_le_pow_sub_one`: Consecutive prime blocks and Chebyshev asymptotics.

## Source correspondence

`main.tex` (Section 2 `eq:kernel operator`; Section 4
`sec:structure`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_16426

open scoped BigOperators Function
open Filter

public section

/-! ### Complementarity $P_{Q-1}^{(Q)} = I - D_Q$ -/

/-- For $Q \geq 2$, every proper divisor $d \mid Q$ with $d > 1$ satisfies $Q / d \leq Q / 2 \leq
Q - 1$, so $P_{Q-1}^{(Q)} = I - D_Q$ on $\mathbb{C}^{\mathbb{Z}/Q\mathbb{Z}}$. -/
lemma projCanonicalZModLM_pred_eq_sub {Q : ℕ} (hQ : 2 ≤ Q) :
    let _ : NeZero Q := ⟨by omega⟩
    projCanonicalZModLM Q (Q - 1) = LinearMap.id - projPrimitiveZModLM Q := by
  let _ : NeZero Q := ⟨by omega⟩
  refine LinearMap.ext fun F ↦ funext fun x ↦ ?_
  rw [projCanonicalZModLM_apply, LinearMap.sub_apply, Pi.sub_apply, LinearMap.id_apply,
    projPrimitiveZModLM_apply]
  have hiff : ∀ a : ZMod Q, (Q / Nat.gcd a.val Q ≤ Q - 1) ↔ ¬ Nat.Coprime a.val Q := fun a ↦ by
    rw [Nat.Coprime]
    have hpos : 0 < Nat.gcd a.val Q := Nat.gcd_pos_of_pos_right a.val (by omega)
    refine ⟨fun hle h1 ↦ by rw [h1, Nat.div_one] at hle; omega, fun hne ↦ ?_⟩
    have := Nat.div_le_div_left (a := Q) (show 2 ≤ Nat.gcd a.val Q by omega) (by omega); omega
  have hsum : projCanonicalZMod Q (Q - 1) F x + projPrimitiveZMod Q F x =
      zmodFourierInv Q (zmodFourier Q F) x := by
    rw [projCanonicalZMod_def, projPrimitiveZMod_def, zmodFourierInv_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hc : Nat.Coprime a.val Q
    · rw [ite_eq_right_iff.mpr fun hle ↦ ((hiff a).mp hle hc).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hc).elim]; ring
    · rw [ite_eq_left_iff.mpr fun h ↦ (h ((hiff a).mpr hc)).elim,
        ite_eq_right_iff.mpr fun h ↦ (hc h).elim]; ring
  rw [zmodFourierInv_zmodFourier] at hsum; exact eq_sub_of_add_eq hsum

/-- Norm lower bound $\|P_{Q-1}^{(Q)}\|_{\ell^p \to \ell^p} \geq \|D_Q\|_{\ell^p \to \ell^p} - 1$
for $Q \geq 2$ and $p \geq 1$. -/
theorem zmodLpOpNorm_projPrimitive_sub_one_le_projCanonical {Q : ℕ} (hQ : 2 ≤ Q)
    {p : ℝ} (hp : 1 ≤ p) :
    let _ : NeZero Q := ⟨by omega⟩
    zmodLpOpNorm Q p hp (projPrimitiveZModLM Q) - 1 ≤
      zmodLpOpNorm Q p hp (projCanonicalZModLM Q (Q - 1)) := by
  let _ : NeZero Q := ⟨by omega⟩
  have heq := projCanonicalZModLM_pred_eq_sub hQ; dsimp only at heq ⊢; rw [heq]
  exact sub_le_zmodLpOpNorm_id_sub Q hp (projPrimitiveZModLM Q)

/-! ### Character Action and Convolution Kernel of $D_Q$ -/

private lemma zmodFourier_zmodChar (Q : ℕ) [NeZero Q] (a b : ZMod Q) :
    zmodFourier Q (fun y ↦ zmodChar Q y a) b = if b = a then 1 else 0 := by
  rw [zmodFourier_def]
  have hQ : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have hterm : ∀ y : ZMod Q,
      zmodChar Q y a * zmodChar Q (-y) b = zmodChar Q y (a - b) := fun y ↦ by
    rw [zmodChar_comm Q y a, zmodChar_neg_left, zmodChar_comm Q y b, ← zmodChar_neg_left,
      ← zmodChar_add_left, ← sub_eq_add_neg, zmodChar_comm]
  simp_rw [hterm, zmodChar_sum_eq_ite Q (a - b)]
  by_cases h : a = b
  · subst h; simp only [sub_self, ↓reduceIte, Complex.ofReal_natCast]; field_simp [hQ]
  · simp [sub_ne_zero.mpr h, Ne.symm h]

/-- Action of $D_Q$ on an additive Fourier character $x \mapsto e(xa/Q)$. -/
lemma projPrimitiveZMod_zmodChar (Q : ℕ) [NeZero Q] (a x : ZMod Q) :
    projPrimitiveZMod Q (fun y ↦ zmodChar Q y a) x =
      if Nat.Coprime a.val Q then zmodChar Q x a else 0 := by
  rw [projPrimitiveZMod_def]; simp_rw [zmodFourier_zmodChar]
  rw [Fintype.sum_eq_single a fun b hb ↦ by simp [hb]]
  simp only [↓reduceIte, mul_one]; split_ifs <;> simp

/-- Convolution kernel $h_Q(x) = \prod_{i=1}^K (q_i \mathbf{1}_{q_i \mid x} - 1)$ on
$\mathbb{Z}/Q\mathbb{Z}$ for $Q = \prod_{i=1}^K q_i$. -/
noncomputable def primitiveKernel {K : ℕ} (q : Fin K → ℕ) (x : ZMod (∏ i, q i)) : ℂ :=
  ∏ i : Fin K, ((if q i ∣ x.val then (q i : ℂ) else 0) - 1)

lemma primitiveKernel_def {K : ℕ} (q : Fin K → ℕ) (x : ZMod (∏ i, q i)) :
    primitiveKernel q x = ∏ i : Fin K, ((if q i ∣ x.val then (q i : ℂ) else 0) - 1) := by rfl

private lemma finset_prod_dvd_of_coprime_nat {ι : Type*} (s : Finset ι) (q : ι → ℕ) {n : ℕ}
    (hcop : (s : Set ι).Pairwise (Nat.Coprime on q)) (hdvd : ∀ i ∈ s, q i ∣ n) :
    (∏ i ∈ s, q i) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.prod_right fun i hi ↦
          hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi)
            (ne_of_mem_of_not_mem hi ha).symm)
        (hdvd a (Finset.mem_insert_self a t))
        (ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a t)))
          fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))

private lemma zmodCast_eq_natCast_val {Q m : ℕ} [NeZero Q] (hdvd : m ∣ Q) (x : ZMod Q) :
    ZMod.castHom hdvd (ZMod m) x = (x.val : ZMod m) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]; simp only [map_natCast]

private lemma zmodChar_finset_sum_left (Q : ℕ) [NeZero Q] {ι : Type*} (s : Finset ι)
    (g : ι → ZMod Q) (a : ZMod Q) :
    zmodChar Q (∑ i ∈ s, g i) a = ∏ i ∈ s, zmodChar Q (g i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zmodChar_add_left, ih]

private def unitMulEquiv {R : Type*} [CommRing R] (u : Rˣ) : R ≃ R where
  toFun x := (u : R) * x
  invFun x := (↑u⁻¹ : R) * x
  left_inv x := by dsimp; rw [← mul_assoc, u.inv_mul, one_mul]
  right_inv x := by dsimp; rw [← mul_assoc, u.mul_inv, one_mul]

private lemma crt_char_factorization {K : ℕ} {q : Fin K → ℕ}
    (hq : ∀ i, 1 ≤ q i) (hcop : Pairwise (Nat.Coprime on q)) :
    let _ : NeZero (∏ i, q i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.ne_of_gt (hq i)⟩
    let _ : ∀ i, NeZero (q i) := fun i ↦ ⟨Nat.ne_of_gt (hq i)⟩
    let e := ZMod.prodEquivPi q hcop
    ∃ φ : ZMod (∏ i, q i) ≃ Π i : Fin K, ZMod (q i),
      (∀ x a : ZMod (∏ i, q i),
        zmodChar (∏ i, q i) x a = ∏ i : Fin K, zmodChar (q i) (e x i) (φ a i)) ∧
      (∀ a i, φ a i = 0 ↔ e a i = 0) := by
  let Q : ℕ := ∏ i : Fin K, q i
  let _ : NeZero Q := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.ne_of_gt (hq i)⟩
  let _ : ∀ i, NeZero (q i) := fun i ↦ ⟨Nat.ne_of_gt (hq i)⟩
  let e := ZMod.prodEquivPi q hcop
  let Q_of : Fin K → ℕ := fun j ↦ ∏ i ∈ Finset.univ.erase j, q i
  let m : Fin K → ZMod Q := fun j ↦ e.symm (Pi.single j 1)
  have hQ_of_dvd : ∀ j : Fin K, Q_of j ∣ (m j).val := fun j ↦
    finset_prod_dvd_of_coprime_nat (Finset.univ.erase j) q (hcop.set_pairwise _) fun i hi ↦
      (ZMod.natCast_eq_zero_iff (m j).val (q i)).mp (by
        have he0 : e (m j) i = 0 := by simp [m, Finset.ne_of_mem_erase hi]
        rwa [ZMod.prodEquivPi_apply, zmodCast_eq_natCast_val] at he0)
  let b_nat : Fin K → ℕ := fun j ↦ (m j).val / Q_of j
  have hm_val : ∀ j : Fin K, (m j).val = Q_of j * b_nat j :=
    fun j ↦ (Nat.mul_div_cancel' (hQ_of_dvd j)).symm
  have hinv : ∀ j : Fin K, (Q_of j : ZMod (q j)) * (b_nat j : ZMod (q j)) = 1 := fun j ↦ by
    calc (Q_of j : ZMod (q j)) * (b_nat j : ZMod (q j))
        = ((Q_of j * b_nat j : ℕ) : ZMod (q j)) := by push_cast; rfl
      _ = e (m j) j := by rw [← hm_val j, ZMod.prodEquivPi_apply, zmodCast_eq_natCast_val]
      _ = 1 := by simp [m]
  let β : ∀ j : Fin K, (ZMod (q j))ˣ := fun j ↦
    ⟨(b_nat j : ZMod (q j)), (Q_of j : ZMod (q j)), by rw [mul_comm, hinv j], hinv j⟩
  let φ : ZMod Q ≃ Π i : Fin K, ZMod (q i) :=
    e.toEquiv.trans (Equiv.piCongrRight fun i ↦ unitMulEquiv (β i))
  refine ⟨φ, fun x a ↦ ?_, fun a i ↦ ?_⟩
  · conv_lhs => rw [show x = ∑ j : Fin K, e.symm (Pi.single j (e x j)) from
      e.injective (by rw [map_sum]; ext i; simp [Finset.sum_apply]), zmodChar_finset_sum_left]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have he_single : e.symm (Pi.single j (e x j)) = ((e x j).val : ZMod Q) * m j := by
      apply e.injective; rw [map_mul, map_natCast, e.apply_symm_apply]; ext i
      by_cases hij : i = j
      · subst hij; rw [Pi.single_eq_same, Pi.mul_apply]
        change e x i = ((e x i).val : ZMod (q i)) * e (m i) i
        rw [ZMod.natCast_zmod_val]; simp [m]
      · simp [m, hij]
    let xj : ℤ := ((e x j).val * b_nat j * Q_of j : ℕ)
    have hcast_lhs : e.symm (Pi.single j (e x j)) = (xj : ZMod Q) := by
      rw [he_single]; conv_lhs => rw [← ZMod.natCast_zmod_val (m j), hm_val j]
      simp only [xj]; push_cast; ring
    have harg : ((xj * (a.val : ℤ) : ℤ) : ℝ) / (Q : ℝ) =
        ((((e x j).val : ℤ) * ((b_nat j * a.val : ℕ) : ℤ) : ℤ) : ℝ) / (q j : ℝ) := by
      have hne : (Q_of j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun i _ ↦ hq i).ne'
      have hQq : (Q : ℝ) = (q j : ℝ) * (Q_of j : ℝ) := by
        dsimp only [Q]
        rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ j), Nat.cast_mul]
      rw [hQq]; simp only [xj]; push_cast; field_simp [hne]
    have h2 : φ a j = (((b_nat j * a.val : ℕ) : ℤ) : ZMod (q j)) := by
      change (β j : ZMod (q j)) * e a j = _
      rw [ZMod.prodEquivPi_apply, zmodCast_eq_natCast_val]; push_cast; rfl
    change zmodChar Q (e.symm (Pi.single j (e x j))) a = zmodChar (q j) (e x j) (φ a j)
    rw [hcast_lhs]; conv_lhs => arg 3; rw [show a = ((a.val : ℤ) : ZMod Q) by simp]
    conv_rhs => arg 2; rw [show e x j = (((e x j).val : ℤ) : ZMod (q j)) by simp]
    conv_rhs => arg 3; rw [h2]
    rw [zmodChar_eq_eChar_int Q, zmodChar_eq_eChar_int (q j)]
    simp only [← Complex.ofReal_intCast, ← Complex.ofReal_div]; congr 2
  · change (β i : ZMod (q i)) * e a i = 0 ↔ e a i = 0
    exact ⟨fun h ↦ by simpa [← mul_assoc] using congrArg ((↑(β i)⁻¹ : ZMod (q i)) * ·) h,
      fun h ↦ by simp [h]⟩

private lemma crt_coprime_iff {K : ℕ} {q : Fin K → ℕ} (hprime : ∀ i, Nat.Prime (q i))
    (hcop : Pairwise (Nat.Coprime on q))
    (φ : ZMod (∏ i, q i) ≃ Π i : Fin K, ZMod (q i))
    (h0 : ∀ a i, φ a i = 0 ↔ ZMod.prodEquivPi q hcop a i = 0) (a : ZMod (∏ i, q i)) :
    Nat.Coprime a.val (∏ i, q i) ↔ ∀ i : Fin K, φ a i ≠ 0 := by
  let _ : NeZero (∏ i, q i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hprime i).ne_zero⟩
  rw [Nat.coprime_fintype_prod_right_iff]; refine forall_congr' fun i ↦ ?_
  rw [ne_eq, h0 a i, ZMod.prodEquivPi_apply, zmodCast_eq_natCast_val,
    ZMod.natCast_eq_zero_iff, Nat.coprime_comm, (hprime i).coprime_iff_not_dvd]

private lemma coprime_ite_eq_prod {K : ℕ} {q : Fin K → ℕ} (hprime : ∀ i, Nat.Prime (q i))
    (hcop : Pairwise (Nat.Coprime on q)) (φ : ZMod (∏ i, q i) ≃ Π i : Fin K, ZMod (q i))
    (h0 : ∀ a i, φ a i = 0 ↔ ZMod.prodEquivPi q hcop a i = 0) (a : ZMod (∏ i, q i)) :
    (if Nat.Coprime a.val (∏ i, q i) then (1 : ℂ) else 0) =
      ∏ i : Fin K, (if φ a i ≠ 0 then (1 : ℂ) else 0) := by
  have hiff := crt_coprime_iff hprime hcop φ h0 a
  by_cases hall : ∀ i : Fin K, φ a i ≠ 0
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (hiff.mpr hall)).elim]
    exact (Finset.prod_eq_one fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ (h (hall i)).elim).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ (hall (hiff.mp h)).elim]
    push Not at hall; rcases hall with ⟨i₀, hi₀⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm

private lemma sum_ne_zero_eq_sub {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ c : ZMod q, (if c ≠ 0 then (1 : ℂ) else 0) * f c) = (∑ c : ZMod q, f c) - f 0 :=
  eq_sub_of_add_eq <| by
    conv_lhs => arg 2; rw [show f 0 = ∑ c : ZMod q, (if c = 0 then f 0 else 0) by simp]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by by_cases hc : c = 0 <;> simp [hc]

/-- Representation of the primitive projection $D_Q$ as convolution with `primitiveKernel` when
$Q = q_1 \cdots q_K$ is a product of distinct primes. -/
theorem projPrimitiveZMod_eq_conv_primitiveKernel {K : ℕ} {q : Fin K → ℕ}
    (hprime : ∀ i, Nat.Prime (q i)) (hcop : Pairwise (Nat.Coprime on q))
    (F : ZMod (∏ i, q i) → ℂ) (x : ZMod (∏ i, q i)) :
    let _ : NeZero (∏ i, q i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hprime i).ne_zero⟩
    projPrimitiveZMod (∏ i, q i) F x =
      (1 / ((∏ i, q i : ℕ) : ℂ)) * ∑ y : ZMod (∏ i, q i), F y * primitiveKernel q (x - y) := by
  let Q : ℕ := ∏ i : Fin K, q i
  let _ : NeZero Q := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hprime i).ne_zero⟩
  let _ : ∀ i, NeZero (q i) := fun i ↦ ⟨(hprime i).ne_zero⟩
  let e := ZMod.prodEquivPi q hcop
  obtain ⟨φ, hchar, h0⟩ := crt_char_factorization (fun i ↦ (hprime i).one_le) hcop
  have hkernel : ∀ z : ZMod Q,
      ∑ a : ZMod Q, (if Nat.Coprime a.val Q then (1 : ℂ) else 0) * zmodChar Q z a =
        primitiveKernel q z := fun z ↦ by
    have hps : ∑ a : ZMod Q, (if Nat.Coprime a.val Q then (1 : ℂ) else 0) * zmodChar Q z a =
        ∑ a : ZMod Q, ∏ i : Fin K,
          ((if φ a i ≠ 0 then (1 : ℂ) else 0) * zmodChar (q i) (e z i) (φ a i)) :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [coprime_ite_eq_prod hprime hcop φ h0 a, hchar z a, Finset.prod_mul_distrib]
    rw [hps, Fintype.sum_equiv φ _ (fun c : Π i : Fin K, ZMod (q i) ↦ ∏ i : Fin K,
        ((if c i ≠ 0 then (1 : ℂ) else 0) * zmodChar (q i) (e z i) (c i))) fun _ ↦ rfl,
      ← Fintype.prod_sum (fun i (c : ZMod (q i)) ↦
        (if c ≠ 0 then (1 : ℂ) else 0) * zmodChar (q i) (e z i) c), primitiveKernel_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [sum_ne_zero_eq_sub (fun c ↦ zmodChar (q i) (e z i) c), zmodChar_zero_right,
      Finset.sum_congr rfl (fun c _ ↦ zmodChar_comm (q i) (e z i) c), zmodChar_sum_eq_ite,
      ZMod.prodEquivPi_apply, zmodCast_eq_natCast_val]
    simp only [ZMod.natCast_eq_zero_iff]
  change projPrimitiveZMod Q F x = _; rw [projPrimitiveZMod_def]
  simp_rw [zmodFourier_def, Complex.ofReal_natCast]
  calc ∑ a : ZMod Q, (if Nat.Coprime a.val Q then (1 : ℂ) else 0) *
          (1 / (Q : ℂ) * ∑ y : ZMod Q, F y * zmodChar Q (-y) a) * zmodChar Q x a
      = ∑ a : ZMod Q, ∑ y : ZMod Q, 1 / (Q : ℂ) * (F y *
          ((if Nat.Coprime a.val Q then (1 : ℂ) else 0) * zmodChar Q (x - y) a)) :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ ↦ by rw [sub_eq_add_neg, zmodChar_add_left]; ring
    _ = (1 / (Q : ℂ)) * ∑ y : ZMod Q, F y * primitiveKernel q (x - y) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by
          rw [← hkernel (x - y), Finset.mul_sum, Finset.mul_sum]

/-! ### CRT Tensor Product and Operator Norm Factorization -/

/-- Tensor product of functions $f_i : \mathbb{Z}/q_i\mathbb{Z} \to \mathbb{C}$ pulled back to
$\mathbb{Z}/(\prod_{i=1}^K q_i)\mathbb{Z}$ via the canonical quotient projections. -/
noncomputable def crtTensorProd {K : ℕ} (q : Fin K → ℕ) (f : ∀ i : Fin K, ZMod (q i) → ℂ)
    (x : ZMod (∏ i, q i)) : ℂ :=
  ∏ i : Fin K, f i (ZMod.castHom (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (ZMod (q i)) x)

lemma crtTensorProd_def {K : ℕ} (q : Fin K → ℕ) (f : ∀ i : Fin K, ZMod (q i) → ℂ)
    (x : ZMod (∏ i, q i)) :
    crtTensorProd q f x = ∏ i : Fin K,
      f i (ZMod.castHom (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (ZMod (q i)) x) := by rfl

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (r : ℝ) : (∏ i ∈ s, g i) ^ r = ∏ i ∈ s, g i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow
        (hg a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Multiplicativity of the normalized $\ell^p$ norm on CRT tensor products. -/
lemma zmodLpNorm_crtTensorProd {K : ℕ} {q : Fin K → ℕ}
    (hq : ∀ i, 1 ≤ q i) (hcop : Pairwise (Nat.Coprime on q))
    {p : ℝ} (f : ∀ i : Fin K, ZMod (q i) → ℂ) :
    let _ : NeZero (∏ i, q i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.ne_of_gt (hq i)⟩
    let _ : ∀ i, NeZero (q i) := fun i ↦ ⟨Nat.ne_of_gt (hq i)⟩
    zmodLpNorm (∏ i, q i) p (crtTensorProd q f) = ∏ i : Fin K, zmodLpNorm (q i) p (f i) := by
  let Q : ℕ := ∏ i : Fin K, q i
  let _ : NeZero Q := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.ne_of_gt (hq i)⟩
  let _ : ∀ i, NeZero (q i) := fun i ↦ ⟨Nat.ne_of_gt (hq i)⟩
  let e := ZMod.prodEquivPi q hcop
  have hnorm_sum : (1 / (Q : ℝ)) * ∑ x : ZMod Q, ‖crtTensorProd q f x‖ ^ p =
      ∏ i : Fin K, ((1 / (q i : ℝ)) * ∑ x_i : ZMod (q i), ‖f i x_i‖ ^ p) := by
    have hterm : ∀ x : ZMod Q,
        ‖crtTensorProd q f x‖ ^ p = ∏ i : Fin K, ‖f i (e.toEquiv x i)‖ ^ p := fun x ↦ by
      rw [crtTensorProd_def, norm_prod, finset_prod_rpow _ _ (fun _ _ ↦ norm_nonneg _)]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [← ZMod.prodEquivPi_apply q hcop]; rfl
    simp_rw [hterm]
    rw [Fintype.sum_equiv e.toEquiv _
        (fun y : Π i : Fin K, ZMod (q i) ↦ ∏ i : Fin K, ‖f i (y i)‖ ^ p) fun _ ↦ rfl,
      ← Fintype.prod_sum (fun i (x_i : ZMod (q i)) ↦ ‖f i x_i‖ ^ p),
      show (1 / (Q : ℝ)) = ∏ i : Fin K, (1 / (q i : ℝ)) by
        simp [Q, one_div, Finset.prod_inv_distrib], ← Finset.prod_mul_distrib]
  change zmodLpNorm Q p (crtTensorProd q f) = _; rw [zmodLpNorm_def, hnorm_sum]
  rw [finset_prod_rpow _ _ fun i _ ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [zmodLpNorm_def]

/-- Tensor-product identity $D_Q(\bigotimes_{i=1}^K f_i) = \bigotimes_{i=1}^K (I - E_{q_i}) f_i$
when $Q = \prod_{i=1}^K q_i$ is a product of distinct primes. -/
lemma projPrimitiveZMod_crtTensorProd {K : ℕ} {q : Fin K → ℕ}
    (hprime : ∀ i, Nat.Prime (q i)) (hcop : Pairwise (Nat.Coprime on q))
    (f : ∀ i : Fin K, ZMod (q i) → ℂ) :
    let _ : NeZero (∏ i, q i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hprime i).ne_zero⟩
    let _ : ∀ i, NeZero (q i) := fun i ↦ ⟨(hprime i).ne_zero⟩
    projPrimitiveZMod (∏ i, q i) (crtTensorProd q f) =
      crtTensorProd q (fun i ↦ subAvgZModLM (q i) (f i)) := by
  let Q : ℕ := ∏ i : Fin K, q i
  let _ : NeZero Q := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hprime i).ne_zero⟩
  let _ : ∀ i, NeZero (q i) := fun i ↦ ⟨(hprime i).ne_zero⟩
  let e := ZMod.prodEquivPi q hcop
  obtain ⟨φ, hchar, h0⟩ := crt_char_factorization (fun i ↦ (hprime i).one_le) hcop
  have hfourier : ∀ a : ZMod Q,
      zmodFourier Q (crtTensorProd q f) a = ∏ i : Fin K, zmodFourier (q i) (f i) (φ a i) := by
    intro a; rw [zmodFourier_def]
    have hterm : ∀ y : ZMod Q, crtTensorProd q f y * zmodChar Q (-y) a =
        ∏ i : Fin K, f i (e.toEquiv y i) * zmodChar (q i) (-(e.toEquiv y i)) (φ a i) :=
      fun y ↦ by
        rw [crtTensorProd_def, hchar (-y) a, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [← ZMod.prodEquivPi_apply q hcop, map_neg]; rfl
    simp_rw [hterm]
    rw [Fintype.sum_equiv e.toEquiv _
        (fun u : Π i : Fin K, ZMod (q i) ↦
          ∏ i : Fin K, f i (u i) * zmodChar (q i) (-(u i)) (φ a i)) fun _ ↦ rfl,
      ← Fintype.prod_sum (fun i (u : ZMod (q i)) ↦ f i u * zmodChar (q i) (-u) (φ a i)),
      show (1 / (Q : ℝ) : ℂ) = ∏ i : Fin K, (1 / (q i : ℝ) : ℂ) by
        simp [Q, one_div, Finset.prod_inv_distrib], ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [zmodFourier_def]
  ext x; change projPrimitiveZMod Q (crtTensorProd q f) x = _
  rw [projPrimitiveZMod_def, crtTensorProd_def]
  have hterm_all : ∀ a : ZMod Q, (if Nat.Coprime a.val Q then (1 : ℂ) else 0) *
      zmodFourier Q (crtTensorProd q f) a * zmodChar Q x a =
        ∏ i : Fin K, ((if φ a i ≠ 0 then (1 : ℂ) else 0) *
          (zmodFourier (q i) (f i) (φ a i) * zmodChar (q i) (e x i) (φ a i))) := fun a ↦ by
    rw [coprime_ite_eq_prod hprime hcop φ h0 a, hfourier a, hchar x a,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  simp_rw [hterm_all]
  rw [Fintype.sum_equiv φ _
      (fun c : Π i : Fin K, ZMod (q i) ↦ ∏ i : Fin K, ((if c i ≠ 0 then (1 : ℂ) else 0) *
        (zmodFourier (q i) (f i) (c i) * zmodChar (q i) (e x i) (c i)))) fun _ ↦ rfl,
    ← Fintype.prod_sum (fun i (c : ZMod (q i)) ↦ (if c ≠ 0 then (1 : ℂ) else 0) *
      (zmodFourier (q i) (f i) c * zmodChar (q i) (e x i) c))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← ZMod.prodEquivPi_apply q hcop, subAvgZModLM_apply,
    sum_ne_zero_eq_sub (fun c ↦ zmodFourier (q i) (f i) c * zmodChar (q i) (e x i) c),
    ← zmodFourierInv_def, zmodFourierInv_zmodFourier, zmodChar_zero_right, mul_one,
    zmodFourier_def, avgZMod_def]
  simp only [zmodChar_zero_right, mul_one]; rfl

/-- Operator norm factorization lower bound
$\|D_Q\|_{\ell^p \to \ell^p} \geq \prod_{i=1}^K \|I - E_{q_i}\|_{\ell^p \to \ell^p}$. -/
theorem prod_subAvgZModOpNorm_le_projPrimitive {K : ℕ} (hK : 1 ≤ K) {q : Fin K → ℕ}
    (hprime : ∀ i, Nat.Prime (q i)) (hcop : Pairwise (Nat.Coprime on q))
    {p : ℝ} (hp : 1 ≤ p) :
    let _ : NeZero (∏ i, q i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hprime i).ne_zero⟩
    let _ : ∀ i, NeZero (q i) := fun i ↦ ⟨(hprime i).ne_zero⟩
    (∏ i : Fin K, zmodLpOpNorm (q i) p hp (subAvgZModLM (q i))) ≤
      zmodLpOpNorm (∏ i, q i) p hp (projPrimitiveZModLM (∏ i, q i)) := by
  let Q : ℕ := ∏ i : Fin K, q i
  have hq : ∀ i, 1 ≤ q i := fun i ↦ (hprime i).one_le
  let _ : NeZero Q := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hprime i).ne_zero⟩
  let _ : ∀ i, NeZero (q i) := fun i ↦ ⟨(hprime i).ne_zero⟩
  let opN : Fin K → ℝ := fun i ↦ zmodLpOpNorm (q i) p hp (subAvgZModLM (q i))
  let opQ : ℝ := zmodLpOpNorm Q p hp (projPrimitiveZModLM Q)
  change (∏ i : Fin K, opN i) ≤ opQ
  by_cases hzero : ∃ i : Fin K, opN i = 0
  · rcases hzero with ⟨i₀, hi₀⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀).trans_le
      (zmodLpOpNorm_nonneg Q p hp (projPrimitiveZModLM Q))
  · push Not at hzero
    have hop_pos : ∀ i : Fin K, 0 < opN i := fun i ↦
      lt_of_le_of_ne (zmodLpOpNorm_nonneg (q i) p hp (subAvgZModLM (q i))) (Ne.symm (hzero i))
    by_contra hlt; push Not at hlt
    have hlim : Tendsto (fun t : ℝ ↦ t ^ K * ∏ i : Fin K, opN i)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (1 ^ K * ∏ i : Fin K, opN i)) :=
      ((continuous_pow K).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨ht0, ht1⟩, ht_bound⟩ := ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT
      zero_lt_one)).and (hlim.eventually (eventually_gt_nhds (by simpa using hlt)))).exists
    choose f hf_ne hf_lt using fun i ↦ exists_witness_of_lt_zmodLpOpNorm (q i) hp
      (subAvgZModLM (q i)) (mul_nonneg ht0.le (hop_pos i).le)
      (mul_lt_of_lt_one_left (hop_pos i) ht1)
    let F : ZMod Q → ℂ := crtTensorProd q f
    let e := ZMod.prodEquivPi q hcop
    have hF_ne : F ≠ 0 := by
      choose x hx_ne using fun i ↦ Function.ne_iff.mp (hf_ne i)
      intro hF0; have hval : crtTensorProd q f (e.symm x) = 0 := congrFun hF0 (e.symm x)
      rw [crtTensorProd_def] at hval
      refine (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_) hval
      rw [← ZMod.prodEquivPi_apply q hcop, e.apply_symm_apply]; exact hx_ne i
    have hnormF : zmodLpNorm Q p F = ∏ i : Fin K, zmodLpNorm (q i) p (f i) :=
      zmodLpNorm_crtTensorProd hq hcop f
    have hnormDF : zmodLpNorm Q p (projPrimitiveZModLM Q F) =
        ∏ i : Fin K, zmodLpNorm (q i) p (subAvgZModLM (q i) (f i)) := by
      have hpr := projPrimitiveZMod_crtTensorProd hprime hcop f; dsimp only at hpr
      rw [show (projPrimitiveZModLM Q F : ZMod Q → ℂ) = projPrimitiveZMod Q (crtTensorProd q f)
        from funext (projPrimitiveZModLM_apply Q F), hpr]
      exact zmodLpNorm_crtTensorProd hq hcop _
    have hprod_lt : (∏ i : Fin K, ((t * opN i) * zmodLpNorm (q i) p (f i))) <
        ∏ i : Fin K, zmodLpNorm (q i) p (subAvgZModLM (q i) (f i)) :=
      Finset.prod_lt_prod_of_nonempty₀ (fun i _ ↦
        mul_pos (mul_pos ht0 (hop_pos i)) (zmodLpNorm_pos (q i) p (hf_ne i)))
        (fun i _ ↦ hf_lt i) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← hnormF, ← hnormDF] at hprod_lt
    linarith [le_zmodLpOpNorm_of_witness Q hp (projPrimitiveZModLM Q) hF_ne,
      (lt_div_iff₀ (zmodLpNorm_pos Q p hF_ne)).mpr hprod_lt]

/-! ### Consecutive Prime Blocks and Chebyshev Asymptotics -/

/-- Consecutive block of $K$ primes starting at index $j_0$: $q_i = p_{j_0 + i}$. -/
noncomputable def shiftedPrimeSeq (j₀ K : ℕ) (i : Fin K) : ℕ := Nat.nth Nat.Prime (j₀ + i.val)

lemma shiftedPrimeSeq_def (j₀ K : ℕ) (i : Fin K) :
    shiftedPrimeSeq j₀ K i = Nat.nth Nat.Prime (j₀ + i.val) := by rfl

/-- Product $Q_K = \prod_{i=0}^{K-1} p_{j_0 + i}$ of a consecutive block of $K$ primes. -/
noncomputable def primeBlockProd (j₀ K : ℕ) : ℕ := ∏ i : Fin K, shiftedPrimeSeq j₀ K i

lemma primeBlockProd_def (j₀ K : ℕ) :
    primeBlockProd j₀ K = ∏ i : Fin K, shiftedPrimeSeq j₀ K i := by rfl

/-- Cutoff $N_K = Q_K - 1$. -/
noncomputable def primeBlockCutoff (j₀ K : ℕ) : ℕ := primeBlockProd j₀ K - 1

lemma primeBlockCutoff_def (j₀ K : ℕ) : primeBlockCutoff j₀ K = primeBlockProd j₀ K - 1 := by rfl

lemma shiftedPrimeSeq_prime (j₀ K : ℕ) (i : Fin K) : Nat.Prime (shiftedPrimeSeq j₀ K i) :=
  Nat.prime_nth_prime (j₀ + i.val)

lemma shiftedPrimeSeq_ge (j₀ K : ℕ) (i : Fin K) :
    Nat.nth Nat.Prime j₀ ≤ shiftedPrimeSeq j₀ K i := by
  rw [shiftedPrimeSeq_def]; exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)

lemma shiftedPrimeSeq_pairwise_coprime (j₀ K : ℕ) :
    Pairwise (Nat.Coprime on shiftedPrimeSeq j₀ K) := fun i₁ i₂ hne ↦
  (Nat.coprime_primes (shiftedPrimeSeq_prime j₀ K i₁)
    (shiftedPrimeSeq_prime j₀ K i₂)).mpr fun heq ↦ by
    rw [shiftedPrimeSeq_def, shiftedPrimeSeq_def] at heq
    exact hne (Fin.ext (by have := Nat.nth_injective Nat.infinite_setOfPred_prime heq; omega))

lemma primeBlockProd_pos (j₀ K : ℕ) : 0 < primeBlockProd j₀ K :=
  primeBlockProd_def j₀ K ▸ Finset.prod_pos fun i _ ↦ (shiftedPrimeSeq_prime j₀ K i).pos

lemma two_le_primeBlockProd {j₀ K : ℕ} (hK : 1 ≤ K) : 2 ≤ primeBlockProd j₀ K := by
  rw [primeBlockProd_def]
  exact (shiftedPrimeSeq_prime j₀ K ⟨0, hK⟩).two_le.trans
    (Nat.le_of_dvd (primeBlockProd_def j₀ K ▸ primeBlockProd_pos j₀ K)
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨0, hK⟩ : Fin K))))

lemma four_le_primeBlockCutoff {j₀ K : ℕ} (hK : 2 ≤ K) : 4 ≤ primeBlockCutoff j₀ K := by
  rw [primeBlockCutoff_def, primeBlockProd_def]
  let i₀ : Fin K := ⟨0, by omega⟩; let i₁ : Fin K := ⟨1, by omega⟩
  have hlt : shiftedPrimeSeq j₀ K i₀ < shiftedPrimeSeq j₀ K i₁ := by
    rw [shiftedPrimeSeq_def, shiftedPrimeSeq_def]
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by simp [i₀, i₁])
  have hmul_dvd : shiftedPrimeSeq j₀ K i₀ * shiftedPrimeSeq j₀ K i₁ ∣
      ∏ i : Fin K, shiftedPrimeSeq j₀ K i := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem _
      (Finset.mem_erase.mpr ⟨by simp [i₀, i₁, Fin.ext_iff], Finset.mem_univ i₁⟩))
  have hp₀ := (shiftedPrimeSeq_prime j₀ K i₀).two_le
  have h6 := (Nat.mul_le_mul hp₀ (show 3 ≤ shiftedPrimeSeq j₀ K i₁ by omega)).trans
    (Nat.le_of_dvd (primeBlockProd_def j₀ K ▸ primeBlockProd_pos j₀ K) hmul_dvd)
  omega

/-- Lower bound on $\|P_{N_K}^{(Q_K)}\|_{\ell^p \to \ell^p}$ from the uniform one-dimensional
lower bound across the prime block `shiftedPrimeSeq j₀ K`. -/
theorem pow_sub_one_le_projCanonical_primeBlock {j₀ K : ℕ} (hK : 1 ≤ K)
    {p : ℝ} (hp : 1 ≤ p) {η : ℝ} (hη : 0 ≤ η)
    (hlb :
      let _ : ∀ i, NeZero (shiftedPrimeSeq j₀ K i) :=
        fun i ↦ ⟨(shiftedPrimeSeq_prime j₀ K i).ne_zero⟩
      ∀ i : Fin K, 1 + η ≤
        zmodLpOpNorm (shiftedPrimeSeq j₀ K i) p hp (subAvgZModLM (shiftedPrimeSeq j₀ K i))) :
    let _ : NeZero (primeBlockProd j₀ K) := ⟨(primeBlockProd_pos j₀ K).ne'⟩
    (1 + η) ^ K - 1 ≤
      zmodLpOpNorm (primeBlockProd j₀ K) p hp
        (projCanonicalZModLM (primeBlockProd j₀ K) (primeBlockCutoff j₀ K)) := by
  let _ : NeZero (primeBlockProd j₀ K) := ⟨(primeBlockProd_pos j₀ K).ne'⟩
  let _ : ∀ i, NeZero (shiftedPrimeSeq j₀ K i) :=
    fun i ↦ ⟨(shiftedPrimeSeq_prime j₀ K i).ne_zero⟩
  have hpow : (1 + η) ^ K ≤ ∏ i : Fin K,
      zmodLpOpNorm (shiftedPrimeSeq j₀ K i) p hp (subAvgZModLM (shiftedPrimeSeq j₀ K i)) := by
    calc (1 + η) ^ K = ∏ _i : Fin K, (1 + η) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun i _ ↦ hlb i
  have hprod := prod_subAvgZModOpNorm_le_projPrimitive hK (shiftedPrimeSeq_prime j₀ K)
    (shiftedPrimeSeq_pairwise_coprime j₀ K) hp
  change (∏ i : Fin K, _) ≤
    zmodLpOpNorm (primeBlockProd j₀ K) p hp (projPrimitiveZModLM (primeBlockProd j₀ K)) at hprod
  have hcomp := zmodLpOpNorm_projPrimitive_sub_one_le_projCanonical
    (two_le_primeBlockProd (j₀ := j₀) hK) hp
  dsimp only at hcomp; rw [primeBlockCutoff_def]
  exact (sub_le_sub_right (hpow.trans hprod) 1).trans hcomp

private lemma primesLE_nth_prime (m : ℕ) :
    Nat.primesLE (Nat.nth Nat.Prime m) = (Finset.range (m + 1)).image (Nat.nth Nat.Prime) := by
  ext p; simp only [Nat.mem_primesLE, Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨hp_le, hp_prime⟩ ↦ ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp_prime⟩,
    fun ⟨i, hi, hpi⟩ ↦ hpi ▸ ⟨(Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr
      (Nat.lt_succ_iff.mp hi), Nat.prime_nth_prime i⟩⟩
  rw [Nat.lt_succ_iff, ← Nat.nth_le_nth Nat.infinite_setOfPred_prime, Nat.nth_count hp_prime]
  exact hp_le

private lemma theta_nth_prime_eq_sum (m : ℕ) :
    Chebyshev.theta (Nat.nth Nat.Prime m : ℝ) =
      ∑ i ∈ Finset.range (m + 1), Real.log (Nat.nth Nat.Prime i : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, primesLE_nth_prime, Finset.sum_image]
  exact fun a _ b _ hab ↦ Nat.nth_injective Nat.infinite_setOfPred_prime hab

private lemma log_primeBlockProd_eq_sum (j₀ K : ℕ) :
    Real.log (primeBlockProd j₀ K : ℝ) =
      ∑ i ∈ Finset.range (j₀ + K), Real.log (Nat.nth Nat.Prime i : ℝ) -
        ∑ i ∈ Finset.range j₀, Real.log (Nat.nth Nat.Prime i : ℝ) := by
  rw [primeBlockProd_def, Nat.cast_prod, Real.log_prod fun i _ ↦
    Nat.cast_ne_zero.mpr (shiftedPrimeSeq_prime j₀ K i).ne_zero]
  simp_rw [shiftedPrimeSeq_def]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ Real.log (Nat.nth Nat.Prime (j₀ + i) : ℝ)),
    Finset.sum_range_add]; ring

/-- Identity $\log Q_K = \vartheta(p_{j_0 + K - 1}) - \vartheta(p_{j_0 - 1})$ for
$j_0, K \geq 1$. -/
lemma log_primeBlockProd_eq_theta_sub {j₀ K : ℕ} (hj₀ : 1 ≤ j₀) (hK : 1 ≤ K) :
    Real.log (primeBlockProd j₀ K : ℝ) =
      Chebyshev.theta (Nat.nth Nat.Prime (j₀ + K - 1) : ℝ) -
        Chebyshev.theta (Nat.nth Nat.Prime (j₀ - 1) : ℝ) := by
  rw [theta_nth_prime_eq_sum (j₀ + K - 1), theta_nth_prime_eq_sum (j₀ - 1),
    show j₀ + K - 1 + 1 = j₀ + K by omega, show j₀ - 1 + 1 = j₀ by omega]
  exact log_primeBlockProd_eq_sum j₀ K

private lemma isTheta_of_ev_nonneg {f g : ℕ → ℝ} {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, 0 ≤ f n ∧ 0 ≤ g n ∧ c * g n ≤ f n ∧ f n ≤ C * g n) :
    f =Θ[atTop] g := by
  refine ⟨Asymptotics.IsBigO.of_bound C ?_, Asymptotics.IsBigO.of_bound (1 / c) ?_⟩
  · filter_upwards [h] with n ⟨hf, hg, _, hle⟩
    rw [Real.norm_of_nonneg hf, Real.norm_of_nonneg hg]; exact hle
  · filter_upwards [h] with n ⟨hf, hg, hge, _⟩
    rw [Real.norm_of_nonneg hg, Real.norm_of_nonneg hf]
    calc g n = (1 / c) * (c * g n) := by field_simp [hc.ne']
      _ ≤ (1 / c) * f n := mul_le_mul_of_nonneg_left hge (by positivity)

private lemma primeCounting_nth_prime (n : ℕ) :
    Nat.primeCounting (Nat.nth Nat.Prime n) = n + 1 := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting',
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]

private lemma one_lt_log_of_four_le {x : ℝ} (hx : 4 ≤ x) : 1 < Real.log x := by
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
    (lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hx)

private lemma nth_prime_isTheta_mul_log :
    (fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) := by
  have hpi_le := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have htend : Tendsto (fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hc_pos : 0 < Real.log 4 + 1 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine isTheta_of_ev_nonneg (c := 1 / (Real.log 4 + 1)) (C := 8 / Real.log 2) (by positivity) ?_
  filter_upwards [htend.eventually hpi_le, eventually_ge_atTop (max 2 ⌈4 / Real.log 2⌉₊)]
    with n hpi hnM
  have ⟨hn2, hM⟩ := max_le_iff.mp hnM
  have hM_le : 4 / Real.log 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM)
  have hpn_ge : n + 2 ≤ Nat.nth Nat.Prime n := Nat.add_two_le_nth_prime n
  have hpn_pos : (0 : ℝ) < (Nat.nth Nat.Prime n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pn_pos : 0 < Real.log (Nat.nth Nat.Prime n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.nth Nat.Prime n))
  refine ⟨Nat.cast_nonneg _, mul_nonneg (Nat.cast_nonneg n)
      (Real.log_nonneg (Nat.one_le_cast.mpr (by omega))), ?_, ?_⟩
  · rw [Nat.floor_natCast, primeCounting_nth_prime n] at hpi
    have hle2 := (le_div_iff₀ hlog_pn_pos).mp
      ((le_of_lt (by push_cast; linarith : (n : ℝ) < ((n + 1 : ℕ) : ℝ))).trans hpi)
    rw [one_div, inv_mul_le_iff₀ hc_pos]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by exact_mod_cast (by omega : n ≤ Nat.nth Nat.Prime n))) (Nat.cast_nonneg n)).trans hle2
  · have hpi4 := Chebyshev.pi_ge_of_four_le (by omega : 4 ≤ Nat.nth Nat.Prime n)
    rw [primeCounting_nth_prime n] at hpi4
    have hpn_bound : (Nat.nth Nat.Prime n : ℝ) ≤
        ((n + 1 : ℝ) / Real.log 2) * Real.log (Nat.nth Nat.Prime n : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      simpa [Nat.cast_add, Nat.cast_one] using (div_le_iff₀ hlog_pn_pos).mp hpi4
    have hsqrt_log : Real.log (Nat.nth Nat.Prime n : ℝ) ≤
        2 * Real.sqrt (Nat.nth Nat.Prime n : ℝ) :=
      (Real.log_le_rpow_div hpn_pos.le (by norm_num : (0 : ℝ) < 1 / 2)).trans_eq
        (by rw [Real.sqrt_eq_rpow]; ring)
    have hsqrt_le : Real.sqrt (Nat.nth Nat.Prime n : ℝ) ≤ 2 * (n + 1 : ℝ) / Real.log 2 := by
      refine le_of_mul_le_mul_left ?_ (Real.sqrt_pos.mpr hpn_pos)
      calc Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.sqrt (Nat.nth Nat.Prime n : ℝ)
          = (Nat.nth Nat.Prime n : ℝ) := Real.mul_self_sqrt hpn_pos.le
        _ ≤ ((n + 1 : ℝ) / Real.log 2) * Real.log (Nat.nth Nat.Prime n : ℝ) := hpn_bound
        _ ≤ ((n + 1 : ℝ) / Real.log 2) * (2 * Real.sqrt (Nat.nth Nat.Prime n : ℝ)) := by gcongr
        _ = Real.sqrt (Nat.nth Nat.Prime n : ℝ) * (2 * (n + 1 : ℝ) / Real.log 2) := by ring
    have hstep : 2 * (n + 1 : ℝ) / Real.log 2 ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      rw [div_le_iff₀ hlog2_pos]; nlinarith [(div_le_iff₀ hlog2_pos).mp hM_le]
    have hpn_le_n4 : (Nat.nth Nat.Prime n : ℝ) ≤ (n : ℝ) ^ 4 := by
      rw [← Real.sq_sqrt hpn_pos.le]; nlinarith [Real.sqrt_nonneg (Nat.nth Nat.Prime n : ℝ)]
    have hlog_pn_le : Real.log (Nat.nth Nat.Prime n : ℝ) ≤ 4 * Real.log (n : ℝ) :=
      (Real.log_le_log hpn_pos hpn_le_n4).trans (by rw [Real.log_pow]; norm_num)
    calc (Nat.nth Nat.Prime n : ℝ)
        ≤ ((n + 1 : ℝ) / Real.log 2) * Real.log (Nat.nth Nat.Prime n : ℝ) := hpn_bound
      _ ≤ ((2 * (n : ℝ)) / Real.log 2) * (4 * Real.log (n : ℝ)) := by
          gcongr; exact_mod_cast (by omega : n + 1 ≤ 2 * n)
      _ = (8 / Real.log 2) * ((n : ℝ) * Real.log (n : ℝ)) := by ring

private lemma theta_nat_isTheta_id :
    (fun n : ℕ ↦ Chebyshev.theta (n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_id).comp tendsto_natCast_atTop_atTop
  have h4 : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    isTheta_of_ev_nonneg (c := 1) (C := 2) one_pos <| (eventually_ge_atTop 1).mono fun n hn ↦ by
      simp only [Real.rpow_one]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact ⟨by positivity, Nat.cast_nonneg n, by linarith, by linarith⟩
  have hlog_o : (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).comp_tendsto h2).trans_isTheta h4
  have hsqrt_o : (fun n : ℕ ↦ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
    have hm := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
      tendsto_natCast_atTop_atTop).const_mul_left 2
    refine ((Asymptotics.isBigO_refl (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop).mul_isLittleO
      hm).congr' (by filter_upwards with n; simp; ring) (Filter.Eventually.of_forall fun n ↦ ?_)
    simp only [Function.comp_def]
    rw [Real.sqrt_eq_rpow,
      ← Real.rpow_add_of_nonneg (Nat.cast_nonneg n) (by norm_num) (by norm_num)]; norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine isTheta_of_ev_nonneg (c := Real.log 2 / 2) (C := Real.log 4) (by positivity) ?_
  filter_upwards [hlog_o.bound (by positivity : 0 < Real.log 2 / 4),
    hsqrt_o.bound (by positivity : 0 < Real.log 2 / 4)] with n hb1 hb2
  have hb1' : Real.log ((n : ℝ) + 1) ≤ (Real.log 2 / 4) * (n : ℝ) :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs, Nat.abs_cast] using hb1)
  have hb2' : 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ (Real.log 2 / 4) * (n : ℝ) :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs, Nat.abs_cast] using hb2)
  exact ⟨Chebyshev.theta_nonneg _, Nat.cast_nonneg _, by linarith [Chebyshev.theta_ge n],
    Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)⟩

private lemma shift_mul_log_isTheta (j₀ : ℕ) :
    (fun K : ℕ ↦ ((j₀ + K - 1 : ℕ) : ℝ) * Real.log ((j₀ + K - 1 : ℕ) : ℝ)) =Θ[atTop]
      (fun K : ℕ ↦ (K : ℝ) * Real.log (K : ℝ)) := by
  let K₀ : ℕ := max 4 (j₀ + 2)
  have hlin : (fun K : ℕ ↦ ((j₀ + K - 1 : ℕ) : ℝ)) =Θ[atTop] (fun K : ℕ ↦ (K : ℝ)) :=
    isTheta_of_ev_nonneg (c := 1 / 2) (C := 2) (by norm_num) <|
      (eventually_ge_atTop K₀).mono fun K hK ↦ by
        simp only [K₀, max_le_iff] at hK
        have hle : (K : ℝ) ≤ 2 * ((j₀ + K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, by linarith,
          by exact_mod_cast (by omega : j₀ + K - 1 ≤ 2 * K)⟩
  have hlog : (fun K : ℕ ↦ Real.log ((j₀ + K - 1 : ℕ) : ℝ)) =Θ[atTop]
      (fun K : ℕ ↦ Real.log (K : ℝ)) :=
    isTheta_of_ev_nonneg (c := 1 / 2) (C := 2) (by norm_num) <|
      (eventually_ge_atTop K₀).mono fun K hK ↦ by
        simp only [K₀, max_le_iff] at hK
        have h2 : 2 ≤ j₀ + K - 1 := by omega
        have hle1 : ((j₀ + K - 1 : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 := by
          exact_mod_cast (by omega : j₀ + K - 1 ≤ 2 * K).trans (by rw [sq]; nlinarith)
        have hle2 : (K : ℝ) ≤ ((j₀ + K - 1 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast (by omega : K ≤ 2 * (j₀ + K - 1)).trans (by rw [sq]; nlinarith)
        have h1 : Real.log ((j₀ + K - 1 : ℕ) : ℝ) ≤ 2 * Real.log (K : ℝ) :=
          (Real.log_le_log (Nat.cast_pos.mpr (by omega)) hle1).trans_eq
            (by rw [Real.log_pow]; ring)
        have h2' : Real.log (K : ℝ) ≤ 2 * Real.log ((j₀ + K - 1 : ℕ) : ℝ) :=
          (Real.log_le_log (Nat.cast_pos.mpr (by omega)) hle2).trans_eq
            (by rw [Real.log_pow]; ring)
        exact ⟨Real.log_nonneg (Nat.one_le_cast.mpr (by omega)),
          Real.log_nonneg (Nat.one_le_cast.mpr (by omega)), by linarith, h1⟩
  exact hlin.mul hlog

/-- Asymptotic growth $\log Q_K = \Theta(K \log K)$ for fixed $j_0$. -/
theorem log_primeBlockProd_isTheta (j₀ : ℕ) :
    (fun K : ℕ ↦ Real.log (primeBlockProd j₀ K : ℝ)) =Θ[atTop]
      (fun K : ℕ ↦ (K : ℝ) * Real.log (K : ℝ)) := by
  let C₀ : ℝ := ∑ i ∈ Finset.range j₀, Real.log (Nat.nth Nat.Prime i : ℝ)
  have hlog_eq : ∀ᶠ K : ℕ in atTop, Real.log (primeBlockProd j₀ K : ℝ) =
      Chebyshev.theta (Nat.nth Nat.Prime (j₀ + K - 1) : ℝ) - C₀ :=
    (eventually_ge_atTop 1).mono fun K hK ↦ by
      rw [log_primeBlockProd_eq_sum j₀ K, theta_nth_prime_eq_sum (j₀ + K - 1),
        show j₀ + K - 1 + 1 = j₀ + K by omega]
  have hshift : Tendsto (fun K : ℕ ↦ j₀ + K - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun K hK ↦ by omega⟩
  have hpn_tendsto : Tendsto (fun K : ℕ ↦ Nat.nth Nat.Prime (j₀ + K - 1)) atTop atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop.comp hshift
  have htheta_comp :
      (fun K : ℕ ↦ Chebyshev.theta (Nat.nth Nat.Prime (j₀ + K - 1) : ℝ)) =Θ[atTop]
        (fun K : ℕ ↦ (Nat.nth Nat.Prime (j₀ + K - 1) : ℝ)) :=
    ⟨theta_nat_isTheta_id.1.comp_tendsto hpn_tendsto,
      theta_nat_isTheta_id.2.comp_tendsto hpn_tendsto⟩
  have htheta_tendsto :
      Tendsto (fun K : ℕ ↦ Chebyshev.theta (Nat.nth Nat.Prime (j₀ + K - 1) : ℝ)) atTop atTop := by
    obtain ⟨c, hc_pos, hcb⟩ := htheta_comp.2.exists_pos
    refine tendsto_atTop_mono' atTop (hcb.bound.mono fun K hK ↦ ?_)
      ((tendsto_natCast_atTop_atTop.comp hpn_tendsto).const_mul_atTop (by positivity : 0 < 1 / c))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Chebyshev.theta_nonneg _)] at hK
    rw [one_div, inv_mul_le_iff₀ hc_pos]; exact hK
  have hconst_o : (fun _ : ℕ ↦ -C₀) =o[atTop]
      (fun K : ℕ ↦ Chebyshev.theta (Nat.nth Nat.Prime (j₀ + K - 1) : ℝ)) :=
    Asymptotics.isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp htheta_tendsto))
  have hsub_isTheta :
      (fun K : ℕ ↦ Real.log (primeBlockProd j₀ K : ℝ)) =Θ[atTop]
        (fun K : ℕ ↦ Chebyshev.theta (Nat.nth Nat.Prime (j₀ + K - 1) : ℝ)) :=
    Filter.EventuallyEq.trans_isTheta
      (by filter_upwards [hlog_eq] with K hK; simp [hK, sub_eq_add_neg, add_comm])
      hconst_o.right_isTheta_add.symm
  have hpn_isTheta :
      (fun K : ℕ ↦ (Nat.nth Nat.Prime (j₀ + K - 1) : ℝ)) =Θ[atTop]
        (fun K : ℕ ↦ ((j₀ + K - 1 : ℕ) : ℝ) * Real.log ((j₀ + K - 1 : ℕ) : ℝ)) :=
    ⟨nth_prime_isTheta_mul_log.1.comp_tendsto hshift,
      nth_prime_isTheta_mul_log.2.comp_tendsto hshift⟩
  exact ((hsub_isTheta.trans htheta_comp).trans hpn_isTheta).trans (shift_mul_log_isTheta j₀)

/-- Asymptotic growth $K = \Theta(\log N_K / \log \log N_K)$ for $N_K = Q_K - 1$. -/
theorem blockCount_isTheta_log_div_log_log (j₀ : ℕ) :
    (fun K : ℕ ↦ (K : ℝ)) =Θ[atTop]
      (fun K : ℕ ↦ Real.log (primeBlockCutoff j₀ K : ℝ) /
        Real.log (Real.log (primeBlockCutoff j₀ K : ℝ))) := by
  have hQ_two_pow : ∀ K : ℕ, 2 ^ K ≤ primeBlockProd j₀ K := fun K ↦ by
    rw [primeBlockProd_def]
    calc 2 ^ K = ∏ _i : Fin K, 2 := by simp
      _ ≤ _ := Finset.prod_le_prod fun i _ ↦ (shiftedPrimeSeq_prime j₀ K i).two_le
  have hlogQ_tendsto : Tendsto (fun K : ℕ ↦ Real.log (primeBlockProd j₀ K : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_mono
      (fun K ↦ by simpa using Nat.cast_le (α := ℝ).mpr (hQ_two_pow K))
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp tendsto_id))
  have hlogN_isTheta_logQ :
      (fun K : ℕ ↦ Real.log (primeBlockCutoff j₀ K : ℝ)) =Θ[atTop]
        (fun K : ℕ ↦ Real.log (primeBlockProd j₀ K : ℝ)) := by
    refine isTheta_of_ev_nonneg (c := 1 / 2) (C := 1) (by norm_num) ?_
    filter_upwards [eventually_ge_atTop 2, hlogQ_tendsto.eventually_ge_atTop (2 * Real.log 2)]
      with K hK hbig
    have hN4 := four_le_primeBlockCutoff (j₀ := j₀) (K := K) hK
    have hQ2 := two_le_primeBlockProd (j₀ := j₀) (K := K) (by omega)
    have hhalf : (primeBlockProd j₀ K : ℝ) / 2 ≤ primeBlockCutoff j₀ K := by
      rw [primeBlockCutoff_def, Nat.cast_sub (by omega), Nat.cast_one]
      have : (2 : ℝ) ≤ primeBlockProd j₀ K := by exact_mod_cast hQ2
      linarith
    have hlog_ge : Real.log (primeBlockProd j₀ K : ℝ) - Real.log 2 ≤
        Real.log (primeBlockCutoff j₀ K : ℝ) := by
      rw [← Real.log_div (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero]
      exact Real.log_le_log (by positivity) hhalf
    have hN_le_Q : (primeBlockCutoff j₀ K : ℝ) ≤ primeBlockProd j₀ K := by
      rw [primeBlockCutoff_def]; exact_mod_cast Nat.sub_le (primeBlockProd j₀ K) 1
    exact ⟨Real.log_nonneg (Nat.one_le_cast.mpr (by omega)),
      Real.log_nonneg (Nat.one_le_cast.mpr (by omega)), by linarith,
      (Real.log_le_log (Nat.cast_pos.mpr (by omega)) hN_le_Q).trans_eq (one_mul _).symm⟩
  have hlogN_isTheta := hlogN_isTheta_logQ.trans (log_primeBlockProd_isTheta j₀)
  obtain ⟨c₁, hc₁_pos, hc₁_bound⟩ := hlogN_isTheta.2.exists_pos
  obtain ⟨c₂, hc₂_pos, hc₂_bound⟩ := hlogN_isTheta.1.exists_pos
  have hlogK_tendsto : Tendsto (fun K : ℕ ↦ Real.log (K : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglogN_isTheta :
      (fun K : ℕ ↦ Real.log (Real.log (primeBlockCutoff j₀ K : ℝ))) =Θ[atTop]
        (fun K : ℕ ↦ Real.log (K : ℝ)) := by
    refine isTheta_of_ev_nonneg (c := 1 / 2) (C := 3) (by norm_num) ?_
    filter_upwards [hc₁_bound.bound, hc₂_bound.bound, eventually_ge_atTop 4,
      hlogK_tendsto.eventually_ge_atTop (|Real.log c₂|),
      hlogK_tendsto.eventually_ge_atTop (2 * |Real.log (1 / c₁)|)]
      with K hK1 hK2 hK4 hbig2 hbig1
    have hN4 := four_le_primeBlockCutoff (j₀ := j₀) (K := K) (by omega)
    have hlogN_gt1 := one_lt_log_of_four_le
      (show (4 : ℝ) ≤ (primeBlockCutoff j₀ K : ℝ) by exact_mod_cast hN4)
    have hlogK_ge1 := one_lt_log_of_four_le (show (4 : ℝ) ≤ K by exact_mod_cast hK4)
    have hK_nn : 0 ≤ (K : ℝ) * Real.log K := mul_nonneg (Nat.cast_nonneg K) (by linarith)
    rw [Real.norm_of_nonneg hK_nn, Real.norm_of_nonneg (by linarith)] at hK1
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hK_nn] at hK2
    have hmul_ge : (1 / c₁) * (K : ℝ) ≤ Real.log (primeBlockCutoff j₀ K : ℝ) := by
      rw [one_div, inv_mul_le_iff₀ hc₁_pos]; nlinarith
    have hlog_ge : Real.log (1 / c₁) + Real.log K ≤
        Real.log (Real.log (primeBlockCutoff j₀ K : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) hmul_ge
    have hprod_le : Real.log (primeBlockCutoff j₀ K : ℝ) ≤ c₂ * (K : ℝ) ^ 2 := by
      have : Real.log (K : ℝ) ≤ K :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      nlinarith
    have hlog_ub : Real.log (Real.log (primeBlockCutoff j₀ K : ℝ)) ≤ 3 * Real.log K := by
      have h1 : Real.log (Real.log (primeBlockCutoff j₀ K : ℝ)) ≤ Real.log c₂ + 2 * Real.log K :=
        (Real.log_le_log (by linarith) hprod_le).trans_eq
          (by rw [Real.log_mul hc₂_pos.ne' (by positivity), Real.log_pow]; norm_num)
      linarith [le_abs_self (Real.log c₂)]
    exact ⟨Real.log_nonneg hlogN_gt1.le, by linarith,
      by linarith [neg_abs_le (Real.log (1 / c₁))], hlog_ub⟩
  have heq : (fun K : ℕ ↦ ((K : ℝ) * Real.log K) / Real.log K) =ᶠ[atTop]
      (fun K : ℕ ↦ (K : ℝ)) :=
    (eventually_ge_atTop 2).mono fun K hK ↦ by
      have hne : Real.log (K : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < K))).ne'
      field_simp [hne]
  exact ((hlogN_isTheta.div hloglogN_isTheta).trans_eventuallyEq heq).symm

/-- For every $\eta > 0$ and starting prime index $j_0$, there exist $c \in (0, 1)$ and $K_0 \geq
2$ such that for all $K \geq K_0$, $N_K \geq 3$ and
$N_K^{c / \log \log N_K} \leq (1 + \eta)^K - 1$. -/
theorem exists_exp_rate_le_pow_sub_one (j₀ : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧
      ∀ K : ℕ, K₀ ≤ K →
        3 ≤ primeBlockCutoff j₀ K ∧
        (primeBlockCutoff j₀ K : ℝ) ^ (c / Real.log (Real.log (primeBlockCutoff j₀ K : ℝ))) ≤
          (1 + η) ^ K - 1 := by
  have hlog_eta_pos : 0 < Real.log (1 + η) := Real.log_pos (by linarith)
  let a : ℝ := Real.log (1 + η) / 2; have ha_pos : 0 < a := by positivity
  obtain ⟨C, hC_pos, hC_bound⟩ := (blockCount_isTheta_log_div_log_log j₀).2.exists_pos
  rw [Asymptotics.isBigOWith_iff, eventually_atTop] at hC_bound
  rcases hC_bound with ⟨K₁, hK₁⟩
  let c : ℝ := min (1 / 2) (a / (2 * C))
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hcC_le : c * C ≤ a := (mul_le_mul_of_nonneg_right (min_le_right _ _) hC_pos.le).trans
    (by field_simp [hC_pos.ne']; linarith)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp ((Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha_pos)).eventually_ge_atTop 2)
  refine ⟨c, hc_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num),
    max 2 (max K₁ K₂), le_max_left _ _, fun K hK ↦ ?_⟩
  have hN4 : 4 ≤ primeBlockCutoff j₀ K := four_le_primeBlockCutoff (le_trans (le_max_left _ _) hK)
  refine ⟨by omega, ?_⟩
  have hN_pos : (0 : ℝ) < (primeBlockCutoff j₀ K : ℝ) := by positivity
  have hloglog_pos : 0 < Real.log (Real.log (primeBlockCutoff j₀ K : ℝ)) := Real.log_pos
    (one_lt_log_of_four_le (show (4 : ℝ) ≤ (primeBlockCutoff j₀ K : ℝ) by exact_mod_cast hN4))
  have hC_K := hK₁ K (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK)
  rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (by omega)))
    hloglog_pos.le), Real.norm_of_nonneg (Nat.cast_nonneg K)] at hC_K
  have hexp_le : Real.exp (c * (Real.log (primeBlockCutoff j₀ K : ℝ) /
        Real.log (Real.log (primeBlockCutoff j₀ K : ℝ)))) ≤ Real.exp (a * (K : ℝ)) :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hC_K hc_pos.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcC_le (Nat.cast_nonneg K)))
  have hy2 : 2 ≤ Real.exp (a * (K : ℝ)) :=
    hK₂ K (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK)
  have hpow_eta : (Real.exp (a * (K : ℝ))) ^ 2 = (1 + η) ^ K := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (a * (K : ℝ)) = (K : ℝ) * Real.log (1 + η) by
      simp only [Nat.cast_ofNat, a]; ring, Real.exp_nat_mul, Real.exp_log (by linarith)]
  rw [Real.rpow_def_of_pos hN_pos, mul_div_assoc', mul_comm _ c, ← mul_div_assoc', ← hpow_eta]
  exact hexp_le.trans (by nlinarith)

end

end Papers.arxiv_2609_16426
