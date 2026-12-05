module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhadip Rana, Sanku Paul, Mrinal Kanti
   Mandal, "An Ideal Random Number Generator Based on Quantum Fluctuations and Rotating Wheel
   for Secure Image Encryption", arXiv:2603.13472v1, https://arxiv.org/abs/2603.13472v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2603_13472.Defs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rotating Wheel Initialization, Dynamic Rotation, and Ideal Entropy

Formalization of the rotating-wheel random number generator (§3.1–§3.3, `main.tex:82–127`,
and Abstract, `main.tex:32`, of `arXiv:2603.13472`).

## Main definitions

- `Papers.arxiv_2603_13472.initWheel`, `swapWheelArray`: sequential-swap wheel initialization
  $w(i) \leftrightarrow w(P(i))$ for $i = 0, \dots, 255$ (§3.1, `main.tex:88`).
- `Papers.arxiv_2603_13472.wheelShiftConst`, `wheelShiftAccel`: constant-increment
  ($t \delta \bmod 256$) and accelerating ($\delta \cdot t(t+1)/2 \bmod 256$) rotation schedules
  (§3.3, `main.tex:124–127`).
- `Papers.arxiv_2603_13472.wheelSample`, `wheelOutputPMF`: 4-tap sampling over a 256-iteration
  cycle and its empirical byte distribution (`PMF (BitVec 8)`).

## Main results

- `Papers.arxiv_2603_13472.swapWheelArray_bijective`: sequential wheel swapping always yields a
  bijection on `Fin 256`.
- `Papers.arxiv_2603_13472.natDist_le_xor`, `one_le_rotationDelta`, `rotationDelta_le_255`:
  $|x - y| \le x \oplus y$ for all $x, y \in \mathbb{N}$, hence $1 \le \delta \le 255$ whenever
  $x_0 \ne y_0$.
- `Papers.arxiv_2603_13472.triangular_mod_pow_two_bijective`: the triangular map
  $t \mapsto t(t+1)/2 \bmod 2^k$ is a bijection on `Fin (2 ^ k)`.
- `Papers.arxiv_2603_13472.wheelOutput_entropy_eq_eight_const` and
  `wheelOutput_entropy_eq_eight_accel`: for any odd $\delta$, any wheel permutation $w$, and any
  tap tuple, the 4-tap output distribution is strictly uniform on `BitVec 8` with exact Shannon
  entropy $8$ bits (reusing `Cslib.Probability.PMF.entropy`).
- `Papers.arxiv_2603_13472.wheelOutput_entropy_le_seven_const` and
  `wheelOutput_entropy_le_seven_accel`: sharpness theorem showing that when $\delta$ is even and
  all four taps share the same parity, the output support has size $\le 128$ and entropy is at
  most $7 < 8$.
-/

public section

namespace Papers.arxiv_2603_13472

/-- Sequential-swap wheel initialization returning a permutation of `Fin 256`
(§3.1, Eq. 4, `main.tex:88`): starting from the identity wheel, sequentially swap positions
$i$ and $P(i)$ for $i = 0, \dots, 255$. -/
def initWheel (P : Fin 256 → Fin 256) : Equiv.Perm (Fin 256) :=
  (List.finRange 256).foldl (fun w i ↦ w * Equiv.swap i (P i)) 1

/-- Raw function-level sequential-swap wheel initialization matching $w(i) \leftrightarrow w(P(i))$
directly on arrays `Fin 256 → Fin 256` (§3.1, `main.tex:88`). -/
def swapWheelArray (P : Fin 256 → Fin 256) : Fin 256 → Fin 256 :=
  (List.finRange 256).foldl (fun w i j ↦ w (Equiv.swap i (P i) j)) id

private theorem foldl_swapWheelArray_eq (P : Fin 256 → Fin 256) (l : List (Fin 256))
    (w : Equiv.Perm (Fin 256)) :
    l.foldl (fun f i j ↦ f (Equiv.swap i (P i) j)) (⇑w) =
      ⇑(l.foldl (fun σ i ↦ σ * Equiv.swap i (P i)) w) := by
  induction l generalizing w with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact ih (w * Equiv.swap a (P a))

/-- The raw sequential-swap wheel array equals the coercion of the permutation `initWheel P`. -/
theorem swapWheelArray_eq_initWheel (P : Fin 256 → Fin 256) :
    swapWheelArray P = ⇑(initWheel P) :=
  foldl_swapWheelArray_eq P (List.finRange 256) 1

/-- Sequential wheel swapping always yields a bijection on `Fin 256`, preserving all 256
distinct byte values (§3.1, `main.tex:85–90`). -/
theorem swapWheelArray_bijective (P : Fin 256 → Fin 256) :
    Function.Bijective (swapWheelArray P) := by
  rw [swapWheelArray_eq_initWheel]
  exact (initWheel P).bijective

/-- Universal bitwise inequality: $|x - y| \le x \oplus y$ for all $x, y \in \mathbb{N}$. -/
theorem natDist_le_xor : ∀ x y : ℕ, Nat.dist x y ≤ x ^^^ y := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro y
    by_cases hx0 : x = 0
    · subst hx0
      simp [Nat.dist]
    have hrec : Nat.dist (x / 2) (y / 2) ≤ (x / 2) ^^^ (y / 2) :=
      ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx0) (by decide)) (y / 2)
    have hxor_div : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor, ← Nat.testBit_succ, ← Nat.testBit_succ, ← Nat.testBit_succ,
        Nat.testBit_xor]
    have hxor_bit0 : (x ^^^ y) % 2 = (x % 2) ^^^ (y % 2) := by
      have h0 := Nat.testBit_xor x y 0
      simp only [Nat.testBit_zero] at h0
      have hxm : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hym : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hzm : (x ^^^ y) % 2 = 0 ∨ (x ^^^ y) % 2 = 1 := Nat.mod_two_eq_zero_or_one (x ^^^ y)
      rcases hxm with hx1 | hx1 <;> rcases hym with hy1 | hy1 <;> rcases hzm with hz1 | hz1 <;>
        simp [hx1, hy1, hz1] at h0 ⊢
    have hdist_def : Nat.dist x y = (x - y) + (y - x) := rfl
    have hdist_half : Nat.dist (x / 2) (y / 2) = (x / 2 - y / 2) + (y / 2 - x / 2) := rfl
    rw [hdist_def]
    rw [hdist_half] at hrec
    have hxmod : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
    have hymod : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
    rcases hxmod with hxm | hxm <;> rcases hymod with hym | hym
    · have h0 : (x % 2) ^^^ (y % 2) = 0 := by rw [hxm, hym]; decide
      omega
    · have h1 : (x % 2) ^^^ (y % 2) = 1 := by rw [hxm, hym]; decide
      omega
    · have h1 : (x % 2) ^^^ (y % 2) = 1 := by rw [hxm, hym]; decide
      omega
    · have h0 : (x % 2) ^^^ (y % 2) = 0 := by rw [hxm, hym]; decide
      omega

/-- Whenever $x_0 \ne y_0$, the dynamic rotation increment satisfies $\delta \ge 1$
(§3.3, `main.tex:125`). -/
theorem one_le_rotationDelta {x0 y0 : Fin 256} (hxy : x0 ≠ y0) :
    1 ≤ rotationDelta x0 y0 := by
  rw [rotationDelta_eq]
  have hne : x0.val ≠ y0.val := fun h ↦ hxy (Fin.ext h)
  have hpos : 0 < Nat.dist x0.val y0.val := by
    simp only [Nat.dist]
    omega
  exact Nat.div_pos (natDist_le_xor x0.val y0.val) hpos

/-- For all $x_0, y_0 \in \mathrm{Fin}\ 256$, $\delta \le 255$. -/
theorem rotationDelta_le_255 (x0 y0 : Fin 256) :
    rotationDelta x0 y0 ≤ 255 := by
  rw [rotationDelta_eq]
  have hlt : x0.val ^^^ y0.val < 2 ^ 8 := Nat.xor_lt_two_pow x0.isLt y0.isLt
  have hdiv : (x0.val ^^^ y0.val) / Nat.dist x0.val y0.val ≤ x0.val ^^^ y0.val :=
    Nat.div_le_self _ _
  omega

/-- Triangular-number bijection modulo $2^k$: the map $t \mapsto t(t+1)/2 \bmod 2^k$ is a
bijection on `Fin (2 ^ k)` for every $k \in \mathbb{N}$. -/
theorem triangular_mod_pow_two_bijective (k : ℕ) :
    Function.Bijective (fun t : Fin (2 ^ k) ↦ Fin.ofNat (2 ^ k) (t.val * (t.val + 1) / 2)) := by
  rw [← Finite.injective_iff_bijective]
  intro a b hab
  have hmod : a.val * (a.val + 1) / 2 % 2 ^ k = b.val * (b.val + 1) / 2 % 2 ^ k := by
    simpa [Fin.ext_iff, Fin.ofNat] using hab
  suffices hle : ∀ u v : Fin (2 ^ k), u.val ≤ v.val →
      u.val * (u.val + 1) / 2 % 2 ^ k = v.val * (v.val + 1) / 2 % 2 ^ k → u = v by
    rcases le_total a.val b.val with h | h
    · exact hle a b h hmod
    · exact (hle b a h hmod.symm).symm
  intro u v huv heq
  have heven_u : 2 ∣ u.val * (u.val + 1) := Nat.even_mul_succ_self u.val |>.two_dvd
  have heven_v : 2 ∣ v.val * (v.val + 1) := Nat.even_mul_succ_self v.val |>.two_dvd
  have hdvd_half : 2 ^ k ∣ (v.val * (v.val + 1) / 2 - u.val * (u.val + 1) / 2) := by
    have hle_tri : u.val * (u.val + 1) / 2 ≤ v.val * (v.val + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul huv (Nat.succ_le_succ huv))
    have hdiv_u := Nat.div_add_mod (u.val * (u.val + 1) / 2) (2 ^ k)
    have hdiv_v := Nat.div_add_mod (v.val * (v.val + 1) / 2) (2 ^ k)
    refine ⟨v.val * (v.val + 1) / 2 / 2 ^ k - u.val * (u.val + 1) / 2 / 2 ^ k, ?_⟩
    rw [Nat.mul_sub]
    omega
  have hdvd_full : 2 ^ (k + 1) ∣ (v.val - u.val) * (v.val + u.val + 1) := by
    have hfactor : 2 * (v.val * (v.val + 1) / 2 - u.val * (u.val + 1) / 2) =
        (v.val - u.val) * (v.val + u.val + 1) := by
      have hu2 : 2 * (u.val * (u.val + 1) / 2) = u.val * (u.val + 1) :=
        Nat.mul_div_cancel' heven_u
      have hv2 : 2 * (v.val * (v.val + 1) / 2) = v.val * (v.val + 1) :=
        Nat.mul_div_cancel' heven_v
      zify [huv, Nat.div_le_div_right (Nat.mul_le_mul huv (Nat.succ_le_succ huv))]
      have hu2z : (2 : ℤ) * ↑(u.val * (u.val + 1) / 2) = ↑u.val * (↑u.val + 1) := by
        exact_mod_cast hu2
      have hv2z : (2 : ℤ) * ↑(v.val * (v.val + 1) / 2) = ↑v.val * (↑v.val + 1) := by
        exact_mod_cast hv2
      linarith [show (↑v.val - ↑u.val) * (↑v.val + ↑u.val + 1 : ℤ) =
        ↑v.val * (↑v.val + 1) - ↑u.val * (↑u.val + 1) by ring]
    rw [← hfactor, pow_succ']
    exact mul_dvd_mul_left 2 hdvd_half
  have hodd_sum : Odd ((v.val - u.val) + (v.val + u.val + 1)) := by
    refine ⟨v.val, ?_⟩
    omega
  by_cases hodd_diff : Odd (v.val - u.val)
  · have hcop : Nat.Coprime (2 ^ (k + 1)) (v.val - u.val) :=
      Nat.Coprime.pow_left (k + 1) (Nat.coprime_two_left.mpr hodd_diff)
    have hdvd2 : 2 ^ (k + 1) ∣ v.val + u.val + 1 := hcop.dvd_of_dvd_mul_left hdvd_full
    have hpos : 0 < v.val + u.val + 1 := by omega
    have hle2 : 2 ^ (k + 1) ≤ v.val + u.val + 1 := Nat.le_of_dvd hpos hdvd2
    have hlt2 : v.val + u.val + 1 < 2 ^ (k + 1) := by
      have hu := u.isLt
      have hv := v.isLt
      rw [pow_succ']
      omega
    omega
  · have hodd_plus : Odd (v.val + u.val + 1) := by
      rw [Nat.not_odd_iff_even] at hodd_diff
      rcases hodd_diff with ⟨m, hm⟩
      rcases hodd_sum with ⟨r, hr⟩
      refine ⟨r - m, ?_⟩
      omega
    have hcop : Nat.Coprime (2 ^ (k + 1)) (v.val + u.val + 1) :=
      Nat.Coprime.pow_left (k + 1) (Nat.coprime_two_left.mpr hodd_plus)
    have hdvd1 : 2 ^ (k + 1) ∣ v.val - u.val := hcop.dvd_of_dvd_mul_right hdvd_full
    by_cases hzero : v.val - u.val = 0
    · exact Fin.ext (by omega)
    · have hle1 : 2 ^ (k + 1) ≤ v.val - u.val := Nat.le_of_dvd (Nat.pos_of_ne_zero hzero) hdvd1
      have hlt1 : v.val - u.val < 2 ^ (k + 1) := by
        have hv := v.isLt
        rw [pow_succ']
        omega
      omega

/-- Constant-increment wheel rotation schedule: shift at iteration $t$ is $t \cdot \delta \bmod 256$
(§3.3, `main.tex:124–127`). -/
def wheelShiftConst (δ : ℕ) (t : Fin 256) : Fin 256 :=
  Fin.ofNat 256 (t.val * δ)

/-- Linearly accelerating wheel rotation schedule: shift at iteration $t$ is
$\delta \cdot t(t+1)/2 \bmod 256$ (§3.3, `main.tex:124–127`). -/
def wheelShiftAccel (δ : ℕ) (t : Fin 256) : Fin 256 :=
  Fin.ofNat 256 (δ * (t.val * (t.val + 1) / 2))

/-- Value formula for `wheelShiftConst`. -/
theorem wheelShiftConst_val (δ : ℕ) (t : Fin 256) :
    (wheelShiftConst δ t).val = t.val * δ % 256 := by rfl

/-- Value formula for `wheelShiftAccel`. -/
theorem wheelShiftAccel_val (δ : ℕ) (t : Fin 256) :
    (wheelShiftAccel δ t).val = δ * (t.val * (t.val + 1) / 2) % 256 := by rfl

private theorem mul_odd_mod_256_bijective {δ : ℕ} (hδ : Odd δ) :
    Function.Bijective (fun x : Fin 256 ↦ Fin.ofNat 256 (δ * x.val)) := by
  rw [← Finite.injective_iff_bijective]
  intro a b hab
  have hmod : δ * a.val % 256 = δ * b.val % 256 := by
    simpa [Fin.ext_iff, Fin.ofNat] using hab
  have hcop : Nat.Coprime 256 δ := by
    have h2 : Nat.Coprime 2 δ := Nat.coprime_two_left.mpr hδ
    simpa [show (256 : ℕ) = 2 ^ 8 by decide] using h2.pow_left 8
  suffices hle : ∀ u v : Fin 256, u.val ≤ v.val →
      δ * u.val % 256 = δ * v.val % 256 → u = v by
    rcases le_total a.val b.val with h | h
    · exact hle a b h hmod
    · exact (hle b a h hmod.symm).symm
  intro u v huv heq
  have hdvd : 256 ∣ δ * (v.val - u.val) := by
    rw [Nat.mul_sub, Nat.dvd_iff_mod_eq_zero]
    have : δ * u.val ≤ δ * v.val := Nat.mul_le_mul_left δ huv
    omega
  have hdvd' : 256 ∣ v.val - u.val := hcop.dvd_of_dvd_mul_left hdvd
  have hlt : v.val - u.val < 256 := by omega
  by_cases h0 : v.val - u.val = 0
  · exact Fin.ext (by omega)
  · have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd'
    omega

/-- For any odd $\delta$, the constant-increment shift $t \mapsto t\delta \bmod 256$ is a
bijection. -/
theorem wheelShiftConst_bijective {δ : ℕ} (hδ : Odd δ) :
    Function.Bijective (wheelShiftConst δ) := by
  have h := mul_odd_mod_256_bijective hδ
  have heq : wheelShiftConst δ = fun t : Fin 256 ↦ Fin.ofNat 256 (δ * t.val) := by
    funext t
    apply Fin.ext
    simp [wheelShiftConst_val, mul_comm]
  rwa [heq]

/-- For any odd $\delta$, the accelerating triangular shift $t \mapsto \delta t(t+1)/2 \bmod 256$
is bijective on `Fin 256`. -/
theorem wheelShiftAccel_bijective {δ : ℕ} (hδ : Odd δ) :
    Function.Bijective (wheelShiftAccel δ) := by
  have htri := triangular_mod_pow_two_bijective 8
  have hmul := mul_odd_mod_256_bijective hδ
  have hcomp : wheelShiftAccel δ =
      (fun x : Fin 256 ↦ Fin.ofNat 256 (δ * x.val)) ∘
        (fun t : Fin 256 ↦ Fin.ofNat 256 (t.val * (t.val + 1) / 2)) := by
    funext t
    apply Fin.ext
    change δ * (t.val * (t.val + 1) / 2) % 256 =
      δ * (t.val * (t.val + 1) / 2 % 256) % 256
    simp [Nat.mul_mod]
  rw [hcomp]
  exact hmul.comp htri

/-- Multi-tap wheel sample at iteration `iter : Fin 256` and tap `tap : Fin 4`
(§3.2–§3.3, `main.tex:98–127`). -/
def wheelSample (shift : Fin 256 → Fin 256) (w : Equiv.Perm (Fin 256)) (taps : TapTuple)
    (iter : Fin 256) (tap : Fin 4) : BitVec 8 :=
  byteEquivFin.symm (w (taps.get tap + shift iter))

/-- Empirical byte distribution (`PMF (BitVec 8)`) of a full 256-iteration (1024-byte)
four-tap rotating-wheel cycle. -/
noncomputable def wheelOutputPMF (shift : Fin 256 → Fin 256) (w : Equiv.Perm (Fin 256))
    (taps : TapTuple) : PMF (BitVec 8) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin 256 × Fin 4)).map
    (fun p ↦ wheelSample shift w taps p.1 p.2)

/-- Whenever `shift` is bijective on `Fin 256`, every byte in `BitVec 8` occurs with exact
uniform probability $1 / 256$ over a 256-iteration 4-tap cycle (flat histogram). -/
theorem wheelOutputPMF_eq_uniform_of_bijective {shift : Fin 256 → Fin 256}
    (hshift : Function.Bijective shift) (w : Equiv.Perm (Fin 256)) (taps : TapTuple) :
    wheelOutputPMF shift w taps = Cslib.Probability.PMF.uniformOfFintype (BitVec 8) := by
  classical
  ext b
  rw [wheelOutputPMF, PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype]
  simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [Fintype.sum_prod_type_right]
  have htap : ∀ j : Fin 4,
      (∑ iter : Fin 256,
        if b = wheelSample shift w taps iter j then
          (Fintype.card (Fin 256 × Fin 4) : ENNReal)⁻¹
        else 0) = (Fintype.card (Fin 256 × Fin 4) : ENNReal)⁻¹ := by
    intro j
    have hbij : Function.Bijective (fun iter : Fin 256 ↦ wheelSample shift w taps iter j) := by
      have h2 : Function.Bijective (fun x : Fin 256 ↦ taps.get j + x) :=
        (Equiv.addLeft (taps.get j)).bijective
      exact byteEquivFin.symm.bijective.comp (w.bijective.comp (h2.comp hshift))
    obtain ⟨i₀, hi₀⟩ := hbij.2 b
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro i _ hne
      have hne' : b ≠ wheelSample shift w taps i j := by
        rw [← hi₀]
        exact fun h ↦ hne (hbij.1 h.symm)
      simp [hne']
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  simp_rw [htap]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcard1 : Fintype.card (Fin 256 × Fin 4) = 1024 := by
    simp [Fintype.card_prod]
  rw [hcard1, card_bitVec8]
  have h1024 : ((1024 : ℕ) : ENNReal) = 4 * 256 := by norm_num
  rw [h1024, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc]
  simp only [Nat.cast_ofNat]
  rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Ideal Shannon entropy $= 8$ bits for any bijective wheel rotation schedule
(Abstract, `main.tex:32`). -/
theorem wheelOutput_entropy_eq_eight_of_bijective {shift : Fin 256 → Fin 256}
    (hshift : Function.Bijective shift) (w : Equiv.Perm (Fin 256)) (taps : TapTuple) :
    Cslib.Probability.PMF.entropy (wheelOutputPMF shift w taps) = 8 := by
  rw [wheelOutputPMF_eq_uniform_of_bijective hshift w taps,
    Cslib.Probability.PMF.entropy_uniform, card_bitVec8]
  have hcard : ((256 : ℕ) : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
  rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  norm_num

/-- Constant-increment rotating wheel achieves ideal Shannon entropy $8$ when $\delta$ is odd. -/
theorem wheelOutput_entropy_eq_eight_const {δ : ℕ} (hδ : Odd δ)
    (w : Equiv.Perm (Fin 256)) (taps : TapTuple) :
    Cslib.Probability.PMF.entropy (wheelOutputPMF (wheelShiftConst δ) w taps) = 8 :=
  wheelOutput_entropy_eq_eight_of_bijective (wheelShiftConst_bijective hδ) w taps

/-- Accelerating (triangular) rotating wheel achieves ideal Shannon entropy $8$ whenever
$\delta$ is odd. -/
theorem wheelOutput_entropy_eq_eight_accel {δ : ℕ} (hδ : Odd δ)
    (w : Equiv.Perm (Fin 256)) (taps : TapTuple) :
    Cslib.Probability.PMF.entropy (wheelOutputPMF (wheelShiftAccel δ) w taps) = 8 :=
  wheelOutput_entropy_eq_eight_of_bijective (wheelShiftAccel_bijective hδ) w taps

/-- General entropy upper bound whenever all rotated tap positions preserve a fixed parity bit:
the output support has cardinality at most $128$, bounding Shannon entropy by $7 < 8$. -/
theorem wheelOutput_entropy_le_seven_of_parity {shift : Fin 256 → Fin 256}
    (w : Equiv.Perm (Fin 256)) (taps : TapTuple) (parity : ℕ) (hpar : parity < 2)
    (hshift_even : ∀ t : Fin 256, (shift t).val % 2 = 0)
    (htaps_par : ∀ j : Fin 4, (taps.get j).val % 2 = parity) :
    Cslib.Probability.PMF.entropy (wheelOutputPMF shift w taps) ≤ 7 := by
  let g : Fin 128 → BitVec 8 := fun k ↦
    byteEquivFin.symm (w ⟨2 * k.val + parity, by omega⟩)
  let h : Fin 256 × Fin 4 → Fin 128 := fun p ↦
    ⟨(taps.get p.2 + shift p.1).val / 2, by omega⟩
  have hfactor : (fun p : Fin 256 × Fin 4 ↦ wheelSample shift w taps p.1 p.2) = g ∘ h := by
    funext p
    simp only [wheelSample, Function.comp_apply, g, h]
    congr 2
    apply Fin.ext
    have hadd : (taps.get p.2 + shift p.1).val =
        ((taps.get p.2).val + (shift p.1).val) % 256 := rfl
    have hmod2 : (taps.get p.2 + shift p.1).val % 2 = parity := by
      rw [hadd]
      have h256 : ((taps.get p.2).val + (shift p.1).val) % 256 % 2 =
          ((taps.get p.2).val + (shift p.1).val) % 2 := Nat.mod_mod_of_dvd _ (by decide)
      rw [h256, Nat.add_mod, htaps_par p.2, hshift_even p.1]
      omega
    change (taps.get p.2 + shift p.1).val = 2 * ((taps.get p.2 + shift p.1).val / 2) + parity
    omega
  rw [wheelOutputPMF, hfactor, ← PMF.map_comp]
  have hle1 := Cslib.Probability.PMF.entropy_map_le
    ((Cslib.Probability.PMF.uniformOfFintype (Fin 256 × Fin 4)).map h) g
  have hle2 := Cslib.Probability.PMF.entropy_le_log_card
    ((Cslib.Probability.PMF.uniformOfFintype (Fin 256 × Fin 4)).map h)
  have hlog : Real.logb 2 (Fintype.card (Fin 128) : ℝ) = 7 := by
    have h128 : (Fintype.card (Fin 128) : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
    rw [h128, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    norm_num
  linarith

/-- Sharpness for even $\delta$ (constant-increment schedule): if $\delta$ is even and all four
taps share the same parity, wheel entropy is at most $7 < 8$. -/
theorem wheelOutput_entropy_le_seven_const {δ : ℕ} (hδ : Even δ)
    (w : Equiv.Perm (Fin 256)) (taps : TapTuple) (parity : ℕ) (hpar : parity < 2)
    (htaps_par : ∀ j : Fin 4, (taps.get j).val % 2 = parity) :
    Cslib.Probability.PMF.entropy (wheelOutputPMF (wheelShiftConst δ) w taps) ≤ 7 := by
  refine wheelOutput_entropy_le_seven_of_parity w taps parity hpar (fun t ↦ ?_) htaps_par
  rw [wheelShiftConst_val, Nat.mod_mod_of_dvd _ (by decide)]
  rcases hδ with ⟨m, rfl⟩
  have h2 : t.val * (m + m) = 2 * (t.val * m) := by ring
  rw [h2]
  omega

/-- Sharpness for even $\delta$ (accelerating triangular schedule): if $\delta$ is even and all
four taps share the same parity, wheel entropy is at most $7 < 8$. -/
theorem wheelOutput_entropy_le_seven_accel {δ : ℕ} (hδ : Even δ)
    (w : Equiv.Perm (Fin 256)) (taps : TapTuple) (parity : ℕ) (hpar : parity < 2)
    (htaps_par : ∀ j : Fin 4, (taps.get j).val % 2 = parity) :
    Cslib.Probability.PMF.entropy (wheelOutputPMF (wheelShiftAccel δ) w taps) ≤ 7 := by
  refine wheelOutput_entropy_le_seven_of_parity w taps parity hpar (fun t ↦ ?_) htaps_par
  rw [wheelShiftAccel_val, Nat.mod_mod_of_dvd _ (by decide)]
  rcases hδ with ⟨m, rfl⟩
  have h2 : (m + m) * (t.val * (t.val + 1) / 2) = 2 * (m * (t.val * (t.val + 1) / 2)) := by ring
  rw [h2]
  omega

end Papers.arxiv_2603_13472
