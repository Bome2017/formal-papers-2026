module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baby C. J., Kamalika Bhattacharjee,
   "Algebraic Characterization of Reversible First Degree Cellular Automata over
   $\mathbb{Z}_d$", arXiv:2603.05253, https://arxiv.org/abs/2603.05253. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05253.Defs

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

/-!
# Sufficiency of the Algebraic Reversibility Conditions for FDCAs

Proof of the sufficiency ("if") direction of Theorem 1 in
Section 3 of Baby C. J. and Kamalika Bhattacharjee,
"Algebraic Characterization of Reversible First Degree Cellular Automata over $\mathbb{Z}_d$"
(`arXiv:2603.05253`).

## Strategy

1. **Prime-power modulus $d = p^e$**: When $p \nmid c_5$, $p \mid c_0, c_1, c_2, c_3$, and
   $p \mid c_4 c_6$ (hence $p \mid c_4$ or $p \mid c_6$), we prove injectivity of $G_n$ on
   $(\mathbb{Z}_{p^e})^n$ by Hensel-style induction on $k \le e$. Given
   $u \equiv v \pmod{p^k}$, every nonlinear term vanishes in the difference modulo $p^{k+1}$,
   and whichever of $c_4$ or $c_6$ is divisible by $p$ also vanishes modulo $p^{k+1}$, leaving
   a triangular linear system with invertible diagonal $c_5$ that forces
   $u \equiv v \pmod{p^{k+1}}$.
2. **General modulus $d \ge 1$**: Strong induction on $d$ splitting off the prime-power factor
   `ordProj[p] d` from its coprime cofactor `ordCompl[p] d` via the Chinese Remainder Theorem
   (`FDCARule.isReversibleAt_mul_iff_of_coprime`).

## Main results

- `isReversibleAt_prime_pow`: sufficiency over prime-power moduli $\mathbb{Z}_{p^e}$.
- `isReversible_of_satisfiesReversibilityConditions`: full sufficiency over $\mathbb{Z}_d$ for
  every $d \ge 1$.
-/

public section

namespace Papers.arxiv_2603_05253

/-! ### Integer lifting helpers -/

private lemma dvd_mul_sub_mul {m a b a' b' : ℤ} (ha : m ∣ a - a') (hb : m ∣ b - b') :
    m ∣ a * b - a' * b' := by
  have heq : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_left ha b) (dvd_mul_of_dvd_right hb a')

private lemma dvd_mul3_sub_mul3 {m a b c a' b' c' : ℤ}
    (ha : m ∣ a - a') (hb : m ∣ b - b') (hc : m ∣ c - c') :
    m ∣ a * b * c - a' * b' * c' :=
  dvd_mul_sub_mul (dvd_mul_sub_mul ha hb) hc

private lemma val_leftNeighbor_eq {d n : ℕ} (u : Fin n → ZMod d) (i : Fin n) :
    ((leftNeighbor u i).val : ℤ) =
      if _ : 0 < i.val then ((u ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).val : ℤ)
      else 0 := by
  by_cases hi : 0 < i.val
  · rw [leftNeighbor_of_pos u hi]
    simp only [hi, ↓reduceDIte]
  · rw [leftNeighbor_of_zero u (by omega)]
    simp only [hi, ↓reduceDIte, ZMod.val_zero, Nat.cast_zero]

private lemma val_rightNeighbor_eq {d n : ℕ} (u : Fin n → ZMod d) (i : Fin n) :
    ((rightNeighbor u i).val : ℤ) =
      if h : i.val + 1 < n then ((u ⟨i.val + 1, h⟩).val : ℤ) else 0 := by
  by_cases hi : i.val + 1 < n
  · rw [rightNeighbor_of_lt u hi]
    simp only [hi, ↓reduceDIte]
  · rw [rightNeighbor_of_not_lt u hi]
    simp only [hi, ↓reduceDIte, ZMod.val_zero, Nat.cast_zero]

/-! ### Prime-power sufficiency via Hensel lifting -/

/-- Over a prime-power state ring `ZMod (p ^ e)`, any FDCA rule satisfying the three algebraic
reversibility conditions is reversible for every lattice size `n`. -/
theorem isReversibleAt_prime_pow {p e : ℕ} (hp : p.Prime) {r : FDCARule (p ^ e)}
    (hr : r.SatisfiesReversibilityConditions) (n : ℕ) : r.IsReversibleAt n := by
  have hpe_ne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  have : NeZero (p ^ e) := ⟨hpe_ne⟩
  rcases Nat.eq_zero_or_pos e with rfl | he_pos
  · have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    rw [r.isReversibleAt_iff_injective]
    intro u v _
    funext i
    exact Subsingleton.elim _ _
  · rcases (r.satisfiesReversibilityConditions_iff).mp hr with ⟨hc5_gcd, hc0, hc1, hc2, hc3, hc46⟩
    have hp_dvd_pe : p ∣ p ^ e := dvd_pow_self p (Nat.pos_iff_ne_zero.mp he_pos)
    have hp_dvd_rad : p ∣ radical (p ^ e) := (prime_dvd_radical_iff hpe_ne hp).mpr hp_dvd_pe
    have hc0p : (p : ℤ) ∣ (r.c0.val : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans hp_dvd_rad hc0)
    have hc1p : (p : ℤ) ∣ (r.c1.val : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans hp_dvd_rad hc1)
    have hc2p : (p : ℤ) ∣ (r.c2.val : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans hp_dvd_rad hc2)
    have hc3p : (p : ℤ) ∣ (r.c3.val : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans hp_dvd_rad hc3)
    have hc46p : p ∣ r.c4.val * r.c6.val := dvd_trans hp_dvd_rad hc46
    have hc5_cop : p.Coprime r.c5.val := by
      have hcop_pe : r.c5.val.Coprime (p ^ e) := hc5_gcd
      exact (hcop_pe.coprime_dvd_right hp_dvd_pe).symm
    rw [r.isReversibleAt_iff_injective]
    intro u v huv
    let U : Fin n → ℤ := fun i ↦ (u i).val
    let V : Fin n → ℤ := fun i ↦ (v i).val
    let UL : Fin n → ℤ := fun i ↦ (leftNeighbor u i).val
    let VL : Fin n → ℤ := fun i ↦ (leftNeighbor v i).val
    let UR : Fin n → ℤ := fun i ↦ (rightNeighbor u i).val
    let VR : Fin n → ℤ := fun i ↦ (rightNeighbor v i).val
    let RZ : ℤ → ℤ → ℤ → ℤ := fun x y z ↦
      (r.c0.val : ℤ) * x * y * z + (r.c1.val : ℤ) * x * y +
      (r.c2.val : ℤ) * x * z + (r.c3.val : ℤ) * y * z +
      (r.c4.val : ℤ) * x + (r.c5.val : ℤ) * y + (r.c6.val : ℤ) * z + (r.c7.val : ℤ)
    have hdiff_pe : ∀ i : Fin n,
        (p : ℤ) ^ e ∣ RZ (UL i) (U i) (UR i) - RZ (VL i) (V i) (VR i) := by
      intro i
      have hcast : ((RZ (UL i) (U i) (UR i) - RZ (VL i) (V i) (VR i) : ℤ) : ZMod (p ^ e)) = 0 := by
        rw [Int.cast_sub, r.intCast_val_localRule, r.intCast_val_localRule]
        have hi := congrFun huv i
        exact sub_eq_zero.mpr hi
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).mp hcast
      simpa using hdvd
    -- Hensel lifting: `p ^ k ∣ U i - V i` for all `k ≤ e` and all `i : Fin n`.
    have hlift : ∀ k : ℕ, k ≤ e → ∀ i : Fin n, (p : ℤ) ^ k ∣ U i - V i := by
      intro k
      induction k with
      | zero =>
        intro _ _
        simp
      | succ k ih =>
        intro hke
        have hprev : ∀ i : Fin n, (p : ℤ) ^ k ∣ U i - V i := ih (Nat.le_of_succ_le hke)
        have hprevL : ∀ i : Fin n, (p : ℤ) ^ k ∣ UL i - VL i := by
          intro i
          dsimp [UL, VL]
          rw [val_leftNeighbor_eq, val_leftNeighbor_eq]
          split_ifs
          · exact hprev _
          · simp
        have hprevR : ∀ i : Fin n, (p : ℤ) ^ k ∣ UR i - VR i := by
          intro i
          dsimp [UR, VR]
          rw [val_rightNeighbor_eq, val_rightNeighbor_eq]
          split_ifs
          · exact hprev _
          · simp
        have hlin : ∀ i : Fin n, (p : ℤ) ^ (k + 1) ∣
            (r.c4.val : ℤ) * (UL i - VL i) + (r.c5.val : ℤ) * (U i - V i) +
              (r.c6.val : ℤ) * (UR i - VR i) := by
          intro i
          have htot : (p : ℤ) ^ (k + 1) ∣ RZ (UL i) (U i) (UR i) - RZ (VL i) (V i) (VR i) :=
            dvd_trans (pow_dvd_pow (p : ℤ) hke) (hdiff_pe i)
          have h0 : (p : ℤ) ^ (k + 1) ∣
              (r.c0.val : ℤ) * (UL i * U i * UR i - VL i * V i * VR i) := by
            rw [pow_succ']
            exact mul_dvd_mul hc0p (dvd_mul3_sub_mul3 (hprevL i) (hprev i) (hprevR i))
          have h1 : (p : ℤ) ^ (k + 1) ∣ (r.c1.val : ℤ) * (UL i * U i - VL i * V i) := by
            rw [pow_succ']
            exact mul_dvd_mul hc1p (dvd_mul_sub_mul (hprevL i) (hprev i))
          have h2 : (p : ℤ) ^ (k + 1) ∣ (r.c2.val : ℤ) * (UL i * UR i - VL i * VR i) := by
            rw [pow_succ']
            exact mul_dvd_mul hc2p (dvd_mul_sub_mul (hprevL i) (hprevR i))
          have h3 : (p : ℤ) ^ (k + 1) ∣ (r.c3.val : ℤ) * (U i * UR i - V i * VR i) := by
            rw [pow_succ']
            exact mul_dvd_mul hc3p (dvd_mul_sub_mul (hprev i) (hprevR i))
          have hdecomp :
              (r.c4.val : ℤ) * (UL i - VL i) + (r.c5.val : ℤ) * (U i - V i) +
                (r.c6.val : ℤ) * (UR i - VR i) =
              (RZ (UL i) (U i) (UR i) - RZ (VL i) (V i) (VR i)) -
                ((r.c0.val : ℤ) * (UL i * U i * UR i - VL i * V i * VR i) +
                  (r.c1.val : ℤ) * (UL i * U i - VL i * V i) +
                  (r.c2.val : ℤ) * (UL i * UR i - VL i * VR i) +
                  (r.c3.val : ℤ) * (U i * UR i - V i * VR i)) := by
            dsimp [RZ]
            ring
          rw [hdecomp]
          exact dvd_sub htot (dvd_add (dvd_add (dvd_add h0 h1) h2) h3)
        have hc5_cop_pow : IsCoprime ((p : ℤ) ^ (k + 1)) (r.c5.val : ℤ) := by
          have hnat : (p ^ (k + 1)).Coprime r.c5.val := hc5_cop.pow_left (k + 1)
          have hint : IsCoprime ((p ^ (k + 1) : ℕ) : ℤ) (r.c5.val : ℤ) :=
            Nat.isCoprime_iff_coprime.mpr hnat
          simpa using hint
        rcases hp.dvd_mul.mp hc46p with hc4p | hc6p
        · have hc4z : (p : ℤ) ∣ (r.c4.val : ℤ) := Int.natCast_dvd_natCast.mpr hc4p
          have hright : ∀ i : Fin n, (p : ℤ) ^ (k + 1) ∣
              (r.c5.val : ℤ) * (U i - V i) + (r.c6.val : ℤ) * (UR i - VR i) := by
            intro i
            have h4 : (p : ℤ) ^ (k + 1) ∣ (r.c4.val : ℤ) * (UL i - VL i) := by
              rw [pow_succ']
              exact mul_dvd_mul hc4z (hprevL i)
            have hsub := dvd_sub (hlin i) h4
            have heq :
                ((r.c4.val : ℤ) * (UL i - VL i) + (r.c5.val : ℤ) * (U i - V i) +
                  (r.c6.val : ℤ) * (UR i - VR i)) - (r.c4.val : ℤ) * (UL i - VL i) =
                (r.c5.val : ℤ) * (U i - V i) + (r.c6.val : ℤ) * (UR i - VR i) := by ring
            rwa [heq] at hsub
          have hback : ∀ m : ℕ, ∀ i : Fin n, n - 1 - i.val = m →
              (p : ℤ) ^ (k + 1) ∣ U i - V i := by
            intro m
            induction m with
            | zero =>
              intro i hi
              have hnot : ¬ i.val + 1 < n := by omega
              have hUR : UR i = 0 := by
                dsimp [UR]; simp only [val_rightNeighbor_eq, hnot, ↓reduceDIte]
              have hVR : VR i = 0 := by
                dsimp [VR]; simp only [val_rightNeighbor_eq, hnot, ↓reduceDIte]
              have hc5_dvd : (p : ℤ) ^ (k + 1) ∣ (r.c5.val : ℤ) * (U i - V i) := by
                simpa [hUR, hVR] using hright i
              exact hc5_cop_pow.dvd_of_dvd_mul_left hc5_dvd
            | succ m ihm =>
              intro i hi
              have hlt : i.val + 1 < n := by omega
              let j : Fin n := ⟨i.val + 1, hlt⟩
              have hj : n - 1 - j.val = m := by dsimp [j]; omega
              have hUR_diff : UR i - VR i = U j - V j := by
                dsimp [UR, VR, U, V, j]
                simp only [val_rightNeighbor_eq, hlt, ↓reduceDIte]
              have h6 : (p : ℤ) ^ (k + 1) ∣ (r.c6.val : ℤ) * (UR i - VR i) := by
                rw [hUR_diff]
                exact dvd_mul_of_dvd_right (ihm j hj) _
              have hc5_dvd : (p : ℤ) ^ (k + 1) ∣ (r.c5.val : ℤ) * (U i - V i) := by
                have hsub := dvd_sub (hright i) h6
                simpa using hsub
              exact hc5_cop_pow.dvd_of_dvd_mul_left hc5_dvd
          intro i
          exact hback (n - 1 - i.val) i rfl
        · have hc6z : (p : ℤ) ∣ (r.c6.val : ℤ) := Int.natCast_dvd_natCast.mpr hc6p
          have hleft : ∀ i : Fin n, (p : ℤ) ^ (k + 1) ∣
              (r.c4.val : ℤ) * (UL i - VL i) + (r.c5.val : ℤ) * (U i - V i) := by
            intro i
            have h6 : (p : ℤ) ^ (k + 1) ∣ (r.c6.val : ℤ) * (UR i - VR i) := by
              rw [pow_succ']
              exact mul_dvd_mul hc6z (hprevR i)
            have hsub := dvd_sub (hlin i) h6
            simpa using hsub
          have hfwd : ∀ m : ℕ, ∀ i : Fin n, i.val = m →
              (p : ℤ) ^ (k + 1) ∣ U i - V i := by
            intro m
            induction m with
            | zero =>
              intro i hi
              have hnot : ¬ 0 < i.val := by omega
              have hUL : UL i = 0 := by
                dsimp [UL]; simp only [val_leftNeighbor_eq, hnot, ↓reduceDIte]
              have hVL : VL i = 0 := by
                dsimp [VL]; simp only [val_leftNeighbor_eq, hnot, ↓reduceDIte]
              have hc5_dvd : (p : ℤ) ^ (k + 1) ∣ (r.c5.val : ℤ) * (U i - V i) := by
                simpa [hUL, hVL] using hleft i
              exact hc5_cop_pow.dvd_of_dvd_mul_left hc5_dvd
            | succ m ihm =>
              intro i hi
              have hpos : 0 < i.val := by omega
              let j : Fin n := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
              have hj : j.val = m := by dsimp [j]; omega
              have hUL_diff : UL i - VL i = U j - V j := by
                dsimp [UL, VL, U, V, j]
                simp only [val_leftNeighbor_eq, hpos, ↓reduceDIte]
              have h4 : (p : ℤ) ^ (k + 1) ∣ (r.c4.val : ℤ) * (UL i - VL i) := by
                rw [hUL_diff]
                exact dvd_mul_of_dvd_right (ihm j hj) _
              have hc5_dvd : (p : ℤ) ^ (k + 1) ∣ (r.c5.val : ℤ) * (U i - V i) := by
                have hsub := dvd_sub (hleft i) h4
                simpa [add_sub_cancel_left] using hsub
              exact hc5_cop_pow.dvd_of_dvd_mul_left hc5_dvd
          intro i
          exact hfwd i.val i rfl
    funext i
    have hpe_dvd : ((p ^ e : ℕ) : ℤ) ∣ (u i).val - (v i).val := by
      rw [Nat.cast_pow]
      exact hlift e le_rfl i
    have hzero : (((u i).val - (v i).val : ℤ) : ZMod (p ^ e)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).mpr hpe_dvd
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hzero
    exact sub_eq_zero.mp hzero

/-! ### General sufficiency via CRT induction -/

private lemma isReversibleAt_of_mul_eq {d a b : ℕ} [NeZero a] [NeZero b]
    (hcop : a.Coprime b) (hab : a * b = d) {r : FDCARule d} {n : ℕ}
    (ha : (r.map (hab ▸ dvd_mul_right a b)).IsReversibleAt n)
    (hb : (r.map (hab ▸ dvd_mul_left b a)).IsReversibleAt n) :
    r.IsReversibleAt n := by
  subst hab
  exact (r.isReversibleAt_mul_iff_of_coprime hcop n).mpr ⟨ha, hb⟩

/-- Sufficiency ("if") direction of Theorem 1: if an FDCA rule over $\mathbb{Z}_d$ ($d \ge 1$)
satisfies the three algebraic reversibility conditions, then it is reversible for every lattice
size $n \in \mathbb{N}$. -/
theorem isReversible_of_satisfiesReversibilityConditions {d : ℕ} [hd : NeZero d] {r : FDCARule d}
    (hr : r.SatisfiesReversibilityConditions) : r.IsReversible := by
  revert hd r
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd r hr
    have hd_ne : d ≠ 0 := NeZero.ne d
    by_cases hd1 : d = 1
    · subst hd1
      rw [r.isReversible_iff]
      intro n
      rw [r.isReversibleAt_iff_injective]
      intro u v _
      funext i
      exact Subsingleton.elim _ _
    · have hp : d.minFac.Prime := Nat.minFac_prime hd1
      let p := d.minFac
      let e := d.factorization p
      let b := ordCompl[p] d
      have hab : p ^ e * b = d := Nat.ordProj_mul_ordCompl_eq_self d p
      have hcop : (p ^ e).Coprime b := (Nat.coprime_ordCompl hp hd_ne).pow_left e
      have hpe_ne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
      have hb_ne : b ≠ 0 := by
        intro hb0
        rw [hb0, mul_zero] at hab
        exact hd_ne hab.symm
      have : NeZero (p ^ e) := ⟨hpe_ne⟩
      have : NeZero b := ⟨hb_ne⟩
      have he_pos : 1 ≤ e :=
        (hp.dvd_iff_one_le_factorization hd_ne).mp (Nat.minFac_dvd d)
      have hpe_ge_two : 2 ≤ p ^ e :=
        le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      have hb_lt : b < d := by
        have hb_pos : 0 < b := Nat.pos_of_ne_zero hb_ne
        calc b = 1 * b := (one_mul b).symm
          _ < p ^ e * b := Nat.mul_lt_mul_of_pos_right (by omega) hb_pos
          _ = d := hab
      have hra : (r.map (hab ▸ dvd_mul_right (p ^ e) b)).SatisfiesReversibilityConditions :=
        hr.map
      have hrb : (r.map (hab ▸ dvd_mul_left b (p ^ e))).SatisfiesReversibilityConditions :=
        hr.map
      have hrev_b : (r.map (hab ▸ dvd_mul_left b (p ^ e))).IsReversible :=
        ih b hb_lt hrb
      rw [r.isReversible_iff]
      intro n
      exact isReversibleAt_of_mul_eq hcop hab
        (isReversibleAt_prime_pow hp hra n) (hrev_b.at n)

end Papers.arxiv_2603_05253
