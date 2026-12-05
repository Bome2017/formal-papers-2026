module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taylor Daniels, Tim Huber, James
   McLaughlin, Dongxi Ye, "Vanishing Coefficients in Products of Quintuple Products",
   arXiv:2606.06701v1, https://arxiv.org/abs/2606.06701v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Int.Basic
public import Papers.arxiv_2606_06701.FormalDissection
public import Papers.arxiv_2606_06701.LatticeInvolution

/-!
# Main Vanishing Theorems, Corollary, Examples, and Remarks

Complete proofs of **Theorem 3 (`\ref{mainthm}`)**, **Example 1 (`\ref{exthem1}`)**,
**Remark 3** (Ono–Robins superlacunarity), **Corollary 1 (`\ref{maincor}`)**,
**Example 2 (`\ref{excor1}`)**, **Remark 4** (concrete nonvanishing coefficients), and the
low-degree experimental vanishing verifications in **Concluding Remarks**.
-/

namespace Papers.arxiv_2606_06701

@[expose] public section

section SymmetryAndArithmetic

/-- Symmetry of `quintProdLaurent` in $(m, n)$. -/
theorem quintProdLaurent_comm (p b m n : ℤ) :
    quintProdLaurent p b m n = quintProdLaurent p b n m := by
  rw [quintProdLaurent_def, quintProdLaurent_def, mul_comm]

/-- Symmetry of `quintProdCoeff` in $(m, n)$. -/
theorem quintProdCoeff_comm (p b m n t : ℤ) :
    quintProdCoeff p b m n t = quintProdCoeff p b n m t := by
  rw [quintProdCoeff_def, quintProdCoeff_def, quintProdLaurent_comm]

/-- Symmetry of `corProdLaurent` in $(m, n)$. -/
theorem corProdLaurent_comm (p b m n : ℤ) :
    corProdLaurent p b m n = corProdLaurent p b n m := by
  rw [corProdLaurent_def, corProdLaurent_def, quintProdLaurent_comm]

/-- Symmetry of `corProdCoeff` in $(m, n)$. -/
theorem corProdCoeff_comm (p b m n t : ℤ) :
    corProdCoeff p b m n t = corProdCoeff p b n m t := by
  rw [corProdCoeff_def, corProdCoeff_def, corProdLaurent_comm]

/-- Modulo-$3$ divisibility dichotomy for $p \equiv 1 \pmod{12}$ with $p = m^2 + n^2$
(`quintupleprodvanish642026matrixproof.tex:473`): at least one of $m, n$ is divisible by $3$. -/
theorem three_dvd_or_of_mod_twelve_one {p m n : ℤ}
    (hp12 : p ≡ 1 [ZMOD 12]) (hp_sum : p = m ^ 2 + n ^ 2) :
    3 ∣ m ∨ 3 ∣ n := by
  have hmod3 : (m ^ 2 + n ^ 2) % 3 = 1 := by
    rw [← hp_sum]
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hp12
    omega
  have hsq : ((m % 3) ^ 2 + (n % 3) ^ 2) % 3 = 1 := by
    rw [← hmod3]
    simp [sq, Int.add_emod, Int.mul_emod]
  have hrm0 : 0 ≤ m % 3 := Int.emod_nonneg m (by norm_num)
  have hrm3 : m % 3 < 3 := Int.emod_lt_of_pos m (by norm_num)
  have hrn0 : 0 ≤ n % 3 := Int.emod_nonneg n (by norm_num)
  have hrn3 : n % 3 < 3 := Int.emod_lt_of_pos n (by norm_num)
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with hm | hm | hm
  · exact Or.inl (Int.dvd_of_emod_eq_zero hm)
  · rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hn | hn | hn
    · exact Or.inr (Int.dvd_of_emod_eq_zero hn)
    · rw [hm, hn] at hsq
      norm_num at hsq
    · rw [hm, hn] at hsq
      norm_num at hsq
  · rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hn | hn | hn
    · exact Or.inr (Int.dvd_of_emod_eq_zero hn)
    · rw [hm, hn] at hsq
      norm_num at hsq
    · rw [hm, hn] at hsq
      norm_num at hsq

/-- Modulo-$3$ divisibility dichotomy for $p \equiv 5 \pmod{12}$ with $p = m^2 + n^2$
(`quintupleprodvanish642026matrixproof.tex:530–531`): either $3 \mid (m - n)$ (**Case 3**) or
$3 \mid (m + n)$ (**Case 4**). -/
theorem three_dvd_sub_or_add_of_mod_twelve_five {p m n : ℤ}
    (hp12 : p ≡ 5 [ZMOD 12]) (hp_sum : p = m ^ 2 + n ^ 2) :
    3 ∣ m - n ∨ 3 ∣ m + n := by
  have hmod3 : (m ^ 2 + n ^ 2) % 3 = 2 := by
    rw [← hp_sum]
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hp12
    omega
  have hsq : ((m % 3) ^ 2 + (n % 3) ^ 2) % 3 = 2 := by
    rw [← hmod3]
    simp [sq, Int.add_emod, Int.mul_emod]
  have hrm0 : 0 ≤ m % 3 := Int.emod_nonneg m (by norm_num)
  have hrm3 : m % 3 < 3 := Int.emod_lt_of_pos m (by norm_num)
  have hrn0 : 0 ≤ n % 3 := Int.emod_nonneg n (by norm_num)
  have hrn3 : n % 3 < 3 := Int.emod_lt_of_pos n (by norm_num)
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with hm | hm | hm <;>
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hn | hn | hn
  · rw [hm, hn] at hsq
    norm_num at hsq
  · rw [hm, hn] at hsq
    norm_num at hsq
  · rw [hm, hn] at hsq
    norm_num at hsq
  · rw [hm, hn] at hsq
    norm_num at hsq
  · refine Or.inl (Int.dvd_of_emod_eq_zero ?_)
    rw [Int.sub_emod, hm, hn]
    norm_num
  · refine Or.inr (Int.dvd_of_emod_eq_zero ?_)
    rw [Int.add_emod, hm, hn]
    norm_num
  · rw [hm, hn] at hsq
    norm_num at hsq
  · refine Or.inr (Int.dvd_of_emod_eq_zero ?_)
    rw [Int.add_emod, hm, hn]
    norm_num
  · refine Or.inl (Int.dvd_of_emod_eq_zero ?_)
    rw [Int.sub_emod, hm, hn]
    norm_num

/-- Existence of a modular inverse $\bar{a}$ modulo prime $p$ whenever $0 < a < p$. -/
lemma exists_modInv_of_prime_pos_lt {a p : ℤ} (hp_prime : Prime p)
    (ha_pos : 0 < a) (ha_lt : a < p) :
    ∃ aBar : ℤ, a * aBar ≡ 1 [ZMOD p] := by
  have hp_nat : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.mp hp_prime
  have ha_nat_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha_pos.ne'
  have ha_nat_lt : a.natAbs < p.natAbs := by omega
  have hndvd : ¬ (p.natAbs ∣ a.natAbs) := Nat.not_dvd_of_pos_of_lt ha_nat_pos ha_nat_lt
  have hcop : IsCoprime a p :=
    Int.isCoprime_iff_nat_coprime.mpr (hp_nat.coprime_iff_not_dvd.mpr hndvd).symm
  obtain ⟨u, v, huv⟩ := hcop
  exact ⟨u, Int.modEq_iff_dvd.mpr ⟨v, by linear_combination -huv⟩⟩

/-- For prime $p \in \mathbb{Z}$ and arbitrary $b \in \mathbb{Z}$, either $p \mid b$ or
$\gcd(b, p) = 1$. -/
lemma dvd_or_isCoprime_of_prime {b p : ℤ} (hp_prime : Prime p) :
    p ∣ b ∨ IsCoprime b p := by
  by_cases hdvd : p ∣ b
  · exact Or.inl hdvd
  · right
    have hp_nat : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.mp hp_prime
    have hnd : ¬ (p.natAbs ∣ b.natAbs) := fun h ↦ hdvd (Int.natAbs_dvd_natAbs.mp h)
    exact Int.isCoprime_iff_nat_coprime.mpr (hp_nat.coprime_iff_not_dvd.mpr hnd).symm

/-- Degenerate vanishing of `quintProdCoeff` and `corProdCoeff` whenever $p \mid b$ ($p > 0$). -/
theorem coeff_eq_zero_of_dvd_param {p b : ℤ} (hp : 0 < p) (hdvd : p ∣ b) (m n k : ℤ) :
    quintProdCoeff p b m n k = 0 ∧ corProdCoeff p b m n k = 0 := by
  obtain ⟨d, rfl⟩ := hdvd
  have hbm : p * d * m = p * (d * m) := mul_assoc p d m
  have hQ0 : quintProdLaurent p (p * d) m n = 0 := by
    rw [quintProdLaurent_def, hbm, quintLaurent_mul_eq_zero hp (d * m), zero_mul]
  have hC0 : corProdLaurent p (p * d) m n = 0 := by
    rw [corProdLaurent_def, hQ0, zero_mul]
  rw [quintProdCoeff_def, corProdCoeff_def, hQ0, hC0, HahnSeries.coeff_zero]
  exact ⟨rfl, rfl⟩

/-- Degenerate analytic vanishing $Q(q^{b m}, q^p) = 0$ whenever $p \mid b$ ($p > 0$, $q \ne 0$,
$\lVert q \rVert < 1$). -/
theorem quintProd_mul_eq_zero_of_dvd {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {p b : ℤ} (hp : 0 < p) (hdvd : p ∣ b) (m : ℤ) :
    quintProd (q ^ (b * m)) (q ^ p) = 0 := by
  obtain ⟨d, rfl⟩ := hdvd
  obtain ⟨_, hhas⟩ := hasSum_quintLaurent hq0 hq hp (p * (d * m))
  rw [quintLaurent_mul_eq_zero hp (d * m)] at hhas
  simp only [HahnSeries.coeff_zero, Int.cast_zero, zero_mul] at hhas
  rw [mul_assoc p d m]
  exact hhas.unique hasSum_zero

end SymmetryAndArithmetic

section Theorem3

/-- Master bridge from an affine lattice involution $(\mathbf{A}, \mathbf{b})$ satisfying
`\eqref{bfAbfbprops1}`–`\eqref{bfAbfbprops4}` to identical vanishing of
`quintProdCoeff p b m n (p * t + b * tau)` for all $t \in \mathbb{Z}$. -/
theorem quintProdCoeff_ap_btau_eq_zero_of_involution {p b m n nBar tau : ℤ}
    (hp : 0 < p) (hnBar : n * nBar ≡ 1 [ZMOD p]) (hb_cop : IsCoprime b p)
    (A : Matrix (Fin 4) (Fin 4) ℤ) (bVec : Fin 4 → ℤ)
    (hA2 : A ^ 2 - 1 = 0) (hb : (A + 1).mulVec bVec = 0)
    (hg : ∀ x : Fin 4 → ℤ, gExpr p b m n nBar tau (A.mulVec x + bVec) = gExpr p b m n nBar tau x)
    (hf : ∀ x : Fin 4 → ℤ,
      fExpr p m nBar tau (A.mulVec x + bVec) ≡ fExpr p m nBar tau x + 1 [ZMOD 2])
    (t : ℤ) :
    quintProdCoeff p b m n (p * t + b * tau) = 0 := by
  have hrest := restrictedLaurent_eq_zero_of_involution A bVec hA2 hb hg hf
  refine (quintProdCoeff_ap_eq_zero_iff_fourfold hp b m n (b * tau)).mpr (fun s ↦ ?_) t
  rw [coeff_fourfoldLaurent_ap_eq_coeff_restrictedLaurent hp hnBar hb_cop s, hrest,
    HahnSeries.coeff_zero]

private lemma mainthm_part1_of_three_dvd_left {p b m n w : ℤ}
    (hp_prime : Prime p) (hp12 : p ≡ 1 [ZMOD 12]) (_hm_pos : 0 < m) (hn_pos : 0 < n)
    (hp_sum : p = m ^ 2 + n ^ 2) (hm3 : 3 ∣ m) (hw : 2 * w ≡ m + n [ZMOD p]) (t : ℤ) :
    quintProdCoeff p b m n (p * t + w * b) = 0 ∧
      quintProdCoeff p b m n (p * t + (w - 3 * b) * b) = 0 := by
  have hp_pos : 0 < p := by nlinarith [sq_nonneg m]
  rcases dvd_or_isCoprime_of_prime (b := b) hp_prime with hdvd | hb_cop
  · exact ⟨(coeff_eq_zero_of_dvd_param hp_pos hdvd m n _).1,
      (coeff_eq_zero_of_dvd_param hp_pos hdvd m n _).1⟩
  · have hn_lt : n < p := by nlinarith
    obtain ⟨nBar, hnBar⟩ := exists_modInv_of_prime_pos_lt hp_prime hn_pos hn_lt
    obtain ⟨hA1, hb1, _, hg1, hf1⟩ :=
      case1_involution_props (b := b) hp12 hn_pos hp_sum hm3 hnBar hw
    obtain ⟨hA2, hb2, _, hg2, hf2⟩ :=
      case2_involution_props (b := b) hp12 hn_pos hp_sum hm3 hnBar hw
    rw [mul_comm w b, mul_comm (w - 3 * b) b]
    exact ⟨quintProdCoeff_ap_btau_eq_zero_of_involution hp_pos hnBar hb_cop _ _
        hA1 hb1 hg1 hf1 t,
      quintProdCoeff_ap_btau_eq_zero_of_involution hp_pos hnBar hb_cop _ _
        hA2 hb2 hg2 hf2 t⟩

/-- **Theorem 3, Part (1) (`\ref{mainthm}`, `\eqref{mainthmeq2}`)**:
for any prime $p \equiv 1 \pmod{12}$ with $p = m^2 + n^2$ ($m, n > 0$) and $2 w \equiv m + n
\pmod p$, the formal Laurent series coefficients $a_k = [q^k]\,Q(q^{bm}, q^p) Q(q^{bn}, q^p)$
satisfy $a_{p t + w b} = a_{p t + (w - 3 b) b} = 0$ for all $b, t \in \mathbb{Z}$. -/
theorem mainthm_part1 {p b m n w : ℤ}
    (hp_prime : Prime p) (hp12 : p ≡ 1 [ZMOD 12]) (hm_pos : 0 < m) (hn_pos : 0 < n)
    (hp_sum : p = m ^ 2 + n ^ 2) (hw : 2 * w ≡ m + n [ZMOD p]) (t : ℤ) :
    quintProdCoeff p b m n (p * t + w * b) = 0 ∧
      quintProdCoeff p b m n (p * t + (w - 3 * b) * b) = 0 := by
  rcases three_dvd_or_of_mod_twelve_one hp12 hp_sum with hm3 | hn3
  · exact mainthm_part1_of_three_dvd_left hp_prime hp12 hm_pos hn_pos hp_sum hm3 hw t
  · rw [quintProdCoeff_comm p b m n, quintProdCoeff_comm p b m n (p * t + (w - 3 * b) * b)]
    have hp_swap : p = n ^ 2 + m ^ 2 := by linarith
    have hw_swap : 2 * w ≡ n + m [ZMOD p] := by rwa [add_comm]
    exact mainthm_part1_of_three_dvd_left hp_prime hp12 hn_pos hm_pos hp_swap hn3 hw_swap t

private lemma mainthm_part2_left {p b m n mBar nBar w : ℤ}
    (hp_prime : Prime p) (hp12 : p ≡ 5 [ZMOD 12]) (hm_pos : 0 < m) (hn_pos : 0 < n)
    (hp_sum : p = m ^ 2 + n ^ 2) (hmBar : m * mBar ≡ 1 [ZMOD p])
    (hnBar : n * nBar ≡ 1 [ZMOD p]) (hw : 2 * w ≡ m + n [ZMOD p]) (t : ℤ) :
    quintProdCoeff p b m n (p * t + (1 - 3 * b * mBar) * w * b) = 0 := by
  have hp_pos : 0 < p := by nlinarith
  rcases dvd_or_isCoprime_of_prime (b := b) hp_prime with hdvd | hb_cop
  · exact (coeff_eq_zero_of_dvd_param hp_pos hdvd m n _).1
  · rw [show (1 - 3 * b * mBar) * w * b = b * ((1 - 3 * b * mBar) * w) by ring]
    rcases three_dvd_sub_or_add_of_mod_twelve_five hp12 hp_sum with hmn3 | hmn3
    · obtain ⟨hA3, hb3, _, hg3, hf3⟩ :=
        case3_involution_props (b := b) hp12 hm_pos hn_pos hp_sum hmn3 hmBar hnBar hw
      exact quintProdCoeff_ap_btau_eq_zero_of_involution hp_pos hnBar hb_cop _ _
        hA3 hb3 hg3 hf3 t
    · obtain ⟨hA4, hb4, _, hg4, hf4⟩ :=
        case4_involution_props (b := b) hp12 hm_pos hn_pos hp_sum hmn3 hmBar hnBar hw
      exact quintProdCoeff_ap_btau_eq_zero_of_involution hp_pos hnBar hb_cop _ _
        hA4 hb4 hg4 hf4 t

/-- **Theorem 3, Part (2) (`\ref{mainthm}`, `\eqref{mainthmeq3}`)**:
for any prime $p \equiv 5 \pmod{12}$ with $p = m^2 + n^2$ ($m, n > 0$), $m \bar{m} \equiv 1
\pmod p$, $n \bar{n} \equiv 1 \pmod p$, and $2 w \equiv m + n \pmod p$, the formal Laurent series
coefficients satisfy $a_{p t + (1 - 3 b \bar{m}) w b} = a_{p t + (1 - 3 b \bar{n}) w b} = 0$ for
all $b, t \in \mathbb{Z}$. -/
theorem mainthm_part2 {p b m n mBar nBar w : ℤ}
    (hp_prime : Prime p) (hp12 : p ≡ 5 [ZMOD 12]) (hm_pos : 0 < m) (hn_pos : 0 < n)
    (hp_sum : p = m ^ 2 + n ^ 2) (hmBar : m * mBar ≡ 1 [ZMOD p])
    (hnBar : n * nBar ≡ 1 [ZMOD p]) (hw : 2 * w ≡ m + n [ZMOD p]) (t : ℤ) :
    quintProdCoeff p b m n (p * t + (1 - 3 * b * mBar) * w * b) = 0 ∧
      quintProdCoeff p b m n (p * t + (1 - 3 * b * nBar) * w * b) = 0 := by
  refine ⟨mainthm_part2_left hp_prime hp12 hm_pos hn_pos hp_sum hmBar hnBar hw t, ?_⟩
  rw [quintProdCoeff_comm p b m n]
  have hp_swap : p = n ^ 2 + m ^ 2 := by linarith
  have hw_swap : 2 * w ≡ n + m [ZMOD p] := by rwa [add_comm]
  exact mainthm_part2_left hp_prime hp12 hn_pos hm_pos hp_swap hnBar hmBar hw_swap t

/-- Uniqueness of the bilateral Laurent coefficients `a : ℤ → ℝ` representing
$Q(q^{bm}, q^p) Q(q^{bn}, q^p)$ on $q \in (0, 1)$. -/
theorem eq_quintProdCoeff_of_hasSum_real {p b m n : ℤ} (hp : 0 < p) {a : ℤ → ℝ}
    (hbdd : ∃ M : ℤ, ∀ t < M, a t = 0)
    (ha : ∀ q : ℝ, 0 < q → q < 1 →
      HasSum (fun t : ℤ ↦ a t * q ^ t)
        (quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p)))
    (t : ℤ) :
    a t = quintProdCoeff p b m n t := by
  obtain ⟨M₁, hM₁⟩ := hbdd
  let M₂ : ℤ := (quintProdLaurent p b m n).order
  have hdiff_bdd : ∃ M : ℤ, ∀ s < M, a s - (quintProdCoeff p b m n s : ℝ) = 0 := by
    refine ⟨min M₁ M₂, fun s hs ↦ ?_⟩
    have hs1 : s < M₁ := lt_of_lt_of_le hs (min_le_left _ _)
    have hs2 : s < M₂ := lt_of_lt_of_le hs (min_le_right _ _)
    have hq0 : quintProdCoeff p b m n s = 0 := by
      rw [quintProdCoeff_def]
      exact HahnSeries.coeff_eq_zero_of_lt_order hs2
    simp [hM₁ s hs1, hq0]
  have hzero := eq_zero_of_bddBelow_hasSum_zero_real hdiff_bdd fun q hq0 hq1 ↦ by
    have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
    obtain ⟨_, hQ⟩ := hasSum_quintProdCoeff (𝕜 := ℝ) hq0.ne' hq_norm hp b m n
    simpa only [sub_mul, sub_self] using (ha q hq0 hq1).sub hQ
  linarith [hzero t]

/-- **Theorem 3 (`\ref{mainthm}`, `\eqref{mainthmeq1}`–`\eqref{mainthmeq3}`)** combined statement:
for any prime $p \equiv 1 \pmod 4$ with $p = m^2 + n^2$ ($m, n > 0$), $b > 0$, and
$2 w \equiv m + n \pmod p$:
1. The bilateral formal Laurent series $\sum_{t \in \mathbb{Z}} a_t q^t$ (`a_t = quintProdCoeff`)
   converges absolutely to $Q(q^{bm}, q^p) Q(q^{bn}, q^p)$ on $0 < \lVert q \rVert < 1$, and
   reduces to a genuine $\mathbb{N}$-indexed Taylor series $\sum_{t = 0}^\infty a_t q^t$ whenever
   $2 b m \le p$ and $2 b n \le p$.
2. When $p \equiv 1 \pmod{12}$, $a_{p t + w b} = a_{p t + (w - 3 b) b} = 0$ for all
   $t \in \mathbb{Z}$.
3. When $p \equiv 5 \pmod{12}$, $m \bar{m} \equiv 1 \pmod p$, and $n \bar{n} \equiv 1 \pmod p$,
   $a_{p t + (1 - 3 b \bar{m}) w b} = a_{p t + (1 - 3 b \bar{n}) w b} = 0$ for all
   $t \in \mathbb{Z}$. -/
theorem mainthm {p b m n w : ℤ}
    (hp_prime : Prime p) (hp4 : p ≡ 1 [ZMOD 4])
    (hm_pos : 0 < m) (hn_pos : 0 < n) (hp_sum : p = m ^ 2 + n ^ 2)
    (hb_pos : 0 < b) (hw : 2 * w ≡ m + n [ZMOD p]) :
    (∀ q : ℝ, 0 < q → q < 1 →
      HasSum (fun t : ℤ ↦ (quintProdCoeff p b m n t : ℝ) * q ^ t)
        (quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p))) ∧
    (2 * b * m ≤ p → 2 * b * n ≤ p → ∀ q : ℝ, 0 < q → q < 1 →
      HasSum (fun t : ℕ ↦ (quintProdCoeff p b m n t : ℝ) * q ^ t)
        (quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p))) ∧
    (p ≡ 1 [ZMOD 12] → ∀ t : ℤ,
      quintProdCoeff p b m n (p * t + w * b) = 0 ∧
        quintProdCoeff p b m n (p * t + (w - 3 * b) * b) = 0) ∧
    (p ≡ 5 [ZMOD 12] → ∀ mBar nBar : ℤ,
      m * mBar ≡ 1 [ZMOD p] → n * nBar ≡ 1 [ZMOD p] → ∀ t : ℤ,
      quintProdCoeff p b m n (p * t + (1 - 3 * b * mBar) * w * b) = 0 ∧
        quintProdCoeff p b m n (p * t + (1 - 3 * b * nBar) * w * b) = 0) := by
  have hp_pos : 0 < p := by
    obtain ⟨_, _⟩ := Int.modEq_iff_dvd.mp hp4
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq0 hq1
    have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
    exact (hasSum_quintProdCoeff hq0.ne' hq_norm hp_pos b m n).2
  · intro hbm hbn q hq0 hq1
    have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
    exact (hasSum_nat_of_two_mul_le hq0.ne' hq_norm hp_pos hb_pos.le hm_pos.le hn_pos.le
      hbm hbn).1
  · intro hp12 t
    exact mainthm_part1 hp_prime hp12 hm_pos hn_pos hp_sum hw t
  · intro hp12 mBar nBar hmBar hnBar t
    exact mainthm_part2 hp_prime hp12 hm_pos hn_pos hp_sum hmBar hnBar hw t

/-- Generalization of `mainthm` over any complete normed field `[NormedField 𝕜] [CompleteSpace 𝕜]`
for `0 < ‖q‖ < 1`, matching `hasSum_quintProdCoeff` and `hasSum_nat_of_two_mul_le`. -/
theorem mainthm_normedField {p b m n w : ℤ}
    (hp_prime : Prime p) (hp4 : p ≡ 1 [ZMOD 4])
    (hm_pos : 0 < m) (hn_pos : 0 < n) (hp_sum : p = m ^ 2 + n ^ 2)
    (hb_pos : 0 < b) (hw : 2 * w ≡ m + n [ZMOD p]) :
    (∀ {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}, q ≠ 0 → ‖q‖ < 1 →
      HasSum (fun t : ℤ ↦ (quintProdCoeff p b m n t : 𝕜) * q ^ t)
        (quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p))) ∧
    (2 * b * m ≤ p → 2 * b * n ≤ p →
      ∀ {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}, q ≠ 0 → ‖q‖ < 1 →
      HasSum (fun t : ℕ ↦ (quintProdCoeff p b m n t : 𝕜) * q ^ t)
        (quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p))) ∧
    (p ≡ 1 [ZMOD 12] → ∀ t : ℤ,
      quintProdCoeff p b m n (p * t + w * b) = 0 ∧
        quintProdCoeff p b m n (p * t + (w - 3 * b) * b) = 0) ∧
    (p ≡ 5 [ZMOD 12] → ∀ mBar nBar : ℤ,
      m * mBar ≡ 1 [ZMOD p] → n * nBar ≡ 1 [ZMOD p] → ∀ t : ℤ,
      quintProdCoeff p b m n (p * t + (1 - 3 * b * mBar) * w * b) = 0 ∧
        quintProdCoeff p b m n (p * t + (1 - 3 * b * nBar) * w * b) = 0) := by
  have hp_pos : 0 < p := by
    obtain ⟨_, _⟩ := Int.modEq_iff_dvd.mp hp4
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro 𝕜 _ _ q hq0 hq
    exact (hasSum_quintProdCoeff hq0 hq hp_pos b m n).2
  · intro hbm hbn 𝕜 _ _ q hq0 hq
    exact (hasSum_nat_of_two_mul_le hq0 hq hp_pos hb_pos.le hm_pos.le hn_pos.le hbm hbn).1
  · intro hp12 t
    exact mainthm_part1 hp_prime hp12 hm_pos hn_pos hp_sum hw t
  · intro hp12 mBar nBar hmBar hnBar t
    exact mainthm_part2 hp_prime hp12 hm_pos hn_pos hp_sum hmBar hnBar hw t

end Theorem3

section Example1AndRemark3

/-- **Example 1, Part (1) (`\ref{exthem1}`, lines 611–622)**:
for $p = 37 = 6^2 + 1^2$ ($w = 22$) and all $b, t \in \mathbb{Z}$,
$a_{37 t + 22 b} = a_{37 t + 22 b - 3 b^2} = 0$. -/
theorem exthem1_part1 (b t : ℤ) :
    quintProdCoeff 37 b 6 1 (37 * t + 22 * b) = 0 ∧
      quintProdCoeff 37 b 6 1 (37 * t + 22 * b - 3 * b ^ 2) = 0 := by
  have hp : Prime (37 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  obtain ⟨h1, h2⟩ := mainthm_part1 (b := b) hp (by decide : (37 : ℤ) ≡ 1 [ZMOD 12])
    (by norm_num) (by norm_num) (by norm_num : (37 : ℤ) = 6 ^ 2 + 1 ^ 2)
    (by decide : (2 * 22 : ℤ) ≡ 6 + 1 [ZMOD 37]) t
  rw [show 37 * t + 22 * b - 3 * b ^ 2 = 37 * t + (22 - 3 * b) * b by ring]
  exact ⟨h1, h2⟩

/-- **Example 1, Part (2) (`\ref{exthem1}`, lines 623–639)**:
for $p = 29 = 5^2 + 2^2$ ($w = 18$, $-3 \bar{m} w \equiv 24 \pmod{29}$,
$-3 \bar{n} w \equiv 2 \pmod{29}$) and all $b, t \in \mathbb{Z}$,
$a_{29 t + 24 b^2 + 18 b} = a_{29 t + 2 b^2 + 18 b} = 0$. -/
theorem exthem1_part2 (b t : ℤ) :
    quintProdCoeff 29 b 5 2 (29 * t + 24 * b ^ 2 + 18 * b) = 0 ∧
      quintProdCoeff 29 b 5 2 (29 * t + 2 * b ^ 2 + 18 * b) = 0 := by
  have hp : Prime (29 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hL := (mainthm_part2 (b := b) (mBar := 6) (nBar := 15) hp
    (by decide : (29 : ℤ) ≡ 5 [ZMOD 12]) (by norm_num) (by norm_num)
    (by norm_num : (29 : ℤ) = 5 ^ 2 + 2 ^ 2)
    (by decide : (5 * 6 : ℤ) ≡ 1 [ZMOD 29])
    (by decide : (2 * 15 : ℤ) ≡ 1 [ZMOD 29])
    (by decide : (2 * 18 : ℤ) ≡ 5 + 2 [ZMOD 29]) (t + 12 * b ^ 2)).1
  have hR := (mainthm_part2 (b := b) (mBar := 6) (nBar := 15) hp
    (by decide : (29 : ℤ) ≡ 5 [ZMOD 12]) (by norm_num) (by norm_num)
    (by norm_num : (29 : ℤ) = 5 ^ 2 + 2 ^ 2)
    (by decide : (5 * 6 : ℤ) ≡ 1 [ZMOD 29])
    (by decide : (2 * 15 : ℤ) ≡ 1 [ZMOD 29])
    (by decide : (2 * 18 : ℤ) ≡ 5 + 2 [ZMOD 29]) (t + 28 * b ^ 2)).2
  rw [show 29 * (t + 12 * b ^ 2) + (1 - 3 * b * 6) * 18 * b =
    29 * t + 24 * b ^ 2 + 18 * b by ring] at hL
  rw [show 29 * (t + 28 * b ^ 2) + (1 - 3 * b * 15) * 18 * b =
    29 * t + 2 * b ^ 2 + 18 * b by ring] at hR
  exact ⟨hL, hR⟩

/-- **Remark 3 (Superlacunarity, `quintupleprodvanish642026matrixproof.tex:641–647`)**:
for any $p > 0$ and $a \in \mathbb{Z}$, every nonzero coefficient of `quintLaurent a p`
($Q(q^a, q^p)$) occurs at a quadratic progression exponent $t = c_2 k^2 + c_1 k + c_0$ over
$\mathbb{Q}$ with strictly positive leading quadratic coefficient $c_2 = 3 p / 2 > 0$. -/
theorem quintLaurent_superlacunary {p : ℤ} (hp : 0 < p) (a t : ℤ)
    (hne : (quintLaurent a p).coeff t ≠ 0) :
    0 < (3 * (p : ℚ)) / 2 ∧
      ∃ k : ℤ,
        ((t : ℚ) = ((3 * p : ℚ) / 2) * (k : ℚ) ^ 2 + (3 * a - (p : ℚ) / 2) * k) ∨
        ((t : ℚ) = ((3 * p : ℚ) / 2) * (k : ℚ) ^ 2 + (3 * a + (p : ℚ) / 2) * k + a) := by
  have hpQ : 0 < (3 * (p : ℚ)) / 2 := by
    have : (0 : ℚ) < p := Int.cast_pos.mpr hp
    linarith
  refine ⟨hpQ, ?_⟩
  rw [coeff_quintLaurent] at hne
  simp only [quintRawCoeff_def, hp, ↓reduceDIte] at hne
  by_cases h1 : (quintExp1_fiber_finite hp a t).toFinset.Nonempty
  · obtain ⟨k, hk⟩ := h1
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred, quintExp1_def] at hk
    refine ⟨k, Or.inl ?_⟩
    have h2 : (2 : ℚ) * (((3 * k - 1) * k / 2 : ℤ) : ℚ) = (3 * (k : ℚ) - 1) * k := by
      exact_mod_cast two_mul_pentagonal_int k
    have htQ : (t : ℚ) = p * (((3 * k - 1) * k / 2 : ℤ) : ℚ) + 3 * a * k := by
      exact_mod_cast hk.symm
    linear_combination htQ + ((p : ℚ) / 2) * h2
  · rw [Finset.not_nonempty_iff_eq_empty] at h1
    rw [h1, Finset.card_empty, Nat.cast_zero, zero_sub, neg_ne_zero, Int.natCast_ne_zero] at hne
    obtain ⟨k, hk⟩ := Finset.card_ne_zero.mp hne
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred, quintExp2_def] at hk
    refine ⟨k, Or.inr ?_⟩
    have h2 : (2 : ℚ) * (((3 * k - 1) * k / 2 : ℤ) : ℚ) = (3 * (k : ℚ) - 1) * k := by
      exact_mod_cast two_mul_pentagonal_int k
    have htQ : (t : ℚ) = p * (((3 * k - 1) * k / 2 : ℤ) : ℚ) + 3 * a * k + (a + p * k) := by
      exact_mod_cast hk.symm
    linear_combination htQ + ((p : ℚ) / 2) * h2

end Example1AndRemark3

section Corollary1AndExample2

/-- **Corollary 1, Part (1) (`\ref{maincor}`, `\eqref{maincoreq2}`)**:
for prime $p \equiv 1 \pmod{12}$ with $p = m^2 + n^2$ ($m, n > 0$) and $2 w \equiv m + n \pmod p$,
the formal Laurent series coefficients $c_k = [q^k]\,Q(q^{bm}, q^p) Q(q^{bn}, q^p) /
(q^p; q^p)_\infty^2$ satisfy $c_{p t + b w} = c_{p t + b (w - 3 b)} = 0$ for all $b, t \in
\mathbb{Z}$. -/
theorem maincor_part1 {p b m n w : ℤ}
    (hp_prime : Prime p) (hp12 : p ≡ 1 [ZMOD 12]) (hm_pos : 0 < m) (hn_pos : 0 < n)
    (hp_sum : p = m ^ 2 + n ^ 2) (hw : 2 * w ≡ m + n [ZMOD p]) (t : ℤ) :
    corProdCoeff p b m n (p * t + b * w) = 0 ∧
      corProdCoeff p b m n (p * t + b * (w - 3 * b)) = 0 := by
  have hp_pos : 0 < p := by nlinarith
  have h1 := (corProdCoeff_ap_eq_zero_iff_quintProdCoeff hp_pos b m n (b * w)).mpr
    (fun s ↦ by
      rw [mul_comm b w]
      exact (mainthm_part1 hp_prime hp12 hm_pos hn_pos hp_sum hw s).1) t
  have h2 := (corProdCoeff_ap_eq_zero_iff_quintProdCoeff hp_pos b m n (b * (w - 3 * b))).mpr
    (fun s ↦ by
      rw [mul_comm b (w - 3 * b)]
      exact (mainthm_part1 hp_prime hp12 hm_pos hn_pos hp_sum hw s).2) t
  exact ⟨h1, h2⟩

/-- **Corollary 1, Part (2) (`\ref{maincor}`, `\eqref{maincoreq3}`)**:
for prime $p \equiv 5 \pmod{12}$ with $p = m^2 + n^2$ ($m, n > 0$), $m \bar{m} \equiv 1 \pmod p$,
$n \bar{n} \equiv 1 \pmod p$, and $2 w \equiv m + n \pmod p$,
$c_{p t + b w (1 - 3 b \bar{m})} = c_{p t + b w (1 - 3 b \bar{n})} = 0$ for all $b, t \in
\mathbb{Z}$. -/
theorem maincor_part2 {p b m n mBar nBar w : ℤ}
    (hp_prime : Prime p) (hp12 : p ≡ 5 [ZMOD 12]) (hm_pos : 0 < m) (hn_pos : 0 < n)
    (hp_sum : p = m ^ 2 + n ^ 2) (hmBar : m * mBar ≡ 1 [ZMOD p])
    (hnBar : n * nBar ≡ 1 [ZMOD p]) (hw : 2 * w ≡ m + n [ZMOD p]) (t : ℤ) :
    corProdCoeff p b m n (p * t + b * w * (1 - 3 * b * mBar)) = 0 ∧
      corProdCoeff p b m n (p * t + b * w * (1 - 3 * b * nBar)) = 0 := by
  have hp_pos : 0 < p := by nlinarith
  have h1 := (corProdCoeff_ap_eq_zero_iff_quintProdCoeff hp_pos b m n
    (b * w * (1 - 3 * b * mBar))).mpr
    (fun s ↦ by
      rw [show b * w * (1 - 3 * b * mBar) = (1 - 3 * b * mBar) * w * b by ring]
      exact (mainthm_part2 hp_prime hp12 hm_pos hn_pos hp_sum hmBar hnBar hw s).1) t
  have h2 := (corProdCoeff_ap_eq_zero_iff_quintProdCoeff hp_pos b m n
    (b * w * (1 - 3 * b * nBar))).mpr
    (fun s ↦ by
      rw [show b * w * (1 - 3 * b * nBar) = (1 - 3 * b * nBar) * w * b by ring]
      exact (mainthm_part2 hp_prime hp12 hm_pos hn_pos hp_sum hmBar hnBar hw s).2) t
  exact ⟨h1, h2⟩

/-- **Corollary 1 (`\ref{maincor}`, `\eqref{maincoreq1}`–`\eqref{maincoreq3}`)** combined
statement with bilateral analytic `HasSum` expansion, sharp Taylor-series criterion
($2 b m \le p$ and $2 b n \le p$), and vanishing arithmetic progressions. -/
theorem maincor {p b m n w : ℤ}
    (hp_prime : Prime p) (hp4 : p ≡ 1 [ZMOD 4])
    (hm_pos : 0 < m) (hn_pos : 0 < n) (hp_sum : p = m ^ 2 + n ^ 2)
    (hb_pos : 0 < b) (hw : 2 * w ≡ m + n [ZMOD p]) :
    (∀ q : ℝ, 0 < q → q < 1 →
      HasSum (fun t : ℤ ↦ (corProdCoeff p b m n t : ℝ) * q ^ t)
        (quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p) /
          TauCeti.qPochhammerInf (q ^ p) (q ^ p) ^ 2)) ∧
    (2 * b * m ≤ p → 2 * b * n ≤ p → ∀ q : ℝ, 0 < q → q < 1 →
      HasSum (fun t : ℕ ↦ (corProdCoeff p b m n t : ℝ) * q ^ t)
        (quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p) /
          TauCeti.qPochhammerInf (q ^ p) (q ^ p) ^ 2)) ∧
    (p ≡ 1 [ZMOD 12] → ∀ t : ℤ,
      corProdCoeff p b m n (p * t + b * w) = 0 ∧
        corProdCoeff p b m n (p * t + b * (w - 3 * b)) = 0) ∧
    (p ≡ 5 [ZMOD 12] → ∀ mBar nBar : ℤ,
      m * mBar ≡ 1 [ZMOD p] → n * nBar ≡ 1 [ZMOD p] → ∀ t : ℤ,
      corProdCoeff p b m n (p * t + b * w * (1 - 3 * b * mBar)) = 0 ∧
        corProdCoeff p b m n (p * t + b * w * (1 - 3 * b * nBar)) = 0) := by
  have hp_pos : 0 < p := by
    obtain ⟨_, _⟩ := Int.modEq_iff_dvd.mp hp4
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq0 hq1
    have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
    exact (hasSum_corProdCoeff hq0.ne' hq_norm hp_pos b m n).2
  · intro hbm hbn q hq0 hq1
    have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
    exact (hasSum_nat_of_two_mul_le hq0.ne' hq_norm hp_pos hb_pos.le hm_pos.le hn_pos.le
      hbm hbn).2
  · intro hp12 t
    exact maincor_part1 hp_prime hp12 hm_pos hn_pos hp_sum hw t
  · intro hp12 mBar nBar hmBar hnBar t
    exact maincor_part2 hp_prime hp12 hm_pos hn_pos hp_sum hmBar hnBar hw t

/-- Generalization of `maincor` over any complete normed field `[NormedField 𝕜] [CompleteSpace 𝕜]`
for `0 < ‖q‖ < 1`, matching `hasSum_corProdCoeff` and `hasSum_nat_of_two_mul_le`. -/
theorem maincor_normedField {p b m n w : ℤ}
    (hp_prime : Prime p) (hp4 : p ≡ 1 [ZMOD 4])
    (hm_pos : 0 < m) (hn_pos : 0 < n) (hp_sum : p = m ^ 2 + n ^ 2)
    (hb_pos : 0 < b) (hw : 2 * w ≡ m + n [ZMOD p]) :
    (∀ {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}, q ≠ 0 → ‖q‖ < 1 →
      HasSum (fun t : ℤ ↦ (corProdCoeff p b m n t : 𝕜) * q ^ t)
        (quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p) /
          TauCeti.qPochhammerInf (q ^ p) (q ^ p) ^ 2)) ∧
    (2 * b * m ≤ p → 2 * b * n ≤ p →
      ∀ {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}, q ≠ 0 → ‖q‖ < 1 →
      HasSum (fun t : ℕ ↦ (corProdCoeff p b m n t : 𝕜) * q ^ t)
        (quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p) /
          TauCeti.qPochhammerInf (q ^ p) (q ^ p) ^ 2)) ∧
    (p ≡ 1 [ZMOD 12] → ∀ t : ℤ,
      corProdCoeff p b m n (p * t + b * w) = 0 ∧
        corProdCoeff p b m n (p * t + b * (w - 3 * b)) = 0) ∧
    (p ≡ 5 [ZMOD 12] → ∀ mBar nBar : ℤ,
      m * mBar ≡ 1 [ZMOD p] → n * nBar ≡ 1 [ZMOD p] → ∀ t : ℤ,
      corProdCoeff p b m n (p * t + b * w * (1 - 3 * b * mBar)) = 0 ∧
        corProdCoeff p b m n (p * t + b * w * (1 - 3 * b * nBar)) = 0) := by
  have hp_pos : 0 < p := by
    obtain ⟨_, _⟩ := Int.modEq_iff_dvd.mp hp4
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro 𝕜 _ _ q hq0 hq
    exact (hasSum_corProdCoeff hq0 hq hp_pos b m n).2
  · intro hbm hbn 𝕜 _ _ q hq0 hq
    exact (hasSum_nat_of_two_mul_le hq0 hq hp_pos hb_pos.le hm_pos.le hn_pos.le hbm hbn).2
  · intro hp12 t
    exact maincor_part1 hp_prime hp12 hm_pos hn_pos hp_sum hw t
  · intro hp12 mBar nBar hmBar hnBar t
    exact maincor_part2 hp_prime hp12 hm_pos hn_pos hp_sum hmBar hnBar hw t

/-- General 8-factor infinite $q$-Pochhammer product representation of
$Q(q^{bm}, q^p) Q(q^{bn}, q^p) / (q^p; q^p)_\infty^2$ (`\eqref{anqn}` divided by
$(q^p; q^p)_\infty^2$). -/
theorem corProd_eq_eight_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {p : ℤ} (hp : 0 < p) (b m n : ℤ) :
    quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p) /
        TauCeti.qPochhammerInf (q ^ p) (q ^ p) ^ 2 =
      (TauCeti.qPochhammerInf (q ^ (b * m)) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ (p - b * m)) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ (b * n)) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ (p - b * n)) (q ^ p)) *
        (TauCeti.qPochhammerInf (q ^ (p - 2 * b * m)) (q ^ (2 * p)) *
          TauCeti.qPochhammerInf (q ^ (2 * b * m + p)) (q ^ (2 * p)) *
          TauCeti.qPochhammerInf (q ^ (p - 2 * b * n)) (q ^ (2 * p)) *
          TauCeti.qPochhammerInf (q ^ (2 * b * n + p)) (q ^ (2 * p))) := by
  have hqp : ‖q ^ p‖ < 1 := norm_zpow_pos_lt_one hq hp
  have hne : TauCeti.qPochhammerInf (q ^ p) (q ^ p) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqp hqp
  rw [quintProd_mul_eq_ten_qPochhammerInf hq0 p b m n]
  field_simp [hne]

/-- **Example 2, Part (1) (`\ref{excor1}`, lines 681–688, repaired $q^{36}$ factor)**:
for $p = 37 = 1^2 + 6^2$ and $b = 1$,
$\frac{Q(q, q^{37}) Q(q^6, q^{37})}{(q^{37}; q^{37})_\infty^2} =
(q, q^6, q^{31}, q^{36}; q^{37})_\infty (q^{25}, q^{35}, q^{39}, q^{49}; q^{74})_\infty =
\sum_{t = 0}^\infty c_t q^t$ (repairing the printed typo $q^{26} \to q^{36}$), and
$c_{37 t + 22} = c_{37 t + 19} = 0$ for all $t \in \mathbb{Z}$. -/
theorem excor1_part1 :
    (∀ {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}, q ≠ 0 → ‖q‖ < 1 →
      quintProd q (q ^ (37 : ℤ)) * quintProd (q ^ (6 : ℤ)) (q ^ (37 : ℤ)) /
          TauCeti.qPochhammerInf (q ^ (37 : ℤ)) (q ^ (37 : ℤ)) ^ 2 =
        (TauCeti.qPochhammerInf q (q ^ (37 : ℤ)) *
            TauCeti.qPochhammerInf (q ^ (6 : ℤ)) (q ^ (37 : ℤ)) *
            TauCeti.qPochhammerInf (q ^ (31 : ℤ)) (q ^ (37 : ℤ)) *
            TauCeti.qPochhammerInf (q ^ (36 : ℤ)) (q ^ (37 : ℤ))) *
          (TauCeti.qPochhammerInf (q ^ (25 : ℤ)) (q ^ (74 : ℤ)) *
            TauCeti.qPochhammerInf (q ^ (35 : ℤ)) (q ^ (74 : ℤ)) *
            TauCeti.qPochhammerInf (q ^ (39 : ℤ)) (q ^ (74 : ℤ)) *
            TauCeti.qPochhammerInf (q ^ (49 : ℤ)) (q ^ (74 : ℤ)))) ∧
    (∀ q : ℝ, 0 < q → q < 1 →
      HasSum (fun t : ℕ ↦ (corProdCoeff 37 1 1 6 t : ℝ) * q ^ t)
        (quintProd q (q ^ (37 : ℤ)) * quintProd (q ^ (6 : ℤ)) (q ^ (37 : ℤ)) /
          TauCeti.qPochhammerInf (q ^ (37 : ℤ)) (q ^ (37 : ℤ)) ^ 2)) ∧
    (∀ t : ℤ,
      corProdCoeff 37 1 1 6 (37 * t + 22) = 0 ∧
        corProdCoeff 37 1 1 6 (37 * t + 19) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro 𝕜 _ q hq0 hq
    have h8 := corProd_eq_eight_qPochhammerInf hq0 hq (by norm_num : (0 : ℤ) < 37) 1 1 6
    norm_num [zpow_one] at h8 ⊢
    linear_combination h8
  · intro q hq0 hq1
    have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
    have hsum := (hasSum_nat_of_two_mul_le (𝕜 := ℝ) (p := 37) (b := 1) (m := 1) (n := 6)
      hq0.ne' hq_norm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2
    simpa only [one_mul, zpow_one] using hsum
  · intro t
    have hp : Prime (37 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    obtain ⟨h1, h2⟩ := maincor_part1 (b := 1) hp (by decide : (37 : ℤ) ≡ 1 [ZMOD 12])
      (by norm_num) (by norm_num) (by norm_num : (37 : ℤ) = 1 ^ 2 + 6 ^ 2)
      (by decide : (2 * 22 : ℤ) ≡ 1 + 6 [ZMOD 37]) t
    norm_num at h1 h2
    exact ⟨h1, h2⟩

/-- **Example 2, Part (2) (`\ref{excor1}`, lines 689–697)**:
for $p = 29 = 2^2 + 5^2$ and $b = 1$,
$\frac{Q(q^2, q^{29}) Q(q^5, q^{29})}{(q^{29}; q^{29})_\infty^2} =
(q^2, q^5, q^{24}, q^{27}; q^{29})_\infty (q^{19}, q^{25}, q^{33}, q^{39}; q^{58})_\infty =
\sum_{t = 0}^\infty c_t q^t$, and $c_{29 t + 42} = c_{29 t + 20} = 0$ for all $t \in \mathbb{Z}$. -/
theorem excor1_part2 :
    (∀ {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}, q ≠ 0 → ‖q‖ < 1 →
      quintProd (q ^ (2 : ℤ)) (q ^ (29 : ℤ)) * quintProd (q ^ (5 : ℤ)) (q ^ (29 : ℤ)) /
          TauCeti.qPochhammerInf (q ^ (29 : ℤ)) (q ^ (29 : ℤ)) ^ 2 =
        (TauCeti.qPochhammerInf (q ^ (2 : ℤ)) (q ^ (29 : ℤ)) *
            TauCeti.qPochhammerInf (q ^ (5 : ℤ)) (q ^ (29 : ℤ)) *
            TauCeti.qPochhammerInf (q ^ (24 : ℤ)) (q ^ (29 : ℤ)) *
            TauCeti.qPochhammerInf (q ^ (27 : ℤ)) (q ^ (29 : ℤ))) *
          (TauCeti.qPochhammerInf (q ^ (19 : ℤ)) (q ^ (58 : ℤ)) *
            TauCeti.qPochhammerInf (q ^ (25 : ℤ)) (q ^ (58 : ℤ)) *
            TauCeti.qPochhammerInf (q ^ (33 : ℤ)) (q ^ (58 : ℤ)) *
            TauCeti.qPochhammerInf (q ^ (39 : ℤ)) (q ^ (58 : ℤ)))) ∧
    (∀ q : ℝ, 0 < q → q < 1 →
      HasSum (fun t : ℕ ↦ (corProdCoeff 29 1 2 5 t : ℝ) * q ^ t)
        (quintProd (q ^ (2 : ℤ)) (q ^ (29 : ℤ)) * quintProd (q ^ (5 : ℤ)) (q ^ (29 : ℤ)) /
          TauCeti.qPochhammerInf (q ^ (29 : ℤ)) (q ^ (29 : ℤ)) ^ 2)) ∧
    (∀ t : ℤ,
      corProdCoeff 29 1 2 5 (29 * t + 42) = 0 ∧
        corProdCoeff 29 1 2 5 (29 * t + 20) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro 𝕜 _ q hq0 hq
    have h8 := corProd_eq_eight_qPochhammerInf hq0 hq (by norm_num : (0 : ℤ) < 29) 1 2 5
    norm_num at h8 ⊢
    linear_combination h8
  · intro q hq0 hq1
    have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
    have hsum := (hasSum_nat_of_two_mul_le (𝕜 := ℝ) (p := 29) (b := 1) (m := 2) (n := 5)
      hq0.ne' hq_norm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2
    simpa only [one_mul] using hsum
  · intro t
    have hp : Prime (29 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have hL := (maincor_part2 (b := 1) (mBar := 15) (nBar := 6) hp
      (by decide : (29 : ℤ) ≡ 5 [ZMOD 12]) (by norm_num) (by norm_num)
      (by norm_num : (29 : ℤ) = 2 ^ 2 + 5 ^ 2)
      (by decide : (2 * 15 : ℤ) ≡ 1 [ZMOD 29])
      (by decide : (5 * 6 : ℤ) ≡ 1 [ZMOD 29])
      (by decide : (2 * 18 : ℤ) ≡ 2 + 5 [ZMOD 29]) (t + 28)).1
    have hR := (maincor_part2 (b := 1) (mBar := 15) (nBar := 6) hp
      (by decide : (29 : ℤ) ≡ 5 [ZMOD 12]) (by norm_num) (by norm_num)
      (by norm_num : (29 : ℤ) = 2 ^ 2 + 5 ^ 2)
      (by decide : (2 * 15 : ℤ) ≡ 1 [ZMOD 29])
      (by decide : (5 * 6 : ℤ) ≡ 1 [ZMOD 29])
      (by decide : (2 * 18 : ℤ) ≡ 2 + 5 [ZMOD 29]) (t + 12)).2
    rw [show 29 * (t + 28) + 1 * 18 * (1 - 3 * 1 * 15) = 29 * t + 20 by ring] at hL
    rw [show 29 * (t + 12) + 1 * 18 * (1 - 3 * 1 * 6) = 29 * t + 42 by ring] at hR
    exact ⟨hR, hL⟩

end Corollary1AndExample2

section LowDegreeAndConcludingRemarks

/-- Explicit low-degree coefficient formula for `quintLaurent a p` when $0 < a$, $3 a < 2 p$,
$3 a \ne p$, and $0 \le t < \min(p + 3 a, 2 p - 3 a)$. -/
theorem quintLaurent_coeff_low_deg {p a t : ℤ} (hp : 0 < p) (ha : 0 < a)
    (h3a : 3 * a < 2 * p) (hne3 : 3 * a ≠ p)
    (ht0 : 0 ≤ t) (ht1 : t < p + 3 * a) (ht2 : t < 2 * p - 3 * a) :
    (quintLaurent a p).coeff t =
      (if t = 0 then 1 else 0) - (if t = a then 1 else 0) -
        (if t = p - 2 * a then 1 else 0) := by
  rw [coeff_quintLaurent]
  simp only [quintRawCoeff_def, hp, ↓reduceDIte]
  have hfib1 : ∀ k : ℤ, quintExp1 a p k = t ↔ k = 0 ∧ t = 0 := fun k ↦ by
    constructor
    · intro hk
      rw [quintExp1_def] at hk
      have h2 := two_mul_pentagonal_int k
      rcases lt_trichotomy k 0 with hlt | rfl | hgt
      · by_cases hk1 : k = -1
        · subst hk1
          norm_num at h2 hk
          omega
        · have hj2 : 2 ≤ -k := by omega
          have hge : 2 * (-k) + 1 ≤ (3 * k - 1) * k / 2 := by
            have : 2 * (2 * (-k) + 1) ≤ (3 * k - 1) * k := by nlinarith
            omega
          have hp_ge : p * (2 * (-k) + 1) ≤ p * ((3 * k - 1) * k / 2) :=
            mul_le_mul_of_nonneg_left hge hp.le
          nlinarith
      · simp at hk
        exact ⟨rfl, hk.symm⟩
      · have hge : 1 ≤ (3 * k - 1) * k / 2 := by
          have : 2 ≤ (3 * k - 1) * k := by nlinarith
          omega
        have hp_ge : p ≤ p * ((3 * k - 1) * k / 2) := by nlinarith
        nlinarith
    · rintro ⟨rfl, rfl⟩
      simp [quintExp1_def]
  have hfib2 : ∀ k : ℤ,
      quintExp2 a p k = t ↔ (k = 0 ∧ t = a) ∨ (k = -1 ∧ t = p - 2 * a) := fun k ↦ by
    constructor
    · intro hk
      rw [quintExp2_def] at hk
      have h2 := two_mul_pentagonal_int k
      rcases lt_trichotomy k 0 with hlt | rfl | hgt
      · by_cases hk1 : k = -1
        · subst hk1
          norm_num at h2
          exact Or.inr ⟨rfl, by omega⟩
        · have hj2 : 2 ≤ -k := by omega
          have hge : 2 * (-k) + 1 ≤ (3 * k - 1) * k / 2 + k := by
            have : 2 * (2 * (-k) + 1) ≤ (3 * k - 1) * k + 2 * k := by nlinarith
            omega
          have hp_ge : p * (2 * (-k) + 1) ≤ p * ((3 * k - 1) * k / 2 + k) :=
            mul_le_mul_of_nonneg_left hge hp.le
          nlinarith
      · simp at hk
        exact Or.inl ⟨rfl, hk.symm⟩
      · have hge : 1 ≤ (3 * k - 1) * k / 2 := by
          have : 2 ≤ (3 * k - 1) * k := by nlinarith
          omega
        have hp_ge : p ≤ p * ((3 * k - 1) * k / 2) := by nlinarith
        nlinarith
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp [quintExp2_def]
      · rw [quintExp2_def]
        have h2 := two_mul_pentagonal_int (-1)
        norm_num at h2 ⊢
        omega
  have hc1 : ((quintExp1_fiber_finite hp a t).toFinset.card : ℤ) =
      if t = 0 then 1 else 0 := by
    by_cases ht_zero : t = 0
    · have heq : (quintExp1_fiber_finite hp a t).toFinset = {0} := by
        ext k
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred, hfib1, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun hk ↦ ⟨hk, ht_zero⟩⟩
      rw [ite_eq_left ht_zero, heq, Finset.card_singleton, Nat.cast_one]
    · have heq : (quintExp1_fiber_finite hp a t).toFinset = ∅ := by
        ext k
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred, hfib1]
        simp [ht_zero]
      rw [ite_eq_right ht_zero, heq, Finset.card_empty, Nat.cast_zero]
  have hc2 : ((quintExp2_fiber_finite hp a t).toFinset.card : ℤ) =
      (if t = a then 1 else 0) + (if t = p - 2 * a then 1 else 0) := by
    by_cases hta : t = a
    · have ht_ne : t ≠ p - 2 * a := by omega
      have heq : (quintExp2_fiber_finite hp a t).toFinset = {0} := by
        ext k
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred, hfib2, Finset.mem_singleton]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ absurd h2.2 ht_ne),
          fun hk ↦ Or.inl ⟨hk, hta⟩⟩
      rw [ite_eq_left hta, ite_eq_right ht_ne, heq, Finset.card_singleton, Nat.cast_one, add_zero]
    · by_cases htp : t = p - 2 * a
      · have heq : (quintExp2_fiber_finite hp a t).toFinset = {-1} := by
          ext k
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred, hfib2, Finset.mem_singleton]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1.2 hta) (fun h2 ↦ h2.1),
            fun hk ↦ Or.inr ⟨hk, htp⟩⟩
        rw [ite_eq_right hta, ite_eq_left htp, heq, Finset.card_singleton, Nat.cast_one, zero_add]
      · have heq : (quintExp2_fiber_finite hp a t).toFinset = ∅ := by
          ext k
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred, hfib2]
          simp [hta, htp]
        rw [ite_eq_right hta, ite_eq_right htp, heq, Finset.card_empty, Nat.cast_zero, add_zero]
  rw [hc1, hc2]
  ring

private lemma coeff_mul_eq_of_trunc {F G A B : LaurentSeries ℤ} {N : ℤ}
    (hF0 : ∀ t < 0, F.coeff t = 0) (hG0 : ∀ t < 0, G.coeff t = 0)
    (hA0 : ∀ t < 0, A.coeff t = 0) (hB0 : ∀ t < 0, B.coeff t = 0)
    (hFA : ∀ t, 0 ≤ t → t ≤ N → F.coeff t = A.coeff t)
    (hGB : ∀ t, 0 ≤ t → t ≤ N → G.coeff t = B.coeff t) :
    (∀ t < 0, (F * G).coeff t = 0) ∧
      (∀ t, 0 ≤ t → t ≤ N → (F * G).coeff t = (A * B).coeff t) := by
  have hvan : ∀ (X Y : LaurentSeries ℤ),
      (∀ t ≤ N, X.coeff t = 0) → (∀ t < 0, Y.coeff t = 0) →
      ∀ t ≤ N, (X * Y).coeff t = 0 := fun X Y hX hY t ht ↦ by
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    by_cases hv : uv.2 < 0
    · exfalso
      exact huv.2.1 (hY uv.2 hv)
    · have hu : uv.1 ≤ N := by omega
      exfalso
      exact huv.1 (hX uv.1 hu)
  have hFG0 : ∀ t < 0, (F * G).coeff t = 0 := fun t ht ↦ by
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    by_cases hv : uv.2 < 0
    · exfalso
      exact huv.2.1 (hG0 uv.2 hv)
    · have hu : uv.1 < 0 := by omega
      exfalso
      exact huv.1 (hF0 uv.1 hu)
  refine ⟨hFG0, fun t ht0 htN ↦ ?_⟩
  have hFA_le : ∀ s ≤ N, (F - A).coeff s = 0 := fun s hs ↦ by
    rw [HahnSeries.coeff_sub]
    by_cases hs0 : s < 0
    · simp [hF0 s hs0, hA0 s hs0]
    · simp [hFA s (not_lt.mp hs0) hs]
  have hGB_le : ∀ s ≤ N, (G - B).coeff s = 0 := fun s hs ↦ by
    rw [HahnSeries.coeff_sub]
    by_cases hs0 : s < 0
    · simp [hG0 s hs0, hB0 s hs0]
    · simp [hGB s (not_lt.mp hs0) hs]
  have hdiff : F * G - A * B = (F - A) * G + (G - B) * A := by ring
  have h1 := hvan (F - A) G hFA_le hG0 t htN
  have h2 := hvan (G - B) A hGB_le hA0 t htN
  have hc := congrArg (fun S : LaurentSeries ℤ ↦ S.coeff t) hdiff
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, h1, h2, add_zero] at hc
  exact sub_eq_zero.mp hc

private lemma single_one_pow (n : ℕ) :
    (HahnSeries.single (1 : ℤ) (1 : ℤ)) ^ n = HahnSeries.single (n : ℤ) (1 : ℤ) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero]
    rfl
  | succ n ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul, Nat.cast_succ]

private lemma coeff_single_one_pow (n : ℕ) (t : ℤ) :
    ((HahnSeries.single (1 : ℤ) (1 : ℤ)) ^ n).coeff t = if t = (n : ℤ) then 1 else 0 := by
  rw [single_one_pow, HahnSeries.coeff_single]
  split_ifs <;> rfl

/-- **Remark 4 (`quintupleprodvanish642026matrixproof.tex:699–701`)**: concrete nonvanishing
coefficients in the series of **Example 2** (`c_0 = 1, c_1 = -1` for $p = 37$, and
`c_0 = 1, c_2 = -1` for $p = 29$). -/
theorem remark4_excor1_nonvanishing :
    corProdCoeff 37 1 1 6 0 = 1 ∧
      corProdCoeff 37 1 1 6 1 = -1 ∧
      corProdCoeff 29 1 2 5 0 = 1 ∧
      corProdCoeff 29 1 2 5 2 = -1 := by
  let X : LaurentSeries ℤ := HahnSeries.single 1 1
  have h10 : ∀ (n : ℕ) (t : ℤ), t < 0 → (X ^ n).coeff t = 0 := fun n t ht ↦ by
    rw [coeff_single_one_pow, ite_eq_right (by omega)]
  have h1_0 : ∀ t < 0, (1 : LaurentSeries ℤ).coeff t = 0 := fun t ht ↦ by
    rw [show (1 : LaurentSeries ℤ) = X ^ 0 by simp, h10 0 t ht]
  have hX0 : ∀ (n : ℕ) (t : ℤ), t < 0 → (1 - X ^ n).coeff t = 0 := fun n t ht ↦ by
    rw [HahnSeries.coeff_sub, h1_0 t ht, h10 n t ht, sub_zero]
  have hinv_trunc : ∀ (d : ℕ), 5 < d →
      ∀ t, 0 ≤ t → t ≤ 5 →
        (HahnSeries.ofPowerSeries ℤ ℤ (invQPochSelfPowerSeries d ^ 2)).coeff t =
          (1 : LaurentSeries ℤ).coeff t := fun d hd t ht0 ht5 ↦ by
    by_cases h0 : t = 0
    · subst h0
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, HahnSeries.ofPowerSeries_apply_coeff,
        invQPochSelfPowerSeries_eq_stretch d, ← map_pow,
        coeff_stretchPowerSeries_of_ne_zero (by omega : d ≠ 0),
        ite_eq_left (Nat.dvd_zero d), Nat.zero_div]
      have hc : (invQPochSelfPowerSeries 1 ^ 2).coeff 0 = 1 := by
        have hm := congrArg PowerSeries.constantCoeff
          (show qPochSelfPowerSeries 1 ^ 2 * invQPochSelfPowerSeries 1 ^ 2 = 1 by
            rw [← mul_pow, qPochSelfPowerSeries_mul_inv, one_pow])
        simpa using hm
      rw [hc, show (1 : LaurentSeries ℤ) = X ^ 0 by simp, coeff_single_one_pow, ite_eq_left rfl]
    · have ht_eq : t = (t.toNat : ℤ) := (Int.toNat_of_nonneg ht0).symm
      rw [ht_eq, HahnSeries.ofPowerSeries_apply_coeff, invQPochSelfPowerSeries_eq_stretch d,
        ← map_pow, coeff_stretchPowerSeries_of_ne_zero (by omega : d ≠ 0)]
      have hnd : ¬ (d ∣ t.toNat) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      rw [ite_eq_right hnd, show (1 : LaurentSeries ℤ) = X ^ 0 by simp, coeff_single_one_pow,
        ite_eq_right (by omega)]
  have h37_1 : ∀ t, 0 ≤ t → t ≤ 5 → (quintLaurent 1 37).coeff t = (1 - X ^ 1).coeff t :=
    fun t ht0 ht5 ↦ by
      rw [quintLaurent_coeff_low_deg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ht0 (by omega) (by omega), HahnSeries.coeff_sub,
        show (1 : LaurentSeries ℤ) = X ^ 0 by simp,
        coeff_single_one_pow, coeff_single_one_pow, ite_eq_right (by omega : t ≠ 37 - 2 * 1)]
      simp
  have h37_6 : ∀ t, 0 ≤ t → t ≤ 5 → (quintLaurent 6 37).coeff t = (1 : LaurentSeries ℤ).coeff t :=
    fun t ht0 ht5 ↦ by
      rw [quintLaurent_coeff_low_deg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ht0 (by omega) (by omega), show (1 : LaurentSeries ℤ) = X ^ 0 by simp,
        coeff_single_one_pow, ite_eq_right (by omega : t ≠ 6),
        ite_eq_right (by omega : t ≠ 37 - 2 * 6)]
      simp
  have hQ37 := coeff_mul_eq_of_trunc
    (fun t ht ↦ quintLaurent_coeff_eq_zero_of_neg (by norm_num) (by norm_num) (by norm_num) ht)
    (fun t ht ↦ quintLaurent_coeff_eq_zero_of_neg (by norm_num) (by norm_num) (by norm_num) ht)
    (hX0 1) h1_0 h37_1 h37_6
  have hC37 := (coeff_mul_eq_of_trunc hQ37.1
    (fun t ht ↦ coeff_ofPowerSeries_eq_zero_of_neg _ ht)
    (fun t ht ↦ by simpa only [mul_one] using hX0 1 t ht)
    h1_0 hQ37.2 (hinv_trunc 37 (by norm_num))).2
  have h29_2 : ∀ t, 0 ≤ t → t ≤ 4 → (quintLaurent 2 29).coeff t = (1 - X ^ 2).coeff t :=
    fun t ht0 ht4 ↦ by
      rw [quintLaurent_coeff_low_deg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ht0 (by omega) (by omega), HahnSeries.coeff_sub,
        show (1 : LaurentSeries ℤ) = X ^ 0 by simp, coeff_single_one_pow, coeff_single_one_pow,
        ite_eq_right (by omega : t ≠ 29 - 2 * 2)]
      simp
  have h29_5 : ∀ t, 0 ≤ t → t ≤ 4 → (quintLaurent 5 29).coeff t = (1 : LaurentSeries ℤ).coeff t :=
    fun t ht0 ht4 ↦ by
      rw [quintLaurent_coeff_low_deg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ht0 (by omega) (by omega), show (1 : LaurentSeries ℤ) = X ^ 0 by simp,
        coeff_single_one_pow, ite_eq_right (by omega : t ≠ 5),
        ite_eq_right (by omega : t ≠ 29 - 2 * 5)]
      simp
  have hQ29 := coeff_mul_eq_of_trunc
    (fun t ht ↦ quintLaurent_coeff_eq_zero_of_neg (by norm_num) (by norm_num) (by norm_num) ht)
    (fun t ht ↦ quintLaurent_coeff_eq_zero_of_neg (by norm_num) (by norm_num) (by norm_num) ht)
    (hX0 2) h1_0 h29_2 h29_5
  have hC29 := (coeff_mul_eq_of_trunc hQ29.1
    (fun t ht ↦ coeff_ofPowerSeries_eq_zero_of_neg _ ht)
    (fun t ht ↦ by simpa only [mul_one] using hX0 2 t ht)
    h1_0 hQ29.2 (fun t ht0 ht4 ↦ hinv_trunc 29 (by norm_num) t ht0 (by omega))).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [corProdCoeff_def, corProdLaurent_def, quintProdLaurent_def, one_mul, one_mul,
      show (37 : ℤ).toNat = 37 by rfl, hC37 0 (by norm_num) (by norm_num), mul_one, mul_one,
      HahnSeries.coeff_sub, show (1 : LaurentSeries ℤ) = X ^ 0 by simp,
      coeff_single_one_pow, coeff_single_one_pow]
    norm_num
  · rw [corProdCoeff_def, corProdLaurent_def, quintProdLaurent_def, one_mul, one_mul,
      show (37 : ℤ).toNat = 37 by rfl, hC37 1 (by norm_num) (by norm_num), mul_one, mul_one,
      HahnSeries.coeff_sub, show (1 : LaurentSeries ℤ) = X ^ 0 by simp,
      coeff_single_one_pow, coeff_single_one_pow]
    norm_num
  · rw [corProdCoeff_def, corProdLaurent_def, quintProdLaurent_def, one_mul, one_mul,
      show (29 : ℤ).toNat = 29 by rfl, hC29 0 (by norm_num) (by norm_num), mul_one, mul_one,
      HahnSeries.coeff_sub, show (1 : LaurentSeries ℤ) = X ^ 0 by simp,
      coeff_single_one_pow, coeff_single_one_pow]
    norm_num
  · rw [corProdCoeff_def, corProdLaurent_def, quintProdLaurent_def, one_mul, one_mul,
      show (29 : ℤ).toNat = 29 by rfl, hC29 2 (by norm_num) (by norm_num), mul_one, mul_one,
      HahnSeries.coeff_sub, show (1 : LaurentSeries ℤ) = X ^ 0 by simp,
      coeff_single_one_pow, coeff_single_one_pow]
    norm_num

/-- **Concluding Remarks, Triple Product (`quintupleprodvanish642026matrixproof.tex:711–718`)**:
exact $t = 0$ coefficient verification $a_6 = a_{16} = a_{18} = 0$ in
$Q(q, q^{31}) Q(q^5, q^{31}) Q(q^6, q^{31}) = \sum_{n = 0}^\infty a_n q^n$. -/
theorem concluding_triple_p31_t0 :
    let P := quintLaurent 1 31 * quintLaurent 5 31 * quintLaurent 6 31
    P.coeff 6 = 0 ∧ P.coeff 16 = 0 ∧ P.coeff 18 = 0 := by
  intro P
  let X : LaurentSeries ℤ := HahnSeries.single 1 1
  have hX0 : ∀ (n : ℕ) (t : ℤ), t < 0 → (1 - X ^ n).coeff t = 0 := fun n t ht ↦ by
    rw [HahnSeries.coeff_sub, show (1 : LaurentSeries ℤ) = X ^ 0 by simp,
      coeff_single_one_pow, coeff_single_one_pow, ite_eq_right (by omega),
      ite_eq_right (by omega), sub_zero]
  have htr : ∀ (a : ℕ), a = 1 ∨ a = 5 ∨ a = 6 →
      ∀ t, 0 ≤ t → t ≤ 18 → (quintLaurent (a : ℤ) 31).coeff t = (1 - X ^ a).coeff t :=
    fun a ha t ht0 ht18 ↦ by
      have ha_pos : 0 < (a : ℤ) := by omega
      have h3a : 3 * (a : ℤ) < 2 * 31 := by omega
      have hne3 : 3 * (a : ℤ) ≠ 31 := by omega
      rw [quintLaurent_coeff_low_deg (by norm_num) ha_pos h3a hne3 ht0 (by omega) (by omega),
        HahnSeries.coeff_sub, show (1 : LaurentSeries ℤ) = X ^ 0 by simp,
        coeff_single_one_pow, coeff_single_one_pow,
        ite_eq_right (by omega : t ≠ 31 - 2 * (a : ℤ))]
      simp
  have h12 := coeff_mul_eq_of_trunc
    (fun t ht ↦ quintLaurent_coeff_eq_zero_of_neg (by norm_num) (by norm_num) (by norm_num) ht)
    (fun t ht ↦ quintLaurent_coeff_eq_zero_of_neg (by norm_num) (by norm_num) (by norm_num) ht)
    (hX0 1) (hX0 5) (htr 1 (Or.inl rfl)) (htr 5 (Or.inr (Or.inl rfl)))
  have h12_neg : ∀ t < 0, ((1 - X ^ 1) * (1 - X ^ 5)).coeff t = 0 :=
    (coeff_mul_eq_of_trunc (N := 0) (hX0 1) (hX0 5) (hX0 1) (hX0 5)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)).1
  have h123 := (coeff_mul_eq_of_trunc h12.1
    (fun t ht ↦ quintLaurent_coeff_eq_zero_of_neg (by norm_num) (by norm_num) (by norm_num) ht)
    h12_neg (hX0 6) h12.2 (htr 6 (Or.inr (Or.inr rfl)))).2
  simp only [Nat.cast_one, Nat.cast_ofNat] at h123
  have hexp : (1 - X ^ 1) * (1 - X ^ 5) * (1 - X ^ 6) =
      X ^ 0 - X ^ 1 - X ^ 5 + X ^ 7 + X ^ 11 - X ^ 12 := by
    rw [pow_zero]
    ring
  have hval : ∀ t : ℤ, 0 ≤ t → t ≤ 18 → t ≠ 0 → t ≠ 1 → t ≠ 5 → t ≠ 7 → t ≠ 11 → t ≠ 12 →
      P.coeff t = 0 := fun t ht0 ht18 h0 h1 h5 h7 h11 h12' ↦ by
    dsimp only [P]
    rw [h123 t ht0 ht18, hexp]
    dsimp only [X]
    simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, coeff_single_one_pow]
    norm_num [h0, h1, h5, h7, h11, h12']
  exact ⟨hval 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    hval 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    hval 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Concluding Remarks, Quadruple Product (`quintupleprodvanish642026matrixproof.tex:719–726`)**:
exact $t = 0$ coefficient verification $b_{21} = b_{25} = b_{26} = b_{30} = 0$ in
$Q(q, q^{41}) Q(q^4, q^{41}) Q(q^5, q^{41}) Q(q^9, q^{41}) = \sum_{n = 0}^\infty b_n q^n$. -/
theorem concluding_quadruple_p41_t0 :
    let Q := quintLaurent 1 41 * quintLaurent 4 41 * quintLaurent 5 41 * quintLaurent 9 41
    Q.coeff 21 = 0 ∧ Q.coeff 25 = 0 ∧ Q.coeff 26 = 0 ∧ Q.coeff 30 = 0 := by
  intro Q
  let X : LaurentSeries ℤ := HahnSeries.single 1 1
  have hX0 : ∀ (n : ℕ) (t : ℤ), t < 0 → (1 - X ^ n).coeff t = 0 := fun n t ht ↦ by
    rw [HahnSeries.coeff_sub, show (1 : LaurentSeries ℤ) = X ^ 0 by simp,
      coeff_single_one_pow, coeff_single_one_pow, ite_eq_right (by omega),
      ite_eq_right (by omega), sub_zero]
  have htr3 : ∀ (a : ℕ), a = 1 ∨ a = 4 ∨ a = 5 →
      ∀ t, 0 ≤ t → t ≤ 30 → (quintLaurent (a : ℤ) 41).coeff t = (1 - X ^ a).coeff t :=
    fun a ha t ht0 ht30 ↦ by
      have ha_pos : 0 < (a : ℤ) := by omega
      have h3a : 3 * (a : ℤ) < 2 * 41 := by omega
      have hne3 : 3 * (a : ℤ) ≠ 41 := by omega
      rw [quintLaurent_coeff_low_deg (by norm_num) ha_pos h3a hne3 ht0 (by omega) (by omega),
        HahnSeries.coeff_sub, show (1 : LaurentSeries ℤ) = X ^ 0 by simp,
        coeff_single_one_pow, coeff_single_one_pow,
        ite_eq_right (by omega : t ≠ 41 - 2 * (a : ℤ))]
      simp
  have htr9 : ∀ t, 0 ≤ t → t ≤ 30 →
      (quintLaurent 9 41).coeff t = (1 - X ^ 9 - X ^ 23).coeff t := fun t ht0 ht30 ↦ by
    rw [quintLaurent_coeff_low_deg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ht0 (by omega) (by omega), HahnSeries.coeff_sub, HahnSeries.coeff_sub,
      show (1 : LaurentSeries ℤ) = X ^ 0 by simp,
      coeff_single_one_pow, coeff_single_one_pow, coeff_single_one_pow]
    norm_num
  have hX9_neg : ∀ t < 0, (1 - X ^ 9 - X ^ 23).coeff t = 0 := fun t ht ↦ by
    rw [HahnSeries.coeff_sub, hX0 9 t ht, coeff_single_one_pow, ite_eq_right (by omega), sub_zero]
  have h12 := coeff_mul_eq_of_trunc
    (fun t ht ↦ quintLaurent_coeff_eq_zero_of_neg (by norm_num) (by norm_num) (by norm_num) ht)
    (fun t ht ↦ quintLaurent_coeff_eq_zero_of_neg (by norm_num) (by norm_num) (by norm_num) ht)
    (hX0 1) (hX0 4) (htr3 1 (Or.inl rfl)) (htr3 4 (Or.inr (Or.inl rfl)))
  have h12_neg := (coeff_mul_eq_of_trunc (N := 0) (hX0 1) (hX0 4) (hX0 1) (hX0 4)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)).1
  have h123 := coeff_mul_eq_of_trunc h12.1
    (fun t ht ↦ quintLaurent_coeff_eq_zero_of_neg (by norm_num) (by norm_num) (by norm_num) ht)
    h12_neg (hX0 5) h12.2 (htr3 5 (Or.inr (Or.inr rfl)))
  have h123_neg := (coeff_mul_eq_of_trunc (N := 0) h12_neg (hX0 5) h12_neg (hX0 5)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)).1
  have h1234 := (coeff_mul_eq_of_trunc h123.1
    (fun t ht ↦ quintLaurent_coeff_eq_zero_of_neg (by norm_num) (by norm_num) (by norm_num) ht)
    h123_neg hX9_neg h123.2 htr9).2
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1234
  have hexp : (1 - X ^ 1) * (1 - X ^ 4) * (1 - X ^ 5) * (1 - X ^ 9 - X ^ 23) =
      X ^ 0 - X ^ 1 - X ^ 4 + X ^ 6 + X ^ 13 - X ^ 15 - X ^ 18 + X ^ 19 -
        X ^ 23 + X ^ 24 + X ^ 27 - X ^ 29 - X ^ 32 + X ^ 33 := by
    rw [pow_zero]
    ring
  have hval : ∀ t : ℤ, 0 ≤ t → t ≤ 30 →
      t ∉ ({0, 1, 4, 6, 13, 15, 18, 19, 23, 24, 27, 29, 32, 33} : Finset ℤ) →
      Q.coeff t = 0 := fun t ht0 ht30 hnot ↦ by
    dsimp only [Q]
    rw [h1234 t ht0 ht30, hexp]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hnot with ⟨h0, h1, h4, h6, h13, h15, h18, h19, h23, h24, h27, h29, h32, h33⟩
    dsimp only [X]
    simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, coeff_single_one_pow]
    norm_num [h0, h1, h4, h6, h13, h15, h18, h19, h23, h24, h27, h29, h32, h33]
  exact ⟨hval 21 (by norm_num) (by norm_num) (by decide),
    hval 25 (by norm_num) (by norm_num) (by decide),
    hval 26 (by norm_num) (by norm_num) (by decide),
    hval 30 (by norm_num) (by norm_num) (by decide)⟩

end LowDegreeAndConcludingRemarks

end

end Papers.arxiv_2606_06701
