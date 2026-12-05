module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, "Sharp Euler-factor positivity
   for the BG-rank-refined five-core crank", arXiv:2610.28186v1, https://arxiv.org/abs/2610.28186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28186.Defs
public import Papers.arxiv_2610_28186.SeriesTools
public import Papers.arxiv_2610_28186.AbacusCoordinates
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import PaperLib.Combinatorics.Young.DoubledPartition

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive Two-Theta Kernel, Support, and Strict-Partition Kernel

Formalization of Section 3 of `arXiv:2610.28186`: `theta0`, `theta1`, `seriesR`, `seriesU`,
quadratic completion and telescoping, `isNonnegUQ_thetaKernel`, `coeff_coeffU_thetaKernel_one_two`,
`thetaKernel_four_support`, `bipartitionBgCount`, `bipartition_bg_ineq`, `strictBgSeries_eq`, and
`strict_bipartition_ineq`.

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`), Section 3:
  Proposition `prop:kernel`, Corollary `cor:kernel-support`, and Remark
  `rem:strict-partition-kernel`.
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial Finset

/-! ### Private indicator-sum and `eulerProd` helpers -/

private lemma sum_Icc_indicator_bij {A B C D : ℤ} {P Q : ℤ → Prop}
    [DecidablePred P] [DecidablePred Q] (e : ℤ ≃ ℤ)
    (he : ∀ x, P x ↔ Q (e x)) (hP : ∀ x, P x → A ≤ x ∧ x ≤ B) (hQ : ∀ y, Q y → C ≤ y ∧ y ≤ D) :
    (∑ x ∈ Icc A B, if P x then (1 : ℤ) else 0) =
      ∑ y ∈ Icc C D, if Q y then (1 : ℤ) else 0 := by
  refine sum_bij_ne_zero (fun x _ _ ↦ e x) ?_ (fun _ _ _ _ _ _ h ↦ e.injective h) ?_ ?_
  · intro x _ hx
    exact mem_Icc.mpr (hQ (e x) ((he x).mp (by by_contra h; exact hx (by simp [h]))))
  · intro y _ hy
    have hpx : P (e.symm y) :=
      (he (e.symm y)).mpr (by simpa using (by by_contra h; exact hy (by simp [h]) : Q y))
    exact ⟨e.symm y, mem_Icc.mpr (hP _ hpx), by simp [hpx], e.apply_symm_apply y⟩
  · intro x _ hx; have hpx : P x := by by_contra h; exact hx (by simp [h])
    simp only [hpx, (he x).mp hpx, ↓reduceIte]

private lemma sum_Icc_two_roots {A B a b : ℤ} {P : ℤ → Prop} [DecidablePred P]
    (hab : a ≠ b) (ha : A ≤ a ∧ a ≤ B) (hb : A ≤ b ∧ b ≤ B)
    (hiff : ∀ x, P x ↔ x = a ∨ x = b) :
    (∑ x ∈ Icc A B, if P x then (1 : ℤ) else 0) = 2 := by
  have hsub : ({a, b} : Finset ℤ) ⊆ Icc A B := fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_Icc]; rcases hx with rfl | rfl <;> assumption
  rw [← sum_subset hsub]
  · rw [sum_pair hab, ite_eq_left_iff.mpr fun h ↦ False.elim (h ((hiff a).mpr (Or.inl rfl))),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ((hiff b).mpr (Or.inr rfl)))]; norm_num
  · intro x _ hx; simp only [mem_insert, mem_singleton] at hx
    simp [show ¬ P x from fun h ↦ hx ((hiff x).mp h)]
lemma eulerProd_congr {c₁ c₂ : ℕ → ℕ} (h : ∀ k, 1 ≤ k → c₁ k = c₂ k) :
    eulerProd c₁ = eulerProd c₂ := by
  ext n; rw [eulerProd_def, eulerProd_def, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  congr 1; exact prod_congr rfl fun k hk ↦ by rw [h k (mem_Icc.mp hk).1]
lemma coeff_X_pow_mul_expand2_congr {d N : ℕ} {f g : SeriesZ}
    (h : ∀ n ≤ N, f.coeff n = g.coeff n) :
    (X ^ d * expand 2 (NeZero.ne 2) f).coeff N = (X ^ d * expand 2 (NeZero.ne 2) g).coeff N := by
  rw [coeff_X_pow_mul', coeff_X_pow_mul']; split_ifs with hle
  · by_cases h2 : 2 ∣ N - d
    · obtain ⟨n, hn⟩ := h2; rw [hn, coeff_expand_mul, coeff_expand_mul, h n (by omega)]
    · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2,
        coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]
  · rfl
private lemma pos_iff_of_X_pow_mul_expand2 {d N : ℕ} {f : SeriesZ} (hf : ∀ n, 1 ≤ f.coeff n) :
    0 < (X ^ d * expand 2 (NeZero.ne 2) f).coeff N ↔ d ≤ N ∧ N % 2 = d % 2 := by
  rw [coeff_X_pow_mul']; split_ifs with hle
  · by_cases h2 : 2 ∣ N - d
    · obtain ⟨n, hn⟩ := h2; rw [hn, coeff_expand_mul]; have := hf n
      exact ⟨fun _ ↦ ⟨hle, by omega⟩, fun _ ↦ by omega⟩
    · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]
      exact ⟨by omega, fun ⟨_, hm⟩ ↦ absurd (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) h2⟩
  · exact ⟨by omega, fun ⟨h, _⟩ ↦ absurd h hle⟩
private lemma coeff_expand2_eq_sum_Icc {f : SeriesZ} {N d : ℕ} {A : ℤ} {L : ℕ → ℤ}
    {P : ℤ → ℕ → Prop} [∀ m, DecidablePred (P · m)] {Q : ℤ → Prop} [DecidablePred Q]
    (hf : ∀ m, f.coeff m = ∑ r ∈ Icc (L m) (m : ℤ), if P r m then (1 : ℤ) else 0)
    (e : ℤ ≃ ℤ) (hQ_imp : ∀ a, Q a → d ≤ N ∧ 2 ∣ (N - d))
    (hiff : ∀ m : ℕ, d ≤ N → N - d = 2 * m → ∀ a, Q a ↔ P (e a) m)
    (hQ : ∀ a, Q a → -A ≤ a ∧ a ≤ A) (hP : ∀ m r, P r m → L m ≤ r ∧ r ≤ m) :
    (∑ a ∈ Icc (-A) A, if Q a then (1 : ℤ) else 0) =
      (X ^ d * expand 2 (NeZero.ne 2) f).coeff N := by
  rw [coeff_X_pow_mul']
  by_cases hle : d ≤ N
  · simp only [hle, ↓reduceIte]
    by_cases h2 : 2 ∣ N - d
    · obtain ⟨m, hm⟩ := h2; rw [hm, coeff_expand_mul, hf m]
      exact sum_Icc_indicator_bij e (hiff m hle hm) hQ (hP m)
    · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]
      exact sum_eq_zero fun a _ ↦ by simp [show ¬ Q a from fun h ↦ h2 (hQ_imp a h).2]
  · simp only [hle, ↓reduceIte]
    exact sum_eq_zero fun a _ ↦ by simp [show ¬ Q a from fun h ↦ hle (hQ_imp a h).1]
lemma quad_nonneg_2h (h : ℤ) : 0 ≤ h * (2 * h - 1) := by
  rcases le_or_gt h 0 with hh | hh <;> nlinarith
lemma coeff_coeffU_thetaS_mul (a b : ℤ) (N : ℕ) :
    (coeffU a thetaS * coeffU b thetaS).coeff N =
      if a * (2 * a - 1) + b * (2 * b - 1) = (N : ℤ) then 1 else 0 := by
  rw [coeffU_thetaS, coeffU_thetaS, ← pow_add, coeff_X_pow]
  have := quad_nonneg_2h a; have := quad_nonneg_2h b
  simp [show N = (a * (2 * a - 1)).toNat + (b * (2 * b - 1)).toNat ↔
      a * (2 * a - 1) + b * (2 * b - 1) = (N : ℤ) by omega]

/-! ### Auxiliary theta and colored-partition series (`eq:theta-def`, `eq:R-def`) -/

/-- The theta series $\vartheta_0(x) = \sum_{r \in \mathbb{Z}} x^{2r^2} = \varphi(x^2)$. -/
noncomputable def theta0 : SeriesZ := expand 2 (NeZero.ne 2) (ramanujanPhi ℤ)
/-- Definitional formula for `theta0`. -/
lemma theta0_def : theta0 = expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) := by rfl
@[simp] lemma coeff_theta0_zero : theta0.coeff 0 = 1 := by
  rw [theta0_def]; change (expand 2 (NeZero.ne 2) (ramanujanPhi ℤ)).coeff (2 * 0) = 1
  rw [coeff_expand_mul, coeff_ramanujanPhi_zero]
lemma coeff_theta0_two_mul_sq {r : ℕ} (hr : 0 < r) : theta0.coeff (2 * r ^ 2) = 2 := by
  rw [theta0_def, coeff_expand_mul, coeff_ramanujanPhi_sq ℤ (Nat.ne_of_gt hr)]
lemma coeff_theta0_eq_zero {n : ℕ} (hn : ∀ r : ℕ, 2 * r ^ 2 ≠ n) : theta0.coeff n = 0 := by
  rw [theta0_def]
  by_cases hd : 2 ∣ n
  · obtain ⟨k, rfl⟩ := hd; rw [coeff_expand_mul]
    exact coeff_ramanujanPhi_eq_zero ℤ fun ⟨r, hr⟩ ↦ hn r (by rw [sq, ← hr])
  · exact coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hd
lemma coeff_theta0 (n : ℕ) [Decidable (∃ r : ℕ, 0 < r ∧ 2 * r ^ 2 = n)] :
    theta0.coeff n = if n = 0 then 1 else if ∃ r : ℕ, 0 < r ∧ 2 * r ^ 2 = n then 2 else 0 := by
  by_cases h0 : n = 0
  · subst h0; simp [coeff_theta0_zero]
  · simp only [h0, ↓reduceIte]
    by_cases hex : ∃ r : ℕ, 0 < r ∧ 2 * r ^ 2 = n
    · simp only [hex, ↓reduceIte]; obtain ⟨r, hr, rfl⟩ := hex; exact coeff_theta0_two_mul_sq hr
    · simp only [hex, ↓reduceIte]
      exact coeff_theta0_eq_zero fun r hr ↦ by
        rcases Nat.eq_zero_or_pos r with rfl | hp <;> [exact h0 (by omega); exact hex ⟨r, hp, hr⟩]
lemma coeff_theta0_eq_sum_int (n : ℕ) :
    theta0.coeff n =
      ∑ r ∈ Icc (-(n : ℤ)) (n : ℤ), if 2 * r ^ 2 = (n : ℤ) then (1 : ℤ) else 0 := by
  classical
  rw [coeff_theta0]
  by_cases h0 : n = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    by_cases hex : ∃ r : ℕ, 0 < r ∧ 2 * r ^ 2 = n
    · simp only [hex, ↓reduceIte]; obtain ⟨r, hr, rfl⟩ := hex
      exact (sum_Icc_two_roots (by omega : (r : ℤ) ≠ -(r : ℤ))
        (by push_cast; constructor <;> nlinarith) (by push_cast; constructor <;> nlinarith)
        fun x ↦ ⟨fun hx ↦ by
            push_cast at hx
            rcases mul_eq_zero.mp (show (x - r) * (x + r) = 0 by linarith) with h | h <;>
              [left; right] <;> omega,
          by rintro (rfl | rfl) <;> push_cast <;> ring⟩).symm
    · simp only [hex, ↓reduceIte]; symm; refine sum_eq_zero fun x _ ↦ ?_
      have hne : 2 * x ^ 2 ≠ (n : ℤ) := fun heq ↦ by
        have hnat : 2 * x.natAbs ^ 2 = n := by
          have : ((2 * x.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by push_cast; rw [sq_abs]; exact heq
          exact_mod_cast this
        rcases Nat.eq_zero_or_pos x.natAbs with hz | hp
        · exact h0 (by rw [hz] at hnat; omega)
        · exact hex ⟨x.natAbs, hp, hnat⟩
      simp [hne]
lemma isNonnegZ_theta0 : IsNonnegZ theta0 := by
  classical
  exact isNonnegZ_iff.mpr fun n ↦ by rw [coeff_theta0]; split_ifs <;> norm_num

/-- The theta series $\vartheta_1(x) = \sum_{r \in \mathbb{Z}} x^{2r(r+1)} = 2 \psi(x^4)$. -/
noncomputable def theta1 : SeriesZ := 2 * expand 4 (NeZero.ne 4) (ramanujanPsi ℤ)
/-- Definitional formula for `theta1`. -/
lemma theta1_def : theta1 = 2 * expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) := by rfl
lemma coeff_theta1_two_mul_mul_succ (r : ℕ) : theta1.coeff (2 * r * (r + 1)) = 2 := by
  rw [theta1_def, show (2 : SeriesZ) = PowerSeries.C (2 : ℤ) by simp, PowerSeries.coeff_C_mul]
  obtain ⟨k, hk⟩ := (Nat.even_mul_succ_self r).two_dvd
  rw [show 2 * r * (r + 1) = 4 * (r * (r + 1) / 2) by
      rw [hk, Nat.mul_div_cancel_left k (by omega)]; linarith,
    coeff_expand_mul, coeff_ramanujanPsi_tri ℤ r, mul_one]
@[simp] lemma coeff_theta1_zero : theta1.coeff 0 = 2 := by
  simpa using coeff_theta1_two_mul_mul_succ 0
lemma coeff_theta1_eq_zero {n : ℕ} (hn : ∀ r : ℕ, 2 * r * (r + 1) ≠ n) : theta1.coeff n = 0 := by
  rw [theta1_def, show (2 : SeriesZ) = PowerSeries.C (2 : ℤ) by simp, PowerSeries.coeff_C_mul]
  by_cases hd : 4 ∣ n
  · obtain ⟨k, rfl⟩ := hd; rw [coeff_expand_mul]
    rw [coeff_ramanujanPsi_eq_zero ℤ fun r hr ↦ by
      obtain ⟨m, hm⟩ := (Nat.even_mul_succ_self r).two_dvd
      have hmk : m = k := by rw [hm, Nat.mul_div_cancel_left m (by omega)] at hr; exact hr
      exact hn r (by subst hmk; nlinarith), mul_zero]
  · rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ hd, mul_zero]
lemma coeff_theta1 (n : ℕ) [Decidable (∃ r : ℕ, 2 * r * (r + 1) = n)] :
    theta1.coeff n = if ∃ r : ℕ, 2 * r * (r + 1) = n then 2 else 0 := by
  by_cases hex : ∃ r : ℕ, 2 * r * (r + 1) = n
  · simp only [hex, ↓reduceIte]; obtain ⟨r, rfl⟩ := hex; exact coeff_theta1_two_mul_mul_succ r
  · simp only [hex, ↓reduceIte]; exact coeff_theta1_eq_zero fun r hr ↦ hex ⟨r, hr⟩
lemma coeff_theta1_eq_sum_int (n : ℕ) :
    theta1.coeff n =
      ∑ r ∈ Icc (-(n : ℤ) - 1) (n : ℤ), if 2 * r * (r + 1) = (n : ℤ) then (1 : ℤ) else 0 := by
  classical
  rw [coeff_theta1]
  by_cases hex : ∃ r : ℕ, 2 * r * (r + 1) = n
  · simp only [hex, ↓reduceIte]; obtain ⟨r, rfl⟩ := hex
    exact (sum_Icc_two_roots (by omega : (r : ℤ) ≠ -(r : ℤ) - 1)
      (by push_cast; constructor <;> nlinarith) (by push_cast; constructor <;> nlinarith)
      fun x ↦ ⟨fun hx ↦ by
          push_cast at hx
          rcases mul_eq_zero.mp (show (x - r) * (x + r + 1) = 0 by linarith) with h | h <;>
            [left; right] <;> omega,
        by rintro (rfl | rfl) <;> push_cast <;> ring⟩).symm
  · simp only [hex, ↓reduceIte]; symm; refine sum_eq_zero fun x _ ↦ ?_
    have hne : 2 * x * (x + 1) ≠ (n : ℤ) := fun heq ↦ by
      by_cases hx : 0 ≤ x
      · lift x to ℕ using hx; exact hex ⟨x, by exact_mod_cast heq⟩
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, -x - 1 = (k : ℤ) := ⟨(-x - 1).toNat, by omega⟩
        have h1 : ((2 * k * (k + 1) : ℕ) : ℤ) = (n : ℤ) := by push_cast; rw [← hk]; linarith
        exact hex ⟨k, by exact_mod_cast h1⟩
    simp [hne]
lemma isNonnegZ_theta1 : IsNonnegZ theta1 := by
  classical
  exact isNonnegZ_iff.mpr fun n ↦ by rw [coeff_theta1]; split_ifs <;> norm_num

/-- Colored-partition series $\mathcal{R}^{(\ell)}_{d, r}(x) = (1 - x^d)^r / (x; x)_\infty^\ell$.
-/
noncomputable def seriesR (ℓ d r : ℕ) : SeriesZ := (1 - X ^ d) ^ r * eulerEInv ^ ℓ
/-- Definitional formula for `seriesR`. -/
lemma seriesR_def (ℓ d r : ℕ) : seriesR ℓ d r = (1 - X ^ d) ^ r * eulerEInv ^ ℓ := by rfl
lemma seriesR_eq_eulerProd {ℓ d r : ℕ} (hd : 1 ≤ d) (hr : r ≤ ℓ) :
    seriesR ℓ d r = eulerProd (Function.update (fun _ ↦ ℓ) d (ℓ - r)) := by
  induction r with
  | zero =>
    rw [seriesR_def, pow_zero, one_mul, Nat.sub_zero, ← eulerProd_const ℓ]
    exact eulerProd_congr fun k _ ↦ by by_cases hk : k = d <;> simp [Function.update, hk]
  | succ r ih =>
    rw [seriesR_def, pow_succ', mul_assoc, ← seriesR_def, ih (by omega),
      one_sub_X_pow_mul_eulerProd hd (by simp [Function.update]; omega)]
    exact eulerProd_congr fun k _ ↦ by
      by_cases hk : k = d
      · subst hk; simp [Function.update]; omega
      · simp [Function.update, hk]
lemma isNonnegZ_seriesR {ℓ d r : ℕ} (hd : 1 ≤ d) (hr : r ≤ ℓ) : IsNonnegZ (seriesR ℓ d r) := by
  rw [seriesR_eq_eulerProd hd hr]; exact isNonnegZ_eulerProd _

/-- Auxiliary correction series $U_t^{(\ell)}(x) = 0$ for $t = 0$ and
$\mathcal{R}^{(\ell)}_{t, 1}(x)$ for $t \ge 1$. -/
noncomputable def seriesU (ℓ t : ℕ) : SeriesZ := if t = 0 then 0 else seriesR ℓ t 1
/-- Definitional formula for `seriesU`. -/
lemma seriesU_def (ℓ t : ℕ) : seriesU ℓ t = if t = 0 then 0 else seriesR ℓ t 1 := by rfl
@[simp] lemma seriesU_zero (ℓ : ℕ) : seriesU ℓ 0 = 0 := by simp [seriesU_def]
lemma seriesU_of_pos {ℓ t : ℕ} (ht : 1 ≤ t) : seriesU ℓ t = seriesR ℓ t 1 := by
  simp [seriesU_def, show t ≠ 0 by omega]
lemma seriesU_eq_mul_eulerEInv (ℓ t : ℕ) : seriesU ℓ t = (1 - X ^ t) * eulerEInv ^ ℓ := by
  by_cases ht : t = 0
  · subst ht; simp [seriesU_zero]
  · rw [seriesU_of_pos (by omega), seriesR_def, pow_one]
lemma isNonnegZ_seriesU {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (t : ℕ) : IsNonnegZ (seriesU ℓ t) := by
  by_cases ht : t = 0
  · subst ht; rw [seriesU_zero]; exact isNonnegZ_zero
  · rw [seriesU_of_pos (by omega)]; exact isNonnegZ_seriesR (by omega) hℓ

/-! ### Quadratic completion and telescoping (`eq:S-coefficient`–`eq:theta-difference-2`) -/

lemma coeff_coeffU_mul_of_support {F G : SeriesUQ} {N : ℕ} {s : Finset ℤ}
    (hs : ∀ n ≤ N, ∀ h : ℤ, (F.coeff n).coeff h ≠ 0 → h ∈ s) (J : ℤ) :
    (coeffU J (F * G)).coeff N = ∑ h ∈ s, (coeffU h F * coeffU (J - h) G).coeff N := by
  classical
  rw [coeff_coeffU, PowerSeries.coeff_mul, laurent_coeff_sum_eq]
  have h1 : ∑ x ∈ antidiagonal N, (F.coeff x.1 * G.coeff x.2).coeff J =
      ∑ x ∈ antidiagonal N, ∑ h ∈ s, (F.coeff x.1).coeff h * (G.coeff x.2).coeff (J - h) :=
    sum_congr rfl fun x hx ↦ by
      have := mem_antidiagonal.mp hx; rw [laurent_coeff_mul_eq]
      exact sum_subset (fun h hh ↦ hs x.1 (by omega) h (Finsupp.mem_support_iff.mp hh))
        fun h _ hnot ↦ by rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
  rw [h1, sum_comm]
  exact sum_congr rfl fun h _ ↦ by
    rw [PowerSeries.coeff_mul]; exact sum_congr rfl fun _ _ ↦ by rw [coeff_coeffU, coeff_coeffU]
lemma thetaS_support_le {n N : ℕ} (hn : n ≤ N) {h : ℤ}
    (hh : (thetaS.coeff n).coeff h ≠ 0) : h ∈ Icc (-(N : ℤ)) (N : ℤ) := by
  rw [coeff_coeff_thetaS] at hh
  have : h * (2 * h - 1) = (n : ℤ) := by by_contra hne; exact hh (by simp [hne])
  rw [mem_Icc]; constructor <;> nlinarith

lemma coeffU_thetaS_sq_even {J : ℤ} (hJ : Even J) :
    coeffU J (thetaS ^ 2) = X ^ (J ^ 2 - J).toNat * expand 2 (NeZero.ne 2) theta0 := by
  obtain ⟨k, rfl⟩ := hJ; ext N
  rw [sq, coeff_coeffU_mul_of_support (fun _ hn _ hh ↦ thetaS_support_le hn hh) (k + k)]
  have hJnn : 0 ≤ (k + k) ^ 2 - (k + k) := by nlinarith
  have hid : ∀ h : ℤ, h * (2 * h - 1) + (k + k - h) * (2 * (k + k - h) - 1) =
      4 * (h - k) ^ 2 + ((k + k) ^ 2 - (k + k)) := fun h ↦ by ring
  rw [sum_congr rfl fun h _ ↦ by rw [coeff_coeffU_thetaS_mul, hid h]]
  refine coeff_expand2_eq_sum_Icc coeff_theta0_eq_sum_int (Equiv.subRight k) ?_ ?_ ?_
    (fun _ _ _ ↦ by constructor <;> nlinarith)
  · intro h hh
    have hleZ : (k + k) ^ 2 - (k + k) ≤ (N : ℤ) := by nlinarith
    have hle : ((k + k) ^ 2 - (k + k)).toNat ≤ N := by omega
    refine ⟨hle, Int.ofNat_dvd.mp ⟨2 * (h - k) ^ 2, ?_⟩⟩
    have : ((N - ((k + k) ^ 2 - (k + k)).toNat : ℕ) : ℤ) =
        (N : ℤ) - ((k + k) ^ 2 - (k + k)) := by omega
    push_cast; linarith
  · intro m _ hm h; simp only [Equiv.subRight_apply]
    have : (2 * m : ℤ) = (N : ℤ) - ((k + k) ^ 2 - (k + k)) := by omega
    constructor <;> intro hh <;> linarith
  · intro h hh; have := quad_nonneg_2h (k + k - h); have := hid h; constructor <;> nlinarith

lemma coeffU_thetaS_sq_odd {J : ℤ} (hJ : Odd J) :
    coeffU J (thetaS ^ 2) = X ^ ((J ^ 2 - J).toNat + 1) * expand 2 (NeZero.ne 2) theta1 := by
  obtain ⟨k, rfl⟩ := hJ; ext N
  rw [sq, coeff_coeffU_mul_of_support (fun _ hn _ hh ↦ thetaS_support_le hn hh) (2 * k + 1)]
  have hJnn : 0 ≤ (2 * k + 1) ^ 2 - (2 * k + 1) := by nlinarith
  have hid : ∀ h : ℤ, h * (2 * h - 1) + (2 * k + 1 - h) * (2 * (2 * k + 1 - h) - 1) =
      4 * (h - k - 1) * (h - k) + (((2 * k + 1) ^ 2 - (2 * k + 1)) + 1) := fun h ↦ by ring
  rw [sum_congr rfl fun h _ ↦ by rw [coeff_coeffU_thetaS_mul, hid h]]
  refine coeff_expand2_eq_sum_Icc coeff_theta1_eq_sum_int (Equiv.subRight (k + 1)) ?_ ?_ ?_
    (fun _ _ _ ↦ by constructor <;> nlinarith)
  · intro h hh
    have hnn : 0 ≤ 4 * (h - k - 1) * (h - k) := by
      rcases le_or_gt (h - k) 0 with h' | h' <;> nlinarith
    have hle : ((2 * k + 1) ^ 2 - (2 * k + 1)).toNat + 1 ≤ N := by omega
    refine ⟨hle, Int.ofNat_dvd.mp ⟨2 * (h - k - 1) * (h - k), ?_⟩⟩
    have : ((N - (((2 * k + 1) ^ 2 - (2 * k + 1)).toNat + 1) : ℕ) : ℤ) =
        (N : ℤ) - (((2 * k + 1) ^ 2 - (2 * k + 1)) + 1) := by omega
    push_cast; linarith
  · intro m _ hm h; simp only [Equiv.subRight_apply]
    have : (2 * m : ℤ) = (N : ℤ) - (((2 * k + 1) ^ 2 - (2 * k + 1)) + 1) := by omega
    constructor <;> intro hh <;> linarith
  · intro h hh; have := quad_nonneg_2h (2 * k + 1 - h); have := hid h; constructor <;> nlinarith

/-- Quadratic completion formula for $[u^J] S(u, q)^2$. -/
lemma coeffU_thetaS_sq (J : ℤ) :
    coeffU J (thetaS ^ 2) =
      if Even J then X ^ (J ^ 2 - J).toNat * expand 2 (NeZero.ne 2) theta0
      else X ^ ((J ^ 2 - J).toNat + 1) * expand 2 (NeZero.ne 2) theta1 := by
  by_cases hJ : Even J
  · simp only [hJ, ↓reduceIte]; exact coeffU_thetaS_sq_even hJ
  · simp only [hJ, ↓reduceIte]; exact coeffU_thetaS_sq_odd (Int.not_even_iff_odd.mp hJ)

/-- Coefficient extraction for $[u^J](u S(u^{-1}, q)^2)$ obtained from `coeffU_thetaS_sq` by
$J \mapsto 1 - J$. -/
lemma coeffU_u_mul_thetaSInv_sq (J : ℤ) :
    coeffU J (PowerSeries.C (T 1) * thetaSInv ^ 2) =
      if Even J then X ^ ((J ^ 2 - J).toNat + 1) * expand 2 (NeZero.ne 2) theta1
      else X ^ (J ^ 2 - J).toNat * expand 2 (NeZero.ne 2) theta0 := by
  rw [show thetaSInv ^ 2 = invertU (thetaS ^ 2) by rw [thetaSInv_def, map_pow], coeffU_C_T_mul,
    coeffU_invertU, show -(J - 1) = 1 - J by ring, coeffU_thetaS_sq,
    show (1 - J) ^ 2 - (1 - J) = J ^ 2 - J by ring]
  by_cases hJ : Even J
  · have : ¬ Even (1 - J) := by obtain ⟨k, rfl⟩ := hJ; intro ⟨m, hm⟩; omega
    simp [hJ, this]
  · have : Even (1 - J) := by obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.mp hJ; exact ⟨-k, by ring⟩
    simp [hJ, this]

/-- Coefficient extraction for the numerator of $\mathcal{F}_{\ell, t}(u, q)$. -/
lemma coeffU_thetaKernel_num (t : ℕ) (J : ℤ) :
    coeffU J (PowerSeries.C (T 1) * thetaSInv ^ 2 - X ^ (2 * t + 1) * thetaS ^ 2) =
      if Even J then X ^ ((J ^ 2 - J).toNat + 1) *
        expand 2 (NeZero.ne 2) (theta1 - theta0 + (1 - X ^ t) * theta0)
      else X ^ (J ^ 2 - J).toNat *
        expand 2 (NeZero.ne 2) (theta0 - X * theta1 + X * (1 - X ^ t) * theta1) := by
  rw [coeffU_sub, coeffU_X_pow_mul, coeffU_u_mul_thetaSInv_sq, coeffU_thetaS_sq]
  by_cases hJ : Even J
  · simp only [hJ, ↓reduceIte]
    rw [show theta1 - theta0 + (1 - X ^ t) * theta0 = theta1 - X ^ t * theta0 by ring,
      map_sub, map_mul, map_pow, expand_X, ← pow_mul]
    have hp : (X : SeriesZ) ^ (2 * t + 1) * X ^ (J ^ 2 - J).toNat =
        X ^ ((J ^ 2 - J).toNat + 1) * X ^ (2 * t) := by rw [← pow_add, ← pow_add]; congr 1; omega
    linear_combination -hp * expand 2 (NeZero.ne 2) theta0
  · simp only [hJ, ↓reduceIte]
    rw [show theta0 - X * theta1 + X * (1 - X ^ t) * theta1 = theta0 - X * X ^ t * theta1 by ring,
      map_sub, map_mul, map_mul, map_pow, expand_X, ← pow_mul]
    have hp : (X : SeriesZ) ^ (2 * t + 1) * X ^ ((J ^ 2 - J).toNat + 1) =
        X ^ (J ^ 2 - J).toNat * (X ^ 2 * X ^ (2 * t)) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    linear_combination -hp * expand 2 (NeZero.ne 2) theta1

/-! #### Partial-sum telescoping identities (`eq:theta-difference-1`, `eq:theta-difference-2`) -/

private noncomputable def partialE (M : ℕ) : SeriesZ :=
  1 + 2 * ∑ m ∈ Icc 1 M, (X : SeriesZ) ^ (2 * m ^ 2)
private noncomputable def partialA (M : ℕ) : SeriesZ :=
  2 * ∑ m ∈ range M, (X : SeriesZ) ^ (2 * m * (m + 1))
private lemma sum_telescope1_eq (M : ℕ) :
    ∑ m ∈ Icc 1 M, (X : SeriesZ) ^ (2 * m * (m - 1)) * (1 - X ^ (2 * m)) ^ 2 =
      partialA M - partialE M + X ^ (2 * M * (M + 1)) := by
  induction M with
  | zero => simp [partialA, partialE]
  | succ M ih =>
    have hIcc : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by ext k; simp; omega
    have hE : partialE (M + 1) = partialE M + 2 * X ^ (2 * (M + 1) ^ 2) := by
      dsimp only [partialE]; rw [hIcc, sum_insert (by simp)]; ring
    have hA : partialA (M + 1) = partialA M + 2 * X ^ (2 * M * (M + 1)) := by
      dsimp only [partialA]; rw [sum_range_succ]; ring
    have hp2 : (X : SeriesZ) ^ (2 * M * (M + 1)) * X ^ (2 * (M + 1)) = X ^ (2 * (M + 1) ^ 2) := by
      rw [← pow_add]; congr 1; ring
    have hp3 : (X : SeriesZ) ^ (2 * M * (M + 1)) * (X ^ (2 * (M + 1))) ^ 2 =
        X ^ (2 * (M + 1) * (M + 1 + 1)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [hIcc, sum_insert (by simp), ih, hA, hE, show M + 1 - 1 = M by omega,
      show (X : SeriesZ) ^ (2 * (M + 1) * M) = X ^ (2 * M * (M + 1)) by congr 1; ring]
    linear_combination (2 : SeriesZ) * hp2 - hp3
private lemma sum_telescope2_eq (M : ℕ) :
    ∑ m ∈ range (M + 1), (X : SeriesZ) ^ (2 * m ^ 2) * (1 - X ^ (2 * m + 1)) ^ 2 =
      partialE M - X * partialA (M + 1) + X ^ (2 * (M + 1) ^ 2) := by
  induction M with
  | zero => simp [partialE, partialA]; ring
  | succ M ih =>
    have hIcc : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by ext k; simp; omega
    have hE : partialE (M + 1) = partialE M + 2 * X ^ (2 * (M + 1) ^ 2) := by
      dsimp only [partialE]; rw [hIcc, sum_insert (by simp)]; ring
    have hA : partialA (M + 1 + 1) =
        partialA (M + 1) + 2 * X ^ (2 * (M + 1) * (M + 1 + 1)) := by
      dsimp only [partialA]; rw [sum_range_succ]; ring
    have hp1 : (X : SeriesZ) ^ (2 * (M + 1) ^ 2) * X ^ (2 * (M + 1) + 1) =
        X * X ^ (2 * (M + 1) * (M + 1 + 1)) := by rw [← pow_add, ← pow_succ']; congr 1; ring
    have hp2 : (X : SeriesZ) ^ (2 * (M + 1) ^ 2) * (X ^ (2 * (M + 1) + 1)) ^ 2 =
        X ^ (2 * (M + 1 + 1) ^ 2) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [sum_range_succ, ih, hE, hA]; linear_combination -(2 : SeriesZ) * hp1 + hp2
private lemma coeff_partialE_eq {n M : ℕ} (hM : n < 2 * (M + 1) ^ 2) :
    (partialE M).coeff n = theta0.coeff n := by
  classical
  rw [partialE, map_add, PowerSeries.coeff_one, coeff_theta0,
    show (2 : SeriesZ) = PowerSeries.C (2 : ℤ) by simp, PowerSeries.coeff_C_mul, map_sum]
  by_cases h0 : n = 0
  · subst h0; simp only [↓reduceIte]
    rw [sum_eq_zero fun m hm ↦ by
      have := (mem_Icc.mp hm).1; rw [coeff_X_pow]; simp [show 0 ≠ 2 * m ^ 2 by nlinarith],
      mul_zero, add_zero]
  · simp only [h0, ↓reduceIte, zero_add]
    by_cases hex : ∃ r : ℕ, 0 < r ∧ 2 * r ^ 2 = n
    · simp only [hex, ↓reduceIte]; obtain ⟨r, hr, rfl⟩ := hex
      rw [sum_eq_single r (fun m _ hmr ↦ by
            rw [coeff_X_pow]; simp [show 2 * r ^ 2 ≠ 2 * m ^ 2 from fun h ↦ hmr (by nlinarith)])
          (fun h ↦ False.elim (h (mem_Icc.mpr ⟨hr, by nlinarith⟩))), coeff_X_pow]; simp
    · simp only [hex, ↓reduceIte]
      rw [sum_eq_zero fun m hm ↦ by
        rw [coeff_X_pow]
        simp [show n ≠ 2 * m ^ 2 from fun h ↦ hex ⟨m, (mem_Icc.mp hm).1, h.symm⟩], mul_zero]
private lemma coeff_partialA_eq {n M : ℕ} (hM : n < 2 * M * (M + 1)) :
    (partialA M).coeff n = theta1.coeff n := by
  classical
  rw [partialA, coeff_theta1, show (2 : SeriesZ) = PowerSeries.C (2 : ℤ) by simp,
    PowerSeries.coeff_C_mul, map_sum]
  by_cases hex : ∃ r : ℕ, 2 * r * (r + 1) = n
  · simp only [hex, ↓reduceIte]; obtain ⟨r, rfl⟩ := hex
    rw [sum_eq_single r (fun m _ hmr ↦ by
          rw [coeff_X_pow]
          simp [show 2 * r * (r + 1) ≠ 2 * m * (m + 1) from fun h ↦ hmr (by nlinarith)])
        (fun h ↦ False.elim (h (mem_range.mpr (by nlinarith)))), coeff_X_pow]; simp
  · simp only [hex, ↓reduceIte]
    rw [sum_eq_zero fun m _ ↦ by
      rw [coeff_X_pow]; simp [show n ≠ 2 * m * (m + 1) from fun h ↦ hex ⟨m, h.symm⟩], mul_zero]

/-- First telescoping theta difference:
$\vartheta_1(x) - \vartheta_0(x) = \sum_{m \ge 1} x^{2m(m-1)} (1 - x^{2m})^2$. -/
theorem coeff_theta1_sub_theta0 {n M : ℕ} (hM : n < 2 * M * (M + 1)) :
    (theta1 - theta0).coeff n =
      (∑ m ∈ Icc 1 M, (X : SeriesZ) ^ (2 * m * (m - 1)) * (1 - X ^ (2 * m)) ^ 2).coeff n := by
  rw [sum_telescope1_eq, map_add, map_sub, map_sub, coeff_X_pow,
    coeff_partialA_eq hM, coeff_partialE_eq (by nlinarith : n < 2 * (M + 1) ^ 2)]
  simp [show n ≠ 2 * M * (M + 1) by omega]

/-- Second telescoping theta difference:
$\vartheta_0(x) - x \vartheta_1(x) = \sum_{m \ge 0} x^{2m^2} (1 - x^{2m+1})^2$. -/
theorem coeff_theta0_sub_X_mul_theta1 {n M : ℕ} (hM : n < 2 * (M + 1) ^ 2) :
    (theta0 - X * theta1).coeff n =
      (∑ m ∈ range (M + 1), (X : SeriesZ) ^ (2 * m ^ 2) * (1 - X ^ (2 * m + 1)) ^ 2).coeff n := by
  rw [sum_telescope2_eq, map_add, map_sub, map_sub, coeff_X_pow, coeff_partialE_eq hM]
  have hX : (X * partialA (M + 1)).coeff n = (X * theta1).coeff n := by
    cases n with
    | zero => simp
    | succ k => rw [coeff_succ_X_mul, coeff_succ_X_mul]; exact coeff_partialA_eq (by nlinarith)
  rw [hX]; simp [show n ≠ 2 * (M + 1) ^ 2 by omega]

lemma coeff_mul_congr_left {f₁ f₂ g : SeriesZ} {n : ℕ}
    (h : ∀ k ≤ n, f₁.coeff k = f₂.coeff k) : (f₁ * g).coeff n = (f₂ * g).coeff n := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact sum_congr rfl fun x hx ↦ by have := mem_antidiagonal.mp hx; rw [h x.1 (by omega)]
lemma coeff_theta1_sub_theta0_mul (g : SeriesZ) {n M : ℕ} (hM : n < 2 * M * (M + 1)) :
    ((theta1 - theta0) * g).coeff n =
      (∑ m ∈ Icc 1 M, (X : SeriesZ) ^ (2 * m * (m - 1)) * (1 - X ^ (2 * m)) ^ 2 * g).coeff n := by
  rw [← sum_mul]
  exact coeff_mul_congr_left fun k hk ↦ coeff_theta1_sub_theta0 (lt_of_le_of_lt hk hM)
lemma coeff_theta0_sub_X_mul_theta1_mul (g : SeriesZ) {n M : ℕ}
    (hM : n < 2 * (M + 1) ^ 2) :
    ((theta0 - X * theta1) * g).coeff n =
      (∑ m ∈ range (M + 1),
        (X : SeriesZ) ^ (2 * m ^ 2) * (1 - X ^ (2 * m + 1)) ^ 2 * g).coeff n := by
  rw [← sum_mul]
  exact coeff_mul_congr_left fun k hk ↦ coeff_theta0_sub_X_mul_theta1 (lt_of_le_of_lt hk hM)

/-! ### Positive two-theta kernel and support (`prop:kernel`, `cor:kernel-support`) -/

lemma coeffU_thetaKernel_eq (ℓ t : ℕ) (J : ℤ) :
    coeffU J (thetaKernel ℓ t) =
      if Even J then X ^ ((J ^ 2 - J).toNat + 1) *
          expand 2 (NeZero.ne 2) ((theta1 - theta0) * eulerEInv ^ ℓ + theta0 * seriesU ℓ t)
      else X ^ (J ^ 2 - J).toNat * expand 2 (NeZero.ne 2)
          ((theta0 - X * theta1) * eulerEInv ^ ℓ + X * theta1 * seriesU ℓ t) := by
  have heuler : eulerDInvUQ ^ ℓ = liftZToUQ (expand 2 (NeZero.ne 2) (eulerEInv ^ ℓ)) := by
    rw [eulerDInvUQ_def, ← map_pow, eulerDInv_def, ← map_pow]
  rw [thetaKernel_def, heuler, coeffU_mul_liftZToUQ, coeffU_thetaKernel_num]
  by_cases hJ : Even J <;> simp only [hJ, ↓reduceIte, mul_assoc, ← map_mul] <;>
    congr 2 <;> rw [seriesU_eq_mul_eulerEInv] <;> ring

/-- Exact finite-sum coefficient formula for $[u^J] \mathcal{F}_{\ell, t}(u, q)$. -/
theorem coeff_coeffU_thetaKernel (ℓ t : ℕ) (J : ℤ) (N : ℕ) :
    (coeffU J (thetaKernel ℓ t)).coeff N =
      if Even J then (X ^ ((J ^ 2 - J).toNat + 1) * expand 2 (NeZero.ne 2)
          ((∑ m ∈ Icc 1 (N + 1), X ^ (2 * m * (m - 1)) * seriesR ℓ (2 * m) 2) +
            theta0 * seriesU ℓ t)).coeff N
      else (X ^ (J ^ 2 - J).toNat * expand 2 (NeZero.ne 2)
          ((∑ m ∈ range (N + 1), X ^ (2 * m ^ 2) * seriesR ℓ (2 * m + 1) 2) +
            X * theta1 * seriesU ℓ t)).coeff N := by
  rw [coeffU_thetaKernel_eq]
  by_cases hJ : Even J <;> simp only [hJ, ↓reduceIte] <;>
    refine coeff_X_pow_mul_expand2_congr fun n hn ↦ ?_
  · rw [map_add, map_add, coeff_theta1_sub_theta0_mul (eulerEInv ^ ℓ) (M := N + 1) (by nlinarith)]
    congr 2; exact sum_congr rfl fun m _ ↦ by rw [seriesR_def, mul_assoc]
  · rw [map_add, map_add,
      coeff_theta0_sub_X_mul_theta1_mul (eulerEInv ^ ℓ) (M := N) (by nlinarith)]
    congr 2; exact sum_congr rfl fun m _ ↦ by rw [seriesR_def, mul_assoc]

/-- Nonnegativity of the general two-theta kernel: for every $\ell \ge 2$ and $t \in \mathbb{N}$,
$\mathcal{F}_{\ell, t}(u, q) \in \mathbb{N}[u, u^{-1}][[q]]$. -/
theorem isNonnegUQ_thetaKernel {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (t : ℕ) : IsNonnegUQ (thetaKernel ℓ t) := by
  rw [isNonnegUQ_iff_forall_coeffU]
  intro J; refine isNonnegZ_iff.mpr fun N ↦ ?_; rw [coeff_coeffU_thetaKernel]
  by_cases hJ : Even J <;> simp only [hJ, ↓reduceIte] <;>
    refine isNonnegZ_iff.mp (isNonnegZ_mul (isNonnegZ_X_pow _) (isNonnegZ_expand (NeZero.ne 2)
      (isNonnegZ_add (isNonnegZ_sum _ fun m hm ↦ isNonnegZ_mul (isNonnegZ_X_pow _)
          (isNonnegZ_seriesR ?_ hℓ)) ?_))) N
  · have := (mem_Icc.mp hm).1; omega
  · exact isNonnegZ_mul isNonnegZ_theta0 (isNonnegZ_seriesU (by omega) t)
  · omega
  · exact isNonnegZ_mul (isNonnegZ_mul isNonnegZ_X isNonnegZ_theta1)
      (isNonnegZ_seriesU (by omega) t)

private lemma coeff_eulerEInv_pow_zero (ℓ : ℕ) : (eulerEInv ^ ℓ).coeff 0 = 1 := by
  rw [← eulerProd_const ℓ, coeff_zero_eulerProd]
private lemma coeff_eulerEInv_pow_one (ℓ : ℕ) : (eulerEInv ^ ℓ).coeff 1 = (ℓ : ℤ) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have he0 : eulerEInv.coeff 0 = 1 := by
      rw [eulerEInv_def, Nat.Partition.coeff_partitionSeries]; simp
    have he1 : eulerEInv.coeff 1 = 1 := by
      rw [eulerEInv_def, Nat.Partition.coeff_partitionSeries]; decide
    rw [pow_succ, PowerSeries.coeff_mul, show antidiagonal 1 = {(0, 1), (1, 0)} by decide,
      sum_pair (by decide), ih, coeff_eulerEInv_pow_zero, he0, he1]; push_cast; ring

/-- Sharpness of the threshold $\ell = 2$:
$[u^1 q^2] \mathcal{F}_{\ell, 0}(u, q) = \ell - 2$ for every $\ell \in \mathbb{N}$. -/
theorem coeff_coeffU_thetaKernel_one_two (ℓ : ℕ) :
    (coeffU 1 (thetaKernel ℓ 0)).coeff 2 = (ℓ : ℤ) - 2 := by
  rw [coeffU_thetaKernel_eq]
  have hnot : ¬ Even (1 : ℤ) := by decide
  simp only [hnot, ↓reduceIte, seriesU_zero, mul_zero, add_zero, one_pow, sub_self,
    Int.toNat_zero, pow_zero, one_mul]
  have hc0 : (theta0 - X * theta1).coeff 0 = 1 := by
    rw [map_sub, coeff_theta0_zero, coeff_zero_X_mul, sub_zero]
  have hc1 : (theta0 - X * theta1).coeff 1 = -2 := by
    rw [map_sub, coeff_succ_X_mul, coeff_theta1_zero,
      coeff_theta0_eq_zero (n := 1) fun r hr ↦ by omega]; ring
  change (expand 2 (NeZero.ne 2) ((theta0 - X * theta1) * eulerEInv ^ ℓ)).coeff (2 * 1) =
    (ℓ : ℤ) - 2
  rw [coeff_expand_mul, PowerSeries.coeff_mul, show antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    sum_pair (by decide), coeff_eulerEInv_pow_one, coeff_eulerEInv_pow_zero, hc0, hc1]; ring

/-- The support threshold $\eta(J) = J^2 - J + \mathbf{1}_{\{J \text{ even}\}}$. -/
def etaSupport (J : ℤ) : ℕ := (J ^ 2 - J).toNat + if Even J then 1 else 0
/-- Definitional formula for `etaSupport`. -/
lemma etaSupport_def (J : ℤ) :
    etaSupport J = (J ^ 2 - J).toNat + if Even J then 1 else 0 := by rfl

private lemma one_le_coeff_eulerProd_of_one_le {c : ℕ → ℕ} (hc1 : 1 ≤ c 1) (n : ℕ) :
    1 ≤ (eulerProd c).coeff n := by
  have hsplit : eulerProd c = eulerFactorInv 1 * eulerProd (Function.update c 1 (c 1 - 1)) := by
    rw [← pow_one (eulerFactorInv 1), ← eulerProd_single le_rfl 1, ← eulerProd_add]
    exact eulerProd_congr fun k _ ↦ by
      by_cases hk : k = 1
      · subst hk; simp [Function.update]; omega
      · simp [Function.update, hk]
  rw [hsplit, PowerSeries.coeff_mul]
  have hterm := single_le_sum (a := (n, 0))
    (f := fun x : ℕ × ℕ ↦
      (eulerFactorInv 1).coeff x.1 * (eulerProd (Function.update c 1 (c 1 - 1))).coeff x.2)
    (fun x _ ↦ mul_nonneg (isNonnegZ_iff.mp (isNonnegZ_eulerFactorInv 1) x.1)
      (isNonnegZ_iff.mp (isNonnegZ_eulerProd _) x.2)) (mem_antidiagonal.mpr (add_zero n))
  rw [coeff_eulerFactorInv le_rfl, coeff_zero_eulerProd] at hterm; simpa using hterm

/-- Exact support of $\mathcal{F}_{4, t}(u, q)$: for every $N, t \in \mathbb{N}$ and $J \in
\mathbb{Z}$, $[q^N u^J] \mathcal{F}_{4, t}(u, q) \ge 0$, and strict positivity holds iff
$N \ge \eta(J)$ and $N \equiv \eta(J) \pmod 2$. -/
theorem thetaKernel_four_support (N t : ℕ) (J : ℤ) :
    0 ≤ (coeffU J (thetaKernel 4 t)).coeff N ∧
      (0 < (coeffU J (thetaKernel 4 t)).coeff N ↔
        etaSupport J ≤ N ∧ N % 2 = etaSupport J % 2) := by
  have hR4 : ∀ {d : ℕ}, 1 ≤ d → ∀ n, 1 ≤ (seriesR 4 d 2).coeff n := fun {d} hd n ↦ by
    rw [seriesR_eq_eulerProd hd (by omega)]
    exact one_le_coeff_eulerProd_of_one_le (by
      by_cases h : (1 : ℕ) = d <;> [subst h; skip] <;> simp [Function.update, *]) n
  refine ⟨isNonnegZ_iff.mp (isNonnegUQ_iff_forall_coeffU.mp
    (isNonnegUQ_thetaKernel (ℓ := 4) (by omega) t) J) N, ?_⟩
  rw [coeffU_thetaKernel_eq]
  by_cases hJ : Even J
  · rw [show etaSupport J = (J ^ 2 - J).toNat + 1 by simp [etaSupport_def, hJ]]
    simp only [hJ, ↓reduceIte]; refine pos_iff_of_X_pow_mul_expand2 fun n ↦ ?_
    rw [map_add, coeff_theta1_sub_theta0_mul (eulerEInv ^ 4) (M := n + 1) (by nlinarith), map_sum]
    have hU := isNonnegZ_iff.mp
      (isNonnegZ_mul isNonnegZ_theta0 (isNonnegZ_seriesU (ℓ := 4) (by omega) t)) n
    have hfirst := single_le_sum (s := Icc 1 (n + 1)) (a := 1)
      (f := fun m ↦ ((X : SeriesZ) ^ (2 * m * (m - 1)) * (1 - X ^ (2 * m)) ^ 2 *
        eulerEInv ^ 4).coeff n)
      (fun m hm ↦ by
        rw [mul_assoc, ← seriesR_def]; exact isNonnegZ_iff.mp (isNonnegZ_mul (isNonnegZ_X_pow _)
          (isNonnegZ_seriesR (by have := (mem_Icc.mp hm).1; omega) (by omega))) n)
      (mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hpos : 1 ≤ ((X : SeriesZ) ^ (2 * 1 * (1 - 1)) * (1 - X ^ (2 * 1)) ^ 2 *
        eulerEInv ^ 4).coeff n := by
      rw [show 2 * 1 * (1 - 1) = 0 by rfl, pow_zero, one_mul, ← seriesR_def]
      exact hR4 (d := 2) (by omega) n
    linarith
  · rw [show etaSupport J = (J ^ 2 - J).toNat by simp [etaSupport_def, hJ]]
    simp only [hJ, ↓reduceIte]; refine pos_iff_of_X_pow_mul_expand2 fun n ↦ ?_
    rw [map_add, coeff_theta0_sub_X_mul_theta1_mul (eulerEInv ^ 4) (M := n) (by nlinarith),
      map_sum]
    have hU := isNonnegZ_iff.mp (isNonnegZ_mul (isNonnegZ_mul isNonnegZ_X isNonnegZ_theta1)
      (isNonnegZ_seriesU (ℓ := 4) (by omega) t)) n
    have hfirst := single_le_sum (s := range (n + 1)) (a := 0)
      (f := fun m ↦ ((X : SeriesZ) ^ (2 * m ^ 2) * (1 - X ^ (2 * m + 1)) ^ 2 *
        eulerEInv ^ 4).coeff n)
      (fun m _ ↦ by
        rw [mul_assoc, ← seriesR_def]; exact isNonnegZ_iff.mp (isNonnegZ_mul (isNonnegZ_X_pow _)
          (isNonnegZ_seriesR (by omega) (by omega))) n) (mem_range.mpr (by omega))
    have hpos : 1 ≤ ((X : SeriesZ) ^ (2 * 0 ^ 2) * (1 - X ^ (2 * 0 + 1)) ^ 2 *
        eulerEInv ^ 4).coeff n := by
      rw [show 2 * 0 ^ 2 = 0 by rfl, pow_zero, one_mul, show 2 * 0 + 1 = 1 by rfl, ← seriesR_def]
      exact hR4 (d := 1) le_rfl n
    linarith

/-- Number $B(N, J)$ of ordered pairs of partitions with total size $N$ and total BG-rank $J$
($0$ for $N < 0$, Section 3.1). -/
noncomputable def bipartitionBgCount (N : ℤ) (J : ℤ) : ℤ :=
  if 0 ≤ N then ∑ x ∈ antidiagonal N.toNat,
    ((univ.filter fun pq : Nat.Partition x.1 × Nat.Partition x.2 ↦
      partBgRank pq.1 + partBgRank pq.2 = J).card : ℤ)
  else 0

/-- Definitional formula for `bipartitionBgCount`. -/
lemma bipartitionBgCount_def (N : ℤ) (J : ℤ) :
    bipartitionBgCount N J =
      if 0 ≤ N then ∑ x ∈ antidiagonal N.toNat,
        ((univ.filter fun pq : Nat.Partition x.1 × Nat.Partition x.2 ↦
          partBgRank pq.1 + partBgRank pq.2 = J).card : ℤ)
      else 0 := by rfl

private lemma coeff_coeff_bgSeriesPlus_sq (N : ℕ) (J : ℤ) :
    (((bgSeriesPlus ^ 2).coeff N).coeff J) = bipartitionBgCount (N : ℤ) J := by
  rw [sq, PowerSeries.coeff_mul, laurent_coeff_sum_eq, bipartitionBgCount_def]
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [bgSeriesPlus_def, PowerSeries.coeff_mk, PowerSeries.coeff_mk, sum_mul, laurent_coeff_sum_eq]
  have h1 : ∑ p : Nat.Partition x.1, (T (partBgRank p) * ∑ q : Nat.Partition x.2,
        T (partBgRank q)).coeff J =
      ∑ p : Nat.Partition x.1, ∑ q : Nat.Partition x.2,
        if partBgRank p + partBgRank q = J then (1 : ℤ) else 0 :=
    sum_congr rfl fun p _ ↦ by
      rw [mul_sum, laurent_coeff_sum_eq]
      exact sum_congr rfl fun q _ ↦ by rw [← T_add, T_apply]
  rw [h1, ← sum_product', ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- Exact bipartition interpretation of $F_t = \mathcal{F}_{4, t}$ (Equation `eq:F-def`):
$[q^N u^J] \mathcal{F}_{4, t}(u, q) = B(N, 1 - J) - B(N - 2t - 1, J)$. -/
theorem coeff_coeffU_thetaKernel_four (N t : ℕ) (J : ℤ) :
    (coeffU J (thetaKernel 4 t)).coeff N =
      bipartitionBgCount (N : ℤ) (1 - J) -
        bipartitionBgCount ((N : ℤ) - 2 * (t : ℤ) - 1) J := by
  have hker : thetaKernel 4 t =
      PowerSeries.C (T 1) * bgSeriesMinus ^ 2 - X ^ (2 * t + 1) * bgSeriesPlus ^ 2 := by
    rw [thetaKernel_def, bgSeriesPlus_eq, bgSeriesMinus_eq]
    ring
  rw [hker, coeffU_sub, map_sub]
  have h1 : (coeffU J (PowerSeries.C (T 1) * bgSeriesMinus ^ 2)).coeff N =
      bipartitionBgCount (N : ℤ) (1 - J) := by
    rw [bgSeriesMinus_def, ← map_pow, coeffU_C_T_mul, coeffU_invertU,
      show -(J - 1) = 1 - J by ring, coeff_coeffU, coeff_coeff_bgSeriesPlus_sq]
  have h2 : (coeffU J (X ^ (2 * t + 1) * bgSeriesPlus ^ 2)).coeff N =
      bipartitionBgCount ((N : ℤ) - 2 * (t : ℤ) - 1) J := by
    rw [coeff_coeffU, coeff_X_pow_mul']
    by_cases hle : 2 * t + 1 ≤ N
    · simp only [hle, ↓reduceIte, coeff_coeff_bgSeriesPlus_sq]; congr 1; omega
    · simp only [hle, ↓reduceIte, bipartitionBgCount_def,
        show ¬ (0 : ℤ) ≤ (N : ℤ) - 2 * (t : ℤ) - 1 by omega]; rfl
  rw [h1, h2]

/-- Two-partition BG-rank difference inequality and exact strict-positivity locus
(Corollary `cor:kernel-support`, Equation `eq:bipartition-inequality`). -/
theorem bipartition_bg_ineq (N t : ℕ) (J : ℤ) :
    0 ≤ bipartitionBgCount (N : ℤ) (1 - J) -
        bipartitionBgCount ((N : ℤ) - 2 * (t : ℤ) - 1) J ∧
      (0 < bipartitionBgCount (N : ℤ) (1 - J) -
          bipartitionBgCount ((N : ℤ) - 2 * (t : ℤ) - 1) J ↔
        etaSupport J ≤ N ∧ N % 2 = etaSupport J % 2) := by
  rw [← coeff_coeffU_thetaKernel_four]
  exact thetaKernel_four_support N t J

/-! ### Strict-partition kernel (`rem:strict-partition-kernel`, `eq:strict-bg-known`) -/

/-- Number of strict partitions of $N$ with BG-rank $j$. -/
noncomputable def strictBgCount (N : ℕ) (j : ℤ) : ℕ :=
  Fintype.card {p : Nat.Partition N //
    (YoungDiagram.ofPartition p).IsStrictPartition ∧ partBgRank p = j}
/-- Definitional formula for `strictBgCount`. -/
lemma strictBgCount_def (N : ℕ) (j : ℤ) :
    strictBgCount N j = Fintype.card {p : Nat.Partition N //
      (YoungDiagram.ofPartition p).IsStrictPartition ∧ partBgRank p = j} := by rfl

/-- Generating series $\sum_{\lambda \text{ strict}} u^{\mathrm{BG}(\lambda)} q^{|\lambda|}$. -/
noncomputable def strictBgSeries : SeriesUQ :=
  PowerSeries.mk fun N ↦ ∑ p ∈ univ.filter (fun p : Nat.Partition N ↦
    (YoungDiagram.ofPartition p).IsStrictPartition), T (partBgRank p)
/-- Definitional formula for `strictBgSeries`. -/
lemma strictBgSeries_def : strictBgSeries = PowerSeries.mk fun N ↦
    ∑ p ∈ univ.filter (fun p : Nat.Partition N ↦
      (YoungDiagram.ofPartition p).IsStrictPartition), T (partBgRank p) := by rfl
@[simp] lemma coeff_coeff_strictBgSeries (N : ℕ) (j : ℤ) :
    ((strictBgSeries.coeff N).coeff j) = (strictBgCount N j : ℤ) := by
  rw [strictBgSeries_def, PowerSeries.coeff_mk, laurent_coeff_sum_eq, strictBgCount_def,
    Fintype.card_subtype]
  have hsum := sum_congr (s₁ := univ.filter (fun p : Nat.Partition N ↦
      (YoungDiagram.ofPartition p).IsStrictPartition)) rfl
    fun p _ ↦ T_apply (R := ℤ) j (partBgRank p)
  rw [hsum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter]

/-! #### Elementary proof of `strictBgSeries = thetaS * eulerDInvUQ` via bounded strict boxes -/

private def consRow (r : ℕ) (μ : YoungDiagram) (h : μ.rowLen 0 ≤ r) : YoungDiagram where
  cells := ((range r).image fun j ↦ (0, j)) ∪ (μ.cells.image fun c ↦ (c.1 + 1, c.2))
  isLowerSet := by
    intro a b hab ha; rw [mem_coe, mem_union] at ha ⊢
    rcases ha with ha | ha
    · left; rw [mem_image] at ha ⊢; obtain ⟨j, hj, rfl⟩ := ha
      exact ⟨b.2, mem_range.mpr (lt_of_le_of_lt hab.2 (mem_range.mp hj)),
        Prod.ext (Nat.eq_zero_of_le_zero hab.1).symm rfl⟩
    · rw [mem_image] at ha; obtain ⟨c, hc, rfl⟩ := ha
      have hcμ : c ∈ μ := (YoungDiagram.mem_cells c).mp hc
      rcases Nat.eq_zero_or_pos b.1 with hb0 | hbpos
      · left; rw [mem_image]; have := YoungDiagram.mem_iff_lt_rowLen.mp hcμ
        have := μ.rowLen_anti 0 c.1 (Nat.zero_le _); have := hab.2
        exact ⟨b.2, mem_range.mpr (by omega), Prod.ext hb0.symm rfl⟩
      · right; rw [mem_image]; have := hab.1
        exact ⟨(b.1 - 1, b.2), (YoungDiagram.mem_cells _).mpr
          (μ.isLowerSet (show (b.1 - 1, b.2) ≤ c from ⟨by omega, hab.2⟩) hcμ),
          Prod.ext (by omega) rfl⟩
private lemma mem_consRow {r : ℕ} {μ : YoungDiagram} {h : μ.rowLen 0 ≤ r} {c : ℕ × ℕ} :
    c ∈ consRow r μ h ↔ (c.1 = 0 ∧ c.2 < r) ∨ (0 < c.1 ∧ (c.1 - 1, c.2) ∈ μ) := by
  change c ∈ (consRow r μ h).cells ↔ _
  simp only [consRow, mem_union, mem_image, mem_range, YoungDiagram.mem_cells]
  refine ⟨?_, ?_⟩
  · rintro (⟨j, hj, hcj⟩ | ⟨d, hd, hcd⟩)
    · exact Or.inl (hcj ▸ ⟨rfl, hj⟩)
    · exact Or.inr (hcd ▸ ⟨Nat.succ_pos _, hd⟩)
  · rintro (⟨hc1, hc2⟩ | ⟨hc1, hd⟩)
    · exact Or.inl ⟨c.2, hc2, Prod.ext hc1.symm rfl⟩
    · exact Or.inr ⟨(c.1 - 1, c.2), hd, Prod.ext (by omega) rfl⟩
private lemma yd_ext {μ ν : YoungDiagram} (h : ∀ c, c ∈ μ ↔ c ∈ ν) : μ = ν :=
  YoungDiagram.ext_iff.mpr <|
    Finset.ext fun c ↦ by rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells]; exact h c
private lemma rowLen_eq_of_mem_iff (μ : YoungDiagram) (i r : ℕ)
    (h : ∀ j, (i, j) ∈ μ ↔ j < r) : μ.rowLen i = r := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp ((h _).mpr hlt))
  · exact lt_irrefl _ ((h _).mp (YoungDiagram.mem_iff_lt_rowLen.mpr hgt))
private lemma disjoint_consRow (r : ℕ) (μ : YoungDiagram) :
    Disjoint ((range r).image fun j ↦ (0, j)) (μ.cells.image fun c ↦ (c.1 + 1, c.2)) := by
  rw [disjoint_left]; intro c hc1 hc2; rw [mem_image] at hc1 hc2
  obtain ⟨_, _, rfl⟩ := hc1; obtain ⟨_, _, h2⟩ := hc2; have := (Prod.mk.inj h2).1; omega
private lemma bgRank_consRow {r : ℕ} {μ : YoungDiagram} {h : μ.rowLen 0 ≤ r} :
    bgRank (consRow r μ h) = (if Odd r then 1 else 0) - bgRank μ := by
  have hsum_alt : ∀ m : ℕ, ∑ j ∈ range m, (-1 : ℤ) ^ j = if Odd m then 1 else 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]; rcases Nat.even_or_odd m with hm | hm
      · simp [Nat.not_odd_iff_even.mpr hm, hm.add_one, hm.neg_one_pow]
      · simp [hm, Nat.not_odd_iff_even.mpr (hm.add_odd odd_one), hm.neg_one_pow]
  rw [bgRank_def, bgRank_def]
  change ∑ c ∈ ((range r).image fun j ↦ (0, j)) ∪
      (μ.cells.image fun c ↦ (c.1 + 1, c.2)), (-1 : ℤ) ^ (c.1 + c.2) = _
  rw [sum_union (disjoint_consRow r μ), sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
    sum_image (fun _ _ _ _ h ↦ Prod.ext (Nat.succ.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)]
  simp only [zero_add, hsum_alt, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1; exact sum_congr rfl fun c _ ↦ by
    rw [show c.1 + 1 + c.2 = (c.1 + c.2) + 1 by omega, pow_succ]; ring
private def dropRow0 (μ : YoungDiagram) : YoungDiagram where
  cells := (μ.cells.filter fun c ↦ 0 < c.1).image fun c ↦ (c.1 - 1, c.2)
  isLowerSet := by
    intro a b hab ha; rw [mem_coe, mem_image] at ha ⊢
    obtain ⟨c, hc, rfl⟩ := ha; rw [mem_filter, YoungDiagram.mem_cells] at hc
    exact ⟨(b.1 + 1, b.2), mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr
      (μ.isLowerSet (show (b.1 + 1, b.2) ≤ c from ⟨by have := hab.1; omega, hab.2⟩) hc.1),
      Nat.succ_pos _⟩, Prod.ext (by omega) rfl⟩
private lemma mem_dropRow0 {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ dropRow0 μ ↔ (c.1 + 1, c.2) ∈ μ := by
  change c ∈ (dropRow0 μ).cells ↔ _
  simp only [dropRow0, mem_image, mem_filter, YoungDiagram.mem_cells]
  refine ⟨?_, fun h ↦ ⟨(c.1 + 1, c.2), ⟨h, Nat.succ_pos _⟩, Prod.ext (by omega) rfl⟩⟩
  rintro ⟨d, ⟨hd, hd1⟩, hcd⟩
  exact (Prod.ext (by have := (Prod.mk.inj hcd).1; omega) (Prod.mk.inj hcd).2 :
    d = (c.1 + 1, c.2)) ▸ hd
private noncomputable def strictBgBounded (M : ℕ) : SeriesUQ :=
  ∑ σ : YoungDiagram.StrictBoxDiagram M, PowerSeries.C (T (bgRank σ.1)) * X ^ σ.1.card
private lemma strictBgBounded_zero : strictBgBounded 0 = 1 := by
  rw [strictBgBounded]
  have huniq : ∀ σ : YoungDiagram.StrictBoxDiagram 0,
      σ = YoungDiagram.StrictBoxDiagram.bot 0 := fun σ ↦ by
    apply Subtype.ext; rw [YoungDiagram.StrictBoxDiagram.coe_bot]
    refine yd_ext fun c ↦ ⟨fun hc ↦ ?_, fun h ↦ False.elim (YoungDiagram.notMem_bot c h)⟩
    have := YoungDiagram.mem_iff_lt_rowLen.mp hc
    have := σ.1.rowLen_anti 0 c.1 (Nat.zero_le _); have := σ.rowLen_zero_le; omega
  rw [sum_eq_single (YoungDiagram.StrictBoxDiagram.bot 0)
    (fun σ _ hne ↦ False.elim (hne (huniq σ))) (fun h ↦ False.elim (h (mem_univ _)))]
  have hcard0 : (⊥ : YoungDiagram).card = 0 := rfl
  simp [YoungDiagram.StrictBoxDiagram.coe_bot, T_zero, hcard0]
lemma invertU_C_T (m : ℤ) : invertU (PowerSeries.C (T m)) = PowerSeries.C (T (-m)) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_invertU, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs
  · exact invert_T m
  · simp
private lemma strictBgBounded_succ (k : ℕ) :
    strictBgBounded (k + 1) = strictBgBounded k +
      PowerSeries.C (T (if Odd (k + 1) then 1 else 0)) * X ^ (k + 1) *
        invertU (strictBgBounded k) := by
  open YoungDiagram in
  rw [strictBgBounded, ← sum_filter_add_sum_filter_not univ
    (fun σ : StrictBoxDiagram (k + 1) ↦ σ.1.rowLen 0 ≤ k)]
  congr 1
  · rw [strictBgBounded]
    refine sum_bij (fun σ hσ ↦ ⟨σ.1, fitsInStrictBox_iff.mpr
        ⟨σ.isStrictPartition, (mem_filter.mp hσ).2⟩⟩) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ hab ↦ Subtype.ext (congrArg (fun x : StrictBoxDiagram k ↦ x.1) hab))
      (fun τ _ ↦ ⟨⟨τ.1, fitsInStrictBox_iff.mpr ⟨τ.isStrictPartition,
          τ.rowLen_zero_le.trans (Nat.le_succ k)⟩⟩,
        mem_filter.mpr ⟨mem_univ _, τ.rowLen_zero_le⟩, Subtype.ext rfl⟩) (fun _ _ ↦ rfl)
  · rw [strictBgBounded, map_sum, mul_sum]; symm
    let f : StrictBoxDiagram k → YoungDiagram :=
      fun τ ↦ consRow (k + 1) τ.1 (τ.rowLen_zero_le.trans (Nat.le_succ k))
    have hrl0 : ∀ τ, (f τ).rowLen 0 = k + 1 := fun τ ↦
      rowLen_eq_of_mem_iff _ 0 _ fun j ↦ by rw [mem_consRow]; simp
    have hrls : ∀ τ i, (f τ).rowLen (i + 1) = τ.1.rowLen i := fun τ i ↦
      rowLen_eq_of_mem_iff _ (i + 1) _ fun j ↦ by rw [mem_consRow]; simp [mem_iff_lt_rowLen]
    have hfit : ∀ τ, (f τ).FitsInStrictBox (k + 1) := fun τ ↦
      fitsInStrictBox_iff.mpr ⟨isStrictPartition_iff_rowLen_succ_lt.mpr fun i hi ↦ by
          cases i with
          | zero => rw [hrl0, hrls]; have := τ.rowLen_zero_le; omega
          | succ i =>
            rw [hrls] at hi; rw [hrls, hrls]
            exact (isStrictPartition_iff_rowLen_succ_lt.mp τ.isStrictPartition) i hi,
        by rw [hrl0]⟩
    refine sum_bij (fun τ _ ↦ ⟨f τ, hfit τ⟩)
      (fun τ _ ↦ mem_filter.mpr ⟨mem_univ _, by rw [hrl0]; omega⟩)
      (fun a _ b _ hab ↦ Subtype.ext <| yd_ext fun c ↦ by
        have h1 : f a = f b := congrArg Subtype.val hab
        have h2 : (c.1 + 1, c.2) ∈ f a ↔ (c.1 + 1, c.2) ∈ f b := by rw [h1]
        simpa [f, mem_consRow] using h2)
      (fun σ hσ ↦ by
        have hσ0 : σ.1.rowLen 0 = k + 1 := by
          have := (mem_filter.mp hσ).2; have := σ.rowLen_zero_le; omega
        have hrow : ∀ i, (dropRow0 σ.1).rowLen i = σ.1.rowLen (i + 1) := fun i ↦
          rowLen_eq_of_mem_iff _ i _ fun j ↦ by rw [mem_dropRow0, mem_iff_lt_rowLen]
        have hfit' : (dropRow0 σ.1).FitsInStrictBox k := fitsInStrictBox_iff.mpr
          ⟨isStrictPartition_iff_rowLen_succ_lt.mpr fun i hi ↦ by
            rw [hrow] at hi; rw [hrow, hrow]
            exact (isStrictPartition_iff_rowLen_succ_lt.mp σ.isStrictPartition) (i + 1) hi,
            by rw [hrow]
               have := (isStrictPartition_iff_rowLen_succ_lt.mp σ.isStrictPartition) 0 (by omega)
               omega⟩
        refine ⟨⟨dropRow0 σ.1, hfit'⟩, mem_univ _, Subtype.ext <| yd_ext fun ⟨i, j⟩ ↦ ?_⟩
        rw [mem_consRow, mem_dropRow0]
        cases i with | zero => simp [mem_iff_lt_rowLen, hσ0] | succ i => simp)
      (fun τ _ ↦ by
        have hcard : (f τ).card = (k + 1) + τ.1.card := by
          change (((range (k + 1)).image fun j ↦ (0, j)) ∪
              (τ.1.cells.image fun c ↦ (c.1 + 1, c.2))).card = (k + 1) + τ.1.cells.card
          rw [card_union_of_disjoint (disjoint_consRow (k + 1) τ.1),
            card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), card_range,
            card_image_of_injective _
              (fun _ _ h ↦ Prod.ext (Nat.succ.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)]
        rw [map_mul, map_pow, invertU_X, invertU_C_T, hcard, bgRank_consRow, pow_add,
          sub_eq_add_neg, T_add, map_mul]; ring)

private noncomputable def qBinomZ (q : SeriesZ) (n : ℕ) (k : ℤ) : SeriesZ :=
  if 0 ≤ k then qBinom q n k.toNat else 0
private lemma qBinomZ_zero_lt (q : SeriesZ) (n : ℕ) {k : ℤ} (hk : k < 0) :
    qBinomZ q n k = 0 := by simp [qBinomZ, show ¬ 0 ≤ k by omega]
private lemma qBinomZ_zero_gt (q : SeriesZ) (n : ℕ) {k : ℤ} (hk : (n : ℤ) < k) :
    qBinomZ q n k = 0 := by
  simp only [qBinomZ, show (0 : ℤ) ≤ k by omega, ↓reduceIte]
  exact qBinom_eq_zero_of_lt q (by omega)
private lemma qBinomZ_symm (q : SeriesZ) (n : ℕ) (k : ℤ) :
    qBinomZ q n ((n : ℤ) - k) = qBinomZ q n k := by
  by_cases h1 : k < 0
  · rw [qBinomZ_zero_lt q n h1, qBinomZ_zero_gt q n (by omega)]
  · by_cases h2 : (n : ℤ) < k
    · rw [qBinomZ_zero_gt q n h2, qBinomZ_zero_lt q n (by omega)]
    · simp only [qBinomZ, show 0 ≤ k by omega, show 0 ≤ (n : ℤ) - k by omega, ↓reduceIte]
      rw [show ((n : ℤ) - k).toNat = n - k.toNat by omega]; exact qBinom_symm q (by omega)
private lemma qBinomZ_succ (q : SeriesZ) (n : ℕ) (k : ℤ) :
    qBinomZ q (n + 1) k = q ^ k.toNat * qBinomZ q n k + qBinomZ q n (k - 1) := by
  by_cases h0 : k < 0
  · rw [qBinomZ_zero_lt q _ h0, qBinomZ_zero_lt q _ h0, qBinomZ_zero_lt q _ (by omega)]; ring
  · by_cases hk0 : k = 0
    · subst hk0; simp [qBinomZ, qBinom_zero_right]
    · simp only [qBinomZ, show 0 ≤ k by omega, show 0 ≤ k - 1 by omega, ↓reduceIte]
      obtain ⟨r, hr⟩ : ∃ r : ℕ, k.toNat = r + 1 := ⟨k.toNat - 1, by omega⟩
      rw [hr, show (k - 1).toNat = r by omega, qBinom_succ_succ]
private lemma qBinomZ_succ_dual (q : SeriesZ) (n : ℕ) (k : ℤ) :
    qBinomZ q (n + 1) k = q ^ ((n : ℤ) + 1 - k).toNat * qBinomZ q n (k - 1) + qBinomZ q n k := by
  have h := qBinomZ_succ q n ((n : ℤ) + 1 - k)
  rw [show qBinomZ q (n + 1) ((n : ℤ) + 1 - k) = qBinomZ q (n + 1) k by
        rw [show (n : ℤ) + 1 - k = ((n + 1 : ℕ) : ℤ) - k by push_cast; ring, qBinomZ_symm],
      show qBinomZ q n ((n : ℤ) + 1 - k) = qBinomZ q n (k - 1) by
        rw [← qBinomZ_symm q n (k - 1)]; congr 1; ring,
      show qBinomZ q n ((n : ℤ) + 1 - k - 1) = qBinomZ q n k by
        rw [← qBinomZ_symm q n k]; congr 1; ring] at h
  exact h
private lemma coeffU_strictBgBounded (M : ℕ) (j : ℤ) :
    coeffU j (strictBgBounded M) =
      X ^ (j * (2 * j - 1)).toNat *
        qBinomZ ((X : SeriesZ) ^ 2) M ((((M + 1) / 2 : ℕ) : ℤ) - j) := by
  set q2 : SeriesZ := X ^ 2
  induction M generalizing j with
  | zero =>
    rw [strictBgBounded_zero, show (0 + 1) / 2 = 0 by decide]
    by_cases hj : j = 0
    · subst hj
      rw [show (X : SeriesZ) ^ ((0 : ℤ) * (2 * 0 - 1)).toNat * qBinomZ q2 0 ((0 : ℕ) - 0) = 1 by
          simp [qBinomZ]]
      ext n; rw [coeff_coeffU, PowerSeries.coeff_one, PowerSeries.coeff_one]; split_ifs <;> simp
    · have hq0 : qBinomZ q2 0 ((0 : ℕ) - j) = 0 := by
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · exact qBinomZ_zero_gt _ 0 (by simp; omega)
        · exact qBinomZ_zero_lt _ 0 (by simp; omega)
      rw [hq0, mul_zero]; ext n; rw [coeff_coeffU, PowerSeries.coeff_one, map_zero]
      split_ifs
      · rw [LaurentPolynomial.coeff_one]; simp [hj]
      · simp
  | succ M ih =>
    rw [strictBgBounded_succ, coeffU_add, mul_assoc, coeffU_C_T_mul, coeffU_X_pow_mul,
      coeffU_invertU]
    rcases Nat.even_or_odd M with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by ring] at ih ⊢
      simp only [show Odd (2 * m + 1) from ⟨m, by ring⟩, ↓reduceIte]
      set K : ℤ := (((m + 1 : ℕ) : ℤ) - j)
      rw [show -(j - 1) = 1 - j by ring, ih j, ih (1 - j), show (2 * m + 1) / 2 = m by omega,
        show (2 * m + 1 + 1) / 2 = m + 1 by omega,
        show qBinomZ q2 (2 * m) ((m : ℤ) - (1 - j)) = qBinomZ q2 (2 * m) K by
          rw [← qBinomZ_symm]; congr 1; simp only [K]; push_cast; ring]
      by_cases hk : 0 ≤ K
      · have := quad_nonneg_2h (1 - j); have := quad_nonneg_2h j
        have hexp : 2 * m + 1 + ((1 - j) * (2 * (1 - j) - 1)).toNat =
            (j * (2 * j - 1)).toNat + 2 * K.toNat := by
          have : (2 * m + 1 : ℤ) + (1 - j) * (2 * (1 - j) - 1) = j * (2 * j - 1) + 2 * K := by
            simp only [K]; push_cast; ring
          omega
        conv_rhs => rw [qBinomZ_succ]
        rw [← mul_assoc, ← pow_add, hexp, pow_add, pow_mul,
          show K - 1 = (m : ℤ) - j by simp only [K]; push_cast; ring]; ring
      · rw [qBinomZ_zero_lt _ _ (by omega), qBinomZ_zero_lt _ _ (by simp only [K] at hk; omega),
          qBinomZ_zero_lt _ _ (by omega)]; ring
    · simp only [Nat.not_odd_iff_even.mpr (show Even (2 * m + 1 + 1) from ⟨m + 1, by ring⟩),
        ↓reduceIte, sub_zero]
      set K : ℤ := (((m + 1 : ℕ) : ℤ) - j)
      rw [ih j, ih (-j), show (2 * m + 1 + 1) / 2 = m + 1 by omega,
        show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega,
        show qBinomZ q2 (2 * m + 1) (((m + 1 : ℕ) : ℤ) - -j) = qBinomZ q2 (2 * m + 1) (K - 1) by
          rw [← qBinomZ_symm]; congr 1; simp only [K]; push_cast; ring]
      by_cases hk : 0 ≤ ((2 * m + 1 : ℕ) : ℤ) + 1 - K
      · have := quad_nonneg_2h (-j); have := quad_nonneg_2h j
        have hexp : 2 * m + 1 + 1 + ((-j) * (2 * (-j) - 1)).toNat =
            (j * (2 * j - 1)).toNat + 2 * (((2 * m + 1 : ℕ) : ℤ) + 1 - K).toNat := by
          have : (2 * m + 1 + 1 : ℤ) + (-j) * (2 * (-j) - 1) =
              j * (2 * j - 1) + 2 * (((2 * m + 1 : ℕ) : ℤ) + 1 - K) := by
            simp only [K]; push_cast; ring
          omega
        conv_rhs => rw [qBinomZ_succ_dual]
        rw [← mul_assoc, ← pow_add, hexp, pow_add, pow_mul]; ring
      · rw [qBinomZ_zero_gt _ (2 * m + 1) (by omega), qBinomZ_zero_gt _ (2 * m + 1) (by omega),
          qBinomZ_zero_gt _ (2 * m + 1 + 1) (by push_cast; omega)]; ring
private lemma qBinom_mul_prod_one_sub (n k : ℕ) (hk : k ≤ n) :
    qBinom (X : SeriesZ) n k * ∏ i ∈ range k, (1 - (X : SeriesZ) ^ (i + 1)) =
      ∏ i ∈ range k, (1 - (X : SeriesZ) ^ (n - k + i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : qBinom (X : SeriesZ) n (k + 1) * (1 - X ^ (k + 1)) =
        qBinom (X : SeriesZ) n k * (1 - X ^ (n - k)) := by
      have h := qBinom_mul_pow_sub_one_ring (X : SeriesZ) n k; linear_combination -h
    rw [prod_range_succ, mul_left_comm, mul_comm (∏ _ ∈ range k, _), hstep, mul_right_comm,
      ih (by omega), prod_range_succ', show n - (k + 1) + 0 + 1 = n - k by omega]
    congr 1; exact prod_congr rfl fun i _ ↦ by congr 2; omega
private lemma coeff_qBinom_eq_coeff_eulerEInv {n k t : ℕ} (hk : k ≤ n) (ht1 : t ≤ k)
    (ht2 : t ≤ n - k) : (qBinom (X : SeriesZ) n k).coeff t = eulerEInv.coeff t := by
  have hinv : (∏ i ∈ range k, (1 - (X : SeriesZ) ^ (i + 1))) *
      (∏ i ∈ range k, eulerFactorInv (i + 1)) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun i _ ↦ one_sub_X_pow_mul_eulerFactorInv (Nat.succ_pos i)
  have hprod : qBinom (X : SeriesZ) n k = (∏ i ∈ range k, eulerFactorInv (i + 1)) *
      ∏ i ∈ range k, (1 - (X : SeriesZ) ^ (n - k + i + 1)) := by
    conv_lhs => rw [← mul_one (qBinom (X : SeriesZ) n k), ← hinv, ← mul_assoc,
      qBinom_mul_prod_one_sub n k hk, mul_comm]
  have hdrop : ∀ (s : Finset ℕ) (f : SeriesZ), (∀ i ∈ s, t < n - k + i + 1) →
      (f * ∏ i ∈ s, (1 - (X : SeriesZ) ^ (n - k + i + 1))).coeff t = f.coeff t := by
    intro s; induction s using Finset.induction_on with
    | empty => intro f _; simp
    | insert a s ha ih =>
      intro f hlt; rw [prod_insert ha, ← mul_assoc, ih _ fun i hi ↦ hlt i (mem_insert_of_mem hi),
        mul_sub, mul_one, map_sub, coeff_mul_X_pow']
      simp [show ¬ n - k + a + 1 ≤ t by have := hlt a (mem_insert_self a s); omega]
  have hIcc : Icc 1 k = (range k).image (· + 1) := by
    ext x; simp only [mem_Icc, mem_image, mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨y, hy, hx⟩ ↦ by omega⟩
  rw [hprod, hdrop _ _ fun i _ ↦ by omega, ← eulerProd_const_one,
    coeff_eulerProd_eq_prod_of_le (fun _ ↦ 1) ht1, hIcc,
    prod_image (fun _ _ _ _ h ↦ by omega)]; simp
private lemma coeff_strictBgBounded_eq {N M : ℕ} (hNM : N ≤ M) :
    (strictBgBounded M).coeff N = strictBgSeries.coeff N := by
  open YoungDiagram in
  rw [strictBgBounded, strictBgSeries_def, PowerSeries.coeff_mk, map_sum]
  have hterm : ∑ σ : StrictBoxDiagram M,
        ((PowerSeries.C (T (bgRank σ.1)) : SeriesUQ) * X ^ σ.1.card).coeff N =
      ∑ σ ∈ univ.filter (fun σ : StrictBoxDiagram M ↦ σ.1.card = N), T (bgRank σ.1) := by
    rw [sum_filter]; exact sum_congr rfl fun σ _ ↦ by simp only [coeff_C_mul_X_pow, eq_comm]
  rw [hterm]
  refine sum_bij (fun σ hσ ↦ σ.1.toPartition (mem_filter.mp hσ).2)
    (fun σ _ ↦ mem_filter.mpr ⟨mem_univ _,
      by rw [ofPartition_toPartition]; exact σ.isStrictPartition⟩)
    (fun _ _ _ _ hab ↦ Subtype.ext <| by
      have h1 := congrArg ofPartition hab
      rwa [ofPartition_toPartition, ofPartition_toPartition] at h1)
    (fun p hp ↦ by
      have hsub : (range ((ofPartition p).rowLen 0)).image (fun j ↦ (0, j)) ⊆
          (ofPartition p).cells := fun c hc ↦ by
        rw [mem_image] at hc; obtain ⟨j, hj, rfl⟩ := hc
        exact (mem_cells _).mpr (mem_iff_lt_rowLen.mpr (mem_range.mp hj))
      have hle := card_le_card hsub
      rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), card_range] at hle
      have hcard : (ofPartition p).cells.card = N := card_ofPartition p
      exact ⟨⟨ofPartition p, fitsInStrictBox_iff.mpr ⟨(mem_filter.mp hp).2, by omega⟩⟩,
        mem_filter.mpr ⟨mem_univ _, hcard⟩, toPartition_ofPartition⟩)
    (fun _ _ ↦ by rw [partBgRank_def, ofPartition_toPartition])

/-- Generating series for strict partitions weighted by BG-rank:
$\sum_{\lambda \text{ strict}} u^{\mathrm{BG}(\lambda)} q^{|\lambda|} = S(u, q) / D(q)$. -/
theorem strictBgSeries_eq : strictBgSeries = thetaS * eulerDInvUQ := by
  refine PowerSeries.ext fun N ↦ LaurentPolynomial.ext fun j ↦ ?_
  rw [← coeff_coeffU, ← coeff_coeffU]; set m := N + j.natAbs
  rw [show (coeffU j strictBgSeries).coeff N = (coeffU j (strictBgBounded (2 * m))).coeff N by
      rw [coeff_coeffU, coeff_coeffU, coeff_strictBgBounded_eq (by omega)],
    coeffU_strictBgBounded, show (2 * m + 1) / 2 = m by omega]
  simp only [qBinomZ, show (0 : ℤ) ≤ (m : ℤ) - j by omega, ↓reduceIte]
  rw [eulerDInvUQ_def, coeffU_mul_liftZToUQ, coeffU_thetaS, eulerDInv_def,
    show qBinom ((X : SeriesZ) ^ 2) (2 * m) ((m : ℤ) - j).toNat =
        expand 2 (NeZero.ne 2) (qBinom (X : SeriesZ) (2 * m) ((m : ℤ) - j).toNat) by
      have h := RingHom.map_qBinom (expand (R := ℤ) 2 (NeZero.ne 2)).toRingHom
        (X : SeriesZ) (2 * m) ((m : ℤ) - j).toNat
      simpa [expand_X] using h.symm]
  exact coeff_X_pow_mul_expand2_congr fun t ht ↦
    coeff_qBinom_eq_coeff_eulerEInv (by omega) (by omega) (by omega)

/-- Number $B_{\mathrm{str}}(N, J)$ of ordered pairs of strict partitions with total size $N$ and
total BG-rank $J$ ($0$ for $N < 0$). -/
noncomputable def strictBipartitionCount (N : ℤ) (J : ℤ) : ℤ :=
  if 0 ≤ N then ∑ x ∈ antidiagonal N.toNat,
    ((univ.filter fun pq : Nat.Partition x.1 × Nat.Partition x.2 ↦
      (YoungDiagram.ofPartition pq.1).IsStrictPartition ∧
        (YoungDiagram.ofPartition pq.2).IsStrictPartition ∧
        partBgRank pq.1 + partBgRank pq.2 = J).card : ℤ)
  else 0
/-- Definitional formula for `strictBipartitionCount`. -/
lemma strictBipartitionCount_def (N : ℤ) (J : ℤ) :
    strictBipartitionCount N J = if 0 ≤ N then ∑ x ∈ antidiagonal N.toNat,
      ((univ.filter fun pq : Nat.Partition x.1 × Nat.Partition x.2 ↦
        (YoungDiagram.ofPartition pq.1).IsStrictPartition ∧
          (YoungDiagram.ofPartition pq.2).IsStrictPartition ∧
          partBgRank pq.1 + partBgRank pq.2 = J).card : ℤ)
    else 0 := by rfl
private lemma coeff_coeff_strictBgSeries_sq (N : ℕ) (J : ℤ) :
    (((strictBgSeries ^ 2).coeff N).coeff J) = strictBipartitionCount (N : ℤ) J := by
  rw [sq, PowerSeries.coeff_mul, laurent_coeff_sum_eq, strictBipartitionCount_def]
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [strictBgSeries_def, PowerSeries.coeff_mk, PowerSeries.coeff_mk, sum_mul,
    laurent_coeff_sum_eq]
  set S1 := univ.filter fun p : Nat.Partition x.1 ↦ (YoungDiagram.ofPartition p).IsStrictPartition
  set S2 := univ.filter fun q : Nat.Partition x.2 ↦ (YoungDiagram.ofPartition q).IsStrictPartition
  have h1 : ∑ p ∈ S1, (T (partBgRank p) * ∑ q ∈ S2, T (partBgRank q)).coeff J =
      ∑ p ∈ S1, ∑ q ∈ S2, if partBgRank p + partBgRank q = J then (1 : ℤ) else 0 :=
    sum_congr rfl fun p _ ↦ by
      rw [mul_sum, laurent_coeff_sum_eq]; exact sum_congr rfl fun q _ ↦ by rw [← T_add, T_apply]
  rw [h1, ← sum_product', ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2; ext ⟨p, q⟩; simp [S1, S2, and_assoc]

/-- Strict-bipartition inequality: for all $N, t \in \mathbb{N}$ and $J \in \mathbb{Z}$,
$B_{\mathrm{str}}(N, 1 - J) - B_{\mathrm{str}}(N - 2t - 1, J) \ge 0$. -/
theorem strict_bipartition_ineq (N t : ℕ) (J : ℤ) :
    0 ≤ strictBipartitionCount (N : ℤ) (1 - J) -
      strictBipartitionCount ((N : ℤ) - 2 * (t : ℤ) - 1) J := by
  have hker : thetaKernel 2 t = PowerSeries.C (T 1) * (invertU strictBgSeries) ^ 2 -
      X ^ (2 * t + 1) * strictBgSeries ^ 2 := by
    rw [thetaKernel_def, strictBgSeries_eq, map_mul, eulerDInvUQ_def, invertU_liftZToUQ,
      ← eulerDInvUQ_def, ← thetaSInv_def]; ring
  have hnn := isNonnegUQ_iff.mp (isNonnegUQ_thetaKernel (by omega : 2 ≤ 2) t) N J
  rw [hker, map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hnn
  have h1 : ((PowerSeries.C (T 1) * (invertU strictBgSeries) ^ 2).coeff N).coeff J =
      strictBipartitionCount (N : ℤ) (1 - J) := by
    rw [← coeff_coeffU, ← map_pow, coeffU_C_T_mul, coeffU_invertU,
      show -(J - 1) = 1 - J by ring, coeff_coeffU, coeff_coeff_strictBgSeries_sq]
  have h2 : ((X ^ (2 * t + 1) * strictBgSeries ^ 2).coeff N).coeff J =
      strictBipartitionCount ((N : ℤ) - 2 * (t : ℤ) - 1) J := by
    rw [coeff_X_pow_mul']
    by_cases hle : 2 * t + 1 ≤ N
    · simp only [hle, ↓reduceIte, coeff_coeff_strictBgSeries_sq]; congr 1; omega
    · simp only [hle, ↓reduceIte, strictBipartitionCount_def,
        show ¬ (0 : ℤ) ≤ (N : ℤ) - 2 * (t : ℤ) - 1 by omega]; rfl
  rw [h1, h2] at hnn; exact hnn

end Papers.arxiv_2610_28186
