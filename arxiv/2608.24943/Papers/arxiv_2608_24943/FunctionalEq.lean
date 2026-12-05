module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. V. Brezhnev, "A Note on the Measure of
   Vector and Pythagorean Theorem", arXiv:2608.24943 (v1), https://arxiv.org/abs/2608.24943.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24943.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Topology.Order.IntermediateValue

/-!
# Functional Equations and Non-Parallelism for Quantitative Measures

This module formalizes Step `(I)` of the proof of Theorem 1 in `arXiv:2608.24943v1`
(`QMP-arXiv.tex`, lines 732–883):

1. Nonnegative additive functions on a bounded interval `[0, M]` (`M > 0`) are linear.
2. Under continuity along rays (`Remark 3`), the scalar action `C c` in axiom `(3)` acts
   multiplicatively via `Q (c • v) = k c * Q v` with `k (-1) = 1` (`Q (-v) = Q v`) and
   `k (c₁ * c₂) = k c₁ * k c₂`.
3. Any nontrivial admissible `ℵ`-pair `(u, v)` is linearly independent (non-parallel).
4. Continuous multiplicative nonnegative functions on `ℝ` have the power-law form
   `k c = |c| ^ α` (`α > 0`), and under smoothness (`Remark 3`) reduce to even integer powers
   `k c = c ^ (2 * p)` (`p ≥ 1`), yielding `Q (a • u + b • v) = (a ^ (2 * p) + b ^ (2 * p)) * Q u`.

## Main declarations

- `additive_on_Icc_nonneg_eq_mul`: linearity of nonnegative additive functions on `[0, M]`.
- `ray_multiplicative_scaling`: multiplicative factorization `Q (c • w) = k c * Q w` on the span
  of an admissible `ℵ`-pair.
- `linearIndependent_of_isAdmissibleAlephPair`: non-parallelism / linear independence of a
  nontrivial admissible `ℵ`-pair.
- `continuous_mul_nonneg_eq_abs_rpow`: continuous power-law solution `k c = |c| ^ α` (`α > 0`).
- `even_pow_of_contDiff_abs_rpow`: reduction of smooth `|c| ^ α` to `c ^ (2 * p)` (`p ≥ 1`).
- `coord_representation_even_pow`: coordinate formula
  `Q (a • u + b • v) = (a ^ (2 * p) + b ^ (2 * p)) * Q u`.

## Source correspondence

- `QMP-arXiv.tex`, lines 732–820: Cauchy additivity of `C_c`, multiplicative scaling `(3')`,
  and `(±)`-involution `Q (-v) = Q v`.
- `QMP-arXiv.tex`, lines 822–833: non-parallelism of `(u, v)`.
- `QMP-arXiv.tex`, lines 836–882: homogeneity `Q (a • v) = Q_num(a) * Q v`, even power law
  `Q_num(a) = a^(2p)`, and intermediate formula `(9)`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_24943

section CauchyAndPowerLaw

/-- Any nonnegative function `g : ℝ → ℝ` that is additive on `[0, M]` (`M > 0`) is linear on
`[0, M]`: `g x = (g M / M) * x`. -/
public theorem additive_on_Icc_nonneg_eq_mul {g : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) M, 0 ≤ g x)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ M → g (x + y) = g x + g y) :
    ∀ x ∈ Set.Icc (0 : ℝ) M, g x = (g M / M) * x := by
  have hg0 : g 0 = 0 := by
    have h := hadd 0 0 le_rfl le_rfl (by linarith)
    rw [add_zero] at h
    linarith
  have hnat : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → (n : ℝ) * t ≤ M → g ((n : ℝ) * t) = (n : ℝ) * g t := by
    intro n
    induction n with
    | zero =>
      intro t _ _
      simp [hg0]
    | succ n ih =>
      intro t ht hle
      have hle' : (n : ℝ) * t ≤ M := by
        have : (n : ℝ) * t ≤ ((n + 1 : ℕ) : ℝ) * t := by
          push_cast
          nlinarith
        linarith
      have hcast : ((n + 1 : ℕ) : ℝ) * t = (n : ℝ) * t + t := by
        push_cast
        ring
      rw [hcast, hadd ((n : ℝ) * t) t (mul_nonneg (Nat.cast_nonneg n) ht) ht (hcast ▸ hle),
        ih t ht hle']
      push_cast
      ring
  have hmono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ M → g x ≤ g y := by
    intro x y hx hxy hy
    have hdiff_nn : 0 ≤ y - x := sub_nonneg.mpr hxy
    have hdiff_le : y - x ≤ M := by linarith
    have heq : y = x + (y - x) := by ring
    have h1 := hadd x (y - x) hx hdiff_nn (heq ▸ hy)
    rw [← heq] at h1
    have h2 : 0 ≤ g (y - x) := hnonneg (y - x) ⟨hdiff_nn, hdiff_le⟩
    linarith
  have hrat : ∀ (k n : ℕ), 0 < n → k ≤ n →
      g ((k : ℝ) * (M / (n : ℝ))) = (g M / M) * ((k : ℝ) * (M / (n : ℝ))) := by
    intro k n hn hkn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiv_nn : 0 ≤ M / (n : ℝ) := div_nonneg hM.le hn_pos.le
    have hmul_eq : (n : ℝ) * (M / (n : ℝ)) = M := mul_div_cancel₀ M hn_pos.ne'
    have hM_eq : g M = (n : ℝ) * g (M / (n : ℝ)) := by
      have h1 := hnat n (M / (n : ℝ)) hdiv_nn hmul_eq.le
      rwa [hmul_eq] at h1
    have hdiv_val : g (M / (n : ℝ)) = g M / (n : ℝ) := by
      rw [hM_eq, mul_div_cancel_left₀ _ hn_pos.ne']
    have hkle : (k : ℝ) * (M / (n : ℝ)) ≤ M := by
      calc (k : ℝ) * (M / (n : ℝ)) ≤ (n : ℝ) * (M / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) hdiv_nn
        _ = M := hmul_eq
    rw [hnat k (M / (n : ℝ)) hdiv_nn hkle, hdiv_val]
    field_simp [hM.ne', hn_pos.ne']
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hxlt
  · rw [div_mul_cancel₀ _ hM.ne']
  · have hgM_nn : 0 ≤ g M := hnonneg M ⟨hM.le, le_rfl⟩
    have hslope_nn : 0 ≤ g M / M := div_nonneg hgM_nn hM.le
    by_contra hne
    have habs_pos : 0 < |g x - (g M / M) * x| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨N, hN⟩ := exists_nat_gt (g M / |g x - (g M / M) * x|)
    have hn_pos_nat : 0 < N + 1 := Nat.succ_pos N
    have hn_pos : (0 : ℝ) < (N + 1 : ℕ) := Nat.cast_pos.mpr hn_pos_nat
    have hstep_pos : 0 < M / ((N + 1 : ℕ) : ℝ) := div_pos hM hn_pos
    set q : ℝ := x * ((N + 1 : ℕ) : ℝ) / M
    have hq_nn : 0 ≤ q := div_nonneg (mul_nonneg hx.1 hn_pos.le) hM.le
    set k : ℕ := Nat.floor q
    have hk_le : (k : ℝ) ≤ q := Nat.floor_le hq_nn
    have hlt_k1 : q < (k : ℝ) + 1 := Nat.lt_floor_add_one q
    have hq_lt_n : q < ((N + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hM]
      nlinarith
    have hk_lt_n : k < N + 1 := by
      by_contra hge
      push Not at hge
      have : (((N + 1 : ℕ) : ℝ)) ≤ (k : ℝ) := Nat.cast_le.mpr hge
      linarith
    have hk1_le_n : k + 1 ≤ N + 1 := Nat.succ_le_of_lt hk_lt_n
    have hlow_x : (k : ℝ) * (M / ((N + 1 : ℕ) : ℝ)) ≤ x := by
      have h1 : (k : ℝ) * (M / ((N + 1 : ℕ) : ℝ)) ≤ q * (M / ((N + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hk_le hstep_pos.le
      have h2 : q * (M / ((N + 1 : ℕ) : ℝ)) = x := by
        dsimp [q]
        field_simp [hM.ne', hn_pos.ne']
      linarith
    have hhigh_x : x ≤ ((k : ℝ) + 1) * (M / ((N + 1 : ℕ) : ℝ)) := by
      have h1 : q * (M / ((N + 1 : ℕ) : ℝ)) ≤ ((k : ℝ) + 1) * (M / ((N + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hlt_k1.le hstep_pos.le
      have h2 : q * (M / ((N + 1 : ℕ) : ℝ)) = x := by
        dsimp [q]
        field_simp [hM.ne', hn_pos.ne']
      linarith
    have hhigh_le_M : ((k + 1 : ℕ) : ℝ) * (M / ((N + 1 : ℕ) : ℝ)) ≤ M := by
      calc ((k + 1 : ℕ) : ℝ) * (M / ((N + 1 : ℕ) : ℝ))
          ≤ ((N + 1 : ℕ) : ℝ) * (M / ((N + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk1_le_n) hstep_pos.le
        _ = M := mul_div_cancel₀ M hn_pos.ne'
    have hglow : (g M / M) * ((k : ℝ) * (M / ((N + 1 : ℕ) : ℝ))) ≤ g x := by
      rw [← hrat k (N + 1) hn_pos_nat (Nat.le_of_lt hk_lt_n)]
      exact hmono (mul_nonneg (Nat.cast_nonneg k) hstep_pos.le) hlow_x hx.2
    have hghigh : g x ≤ (g M / M) * (((k : ℝ) + 1) * (M / ((N + 1 : ℕ) : ℝ))) := by
      have hcast_k1 : (((k : ℝ) + 1) * (M / ((N + 1 : ℕ) : ℝ))) =
          ((k + 1 : ℕ) : ℝ) * (M / ((N + 1 : ℕ) : ℝ)) := by push_cast; ring
      rw [hcast_k1, ← hrat (k + 1) (N + 1) hn_pos_nat hk1_le_n]
      exact hmono hx.1 (hcast_k1 ▸ hhigh_x) hhigh_le_M
    have hdiff_bound : |g x - (g M / M) * x| ≤ g M / ((N + 1 : ℕ) : ℝ) := by
      rw [abs_le]
      have hstep_eq : (g M / M) * (M / ((N + 1 : ℕ) : ℝ)) = g M / ((N + 1 : ℕ) : ℝ) := by
        field_simp [hM.ne', hn_pos.ne']
      constructor
      · have h1 : (g M / M) * ((k : ℝ) * (M / ((N + 1 : ℕ) : ℝ))) - (g M / M) * x =
            -(g M / M) * (x - (k : ℝ) * (M / ((N + 1 : ℕ) : ℝ))) := by ring
        have h2 : x - (k : ℝ) * (M / ((N + 1 : ℕ) : ℝ)) ≤ M / ((N + 1 : ℕ) : ℝ) := by
          linarith
        nlinarith
      · have h1 : (g M / M) * (((k : ℝ) + 1) * (M / ((N + 1 : ℕ) : ℝ))) - (g M / M) * x =
            (g M / M) * (((k : ℝ) + 1) * (M / ((N + 1 : ℕ) : ℝ)) - x) := by ring
        have h2 : ((k : ℝ) + 1) * (M / ((N + 1 : ℕ) : ℝ)) - x ≤ M / ((N + 1 : ℕ) : ℝ) := by
          linarith
        nlinarith
    have hN_bound : g M / ((N + 1 : ℕ) : ℝ) < |g x - (g M / M) * x| := by
      rw [div_lt_iff₀ hn_pos]
      have hN' : g M < (N : ℝ) * |g x - (g M / M) * x| := (div_lt_iff₀ habs_pos).mp hN
      push_cast
      nlinarith
    linarith

/-- Continuous multiplicative nonnegative solutions on `ℝ` with `k 0 = 0` and `k 1 = 1` have the
power-law form `k c = |c| ^ α` for a unique `α > 0`. -/
public theorem continuous_mul_nonneg_eq_abs_rpow {k : ℝ → ℝ}
    (hcont : Continuous k) (hnonneg : ∀ x : ℝ, 0 ≤ k x)
    (hk0 : k 0 = 0) (hk1 : k 1 = 1) (hmul : ∀ x y : ℝ, k (x * y) = k x * k y) :
    ∃ α : ℝ, 0 < α ∧ ∀ c : ℝ, k c = |c| ^ α := by
  have hk_neg1 : k (-1) = 1 := by
    have hsq : k (-1) ^ 2 = 1 := by
      calc k (-1) ^ 2 = k (-1) * k (-1) := sq (k (-1))
        _ = k ((-1) * (-1)) := (hmul (-1) (-1)).symm
        _ = k 1 := by norm_num
        _ = 1 := hk1
    nlinarith [hnonneg (-1)]
  have hk_neg : ∀ x : ℝ, k (-x) = k x := by
    intro x
    calc k (-x) = k ((-1) * x) := by ring_nf
      _ = k (-1) * k x := hmul (-1) x
      _ = k x := by rw [hk_neg1, one_mul]
  have hk_pos : ∀ x : ℝ, x ≠ 0 → 0 < k x := by
    intro x hx
    by_contra hle
    have hkx0 : k x = 0 := le_antisymm (not_lt.mp hle) (hnonneg x)
    have h1 : k 1 = 0 := by
      calc k 1 = k (x * x⁻¹) := by rw [mul_inv_cancel₀ hx]
        _ = k x * k x⁻¹ := hmul x x⁻¹
        _ = 0 := by rw [hkx0, zero_mul]
    linarith
  let g : ℝ → ℝ := fun t ↦ Real.log (k (Real.exp t))
  have hg_cont : Continuous g :=
    Continuous.log (hcont.comp Real.continuous_exp) (fun t ↦ (hk_pos _ (Real.exp_ne_zero t)).ne')
  have hg_add : ∀ s t : ℝ, g (s + t) = g s + g t := by
    intro s t
    dsimp [g]
    rw [Real.exp_add, hmul,
      Real.log_mul (hk_pos _ (Real.exp_ne_zero s)).ne' (hk_pos _ (Real.exp_ne_zero t)).ne']
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [Real.exp_zero, hk1, Real.log_one]
  have hg_neg : ∀ t : ℝ, g (-t) = -g t := by
    intro t
    have h := hg_add t (-t)
    rw [add_neg_cancel, hg0] at h
    linarith
  have hg_nat : ∀ (n : ℕ) (t : ℝ), g ((n : ℝ) * t) = (n : ℝ) * g t := by
    intro n
    induction n with
    | zero => intro t; simp [hg0]
    | succ n ih =>
      intro t
      have hcast : ((n + 1 : ℕ) : ℝ) * t = (n : ℝ) * t + t := by push_cast; ring
      rw [hcast, hg_add, ih]
      push_cast
      ring
  have hg_int : ∀ (m : ℤ) (t : ℝ), g ((m : ℝ) * t) = (m : ℝ) * g t := by
    intro m t
    cases m with
    | ofNat n => exact hg_nat n t
    | negSucc n =>
      have hcast : ((Int.negSucc n : ℤ) : ℝ) * t = -(((n + 1 : ℕ) : ℝ) * t) := by
        push_cast
        ring
      rw [hcast, hg_neg, hg_nat]
      push_cast
      ring
  have hg_rat : ∀ q : ℚ, g (q : ℝ) = g 1 * (q : ℝ) := by
    intro q
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    have h1 : (q.den : ℝ) * g (q : ℝ) = g ((q.den : ℝ) * (q : ℝ)) := (hg_nat q.den (q : ℝ)).symm
    have h2 : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) * 1 := by
      rw [mul_one, mul_comm, Rat.cast_def, div_mul_cancel₀ _ hden_ne]
    rw [h2, hg_int q.num 1] at h1
    calc g (q : ℝ) = ((q.num : ℝ) * g 1) / (q.den : ℝ) := by
          rw [← h1, mul_div_cancel_left₀ _ hden_ne]
      _ = g 1 * (q : ℝ) := by rw [Rat.cast_def]; ring
  have hg_lin : ∀ t : ℝ, g t = g 1 * t := by
    have hfun : g = fun t : ℝ ↦ g 1 * t :=
      Rat.denseRange_cast.equalizer hg_cont (continuous_const.mul continuous_id)
        (funext hg_rat)
    intro t
    exact congrFun hfun t
  set α : ℝ := g 1
  have hk_rpow_pos : ∀ x : ℝ, 0 < x → k x = x ^ α := by
    intro x hx
    have hlog : g (Real.log x) = α * Real.log x := hg_lin (Real.log x)
    dsimp [g] at hlog
    rw [Real.exp_log hx] at hlog
    rw [Real.rpow_def_of_pos hx, mul_comm, ← hlog, Real.exp_log (hk_pos x hx.ne')]
  have hα_pos : 0 < α := by
    by_contra hle
    push Not at hle
    have h12 : (1 : ℝ) ≤ k (1 / 2) := by
      rw [hk_rpow_pos (1 / 2) (by norm_num)]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) hle
    have hpow_ge : ∀ n : ℕ, (1 : ℝ) ≤ k ((1 / 2 : ℝ) ^ n) := by
      intro n
      induction n with
      | zero => simp [hk1]
      | succ n ih =>
        rw [pow_succ, hmul]
        nlinarith [hnonneg ((1 / 2 : ℝ) ^ n), hnonneg (1 / 2)]
    have htend : Filter.Tendsto (fun n : ℕ ↦ k ((1 / 2 : ℝ) ^ n)) Filter.atTop (nhds (k 0)) :=
      (hcont.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [hk0] at htend
    have hlim_ge : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Filter.Eventually.of_forall hpow_ge)
    linarith
  refine ⟨α, hα_pos, fun c ↦ ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · rw [hk0, abs_zero, Real.zero_rpow hα_pos.ne']
  · have habs_pos : 0 < |c| := abs_pos.mpr hc
    have hk_abs : k c = k |c| := by
      rcases le_or_gt 0 c with hge | hlt
      · rw [abs_of_nonneg hge]
      · rw [abs_of_neg hlt, hk_neg]
    rw [hk_abs, hk_rpow_pos |c| habs_pos]

/-- If `x ↦ |x| ^ α` (`α > 0`) is smooth on `ℝ` (`Remark 3`), then `α = 2 * p` for a positive
integer `p ≥ 1` (`QMP-arXiv.tex:850-859`). -/
public theorem even_pow_of_contDiff_abs_rpow {α : ℝ} (hα : 0 < α)
    (hsmooth : ContDiff ℝ ⊤ (fun x : ℝ ↦ |x| ^ α)) :
    ∃ p : ℕ, 1 ≤ p ∧ α = (2 * p : ℝ) := by
  let k : ℝ → ℝ := fun x ↦ |x| ^ α
  have hderiv_pos : ∀ (n : ℕ) (β : ℝ),
      Set.EqOn (iteratedDeriv n (fun x : ℝ ↦ x ^ β))
        (fun x : ℝ ↦ (∏ j ∈ Finset.range n, (β - (j : ℝ))) * x ^ (β - (n : ℝ)))
        (Set.Ioi 0) := by
    intro n
    induction n with
    | zero =>
      intro β x _
      simp
    | succ n ih =>
      intro β x hx
      rw [iteratedDeriv_succ]
      have heq : Set.EqOn (iteratedDeriv n (fun y : ℝ ↦ y ^ β))
          (fun y : ℝ ↦ (∏ j ∈ Finset.range n, (β - (j : ℝ))) * y ^ (β - (n : ℝ)))
          (Set.Ioi 0) := ih β
      have hnhds : Set.Ioi (0 : ℝ) ∈ nhds x := Ioi_mem_nhds hx
      rw [(Filter.eventuallyEq_of_mem hnhds heq).deriv_eq]
      rw [deriv_const_mul _ (Real.differentiableAt_rpow_const_of_ne (β - (n : ℝ)) hx.ne')]
      rw [(Real.hasDerivAt_rpow_const (p := β - (n : ℝ)) (Or.inl hx.ne')).deriv]
      rw [Finset.prod_range_succ]
      have hsub : β - (n : ℝ) - 1 = β - ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hsub]
      ring
  have hk_pos_deriv : ∀ (n : ℕ) {x : ℝ}, 0 < x →
      iteratedDeriv n k x = (∏ j ∈ Finset.range n, (α - (j : ℝ))) * x ^ (α - (n : ℝ)) := by
    intro n x hx
    have hnhds : Set.Ioi (0 : ℝ) ∈ nhds x := Ioi_mem_nhds hx
    have heq : k =ᶠ[nhds x] fun y : ℝ ↦ y ^ α := by
      filter_upwards [hnhds] with y hy
      dsimp [k]
      rw [abs_of_pos hy]
    rw [heq.iteratedDeriv_eq n]
    exact hderiv_pos n α hx
  have hk_neg_deriv : ∀ (n : ℕ) {x : ℝ}, x < 0 →
      iteratedDeriv n k x =
        (-1 : ℝ) ^ n * (∏ j ∈ Finset.range n, (α - (j : ℝ))) * (-x) ^ (α - (n : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      simp [k, abs_of_neg hx]
    | succ n ih =>
      intro x hx
      rw [iteratedDeriv_succ]
      have hnhds : Set.Iio (0 : ℝ) ∈ nhds x := Iio_mem_nhds hx
      have heq : iteratedDeriv n k =ᶠ[nhds x] fun y : ℝ ↦
          (-1 : ℝ) ^ n * (∏ j ∈ Finset.range n, (α - (j : ℝ))) * (-y) ^ (α - (n : ℝ)) := by
        filter_upwards [hnhds] with y hy
        exact ih hy
      rw [heq.deriv_eq]
      have hdiff : DifferentiableAt ℝ (fun y : ℝ ↦ (-y) ^ (α - (n : ℝ))) x :=
        (Real.differentiableAt_rpow_const_of_ne (α - (n : ℝ)) (neg_ne_zero.mpr hx.ne)).comp x
          differentiableAt_id.neg
      rw [deriv_const_mul _ hdiff]
      have hchain : deriv (fun y : ℝ ↦ (-y) ^ (α - (n : ℝ))) x =
          ((α - (n : ℝ)) * (-x) ^ (α - (n : ℝ) - 1)) * (-1) := by
        have h1 := HasDerivAt.comp x
          (Real.hasDerivAt_rpow_const (p := α - (n : ℝ)) (Or.inl (neg_ne_zero.mpr hx.ne)))
          (hasDerivAt_neg x)
        exact h1.deriv
      rw [hchain, Finset.prod_range_succ, pow_succ]
      have hsub : α - (n : ℝ) - 1 = α - ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hsub]
      ring
  set n : ℕ := Nat.floor α + 1
  have hn_gt : α < (n : ℝ) := by
    dsimp [n]
    push_cast
    exact Nat.lt_floor_add_one α
  have hprod_zero : (∏ j ∈ Finset.range n, (α - (j : ℝ))) = 0 := by
    by_contra hne
    set C : ℝ := |∏ j ∈ Finset.range n, (α - (j : ℝ))|
    have hC_pos : 0 < C := abs_pos.mpr hne
    have hcont_at : ContinuousAt (iteratedDeriv n k) 0 :=
      (hsmooth.continuous_iteratedDeriv n le_top).continuousAt
    have hbnd : ∃ δ > 0, ∀ x : ℝ,
        dist x 0 < δ → dist (iteratedDeriv n k x) (iteratedDeriv n k 0) < 1 :=
      Metric.continuousAt_iff.mp hcont_at 1 zero_lt_one
    rcases hbnd with ⟨δ, hδ_pos, hδ⟩
    simp only [Real.dist_eq, sub_zero] at hδ
    set B : ℝ := (|iteratedDeriv n k 0| + 2) / C
    have hB_pos : 0 < B := div_pos (by positivity) hC_pos
    have hexp_pos : 0 < (n : ℝ) - α := sub_pos.mpr hn_gt
    set x : ℝ := min (δ / 2) ((B + 1) ^ (-1 / ((n : ℝ) - α)))
    have hx_pos : 0 < x := by
      refine lt_min (half_pos hδ_pos) ?_
      exact Real.rpow_pos_of_pos (by linarith) _
    have hx_lt_δ : |x| < δ := by
      rw [abs_of_pos hx_pos]
      have : x ≤ δ / 2 := min_le_left _ _
      linarith
    have hx_le_pow : x ≤ (B + 1) ^ (-1 / ((n : ℝ) - α)) := min_le_right _ _
    have hx_rpow_ge : B + 1 ≤ x ^ (α - (n : ℝ)) := by
      have hneg_exp : α - (n : ℝ) = -((n : ℝ) - α) := by ring
      rw [hneg_exp, Real.rpow_neg hx_pos.le]
      have h1 : x ^ ((n : ℝ) - α) ≤ ((B + 1) ^ (-1 / ((n : ℝ) - α))) ^ ((n : ℝ) - α) :=
        Real.rpow_le_rpow hx_pos.le hx_le_pow hexp_pos.le
      have h2 : ((B + 1) ^ (-1 / ((n : ℝ) - α))) ^ ((n : ℝ) - α) = (B + 1)⁻¹ := by
        rw [← Real.rpow_mul (by linarith)]
        have hmul_one : (-1 / ((n : ℝ) - α)) * ((n : ℝ) - α) = -1 := by
          field_simp [hexp_pos.ne']
        rw [hmul_one, Real.rpow_neg_one]
      have hpos1 : 0 < x ^ ((n : ℝ) - α) := Real.rpow_pos_of_pos hx_pos _
      rw [le_inv_comm₀ (by linarith) hpos1]
      linarith
    have hval_ge : |iteratedDeriv n k 0| + 2 ≤ |iteratedDeriv n k x| := by
      rw [hk_pos_deriv n hx_pos, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
      have : C * (B + 1) = |iteratedDeriv n k 0| + 2 + C := by
        dsimp [B]
        field_simp [hC_pos.ne']
      nlinarith
    have hclose := hδ x hx_lt_δ
    have habs_tri : |iteratedDeriv n k x| - |iteratedDeriv n k 0| ≤
        |iteratedDeriv n k x - iteratedDeriv n k 0| := abs_sub_abs_le_abs_sub _ _
    linarith
  rw [Finset.prod_eq_zero_iff] at hprod_zero
  rcases hprod_zero with ⟨m, _, hm_eq⟩
  have hα_nat : α = (m : ℝ) := sub_eq_zero.mp hm_eq
  have hm_pos : 1 ≤ m := by
    by_contra hlt
    push Not at hlt
    have hm0 : m = 0 := Nat.lt_one_iff.mp hlt
    rw [hm0, Nat.cast_zero] at hα_nat
    linarith
  rcases Nat.even_or_odd m with ⟨p, hp⟩ | ⟨p, hp⟩
  · refine ⟨p, ?_, ?_⟩
    · omega
    · rw [hα_nat, hp]
      push_cast
      ring
  · exfalso
    have hcont_m : ContinuousAt (iteratedDeriv m k) 0 :=
      (hsmooth.continuous_iteratedDeriv m le_top).continuousAt
    have htend_pos : Filter.Tendsto (iteratedDeriv m k) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (iteratedDeriv m k 0)) := hcont_m.continuousWithinAt
    have htend_neg : Filter.Tendsto (iteratedDeriv m k) (nhdsWithin 0 (Set.Iio 0))
        (nhds (iteratedDeriv m k 0)) := hcont_m.continuousWithinAt
    have hprod_fact : (∏ j ∈ Finset.range m, ((m : ℝ) - (j : ℝ))) = (Nat.factorial m : ℝ) := by
      suffices ∀ r : ℕ, (∏ j ∈ Finset.range r, ((r : ℝ) - (j : ℝ))) = (Nat.factorial r : ℝ) from
        this m
      intro r
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [Finset.prod_range_succ']
        have hshift : (∏ j ∈ Finset.range r, (((r + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ))) =
            ∏ j ∈ Finset.range r, ((r : ℝ) - (j : ℝ)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          push_cast
          ring
        rw [hshift, ihr, Nat.factorial_succ]
        push_cast
        ring
    have hev_pos : iteratedDeriv m k =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun _ : ℝ ↦ (Nat.factorial m : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [hk_pos_deriv m hx, hα_nat, sub_self, Real.rpow_zero, mul_one, hprod_fact]
    have hev_neg : iteratedDeriv m k =ᶠ[nhdsWithin 0 (Set.Iio 0)]
        fun _ : ℝ ↦ -(Nat.factorial m : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [hk_neg_deriv m hx, hα_nat, sub_self, Real.rpow_zero, mul_one, hprod_fact]
      have hneg1 : (-1 : ℝ) ^ m = -1 := by
        rw [hp, pow_add, pow_mul]
        norm_num
      rw [hneg1]
      ring
    have heq_pos : iteratedDeriv m k 0 = (Nat.factorial m : ℝ) :=
      tendsto_nhds_unique htend_pos (tendsto_const_nhds.congr' hev_pos.symm)
    have heq_neg : iteratedDeriv m k 0 = -(Nat.factorial m : ℝ) :=
      tendsto_nhds_unique htend_neg (tendsto_const_nhds.congr' hev_neg.symm)
    have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    linarith

section VectorSpaceStepI

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- **Step `(I)` multiplicative scaling (`QMP-arXiv.tex:785-841`)**: If `(u, v)` is an admissible
`ℵ`-pair for `Q` with `0 < Q u` and `t ↦ Q (t • u)` is continuous, then `k c := Q (c • u) / Q u`
is continuous, nonnegative, multiplicative (`k (c₁ * c₂) = k c₁ * k c₂`), satisfies `k (-1) = 1`,
and acts on the entire span of `{u, v}` via `Q (c • w) = k c * Q w`. -/
public theorem ray_multiplicative_scaling {Q : QuantitativeMeasure V} {u v : V}
    (hadm : IsAdmissibleAlephPair Q u v) (hQu : 0 < Q u)
    (hcont : Continuous (fun t : ℝ ↦ Q (t • u))) :
    let k : ℝ → ℝ := fun c ↦ Q (c • u) / Q u
    Continuous k ∧ (∀ c : ℝ, 0 ≤ k c) ∧ k 0 = 0 ∧ k 1 = 1 ∧ k (-1) = 1 ∧
      (∀ c₁ c₂ : ℝ, k (c₁ * c₂) = k c₁ * k c₂) ∧
      (∀ (c : ℝ) (w : V), w ∈ Submodule.span ℝ ({u, v} : Set V) → Q (c • w) = k c * Q w) := by
  intro k
  rcases hadm.scalar_action with ⟨C, hC⟩
  have hQ0 : Q 0 = 0 := map_zero_of_isAdmissibleAlephPair hadm
  have hQuv : Q u = Q v := map_fst_eq_snd_of_isAdmissibleAlephPair hadm
  have hf_v : ∀ b : ℝ, Q (b • v) = Q (b • u) := by
    intro b
    rw [hC b v, ← hQuv, ← hC b u]
  have hk_cont : Continuous k := hcont.div_const (Q u)
  have hk_nn : ∀ c : ℝ, 0 ≤ k c := fun c ↦ div_nonneg (Q.nonneg (c • u)) hQu.le
  have hk0 : k 0 = 0 := by
    dsimp [k]
    rw [zero_smul, hQ0, zero_div]
  have hk1 : k 1 = 1 := by
    dsimp [k]
    rw [one_smul, div_self hQu.ne']
  have hCc_Icc : ∀ (c : ℝ) (x : ℝ), x ∈ Set.Icc (0 : ℝ) (Q u) → C c x = k c * x := by
    intro c x hx
    have hivt : Set.Icc (Q ((0 : ℝ) • u)) (Q ((1 : ℝ) • u)) ⊆
        (fun t : ℝ ↦ Q (t • u)) '' Set.Icc (0 : ℝ) 1 :=
      intermediate_value_Icc zero_le_one hcont.continuousOn
    rw [zero_smul, hQ0, one_smul] at hivt
    have hCc_add : ∀ y z : ℝ, 0 ≤ y → 0 ≤ z → y + z ≤ Q u → C c (y + z) = C c y + C c z := by
      intro y z hy hz hyz
      obtain ⟨a, _, ha⟩ := hivt ⟨hy, by linarith⟩
      obtain ⟨b, _, hb⟩ := hivt ⟨hz, by linarith⟩
      dsimp only at ha hb
      have hb' : Q (b • v) = z := by rw [hf_v, hb]
      calc C c (y + z) = C c (Q (a • u) + Q (b • v)) := by rw [ha, hb']
        _ = C c (Q (a • u + b • v)) := by rw [hadm.coord_additive a b]
        _ = Q (c • (a • u + b • v)) := (hC c _).symm
        _ = Q ((c * a) • u + (c * b) • v) := by rw [smul_add, mul_smul, mul_smul]
        _ = Q (c • (a • u)) + Q (c • (b • v)) := by
            rw [hadm.coord_additive (c * a) (c * b), mul_smul, mul_smul]
        _ = C c (Q (a • u)) + C c (Q (b • v)) := by rw [hC c (a • u), hC c (b • v)]
        _ = C c y + C c z := by rw [ha, hb']
    have hCc_nn : ∀ y ∈ Set.Icc (0 : ℝ) (Q u), 0 ≤ C c y := by
      intro y hy
      obtain ⟨a, _, ha⟩ := hivt hy
      dsimp only at ha
      rw [← ha, ← hC c (a • u)]
      exact Q.nonneg _
    have hlin := additive_on_Icc_nonneg_eq_mul hQu hCc_nn hCc_add x hx
    have hCcM : C c (Q u) = Q (c • u) := (hC c u).symm
    rw [hCcM] at hlin
    exact hlin
  have hsmall_mul : ∀ a b : ℝ, Q (a • u) ≤ Q u → k (b * a) = k b * k a := by
    intro a b ha
    have h1 : Q ((b * a) • u) = C b (Q (a • u)) := by
      rw [mul_smul, hC b (a • u)]
    have h2 : C b (Q (a • u)) = k b * Q (a • u) :=
      hCc_Icc b (Q (a • u)) ⟨Q.nonneg _, ha⟩
    dsimp [k] at h1 h2 ⊢
    rw [h1, h2]
    ring
  have hmul : ∀ c₁ c₂ : ℝ, k (c₁ * c₂) = k c₁ * k c₂ := by
    intro c₁ c₂
    have hcont0 : ContinuousAt (fun t : ℝ ↦ Q (t • u)) 0 := hcont.continuousAt
    have hbnd : ∃ δ > 0, ∀ t : ℝ, dist t 0 < δ → dist (Q (t • u)) (Q ((0 : ℝ) • u)) < Q u :=
      Metric.continuousAt_iff.mp hcont0 (Q u) hQu
    rcases hbnd with ⟨δ, hδ_pos, hδ⟩
    simp only [Real.dist_eq, sub_zero, zero_smul, hQ0] at hδ
    have hsmall_of_lt : ∀ t : ℝ, |t| < δ → Q (t • u) ≤ Q u := by
      intro t ht
      have h1 := hδ t ht
      rw [abs_of_nonneg (Q.nonneg _)] at h1
      exact h1.le
    have hk_ne_zero : ∀ x : ℝ, x ≠ 0 → k x ≠ 0 := by
      intro x hx hkx0
      have hQx_le : Q (x • u) ≤ Q u := by
        have h1 : Q (x • u) = k x * Q u := by dsimp [k]; rw [div_mul_cancel₀ _ hQu.ne']
        rw [h1, hkx0, zero_mul]
        exact hQu.le
      have h1 : k 1 = 0 := by
        calc k 1 = k (x⁻¹ * x) := by rw [inv_mul_cancel₀ hx]
          _ = k x⁻¹ * k x := hsmall_mul x x⁻¹ hQx_le
          _ = 0 := by rw [hkx0, mul_zero]
      linarith
    have hk_inv_mul : ∀ m n : ℝ, m ≠ 0 → n ≠ 0 →
        Q (m⁻¹ • u) ≤ Q u → Q (n⁻¹ • u) ≤ Q u → Q ((m * n)⁻¹ • u) ≤ Q u →
        k (m * n) = k m * k n := by
      intro m n hm hn hQm hQn hQmn
      have hm_inv : k m * k m⁻¹ = 1 := by
        calc k m * k m⁻¹ = k (m * m⁻¹) := (hsmall_mul m⁻¹ m hQm).symm
          _ = k 1 := by rw [mul_inv_cancel₀ hm]
          _ = 1 := hk1
      have hn_inv : k n * k n⁻¹ = 1 := by
        calc k n * k n⁻¹ = k (n * n⁻¹) := (hsmall_mul n⁻¹ n hQn).symm
          _ = k 1 := by rw [mul_inv_cancel₀ hn]
          _ = 1 := hk1
      have hmn_inv : k (m * n) * k (m * n)⁻¹ = 1 := by
        calc k (m * n) * k (m * n)⁻¹ = k ((m * n) * (m * n)⁻¹) :=
              (hsmall_mul (m * n)⁻¹ (m * n) hQmn).symm
          _ = k 1 := by rw [mul_inv_cancel₀ (mul_ne_zero hm hn)]
          _ = 1 := hk1
      have hinv_prod : k (m * n)⁻¹ = k m⁻¹ * k n⁻¹ := by
        rw [mul_inv_rev, mul_comm n⁻¹ m⁻¹]
        exact hsmall_mul n⁻¹ m⁻¹ hQn
      rw [hinv_prod] at hmn_inv
      have hprod_eq : (k m * k n) * (k m⁻¹ * k n⁻¹) = 1 := by
        calc (k m * k n) * (k m⁻¹ * k n⁻¹) = (k m * k m⁻¹) * (k n * k n⁻¹) := by ring
          _ = 1 * 1 := by rw [hm_inv, hn_inv]
          _ = 1 := one_mul 1
      have hne_inv : k m⁻¹ * k n⁻¹ ≠ 0 :=
        mul_ne_zero (hk_ne_zero m⁻¹ (inv_ne_zero hm)) (hk_ne_zero n⁻¹ (inv_ne_zero hn))
      exact mul_right_cancel₀ hne_inv (hmn_inv.trans hprod_eq.symm)
    set Mmax : ℝ := max (max |c₁| |c₂|) 1
    obtain ⟨N, hN⟩ := exists_nat_gt (Mmax / δ)
    set n : ℝ := ((N + 1 : ℕ) : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr (Nat.succ_pos N)
    have hn_ge_one : 1 ≤ n := by
      dsimp [n]
      push_cast
      linarith
    have hdiv_lt : ∀ x : ℝ, |x| ≤ Mmax → |x / n| < δ := by
      intro x hx
      rw [abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
      have h1 : Mmax < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
      dsimp [n]
      push_cast
      nlinarith
    have hn_inv_lt : |n⁻¹| < δ := by
      rw [← one_div]
      exact hdiv_lt 1 (by rw [abs_one]; exact le_max_right _ _)
    have hnn_inv_lt : |(n * n)⁻¹| < δ := by
      rw [abs_inv, abs_mul, abs_of_pos hn_pos]
      have h1 : (n * n)⁻¹ ≤ n⁻¹ := inv_anti₀ hn_pos (by nlinarith)
      rw [abs_inv, abs_of_pos hn_pos] at hn_inv_lt
      linarith
    have hc₁_lt : |c₁ / n| < δ := hdiv_lt c₁ (le_trans (le_max_left _ _) (le_max_left _ _))
    have hc₂_lt : |c₂ / n| < δ := hdiv_lt c₂ (le_trans (le_max_right _ _) (le_max_left _ _))
    have hQ_ninv : Q (n⁻¹ • u) ≤ Q u := hsmall_of_lt n⁻¹ hn_inv_lt
    have hQ_nninv : Q ((n * n)⁻¹ • u) ≤ Q u := hsmall_of_lt (n * n)⁻¹ hnn_inv_lt
    have hQ₁_le : Q ((c₁ / n) • u) ≤ Q u := hsmall_of_lt (c₁ / n) hc₁_lt
    have hQ₂_le : Q ((c₂ / n) • u) ≤ Q u := hsmall_of_lt (c₂ / n) hc₂_lt
    have hk_nn_mul : k (n * n) = k n * k n :=
      hk_inv_mul n n hn_pos.ne' hn_pos.ne' hQ_ninv hQ_ninv hQ_nninv
    have hk_c₁ : k c₁ = k n * k (c₁ / n) := by
      have hc1_eq : c₁ = n * (c₁ / n) := (mul_div_cancel₀ c₁ hn_pos.ne').symm
      conv_lhs => rw [hc1_eq]
      exact hsmall_mul (c₁ / n) n hQ₁_le
    have hk_c₂ : k c₂ = k n * k (c₂ / n) := by
      have hc2_eq : c₂ = n * (c₂ / n) := (mul_div_cancel₀ c₂ hn_pos.ne').symm
      conv_lhs => rw [hc2_eq]
      exact hsmall_mul (c₂ / n) n hQ₂_le
    have hk₁_le_one : k (c₁ / n) ≤ 1 := (div_le_one hQu).mpr hQ₁_le
    have hk₂_le_one : k (c₂ / n) ≤ 1 := (div_le_one hQu).mpr hQ₂_le
    have hQ₁₂_le : Q (((c₁ / n) * (c₂ / n)) • u) ≤ Q u := by
      have h1 : k ((c₁ / n) * (c₂ / n)) = k (c₁ / n) * k (c₂ / n) :=
        hsmall_mul (c₂ / n) (c₁ / n) hQ₂_le
      have h2 : k (c₁ / n) * k (c₂ / n) ≤ 1 * 1 :=
        mul_le_mul hk₁_le_one hk₂_le_one (hk_nn _) zero_le_one
      have h3 : Q (((c₁ / n) * (c₂ / n)) • u) = k ((c₁ / n) * (c₂ / n)) * Q u := by
        dsimp [k]
        rw [div_mul_cancel₀ _ hQu.ne']
      rw [h3]
      nlinarith
    calc k (c₁ * c₂) = k ((n * n) * ((c₁ / n) * (c₂ / n))) := by
          congr 1
          field_simp [hn_pos.ne']
      _ = k (n * n) * k ((c₁ / n) * (c₂ / n)) :=
          hsmall_mul ((c₁ / n) * (c₂ / n)) (n * n) hQ₁₂_le
      _ = (k n * k n) * (k (c₁ / n) * k (c₂ / n)) := by
          rw [hk_nn_mul, hsmall_mul (c₂ / n) (c₁ / n) hQ₂_le]
      _ = (k n * k (c₁ / n)) * (k n * k (c₂ / n)) := by ring
      _ = k c₁ * k c₂ := by rw [← hk_c₁, ← hk_c₂]
  have hk_neg1 : k (-1) = 1 := by
    have hsq : k (-1) ^ 2 = 1 := by
      calc k (-1) ^ 2 = k (-1) * k (-1) := sq (k (-1))
        _ = k ((-1) * (-1)) := (hmul (-1) (-1)).symm
        _ = k 1 := by norm_num
        _ = 1 := hk1
    nlinarith [hk_nn (-1)]
  have hQ_u_act : ∀ a : ℝ, Q (a • u) = k a * Q u := by
    intro a
    dsimp [k]
    rw [div_mul_cancel₀ _ hQu.ne']
  have hQ_v_act : ∀ b : ℝ, Q (b • v) = k b * Q v := by
    intro b
    rw [hf_v b, hQ_u_act b, hQuv]
  refine ⟨hk_cont, hk_nn, hk0, hk1, hk_neg1, hmul, fun c w hw ↦ ?_⟩
  rw [Submodule.mem_span_pair] at hw
  rcases hw with ⟨a, b, rfl⟩
  calc Q (c • (a • u + b • v)) = Q ((c * a) • u + (c * b) • v) := by
        rw [smul_add, mul_smul, mul_smul]
    _ = Q ((c * a) • u) + Q ((c * b) • v) := hadm.coord_additive (c * a) (c * b)
    _ = k (c * a) * Q u + k (c * b) * Q v := by rw [hQ_u_act, hQ_v_act]
    _ = k c * (k a * Q u + k b * Q v) := by rw [hmul c a, hmul c b]; ring
    _ = k c * (Q (a • u) + Q (b • v)) := by rw [hQ_u_act, hQ_v_act]
    _ = k c * Q (a • u + b • v) := by rw [hadm.coord_additive a b]

/-- **Non-parallelism (`QMP-arXiv.tex:822-833`)**: Any admissible `ℵ`-pair `(u, v)` with
`0 < Q u` and continuous ray profile `t ↦ Q (t • u)` is linearly independent. -/
public theorem linearIndependent_of_isAdmissibleAlephPair {Q : QuantitativeMeasure V} {u v : V}
    (hadm : IsAdmissibleAlephPair Q u v) (hQu : 0 < Q u)
    (hcont : Continuous (fun t : ℝ ↦ Q (t • u))) :
    LinearIndependent ℝ ![u, v] := by
  obtain ⟨hk_cont, hk_nn, hk0, hk1, _, hmul, _⟩ := ray_multiplicative_scaling hadm hQu hcont
  set k : ℝ → ℝ := fun c ↦ Q (c • u) / Q u
  have hQuv : Q u = Q v := map_fst_eq_snd_of_isAdmissibleAlephPair hadm
  rcases hadm.scalar_action with ⟨C, hC⟩
  have hQ_u : ∀ a : ℝ, Q (a • u) = k a * Q u := by
    intro a; dsimp [k]; rw [div_mul_cancel₀ _ hQu.ne']
  have hQ_v : ∀ b : ℝ, Q (b • v) = k b * Q u := by
    intro b; rw [hC b v, ← hQuv, ← hC b u, hQ_u b]
  have hk_pos_of_ne : ∀ x : ℝ, x ≠ 0 → 0 < k x := by
    intro x hx
    by_contra hle
    have hkx0 : k x = 0 := le_antisymm (not_lt.mp hle) (hk_nn x)
    have h1 : k 1 = 0 := by
      calc k 1 = k (x * x⁻¹) := by rw [mul_inv_cancel₀ hx]
        _ = k x * k x⁻¹ := hmul x x⁻¹
        _ = 0 := by rw [hkx0, zero_mul]
    linarith
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
  have h0 : Q (g 0 • u + g 1 • v) = 0 := by
    rw [hg, map_zero_of_isAdmissibleAlephPair hadm]
  rw [hadm.coord_additive (g 0) (g 1), hQ_u (g 0), hQ_v (g 1)] at h0
  have hsum0 : k (g 0) + k (g 1) = 0 := by
    have : (k (g 0) + k (g 1)) * Q u = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hQu.ne'
  have hk_g0 : k (g 0) = 0 := le_antisymm (by linarith [hk_nn (g 1)]) (hk_nn (g 0))
  have hk_g1 : k (g 1) = 0 := le_antisymm (by linarith [hk_nn (g 0)]) (hk_nn (g 1))
  intro i
  fin_cases i
  · by_contra hne
    linarith [hk_pos_of_ne (g 0) hne]
  · by_contra hne
    linarith [hk_pos_of_ne (g 1) hne]

/-- **Intermediate coordinate representation (`QMP-arXiv.tex:876-882`, eq. `(9)`)**: For a
smooth ray profile (`Remark 3`), an admissible `ℵ`-pair `(u, v)` with `0 < Q u` satisfies
`Q (a • u + b • v) = (a ^ (2 * p) + b ^ (2 * p)) * Q u` for some positive integer `p ≥ 1`. -/
public theorem coord_representation_even_pow {Q : QuantitativeMeasure V} {u v : V}
    (hadm : IsAdmissibleAlephPair Q u v) (hQu : 0 < Q u)
    (hsmooth : ContDiff ℝ ⊤ (fun t : ℝ ↦ Q (t • u))) :
    ∃ p : ℕ, 1 ≤ p ∧ ∀ a b : ℝ, Q (a • u + b • v) = (a ^ (2 * p) + b ^ (2 * p)) * Q u := by
  obtain ⟨hk_cont, hk_nn, hk0, hk1, _, hmul, _⟩ :=
    ray_multiplicative_scaling hadm hQu hsmooth.continuous
  set k : ℝ → ℝ := fun c ↦ Q (c • u) / Q u
  obtain ⟨α, hα_pos, hk_rpow⟩ := continuous_mul_nonneg_eq_abs_rpow hk_cont hk_nn hk0 hk1 hmul
  have hk_smooth : ContDiff ℝ ⊤ (fun x : ℝ ↦ |x| ^ α) := by
    have heq : (fun x : ℝ ↦ |x| ^ α) = k := funext fun x ↦ (hk_rpow x).symm
    rw [heq]
    exact hsmooth.div_const (Q u)
  obtain ⟨p, hp_pos, hα_eq⟩ := even_pow_of_contDiff_abs_rpow hα_pos hk_smooth
  have hα_nat : α = ((2 * p : ℕ) : ℝ) := by
    push_cast
    exact hα_eq
  have hQuv : Q u = Q v := map_fst_eq_snd_of_isAdmissibleAlephPair hadm
  rcases hadm.scalar_action with ⟨C, hC⟩
  refine ⟨p, hp_pos, fun a b ↦ ?_⟩
  have hQa : Q (a • u) = a ^ (2 * p) * Q u := by
    have h1 : Q (a • u) = k a * Q u := by dsimp [k]; rw [div_mul_cancel₀ _ hQu.ne']
    rw [h1, hk_rpow a, hα_nat, Real.rpow_natCast, Even.pow_abs (even_two_mul p)]
  have hQb : Q (b • v) = b ^ (2 * p) * Q u := by
    have h1 : Q (b • v) = k b * Q u := by
      rw [hC b v, ← hQuv, ← hC b u]
      dsimp [k]
      rw [div_mul_cancel₀ _ hQu.ne']
    rw [h1, hk_rpow b, hα_nat, Real.rpow_natCast, Even.pow_abs (even_two_mul p)]
  rw [hadm.coord_additive a b, hQa, hQb]
  ring

end VectorSpaceStepI

end CauchyAndPowerLaw

end Papers.arxiv_2608_24943
