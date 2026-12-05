module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Qinghong Zhao, "Gap spectra and
   densities of slow Fibonacci walks", arXiv:2608.19886, https://arxiv.org/abs/2608.19886.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19886.PhaseMap

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Sequences

/-!
# Asymptotic Layer Coding

Asymptotic layer coding (`lem:layer-coding`) from Section 2 of Yaping Mao and Qinghong Zhao,
*Gap spectra and densities of slow Fibonacci walks*
(`Manuscript.tex`, `arXiv:2608.19886`).

## Main declarations

* **Auxiliary fractional-part and limit lemmas**: `fract_eq_sub_int`, `fract_add_fract_left`,
  `fract_sub_fract_right`, `tendsto_two_mul_add`, `tendsto_fib_real_atTop`,
  `tendsto_nat_of_div_fib_sq`, `tendsto_LApprox`.
* **Layer coding (`lem:layer-coding`)**: `tendsto_fib_shift_div_fib`, `isCompact_Tcal`,
  `layer_coding_even`, `layer_coding_odd`, `layer_coding_even_nat`, `layer_coding_odd_sub_nat`,
  `layer_coding_even_two_mul`, `layer_coding_odd_two_mul_add_one`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2608.19886`):
  * Section 2, Lemma `\label{lem:layer-coding}`, `\eqref{eq:layer-code-D}`,
    `\eqref{eq:layer-code-U}`: `layer_coding_even`, `layer_coding_odd`,
    `layer_coding_even_nat`, `layer_coding_odd_sub_nat`, `layer_coding_even_two_mul`,
    `layer_coding_odd_two_mul_add_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_19886

open Filter Set
open scoped Topology goldenRatio

/-! ### 1. Fractional-part and limit helpers -/
section Helpers

/-- Fractional part of `x ∈ [k, k + 1)` equals `x - k`. -/
theorem fract_eq_sub_int {x : ℝ} {k : ℤ} (h0 : (k : ℝ) ≤ x) (h1 : x < (k : ℝ) + 1) :
    Int.fract x = x - k := by
  conv_lhs => rw [show x = (x - k) + (k : ℤ) by ring]
  rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]

/-- Fractional part absorbs a left inner `Int.fract`: `{ {x} + y } = {x + y}`. -/
theorem fract_add_fract_left (x y : ℝ) :
    Int.fract (Int.fract x + y) = Int.fract (x + y) := by
  rw [show x + y = (Int.fract x + y) + (⌊x⌋ : ℤ) by rw [Int.fract]; ring, Int.fract_add_intCast]

/-- Fractional part absorbs a right inner `Int.fract` under subtraction: `{x - {y}} = {x - y}`. -/
theorem fract_sub_fract_right (x y : ℝ) :
    Int.fract (x - Int.fract y) = Int.fract (x - y) := by
  rw [show x - y = (x - Int.fract y) + (-⌊y⌋ : ℤ) by rw [Int.fract]; push_cast; ring,
    Int.fract_add_intCast]

/-- The affine sequence `k ↦ 2 * k + c` diverges to `atTop`. -/
theorem tendsto_two_mul_add (c : ℕ) : Tendsto (fun k : ℕ ↦ 2 * k + c) atTop atTop :=
  Filter.tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun k hk ↦ by omega⟩

/-- The real-cast Fibonacci sequence `s ↦ (F_s : ℝ)` diverges to `atTop`. -/
theorem tendsto_fib_real_atTop : Tendsto (fun s : ℕ ↦ (Nat.fib s : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp <| Filter.tendsto_atTop.mpr fun b ↦
    eventually_atTop.mpr ⟨b + 1, fun n hn ↦ by have := Nat.le_fib_add_one n; omega⟩

/-- If `n_k / F_{t_k}^2 → u > 0` with `t_k → ∞`, then `(n_k : ℝ) → ∞`. -/
theorem tendsto_nat_of_div_fib_sq {t n : ℕ → ℕ} {u : ℝ}
    (ht : Tendsto t atTop atTop) (hu : 0 < u)
    (hscale : Tendsto (fun k ↦ (n k : ℝ) / (Nat.fib (t k) : ℝ) ^ 2) atTop (𝓝 u)) :
    Tendsto (fun k ↦ (n k : ℝ)) atTop atTop := by
  have hfib_sq : Tendsto (fun k ↦ (Nat.fib (t k) : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_fib_real_atTop.comp ht)
  refine (Tendsto.pos_mul_atTop hu hscale hfib_sq).congr' ?_
  filter_upwards [ht.eventually_ge_atTop 1] with k hk
  have hf : (Nat.fib (t k) : ℝ) ^ 2 ≠ 0 := by
    have := Nat.fib_pos.mpr (show 0 < t k by omega); positivity
  exact div_mul_cancel₀ _ hf

/-- Joint convergence `LApprox (s i) (w i) → LLimit ab` when `s i → ∞` and `w i → ab`. -/
theorem tendsto_LApprox {s : ℕ → ℕ} {w : ℕ → ℝ × ℝ} {ab : ℝ × ℝ}
    (hs : Tendsto s atTop atTop) (hw : Tendsto w atTop (𝓝 ab)) :
    Tendsto (fun i ↦ LApprox (s i) (w i)) atTop (𝓝 (LLimit ab)) := by
  simp_rw [LApprox_def]; rw [LLimit_def]
  have h1 : Tendsto (fun i ↦ (w i).1) atTop (𝓝 ab.1) :=
    continuous_fst.continuousAt.tendsto.comp hw
  have h2 : Tendsto (fun i ↦ (w i).2) atTop (𝓝 ab.2) :=
    continuous_snd.continuousAt.tendsto.comp hw
  refine (h1.add ((tendsto_qRatio.comp hs).mul h2)).prodMk_nhds ?_
  simpa [div_eq_inv_mul] using (tendsto_kappa.comp hs).mul ((tendsto_const_nhds.mul h2).sub h1)

end Helpers

/-! ### 2. Layer coding (`lem:layer-coding`) -/
section LayerCoding

/-- Ratio limit `F_{(s + m).toNat} / F_s → φ ^ m` as `s → ∞` for any integer shift `m : ℤ`. -/
theorem tendsto_fib_shift_div_fib (m : ℤ) :
    Tendsto (fun s : ℕ ↦ (Nat.fib ((s : ℤ) + m).toNat : ℝ) / (Nat.fib s : ℝ))
      atTop (𝓝 (Real.goldenRatio ^ m)) := by
  have hshift_top : Tendsto (fun s : ℕ ↦ ((s : ℤ) + m).toNat) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b + m.natAbs, fun s hs ↦ by omega⟩
  have hsqrt : (1 / √5 : ℝ) ≠ 0 := by positivity
  have hdiv : Tendsto (fun s : ℕ ↦ kappa ((s : ℤ) + m).toNat / kappa s * φ ^ m)
      atTop (𝓝 ((1 / √5) / (1 / √5) * φ ^ m)) :=
    ((tendsto_kappa.comp hshift_top).div tendsto_kappa hsqrt).mul_const (φ ^ m)
  rw [div_self hsqrt, one_mul] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (m.natAbs + 1)] with s hs
  set k : ℕ := ((s : ℤ) + m).toNat
  have hk_eq : (k : ℤ) = (s : ℤ) + m := Int.toNat_of_nonneg (by omega)
  have hkf : ∀ j : ℕ, (Nat.fib j : ℝ) = kappa j * φ ^ (j : ℤ) := fun j ↦ by
    rw [kappa_def, mul_assoc, ← zpow_add₀ Real.goldenRatio_ne_zero, neg_add_cancel, zpow_zero,
      mul_one]
  rw [hkf k, hkf s, hk_eq, zpow_add₀ Real.goldenRatio_ne_zero]
  field_simp [zpow_ne_zero (s : ℤ) Real.goldenRatio_ne_zero]

/-- Compactness of the closed triangle `Tcal = {(A, B) | 0 ≤ A ≤ B ≤ 1}`. -/
theorem isCompact_Tcal : IsCompact Tcal := by
  have heq : Tcal = (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | p.1 ≤ p.2} := by
    ext p
    simp only [mem_Tcal_iff_coords, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨⟨h1, h2.trans h3⟩, ⟨h1.trans h2, h3⟩⟩, h2⟩,
      fun ⟨⟨⟨h1, _⟩, ⟨_, h3⟩⟩, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)

private lemma fib_mul_fib_le_fib_add {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    Nat.fib a * Nat.fib (b + 1) ≤ Nat.fib (a + b) := by
  have h := Nat.fib_add (a - 1) b
  rw [show a - 1 + b + 1 = a + b by omega, show a - 1 + 1 = a by omega] at h; omega

private lemma nat_le_fib_succ_sq (r : ℕ) : (r : ℝ) ≤ (Nat.fib (r + 1) : ℝ) ^ 2 := by
  have hr1 : r ≤ Nat.fib (r + 1) := by have := Nat.le_fib_add_one (r + 1); omega
  exact_mod_cast (Nat.le_self_pow (by norm_num) r).trans (Nat.pow_le_pow_left hr1 2)

private lemma canonical_le_two_mul_fib_sq {n : ℕ} (hn : 2 ≤ n) :
    n ≤ 2 * (Nat.fib (canonicalIndex n)) ^ 2 := by
  obtain ⟨_, hab, hb, hneq⟩ := canonicalRep_spec hn
  have h1 := Nat.mul_le_mul_right (Nat.fib (canonicalIndex n)) (hab.trans hb)
  have h2 := Nat.mul_le_mul hb (Nat.fib_mono (show canonicalIndex n - 1 ≤ canonicalIndex n by
    omega))
  rw [sq]; omega

private lemma half_le_qRatio {s : ℕ} (hs : 2 ≤ s) : (1 / 2 : ℝ) ≤ qRatio s := by
  have hpos : (0 : ℝ) < Nat.fib s := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hrec := Nat.fib_add_two (n := s - 2)
  rw [show s - 2 + 2 = s by omega, show s - 2 + 1 = s - 1 by omega] at hrec
  have hmono : Nat.fib (s - 2) ≤ Nat.fib (s - 1) := Nat.fib_mono (by omega)
  have hle : (Nat.fib s : ℝ) ≤ 2 * (Nat.fib (s - 1) : ℝ) := by
    exact_mod_cast (by omega : Nat.fib s ≤ 2 * Nat.fib (s - 1))
  rw [qRatio_def, div_le_div_iff₀ (by positivity : (0 : ℝ) < 2) hpos]; linarith

private lemma fib_le_phi_pow (s : ℕ) : (Nat.fib s : ℝ) ≤ φ ^ s := by
  induction s using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using Real.one_lt_goldenRatio.le
  | more s ih0 ih1 =>
    have hfib : (Nat.fib (s + 2) : ℝ) = Nat.fib s + Nat.fib (s + 1) := by
      exact_mod_cast Nat.fib_add_two
    calc _ ≤ φ ^ s + φ ^ (s + 1) := by linarith
      _ = φ ^ s * φ ^ 2 := by rw [Real.goldenRatio_sq]; ring
      _ = φ ^ (s + 2) := by ring

private lemma kappa_le_one (s : ℕ) : kappa s ≤ 1 := by
  rw [kappa_def, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
    div_le_one (pow_pos Real.goldenRatio_pos s)]
  exact fib_le_phi_pow s

private lemma eSeq_parity_cases {s t n : ℕ} (hn : 1 ≤ n) :
    (Even s ↔ Even t) ∧ eSeq s n = eSeq t n ∨
    (Even s ↔ ¬ Even t) ∧ eSeq s n = 1 - eSeq t n := by
  rcases Nat.even_or_odd s with hs | hs <;> rcases Nat.even_or_odd t with ht | ht
  · exact Or.inl ⟨by tauto, by rw [eSeq_even hs, eSeq_even ht]⟩
  · exact Or.inr ⟨⟨fun _ ↦ Nat.not_even_iff_odd.mpr ht, fun _ ↦ hs⟩,
      by rw [eSeq_even hs, eSeq_odd ht hn]; ring⟩
  · exact Or.inr ⟨⟨fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hs), fun h ↦ absurd ht h⟩,
      by rw [eSeq_odd hs hn, eSeq_even ht]⟩
  · exact Or.inl ⟨⟨fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hs),
        fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ht)⟩,
      by rw [eSeq_odd hs hn, eSeq_odd ht hn]⟩

private lemma le_thetaFn_of_mem_Tcal {u p : ℝ} {j : ℤ} (hu : 0 < u)
    (hmem : LLimitInv (φ ^ (-4 * j) * u, p) ∈ Tcal) : p ≤ thetaFn u := by
  have hle_min := ((mem_Tcal_iff (φ ^ (-4 * j) * u, p)).mp hmem).2
  let r : ℤ := thetaShift u; let ξ : ℝ := thetaXi u
  have hξ : ξ ∈ Set.Ico (φ ^ (-3 : ℤ)) φ := thetaXi_mem_Ico hu
  have hx_eq : φ ^ (-4 * j) * u = φ ^ (-4 * (j + r)) * ξ := by
    dsimp [ξ, r]; rw [thetaXi_def, ← mul_assoc, ← zpow_add₀ Real.goldenRatio_ne_zero]
    congr 2; ring
  have hθ_ge : alphaConst ≤ thetaFn u := (mem_JInterval_iff.mp (thetaFn_mem_JInterval hu)).1
  rcases lt_trichotomy (j + r) 0 with hlt | heq | hgt
  · have hpow : φ ^ (4 : ℤ) ≤ φ ^ (-4 * (j + r)) :=
      (zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega)
    have hx_ge : φ ≤ φ ^ (-4 * j) * u := by
      rw [hx_eq]
      calc φ = φ ^ (4 : ℤ) * φ ^ (-3 : ℤ) := by
            rw [← zpow_add₀ Real.goldenRatio_ne_zero]; norm_num
        _ ≤ φ ^ (-4 * (j + r)) * ξ := mul_le_mul hpow hξ.1 (zpow_pos Real.goldenRatio_pos _).le
            (zpow_pos Real.goldenRatio_pos _).le
    have h1 := hle_min.trans (min_le_right _ _)
    have h2 : 1 - φ / √5 = alphaConst := by
      have := alphaConst_add_betaConst; rw [betaConst_def] at this; linarith
    have h3 : φ / √5 ≤ (φ ^ (-4 * j) * u) / √5 := div_le_div_of_nonneg_right hx_ge (by positivity)
    linarith
  · rw [show φ ^ (-4 * j) * u = ξ by rw [hx_eq, heq]; simp] at hle_min
    exact hle_min.trans (by rw [thetaFn_def])
  · have hpow : φ ^ (-4 * (j + r)) ≤ φ ^ (-4 : ℤ) :=
      (zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega)
    have hx_le : φ ^ (-4 * j) * u ≤ φ ^ (-3 : ℤ) := by
      rw [hx_eq]
      calc φ ^ (-4 * (j + r)) * ξ ≤ φ ^ (-4 : ℤ) * φ :=
            mul_le_mul hpow hξ.2.le
              (lt_of_lt_of_le (zpow_pos Real.goldenRatio_pos _) hξ.1).le
              (zpow_pos Real.goldenRatio_pos _).le
        _ = φ ^ (-3 : ℤ) := by
            conv_lhs => rhs; rw [← zpow_one φ]
            rw [← zpow_add₀ Real.goldenRatio_ne_zero]; norm_num
    have h1 := hle_min.trans (min_le_left _ _)
    have h2 : φ ^ 2 * φ ^ (-3 : ℤ) / √5 = alphaConst := by
      rw [alphaConst_def, show (φ ^ 2 : ℝ) = φ ^ (2 : ℤ) from (zpow_natCast φ 2).symm,
        ← zpow_add₀ Real.goldenRatio_ne_zero, show (2 : ℤ) + -3 = -1 by norm_num, zpow_neg_one]
    have h3 : φ ^ 2 * (φ ^ (-4 * j) * u) / √5 ≤ φ ^ 2 * φ ^ (-3 : ℤ) / √5 := by gcongr
    linarith

private lemma finset_exists_frequently {α : Type*} {S : Finset α} {P : α → ℕ → Prop}
    (h : ∃ᶠ i in atTop, ∃ k ∈ S, P k i) : ∃ k ∈ S, ∃ᶠ i in atTop, P k i := by
  by_contra hall; push Not at hall
  obtain ⟨i, ⟨k, hk, hp⟩, hi⟩ :=
    (h.and_eventually ((Filter.eventually_all_finset S).mpr hall)).exists
  exact hi k hk hp

private lemma canonicalIndex_sub_bdd {t m : ℕ → ℕ} {u p : ℝ}
    (ht : Tendsto t atTop atTop) (hu : 0 < u)
    (hm_ge2 : ∀ᶠ k in atTop, 2 ≤ m k)
    (hscale : Tendsto (fun k ↦ (m k : ℝ) / (Nat.fib (t k) : ℝ) ^ 2) atTop (𝓝 u))
    (hphase : Tendsto (fun k ↦ eSeq (t k) (m k)) atTop (𝓝 p)) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ M₁ M₂ : ℕ, ∀ᶠ k in atTop,
      -(M₁ : ℤ) ≤ (canonicalIndex (m k) : ℤ) - (t k : ℤ) ∧
        (canonicalIndex (m k) : ℤ) - (t k : ℤ) ≤ M₂ := by
  set c : ℝ := min p (1 - p) / 2
  have hc_pos : 0 < c := by positivity [sub_pos.mpr hp1]
  refine ⟨Nat.ceil (4 / u), Nat.ceil (4 * φ * u / c), ?_⟩
  have hlo_ev : ∀ᶠ k in atTop, u / 2 ≤ (m k : ℝ) / (Nat.fib (t k) : ℝ) ^ 2 :=
    hscale.eventually (le_mem_nhds (by linarith : u / 2 < u))
  have hhi_ev : ∀ᶠ k in atTop, (m k : ℝ) / (Nat.fib (t k) : ℝ) ^ 2 ≤ 2 * u :=
    hscale.eventually (ge_mem_nhds (by linarith : u < 2 * u))
  filter_upwards [hm_ge2, ht.eventually_ge_atTop 2, hlo_ev, hhi_ev,
    Metric.tendsto_nhds.mp hphase c hc_pos] with k hmk ht2 hlo hhi hph
  set s := canonicalIndex (m k); have hs2 : 2 ≤ s := two_le_canonicalIndex hmk
  have hFt_pos : (0 : ℝ) < Nat.fib (t k) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hFs_pos : (0 : ℝ) < Nat.fib s := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  constructor
  · rcases le_or_gt (t k) s with hts | hst
    · omega
    · set r : ℕ := t k - s
      have hfib_ge : (Nat.fib s : ℝ) * Nat.fib (r + 1) ≤ Nat.fib (t k) := by
        have := fib_mul_fib_le_fib_add (a := s) (by omega) r
        rw [show s + r = t k by omega] at this; exact_mod_cast this
      have hm_ub : (m k : ℝ) ≤ 2 * (Nat.fib s : ℝ) ^ 2 := by
        exact_mod_cast canonical_le_two_mul_fib_sq hmk
      have hm_lb : u / 2 * (Nat.fib (t k) : ℝ) ^ 2 ≤ m k := by
        rwa [le_div_iff₀ (sq_pos_of_pos hFt_pos)] at hlo
      have hsq : ((Nat.fib s : ℝ) * Nat.fib (r + 1)) ^ 2 ≤ (Nat.fib (t k) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hfib_ge 2
      have hfr_sq : (Nat.fib (r + 1) : ℝ) ^ 2 ≤ 4 / u := by
        have h1 : u / 2 * ((Nat.fib s : ℝ) ^ 2 * (Nat.fib (r + 1) : ℝ) ^ 2) ≤
            2 * (Nat.fib s : ℝ) ^ 2 := by
          nlinarith [mul_pow (Nat.fib s : ℝ) (Nat.fib (r + 1) : ℝ) 2]
        have h2 : u / 2 * (Nat.fib (r + 1) : ℝ) ^ 2 ≤ 2 := by nlinarith [sq_pos_of_pos hFs_pos]
        rw [le_div_iff₀ hu]; linarith
      have hceil : r ≤ Nat.ceil (4 / u) := by
        exact_mod_cast ((nat_le_fib_succ_sq r).trans hfr_sq).trans (Nat.le_ceil _)
      omega
  · rcases le_or_gt s (t k) with hst | hts
    · omega
    · set d : ℕ := s - t k
      have hfib_ge : (Nat.fib (t k) : ℝ) * Nat.fib (d + 1) ≤ Nat.fib s := by
        have := fib_mul_fib_le_fib_add (a := t k) (by omega) d
        rw [show t k + d = s by omega] at this; exact_mod_cast this
      have he_ge : c ≤ eSeq s (m k) := by
        have hph' := abs_lt.mp hph
        have hc1 : c ≤ p / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have hc2 : c ≤ (1 - p) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        rcases eSeq_parity_cases (s := s) (t := t k) (by omega : 1 ≤ m k) with
          ⟨_, heq⟩ | ⟨_, heq⟩ <;> rw [heq] <;> linarith
      have hL := LApprox_cand (show 1 ≤ s by omega) (m k)
      have hL1 := congrArg Prod.fst hL; have hL2 := congrArg Prod.snd hL
      rw [LApprox_def] at hL1 hL2; dsimp only at hL1 hL2
      have hA_eq : (aCand s (m k) : ℝ) = canonicalA (m k) := by
        exact_mod_cast (canonicalA_eq_aCand hmk).symm
      have hB_eq : (bCand s (m k) : ℝ) = canonicalB (m k) := by
        exact_mod_cast (canonicalB_eq_bCand hmk).symm
      rw [hA_eq, hB_eq] at hL1 hL2
      have hA_nn : (0 : ℝ) ≤ (canonicalA (m k) : ℝ) / Nat.fib s := by positivity
      have hB_nn : (0 : ℝ) ≤ (canonicalB (m k) : ℝ) / Nat.fib s := by positivity
      have hB_le : (canonicalB (m k) : ℝ) / Nat.fib s ≤ 2 * ((m k : ℝ) / (Nat.fib s : ℝ) ^ 2) :=
        by nlinarith [half_le_qRatio hs2]
      have he_le : eSeq s (m k) ≤ 2 * φ * ((m k : ℝ) / (Nat.fib s : ℝ) ^ 2) := by
        have hk_nn : 0 ≤ kappa s := by
          rw [kappa_def]
          exact mul_nonneg (Nat.cast_nonneg _) (zpow_pos Real.goldenRatio_pos _).le
        have h1 : eSeq s (m k) ≤ 1 * (φ * ((canonicalB (m k) : ℝ) / Nat.fib s)) := by
          rw [← hL2]
          exact (mul_le_mul_of_nonneg_left (by linarith) hk_nn).trans
            (mul_le_mul_of_nonneg_right (kappa_le_one s) (by positivity [Real.goldenRatio_pos]))
        nlinarith [Real.goldenRatio_pos]
      have hFd_pos : (0 : ℝ) < Nat.fib (d + 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
      have hx_le : (m k : ℝ) / (Nat.fib s : ℝ) ^ 2 ≤ 2 * u / (Nat.fib (d + 1) : ℝ) ^ 2 := by
        have hmk_ub : (m k : ℝ) ≤ 2 * u * (Nat.fib (t k) : ℝ) ^ 2 := by
          rwa [div_le_iff₀ (sq_pos_of_pos hFt_pos)] at hhi
        have hsq : (Nat.fib (t k) : ℝ) ^ 2 * (Nat.fib (d + 1) : ℝ) ^ 2 ≤ (Nat.fib s : ℝ) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hfib_ge 2
        rw [div_le_div_iff₀ (sq_pos_of_pos hFs_pos) (sq_pos_of_pos hFd_pos)]
        nlinarith [sq_pos_of_pos hFd_pos]
      have hfd_sq : (Nat.fib (d + 1) : ℝ) ^ 2 ≤ 4 * φ * u / c := by
        have h1 : c ≤ 4 * φ * u / (Nat.fib (d + 1) : ℝ) ^ 2 := calc
          c ≤ 2 * φ * ((m k : ℝ) / (Nat.fib s : ℝ) ^ 2) := he_ge.trans he_le
          _ ≤ 2 * φ * (2 * u / (Nat.fib (d + 1) : ℝ) ^ 2) := by gcongr
          _ = 4 * φ * u / (Nat.fib (d + 1) : ℝ) ^ 2 := by ring
        rw [le_div_iff₀ (sq_pos_of_pos hFd_pos)] at h1; rw [le_div_iff₀ hc_pos]; linarith
      have hceil : d ≤ Nat.ceil (4 * φ * u / c) := by
        exact_mod_cast ((nat_le_fib_succ_sq d).trans hfd_sq).trans (Nat.le_ceil _)
      omega

private lemma layer_coding_core {t m : ℕ → ℕ} {u p : ℝ}
    (ht : Tendsto t atTop atTop) (hu : 0 < u)
    (hscale : Tendsto (fun k ↦ (m k : ℝ) / (Nat.fib (t k) : ℝ) ^ 2) atTop (𝓝 u))
    (hphase : Tendsto (fun k ↦ eSeq (t k) (m k)) atTop (𝓝 p))
    (hp0 : 0 < p) (hp1 : p < 1) (hpθ : p ≠ thetaFn u) :
    ∀ᶠ k in atTop, 2 ≤ m k ∧
      (Even ((canonicalIndex (m k) : ℤ) - (t k : ℤ)) ↔ p < thetaFn u) := by
  have hm_ge2 : ∀ᶠ k in atTop, 2 ≤ m k :=
    ((tendsto_nat_of_div_fib_sq ht hu hscale).eventually_ge_atTop 2).mono fun _ h ↦ by
      exact_mod_cast h
  obtain ⟨M₁, M₂, hbd⟩ := canonicalIndex_sub_bdd ht hu hm_ge2 hscale hphase hp0 hp1
  have hparity :
      ∀ᶠ k in atTop, Even ((canonicalIndex (m k) : ℤ) - (t k : ℤ)) ↔ p < thetaFn u := by
    by_contra hnot
    have hfreq : ∃ᶠ k in atTop, ∃ k₀ ∈ Finset.Icc (-(M₁ : ℤ)) (M₂ : ℤ),
        2 ≤ m k ∧ (canonicalIndex (m k) : ℤ) - (t k : ℤ) = k₀ ∧ ¬(Even k₀ ↔ p < thetaFn u) :=
      ((Filter.not_eventually.mp hnot).and_eventually (hm_ge2.and hbd)).mono fun k hk ↦
        ⟨(canonicalIndex (m k) : ℤ) - (t k : ℤ), Finset.mem_Icc.mpr hk.2.2, hk.2.1, rfl, hk.1⟩
    obtain ⟨k₀, _, hk₀_freq⟩ := finset_exists_frequently hfreq
    obtain ⟨σ, hσ_mono, hσ⟩ := Filter.extraction_of_frequently_atTop hk₀_freq
    let w : ℕ → ℝ × ℝ := fun i ↦
      ((canonicalA (m (σ i)) : ℝ) / Nat.fib (canonicalIndex (m (σ i))),
       (canonicalB (m (σ i)) : ℝ) / Nat.fib (canonicalIndex (m (σ i))))
    have hw_mem : ∀ i, w i ∈ Tcal := fun i ↦ by
      have hm2 := (hσ i).1; obtain ⟨_, hab, hb, _⟩ := canonicalRep_spec hm2
      have hFpos : (0 : ℝ) < Nat.fib (canonicalIndex (m (σ i))) := by
        exact_mod_cast Nat.fib_pos.mpr (by have := two_le_canonicalIndex hm2; omega)
      exact mem_Tcal_iff_coords.mpr ⟨by positivity,
        div_le_div_of_nonneg_right (by exact_mod_cast hab) hFpos.le,
        (div_le_one hFpos).mpr (by exact_mod_cast hb)⟩
    obtain ⟨ab, hab_mem, τ, hτ_mono, hw_lim⟩ := isCompact_Tcal.tendsto_subseq hw_mem
    let idx : ℕ → ℕ := σ ∘ τ
    have hidx_top : Tendsto idx atTop atTop := hσ_mono.tendsto_atTop.comp hτ_mono.tendsto_atTop
    have ht_idx : Tendsto (fun i ↦ t (idx i)) atTop atTop := ht.comp hidx_top
    have hm_idx : ∀ i, 2 ≤ m (idx i) := fun i ↦ (hσ (τ i)).1
    have hs_eq : ∀ i, (canonicalIndex (m (idx i)) : ℤ) = (t (idx i) : ℤ) + k₀ := fun i ↦ by
      have := (hσ (τ i)).2.1; dsimp [idx]; omega
    have hs_top : Tendsto (fun i ↦ canonicalIndex (m (idx i))) atTop atTop :=
      Filter.tendsto_atTop.mpr fun B ↦ (ht_idx.eventually_ge_atTop (B + k₀.natAbs)).mono
        fun i hi ↦ by have := hs_eq i; omega
    have hL_lim : Tendsto (fun i ↦ LApprox (canonicalIndex (m (idx i))) (w (τ i)))
        atTop (𝓝 (LLimit ab)) := tendsto_LApprox hs_top hw_lim
    have hL_eq : ∀ i, LApprox (canonicalIndex (m (idx i))) (w (τ i)) =
        ((m (idx i) : ℝ) / (Nat.fib (canonicalIndex (m (idx i))) : ℝ) ^ 2,
         eSeq (canonicalIndex (m (idx i))) (m (idx i))) := fun i ↦ by
      have hm2 := hm_idx i
      have hcand := LApprox_cand (show 1 ≤ canonicalIndex (m (idx i)) by
        have := two_le_canonicalIndex hm2; omega) (m (idx i))
      have hA : (aCand (canonicalIndex (m (idx i))) (m (idx i)) : ℝ) =
          canonicalA (m (idx i)) := by exact_mod_cast (canonicalA_eq_aCand hm2).symm
      have hB : (bCand (canonicalIndex (m (idx i))) (m (idx i)) : ℝ) =
          canonicalB (m (idx i)) := by exact_mod_cast (canonicalB_eq_bCand hm2).symm
      rw [hA, hB] at hcand; exact hcand
    have hratio : Tendsto (fun i ↦ (Nat.fib (canonicalIndex (m (idx i))) : ℝ) /
        (Nat.fib (t (idx i)) : ℝ)) atTop (𝓝 (φ ^ k₀)) := by
      refine ((tendsto_fib_shift_div_fib k₀).comp ht_idx).congr' ?_
      filter_upwards [ht_idx.eventually_ge_atTop k₀.natAbs] with i hi
      dsimp only [Function.comp_apply]
      rw [show ((t (idx i) : ℤ) + k₀).toNat = canonicalIndex (m (idx i)) by
        have := hs_eq i; omega]
    have hfst_lim : Tendsto (fun i ↦ (m (idx i) : ℝ) /
        (Nat.fib (canonicalIndex (m (idx i))) : ℝ) ^ 2) atTop (𝓝 (φ ^ (-2 * k₀) * u)) := by
      have hdiv := (hscale.comp hidx_top).div (hratio.pow 2)
        (pow_ne_zero 2 (zpow_ne_zero k₀ Real.goldenRatio_ne_zero))
      rw [show u / (φ ^ k₀) ^ 2 = φ ^ (-2 * k₀) * u by
        rw [div_eq_inv_mul, ← zpow_natCast (φ ^ k₀) 2, ← zpow_mul, ← zpow_neg]
        congr 2; ring] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [ht_idx.eventually_ge_atTop 1] with i hi
      dsimp only [Function.comp_apply, Pi.div_apply]
      have hFt_ne : (Nat.fib (t (idx i)) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.fib_pos.mpr (by omega)).ne'
      field_simp [hFt_ne]
    have hL_fst : (LLimit ab).1 = φ ^ (-2 * k₀) * u :=
      tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp hL_lim)
        (hfst_lim.congr fun i ↦ (congrArg Prod.fst (hL_eq i)).symm)
    have hbad : ¬(Even k₀ ↔ p < thetaFn u) := (hσ 0).2.2
    rcases Int.even_or_odd k₀ with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hsnd_eq : ∀ i, eSeq (canonicalIndex (m (idx i))) (m (idx i)) =
          eSeq (t (idx i)) (m (idx i)) := fun i ↦ by
        have hpar : Even (canonicalIndex (m (idx i))) ↔ Even (t (idx i)) := by
          have := hs_eq i; simp only [Nat.even_iff]; omega
        have hm1 : 1 ≤ m (idx i) := by have := hm_idx i; omega
        rcases eSeq_parity_cases (s := canonicalIndex (m (idx i))) (t := t (idx i)) hm1 with
          ⟨_, heq⟩ | ⟨hnotp, _⟩
        · exact heq
        · exfalso; tauto
      have hL_snd : (LLimit ab).2 = p :=
        tendsto_nhds_unique (continuous_snd.continuousAt.tendsto.comp hL_lim)
          ((hphase.comp hidx_top).congr fun i ↦ by
            dsimp only [Function.comp_apply]; rw [← hsnd_eq i, hL_eq i])
      have hLab : LLimit ab = (φ ^ (-4 * q) * u, p) :=
        Prod.ext (by rw [hL_fst]; congr 2; ring) hL_snd
      have hple : p ≤ thetaFn u :=
        le_thetaFn_of_mem_Tcal hu (by rw [← hLab, LLimitInv_LLimit]; exact hab_mem)
      exact hbad ⟨fun _ ↦ lt_of_le_of_ne hple hpθ, fun _ ↦ ⟨q, rfl⟩⟩
    · have hsnd_eq : ∀ i, eSeq (canonicalIndex (m (idx i))) (m (idx i)) =
          1 - eSeq (t (idx i)) (m (idx i)) := fun i ↦ by
        have hpar : Even (canonicalIndex (m (idx i))) ↔ ¬ Even (t (idx i)) := by
          have := hs_eq i; simp only [Nat.even_iff]; omega
        have hm1 : 1 ≤ m (idx i) := by have := hm_idx i; omega
        rcases eSeq_parity_cases (s := canonicalIndex (m (idx i))) (t := t (idx i)) hm1 with
          ⟨hp', _⟩ | ⟨_, heq⟩
        · exfalso; tauto
        · exact heq
      have hL_snd : (LLimit ab).2 = 1 - p :=
        tendsto_nhds_unique (continuous_snd.continuousAt.tendsto.comp hL_lim)
          ((tendsto_const_nhds.sub (hphase.comp hidx_top)).congr fun i ↦ by
            dsimp only [Function.comp_apply]; rw [← hsnd_eq i, hL_eq i])
      have hLab : LLimit ab = (φ ^ (-4 * q) * (φ ^ (-2 : ℤ) * u), 1 - p) :=
        Prod.ext (by
          rw [hL_fst, ← mul_assoc, ← zpow_add₀ Real.goldenRatio_ne_zero]; congr 2; ring) hL_snd
      have h1p_le : 1 - p ≤ thetaFn (φ ^ (-2 : ℤ) * u) :=
        le_thetaFn_of_mem_Tcal (mul_pos (zpow_pos Real.goldenRatio_pos _) hu)
          (by rw [← hLab, LLimitInv_LLimit]; exact hab_mem)
      rw [thetaFn_mul_phi_inv_sq hu] at h1p_le
      exact hbad ⟨fun he ↦ absurd he (Int.not_even_iff_odd.mpr ⟨q, rfl⟩),
        fun hlt ↦ absurd hlt (not_lt.mpr (by linarith))⟩
  filter_upwards [hm_ge2, hparity] with k h1 h2 using ⟨h1, h2⟩

private lemma tendsto_add_int_div_fib_sq {t n : ℕ → ℕ} {u : ℝ} (h : ℤ)
    (ht : Tendsto t atTop atTop) (hu : 0 < u)
    (hscale : Tendsto (fun k ↦ (n k : ℝ) / (Nat.fib (t k) : ℝ) ^ 2) atTop (𝓝 u)) :
    (∀ᶠ k in atTop, 2 ≤ (n k : ℤ) + h) ∧
      Tendsto (fun k ↦ (((n k : ℤ) + h).toNat : ℝ) / (Nat.fib (t k) : ℝ) ^ 2) atTop (𝓝 u) := by
  have hge2 : ∀ᶠ k in atTop, 2 ≤ (n k : ℤ) + h :=
    ((tendsto_nat_of_div_fib_sq ht hu hscale).eventually_ge_atTop ((h.natAbs + 2 : ℕ) : ℝ)).mono
      fun k hk ↦ by
        have hnk : h.natAbs + 2 ≤ n k := by exact_mod_cast hk
        omega
  have hfib_sq : Tendsto (fun k ↦ (Nat.fib (t k) : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_fib_real_atTop.comp ht)
  refine ⟨hge2, ?_⟩
  have hsum := hscale.add ((tendsto_const_nhds (x := (h : ℝ))).div_atTop hfib_sq)
  rw [add_zero] at hsum
  refine hsum.congr' (hge2.mono fun k hk ↦ ?_)
  dsimp only
  have hcast : (((n k : ℤ) + h).toNat : ℝ) = (n k : ℝ) + (h : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ (n k : ℤ) + h by omega)
  rw [hcast, add_div]

private lemma one_sub_delta_sub_int {n m : ℕ} {h : ℤ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (heq : (m : ℤ) = (n : ℤ) - h) :
    1 - delta m = Int.fract ((1 - delta n) + (h : ℝ) * Real.goldenRatio⁻¹) := by
  have h1 : ∀ {k : ℕ}, 1 ≤ k → 1 - delta k = Int.fract (-(φ⁻¹ * k)) := fun {k} hk ↦ by
    rw [Int.fract_neg (by rw [← delta_eq_fract_inv]; exact (delta_pos_of_pos hk).ne'),
      ← delta_eq_fract_inv]
  have hcast : (m : ℝ) = (n : ℝ) - (h : ℝ) := by exact_mod_cast heq
  rw [h1 hm, h1 hn, fract_add_fract_left, hcast]; congr 1; ring

/-- **Layer Coding Lemma (`lem:layer-coding`, even parity)**: for even `t_k → ∞` with
`n_k / F_{t_k}^2 → u > 0`, `δ_{n_k} → z`, and `{z + h φ⁻¹} ∉ {0, Θ(u)}`, eventually
`n_k + h ∈ D ↔ {z + h φ⁻¹} < Θ(u)`. -/
theorem layer_coding_even {t n : ℕ → ℕ} {u z : ℝ} {h : ℤ}
    (ht : Tendsto t atTop atTop) (heven : ∀ k, Even (t k))
    (hn2 : ∀ᶠ k in atTop, 2 ≤ n k) (hu : 0 < u)
    (hscale : Tendsto (fun k ↦ (n k : ℝ) / (Nat.fib (t k) : ℝ) ^ 2) atTop (𝓝 u))
    (hphase : Tendsto (fun k ↦ delta (n k)) atTop (𝓝 z))
    (hp0 : Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) ≠ 0)
    (hpθ : Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) ≠ thetaFn u) :
    ∀ᶠ k in atTop, 2 ≤ (n k : ℤ) + h ∧
      (((n k : ℤ) + h).toNat ∈ downSet ↔
        Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) < thetaFn u) := by
  set p := Int.fract (z + (h : ℝ) * φ⁻¹)
  obtain ⟨hge2, hscale_m⟩ := tendsto_add_int_div_fib_sq h ht hu hscale
  let m : ℕ → ℕ := fun k ↦ ((n k : ℤ) + h).toNat
  have hphase_m : Tendsto (fun k ↦ eSeq (t k) (m k)) atTop (𝓝 p) := by
    have hlim :=
      (continuousAt_fract (sub_ne_zero.mp hp0)).tendsto.comp (hphase.add tendsto_const_nhds)
    refine hlim.congr' (hge2.mono fun k hk ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [eSeq_even (heven k), delta_add_int (n := n k) (m := m k) (h := h)
      (Int.toNat_of_nonneg (by omega)), mul_comm φ⁻¹]
  have hcore := layer_coding_core ht hu hscale_m hphase_m
    (lt_of_le_of_ne (Int.fract_nonneg _) hp0.symm) (Int.fract_lt_one _) hpθ
  filter_upwards [hn2, hge2, hcore] with k _ hk2 ⟨hm2, hpar⟩
  refine ⟨hk2, ?_⟩
  rw [mem_downSet_iff, and_iff_right hm2, ← hpar]
  have htk := heven k; dsimp [m] at *; simp only [Nat.even_iff, Int.even_iff] at htk ⊢; omega

/-- **Layer Coding Lemma (`lem:layer-coding`, odd parity)**: for odd `t_k → ∞` with
`n_k / F_{t_k}^2 → u > 0`, `1 - δ_{n_k} → z`, and `{z + h φ⁻¹} ∉ {0, Θ(u)}`, eventually
`n_k - h ∈ U ↔ {z + h φ⁻¹} < Θ(u)`. -/
theorem layer_coding_odd {t n : ℕ → ℕ} {u z : ℝ} {h : ℤ}
    (ht : Tendsto t atTop atTop) (hodd : ∀ k, Odd (t k))
    (hn2 : ∀ᶠ k in atTop, 2 ≤ n k) (hu : 0 < u)
    (hscale : Tendsto (fun k ↦ (n k : ℝ) / (Nat.fib (t k) : ℝ) ^ 2) atTop (𝓝 u))
    (hphase : Tendsto (fun k ↦ 1 - delta (n k)) atTop (𝓝 z))
    (hp0 : Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) ≠ 0)
    (hpθ : Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) ≠ thetaFn u) :
    ∀ᶠ k in atTop, 2 ≤ (n k : ℤ) - h ∧
      (((n k : ℤ) - h).toNat ∈ upSet ↔
        Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) < thetaFn u) := by
  set p := Int.fract (z + (h : ℝ) * φ⁻¹)
  obtain ⟨hge2', hscale_m'⟩ := tendsto_add_int_div_fib_sq (-h) ht hu hscale
  have hge2 : ∀ᶠ k in atTop, 2 ≤ (n k : ℤ) - h := hge2'.mono fun _ hk ↦ by omega
  let m : ℕ → ℕ := fun k ↦ ((n k : ℤ) - h).toNat
  have hscale_m : Tendsto (fun k ↦ (m k : ℝ) / (Nat.fib (t k) : ℝ) ^ 2) atTop (𝓝 u) :=
    hscale_m'.congr fun _ ↦ by simp only [m, sub_eq_add_neg]
  have hphase_m : Tendsto (fun k ↦ eSeq (t k) (m k)) atTop (𝓝 p) := by
    have hlim :=
      (continuousAt_fract (sub_ne_zero.mp hp0)).tendsto.comp (hphase.add tendsto_const_nhds)
    refine hlim.congr' ?_
    filter_upwards [hn2, hge2] with k hnk hk
    dsimp only [Function.comp_apply]
    have hm1 : 1 ≤ m k := by dsimp [m]; omega
    rw [eSeq_odd (hodd k) hm1,
      one_sub_delta_sub_int (by omega) hm1 (Int.toNat_of_nonneg (by omega))]
  have hcore := layer_coding_core ht hu hscale_m hphase_m
    (lt_of_le_of_ne (Int.fract_nonneg _) hp0.symm) (Int.fract_lt_one _) hpθ
  filter_upwards [hge2, hcore] with k hk2 ⟨hm2, hpar⟩
  refine ⟨hk2, ?_⟩
  rw [mem_upSet_iff, and_iff_right hm2, ← hpar]
  have htk := hodd k; dsimp [m] at *; simp only [Nat.odd_iff, Int.even_iff] at htk ⊢; omega

/-- Natural-number shift corollary of `layer_coding_even`. -/
theorem layer_coding_even_nat {t n : ℕ → ℕ} {u z : ℝ} (h : ℕ)
    (ht : Tendsto t atTop atTop) (heven : ∀ k, Even (t k))
    (hn2 : ∀ᶠ k in atTop, 2 ≤ n k) (hu : 0 < u)
    (hscale : Tendsto (fun k ↦ (n k : ℝ) / (Nat.fib (t k) : ℝ) ^ 2) atTop (𝓝 u))
    (hphase : Tendsto (fun k ↦ delta (n k)) atTop (𝓝 z))
    (hp0 : Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) ≠ 0)
    (hpθ : Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) ≠ thetaFn u) :
    ∀ᶠ k in atTop, n k + h ∈ downSet ↔
      Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) < thetaFn u := by
  have hev := layer_coding_even (h := (h : ℤ)) ht heven hn2 hu hscale hphase
    (by simpa using hp0) (by simpa using hpθ)
  filter_upwards [hev] with k ⟨_, hk⟩
  have hadd : ((n k : ℤ) + (h : ℤ)).toNat = n k + h := by omega
  simpa [hadd] using hk

/-- Natural-number subtraction corollary of `layer_coding_odd`. -/
theorem layer_coding_odd_sub_nat {t n : ℕ → ℕ} {u z : ℝ} (h : ℕ)
    (ht : Tendsto t atTop atTop) (hodd : ∀ k, Odd (t k))
    (hn2 : ∀ᶠ k in atTop, 2 ≤ n k) (hu : 0 < u)
    (hscale : Tendsto (fun k ↦ (n k : ℝ) / (Nat.fib (t k) : ℝ) ^ 2) atTop (𝓝 u))
    (hphase : Tendsto (fun k ↦ 1 - delta (n k)) atTop (𝓝 z))
    (hp0 : Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) ≠ 0)
    (hpθ : Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) ≠ thetaFn u) :
    ∀ᶠ k in atTop, h + 2 ≤ n k ∧ (n k - h ∈ upSet ↔
      Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) < thetaFn u) := by
  have hev := layer_coding_odd (h := (h : ℤ)) ht hodd hn2 hu hscale hphase
    (by simpa using hp0) (by simpa using hpθ)
  filter_upwards [hev] with k ⟨hge, hk⟩
  have hsub : ((n k : ℤ) - (h : ℤ)).toNat = n k - h := by omega
  exact ⟨by omega, by simpa [hsub] using hk⟩

/-- Direct even-index corollary (`t k = 2 * k`) of `layer_coding_even`. -/
theorem layer_coding_even_two_mul {n : ℕ → ℕ} {u z : ℝ} {h : ℤ}
    (hn2 : ∀ᶠ k in atTop, 2 ≤ n k) (hu : 0 < u)
    (hscale : Tendsto (fun k ↦ (n k : ℝ) / (Nat.fib (2 * k) : ℝ) ^ 2) atTop (𝓝 u))
    (hphase : Tendsto (fun k ↦ delta (n k)) atTop (𝓝 z))
    (hp0 : Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) ≠ 0)
    (hpθ : Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) ≠ thetaFn u) :
    ∀ᶠ k in atTop, 2 ≤ (n k : ℤ) + h ∧
      (((n k : ℤ) + h).toNat ∈ downSet ↔
        Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) < thetaFn u) :=
  layer_coding_even (by simpa using tendsto_two_mul_add 0) (fun k ↦ ⟨k, by ring⟩)
    hn2 hu hscale hphase hp0 hpθ

/-- Direct odd-index corollary (`t k = 2 * k + 1`) of `layer_coding_odd`. -/
theorem layer_coding_odd_two_mul_add_one {n : ℕ → ℕ} {u z : ℝ} {h : ℤ}
    (hn2 : ∀ᶠ k in atTop, 2 ≤ n k) (hu : 0 < u)
    (hscale : Tendsto (fun k ↦ (n k : ℝ) / (Nat.fib (2 * k + 1) : ℝ) ^ 2) atTop (𝓝 u))
    (hphase : Tendsto (fun k ↦ 1 - delta (n k)) atTop (𝓝 z))
    (hp0 : Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) ≠ 0)
    (hpθ : Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) ≠ thetaFn u) :
    ∀ᶠ k in atTop, 2 ≤ (n k : ℤ) - h ∧
      (((n k : ℤ) - h).toNat ∈ upSet ↔
        Int.fract (z + (h : ℝ) * Real.goldenRatio⁻¹) < thetaFn u) :=
  layer_coding_odd (tendsto_two_mul_add 1) (fun k ↦ ⟨k, rfl⟩) hn2 hu hscale hphase hp0 hpθ

end LayerCoding

end Papers.arxiv_2608_19886
