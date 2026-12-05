module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29935.DeterministicEstimates

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Deterministic Multilinear Bounds, Symmetries, and Splittings

This module proves the deterministic Section 4.1 multilinear estimates (`LEM:N01`–`LEM:N31`) and
structural properties for the normal form operators of `arXiv:2610.29935`:

* **Weight submultiplicativity** without extra $2^s$ factors (`weight_add_mul_le`,
  `weight_add3_mul_le`, `weight_add4_mul_le`).
* **Zero-mode vanishing** (`*_zero_mode`), **cutoff support** (`*_eq_zero_of_not_inMode`), and
  **Hermitian symmetry** (`(-n) ↦ star`) for all 16 coefficient operators.
* **Operator splittings** `opN1Coeff_eq_add` and `opN2Coeff_eq_add`, together with modewise
  summability for `opN1Coeff` and `opN2Coeff`.
* **Section 4.1 deterministic $\ell^2_s$ bounds** (`s ≥ 0`, uniform in `t` and `M`) for
  $\mathcal{B}^{(2)}$, $\mathcal{B}^{(3)}$, $\mathcal{N}^{(1)}_1$, $\mathcal{N}^{(2)}_1$,
  $\mathcal{N}^{(3),1}$, and $\mathcal{N}^{(3),2}$, plus majorant bounds supporting uniform-in-$t$
  Galerkin convergence in `DriftAndNoiseBounds.lean`.

## Source correspondence

* Section 3 and Section 4.1 (`LEM:N01`–`LEM:N31`) of
  `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Real Set Topology

namespace Papers.arxiv_2610_29935

/-! ### Weight Submultiplicativity and Auxiliary Numeric Helpers -/

/-- Multiplicative submultiplicativity of the Sobolev weight for $s \ge 0$ without $2^s$. -/
theorem weight_add_mul_le {s : ℝ} (hs : 0 ≤ s) (n₁ n₂ : ℤ) :
    TauCeti.CircleSobolev.weight s (n₁ + n₂) ≤
      TauCeti.CircleSobolev.weight s n₁ * TauCeti.CircleSobolev.weight s n₂ := by
  simpa only [abs_of_nonneg hs] using TauCeti.CircleSobolev.weight_add_le s n₁ n₂

/-- Three-term multiplicative submultiplicativity of the Sobolev weight for $s \ge 0$. -/
theorem weight_add3_mul_le {s : ℝ} (hs : 0 ≤ s) (n₁ n₂ n₃ : ℤ) :
    TauCeti.CircleSobolev.weight s (n₁ + n₂ + n₃) ≤
      TauCeti.CircleSobolev.weight s n₁ * TauCeti.CircleSobolev.weight s n₂ *
        TauCeti.CircleSobolev.weight s n₃ :=
  weight_add3_le hs n₁ n₂ n₃

/-- Four-term multiplicative submultiplicativity of the Sobolev weight for $s \ge 0$. -/
theorem weight_add4_mul_le {s : ℝ} (hs : 0 ≤ s) (n₁ n₂ n₃ n₄ : ℤ) :
    TauCeti.CircleSobolev.weight s (n₁ + n₂ + n₃ + n₄) ≤
      TauCeti.CircleSobolev.weight s n₁ * TauCeti.CircleSobolev.weight s n₂ *
        TauCeti.CircleSobolev.weight s n₃ * TauCeti.CircleSobolev.weight s n₄ :=
  weight_add4_le hs n₁ n₂ n₃ n₄

private theorem one_le_abs_int {n : ℤ} (hn : n ≠ 0) : (1 : ℝ) ≤ |(n : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
  exact_mod_cast h1

private theorem inv_abs_int_le_one {n : ℤ} (hn : n ≠ 0) : |(n : ℝ)|⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_abs_int hn)

private theorem abs_rpow_neg_le_weight {p : ℝ} (hp : 0 ≤ p) {n : ℤ} (hn : n ≠ 0) :
    |(n : ℝ)| ^ (-p) ≤ (2 : ℝ) ^ p * TauCeti.CircleSobolev.weight (-p) n := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := one_le_abs_int hn
  have hpos : 0 < |(n : ℝ)| := by linarith
  rw [TauCeti.CircleSobolev.weight_def, Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
    ← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hp
  rw [inv_le_iff_one_le_mul₀ hpos, mul_right_comm, ← div_eq_mul_inv, one_le_div (by positivity)]
  linarith

private theorem inv_abs_int_le_weight {n : ℤ} (hn : n ≠ 0) :
    |(n : ℝ)|⁻¹ ≤ 2 * TauCeti.CircleSobolev.weight (-1) n := by
  simpa only [Real.rpow_neg_one, Real.rpow_one] using abs_rpow_neg_le_weight zero_le_one hn

private theorem summable_sq_norm_of_l2s {s : ℝ} (hs : 0 ≤ s) {a : ℤ → ℂ}
    (ha : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2)) :
    Summable (fun n : ℤ ↦ ‖a n‖ ^ 2) := by
  refine ha.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
  have hw : 1 ≤ TauCeti.CircleSobolev.weight (2 * s) n :=
    TauCeti.CircleSobolev.one_le_weight (by linarith) n
  exact le_mul_of_one_le_left (sq_nonneg _) hw

private theorem l2sNorm_zero_le {s : ℝ} (hs : 0 ≤ s) {a : ℤ → ℂ}
    (ha : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2)) :
    l2sNorm 0 a ≤ l2sNorm s a := by
  refine l2sNorm_le_of_tsum_sq_le (l2sNorm_nonneg s a) ?_
  rw [l2sNorm_sq]
  refine (summable_sq_norm_of_l2s hs ha).congr (fun n ↦ ?_) |>.tsum_le_tsum (fun n ↦ ?_) ha
  · simp [TauCeti.CircleSobolev.weight_zero_left]
  · have hw : TauCeti.CircleSobolev.weight (2 * 0) n ≤ TauCeti.CircleSobolev.weight (2 * s) n :=
      TauCeti.CircleSobolev.weight_le_weight (by linarith) n
    exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)

/-! ### Zero-Mode Vanishing and Cutoff Support -/

theorem not_memN2_zero {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (n₁ n₂ n₃ : ℤ) :
    ¬ memN2 K M 0 n₁ n₂ n₃ := by
  intro h
  obtain ⟨_, _, _, hsum, hmod, _, _⟩ := (memN2_iff K M 0 n₁ n₂ n₃).1 h
  have hsum' : (0 : ℤ) = (n₁ + n₂) + n₃ := hsum
  rw [modulation_eq_neg_three_mul hsum'] at hmod
  simp only [mul_zero, zero_mul, Int.cast_zero, abs_zero] at hmod
  linarith

theorem memN2_neg {K : ℝ} {M : Option ℕ} {n n₁ n₂ n₃ : ℤ} :
    memN2 K M (-n) (-n₁) (-n₂) (-n₃) ↔ memN2 K M n n₁ n₂ n₃ := by
  have heq : -n₁ + -n₂ = -(n₁ + n₂) := by ring
  rw [memN2_iff, memN2_iff, heq]
  simp only [neg_ne_zero, modulation_neg, Int.cast_neg, abs_neg, inMode_neg]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, by omega, h5, h6, h7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, by omega, h5, h6, h7⟩⟩

private theorem tsum_ite_eq_zero {α : Type*} {P : α → Prop} [DecidablePred P]
    {f : α → ℂ} (h : ∀ x, ¬ P x) :
    (∑' x : α, if P x then f x else 0) = 0 := by
  simp [h]

private theorem mul_tsum_ite_eq_zero {α : Type*} {P : α → Prop} [DecidablePred P]
    {c : ℂ} {f : α → ℂ} (h : ∀ x, ¬ P x) :
    c * (∑' x : α, if P x then f x else 0) = 0 := by
  simp [h]

theorem opN1Coeff_zero_mode (M : Option ℕ) (t : ℝ) (a b : ℤ → ℂ) :
    opN1Coeff M t a b 0 = 0 := by
  simp [opN1Coeff_def]

theorem opN11Coeff_zero_mode (K : ℝ) (M : Option ℕ) (t : ℝ) (a b : ℤ → ℂ) :
    opN11Coeff K M t a b 0 = 0 := by
  simp [opN11Coeff_def]

theorem opN12Coeff_zero_mode (K : ℝ) (M : Option ℕ) (t : ℝ) (a b : ℤ → ℂ) :
    opN12Coeff K M t a b 0 = 0 := by
  simp [opN12Coeff_def]

theorem opB2Coeff_zero_mode {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ) (a b : ℤ → ℂ) :
    opB2Coeff K M t a b 0 = 0 := by
  rw [opB2Coeff_def]
  exact tsum_ite_eq_zero fun n₁ ↦ not_memA1c_zero hK M n₁ (0 - n₁)

theorem opN2Coeff_zero_mode {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ) (a b c : ℤ → ℂ) :
    opN2Coeff K M t a b c 0 = 0 := by
  rw [opN2Coeff_def]
  exact mul_tsum_ite_eq_zero fun p ↦ not_memN2_zero hK M p.1 p.2 (0 - p.1 - p.2)

theorem opN21Coeff_zero_mode {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ) (a b c : ℤ → ℂ) :
    opN21Coeff K M t a b c 0 = 0 := by
  rw [opN21Coeff_def]
  exact mul_tsum_ite_eq_zero fun p ↦ not_memA2_zero hK M p.1 p.2 (0 - p.1 - p.2)

theorem opN22Coeff_zero_mode {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ) (a b c : ℤ → ℂ) :
    opN22Coeff K M t a b c 0 = 0 := by
  rw [opN22Coeff_def]
  exact mul_tsum_ite_eq_zero fun p ↦ not_memA2c_zero hK M p.1 p.2 (0 - p.1 - p.2)

theorem opB3Coeff_zero_mode {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ) (a b c : ℤ → ℂ) :
    opB3Coeff K M t a b c 0 = 0 := by
  rw [opB3Coeff_def]
  exact mul_tsum_ite_eq_zero fun p ↦ not_memA2c_zero hK M p.1 p.2 (0 - p.1 - p.2)

theorem opN31Coeff_zero_mode {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (a₁ a₂ a₃ a₄ : ℤ → ℂ) : opN31Coeff K M t a₁ a₂ a₃ a₄ 0 = 0 := by
  rw [opN31Coeff_def]
  exact mul_tsum_ite_eq_zero fun p ↦ not_memA31_zero hK M p.1 p.2.1 p.2.2 (0 - p.1 - p.2.1 - p.2.2)

theorem opN32Coeff_zero_mode {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (a₁ a₂ a₃ a₄ : ℤ → ℂ) : opN32Coeff K M t a₁ a₂ a₃ a₄ 0 = 0 := by
  rw [opN32Coeff_def]
  exact mul_tsum_ite_eq_zero fun p ↦ not_memA32_zero hK M p.1 p.2.1 p.2.2 (0 - p.1 - p.2.1 - p.2.2)

theorem opQ2Coeff_zero_mode {s K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) : opQ2Coeff K M t Φ 0 = 0 := by
  rw [opQ2Coeff_def]
  exact mul_tsum_ite_eq_zero fun n₁ ↦ not_memA1c_zero hK M n₁ (0 - n₁)

theorem opQ31Coeff_zero_mode {s K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ) (a : ℤ → ℂ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) : opQ31Coeff K M t a Φ 0 = 0 := by
  rw [opQ31Coeff_def]
  exact mul_tsum_ite_eq_zero fun p ↦ not_memA2c_zero hK M p.1 p.2 (0 - p.1 - p.2)

theorem opQ32Coeff_zero_mode {s K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ) (a : ℤ → ℂ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) : opQ32Coeff K M t a Φ 0 = 0 := by
  rw [opQ32Coeff_def]
  exact mul_tsum_ite_eq_zero fun p ↦ not_memA2c_zero hK M p.1 p.2 (0 - p.1 - p.2)

theorem opGamma2Coeff_zero_mode {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ) (a b : ℤ → ℂ) :
    opGamma2Coeff K M t a b 0 = 0 := by
  rw [opGamma2Coeff_def]
  exact mul_tsum_ite_eq_zero fun n₁ ↦ not_memA1c_zero hK M n₁ (0 - n₁)

theorem opGamma31Coeff_zero_mode {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (a c b : ℤ → ℂ) : opGamma31Coeff K M t a c b 0 = 0 := by
  rw [opGamma31Coeff_def]
  exact mul_tsum_ite_eq_zero fun p ↦ not_memA2c_zero hK M p.1 p.2 (0 - p.1 - p.2)

theorem opGamma32Coeff_zero_mode {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (a c b : ℤ → ℂ) : opGamma32Coeff K M t a c b 0 = 0 := by
  rw [opGamma32Coeff_def]
  exact mul_tsum_ite_eq_zero fun p ↦ not_memA2c_zero hK M p.1 p.2 (0 - p.1 - p.2)

theorem opN1Coeff_eq_zero_of_not_inMode {M : Option ℕ} {n : ℤ} (hn : ¬ inMode M n)
    (t : ℝ) (a b : ℤ → ℂ) : opN1Coeff M t a b n = 0 := by
  simp [opN1Coeff_def, hn]

theorem opN11Coeff_eq_zero_of_not_inMode (K : ℝ) {M : Option ℕ} {n : ℤ} (hn : ¬ inMode M n)
    (t : ℝ) (a b : ℤ → ℂ) : opN11Coeff K M t a b n = 0 := by
  rw [opN11Coeff_def]
  exact mul_tsum_ite_eq_zero fun n₁ h ↦ hn ((memA1_iff K M n n₁ (n - n₁)).1 h).2.2.2.2

theorem opN12Coeff_eq_zero_of_not_inMode (K : ℝ) {M : Option ℕ} {n : ℤ} (hn : ¬ inMode M n)
    (t : ℝ) (a b : ℤ → ℂ) : opN12Coeff K M t a b n = 0 := by
  rw [opN12Coeff_def]
  exact mul_tsum_ite_eq_zero fun n₁ h ↦ hn ((memA1c_iff K M n n₁ (n - n₁)).1 h).2.2.2.2

theorem opB2Coeff_eq_zero_of_not_inMode (K : ℝ) {M : Option ℕ} {n : ℤ} (hn : ¬ inMode M n)
    (t : ℝ) (a b : ℤ → ℂ) : opB2Coeff K M t a b n = 0 := by
  rw [opB2Coeff_def]
  exact tsum_ite_eq_zero fun n₁ h ↦ hn ((memA1c_iff K M n n₁ (n - n₁)).1 h).2.2.2.2

theorem opN2Coeff_eq_zero_of_not_inMode (K : ℝ) {M : Option ℕ} {n : ℤ} (hn : ¬ inMode M n)
    (t : ℝ) (a b c : ℤ → ℂ) : opN2Coeff K M t a b c n = 0 := by
  rw [opN2Coeff_def]
  exact mul_tsum_ite_eq_zero fun p h ↦ hn ((memN2_iff K M n p.1 p.2 _).1 h).2.2.2.2.2.1

theorem opN21Coeff_eq_zero_of_not_inMode (K : ℝ) {M : Option ℕ} {n : ℤ} (hn : ¬ inMode M n)
    (t : ℝ) (a b c : ℤ → ℂ) : opN21Coeff K M t a b c n = 0 := by
  rw [opN21Coeff_def]
  exact mul_tsum_ite_eq_zero fun p h ↦ hn ((memA2_iff K M n p.1 p.2 _).1 h).2.2.2.2.2.2.1

theorem opN22Coeff_eq_zero_of_not_inMode (K : ℝ) {M : Option ℕ} {n : ℤ} (hn : ¬ inMode M n)
    (t : ℝ) (a b c : ℤ → ℂ) : opN22Coeff K M t a b c n = 0 := by
  rw [opN22Coeff_def]
  exact mul_tsum_ite_eq_zero fun p h ↦ hn ((memA2c_iff K M n p.1 p.2 _).1 h).2.2.2.2.2.2.1

theorem opB3Coeff_eq_zero_of_not_inMode (K : ℝ) {M : Option ℕ} {n : ℤ} (hn : ¬ inMode M n)
    (t : ℝ) (a b c : ℤ → ℂ) : opB3Coeff K M t a b c n = 0 := by
  rw [opB3Coeff_def]
  exact mul_tsum_ite_eq_zero fun p h ↦ hn ((memA2c_iff K M n p.1 p.2 _).1 h).2.2.2.2.2.2.1

theorem opN31Coeff_eq_zero_of_not_inMode (K : ℝ) {M : Option ℕ} {n : ℤ} (hn : ¬ inMode M n)
    (t : ℝ) (a₁ a₂ a₃ a₄ : ℤ → ℂ) : opN31Coeff K M t a₁ a₂ a₃ a₄ n = 0 := by
  rw [opN31Coeff_def]
  exact mul_tsum_ite_eq_zero fun p h ↦ hn ((memA31_iff K M n p.1 p.2.1 p.2.2 _).1 h).2.2.2.2.2.2.2.1

theorem opN32Coeff_eq_zero_of_not_inMode (K : ℝ) {M : Option ℕ} {n : ℤ} (hn : ¬ inMode M n)
    (t : ℝ) (a₁ a₂ a₃ a₄ : ℤ → ℂ) : opN32Coeff K M t a₁ a₂ a₃ a₄ n = 0 := by
  rw [opN32Coeff_def]
  exact mul_tsum_ite_eq_zero fun p h ↦ hn ((memA32_iff K M n p.1 p.2.1 p.2.2 _).1 h).2.2.2.2.2.2.2.1

theorem opQ2Coeff_eq_zero_of_not_inMode {s : ℝ} (K : ℝ) {M : Option ℕ} {n : ℤ}
    (hn : ¬ inMode M n) (t : ℝ) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) :
    opQ2Coeff K M t Φ n = 0 := by
  rw [opQ2Coeff_def]
  exact mul_tsum_ite_eq_zero fun n₁ h ↦ hn ((memA1c_iff K M n n₁ (n - n₁)).1 h).2.2.2.2

theorem opQ31Coeff_eq_zero_of_not_inMode {s : ℝ} (K : ℝ) {M : Option ℕ} {n : ℤ}
    (hn : ¬ inMode M n) (t : ℝ) (a : ℤ → ℂ) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) :
    opQ31Coeff K M t a Φ n = 0 := by
  rw [opQ31Coeff_def]
  exact mul_tsum_ite_eq_zero fun p h ↦ hn ((memA2c_iff K M n p.1 p.2 _).1 h).2.2.2.2.2.2.1

theorem opQ32Coeff_eq_zero_of_not_inMode {s : ℝ} (K : ℝ) {M : Option ℕ} {n : ℤ}
    (hn : ¬ inMode M n) (t : ℝ) (a : ℤ → ℂ) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) :
    opQ32Coeff K M t a Φ n = 0 := by
  rw [opQ32Coeff_def]
  exact mul_tsum_ite_eq_zero fun p h ↦ hn ((memA2c_iff K M n p.1 p.2 _).1 h).2.2.2.2.2.2.1

theorem opGamma2Coeff_eq_zero_of_not_inMode (K : ℝ) {M : Option ℕ} {n : ℤ}
    (hn : ¬ inMode M n) (t : ℝ) (a b : ℤ → ℂ) : opGamma2Coeff K M t a b n = 0 := by
  rw [opGamma2Coeff_def]
  exact mul_tsum_ite_eq_zero fun n₁ h ↦ hn ((memA1c_iff K M n n₁ (n - n₁)).1 h).2.2.2.2

theorem opGamma31Coeff_eq_zero_of_not_inMode (K : ℝ) {M : Option ℕ} {n : ℤ}
    (hn : ¬ inMode M n) (t : ℝ) (a c b : ℤ → ℂ) : opGamma31Coeff K M t a c b n = 0 := by
  rw [opGamma31Coeff_def]
  exact mul_tsum_ite_eq_zero fun p h ↦ hn ((memA2c_iff K M n p.1 p.2 _).1 h).2.2.2.2.2.2.1

theorem opGamma32Coeff_eq_zero_of_not_inMode (K : ℝ) {M : Option ℕ} {n : ℤ}
    (hn : ¬ inMode M n) (t : ℝ) (a c b : ℤ → ℂ) : opGamma32Coeff K M t a c b n = 0 := by
  rw [opGamma32Coeff_def]
  exact mul_tsum_ite_eq_zero fun p h ↦ hn ((memA2c_iff K M n p.1 p.2 _).1 h).2.2.2.2.2.2.1

/-! ### Hermitian Symmetry `(-n) ↦ star` -/

private theorem tsum_conj_eq {ι : Type*} (e : ι ≃ ι) {f g : ι → ℂ}
    (h : ∀ x : ι, f (e x) = star (g x)) :
    (∑' x : ι, f x) = star (∑' x : ι, g x) := by
  rw [← e.tsum_eq f]
  by_cases hsum : Summable g
  · change (∑' x : ι, f (e x)) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∑' x : ι, g x)
    rw [ContinuousLinearMap.map_tsum _ hsum]
    exact tsum_congr h
  · have hns : ¬ Summable (fun x : ι ↦ f (e x)) := by
      intro hs
      apply hsum
      have hs' := Complex.conjCLE.toContinuousLinearMap.summable hs
      refine hs'.congr fun x ↦ ?_
      change star (f (e x)) = g x
      rw [h x, star_star]
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hns, star_zero]

private theorem mul_tsum_conj_eq {ι : Type*} (e : ι ≃ ι) {c₁ c₂ : ℂ} {f g : ι → ℂ}
    (hc : c₁ = star c₂) (h : ∀ x : ι, f (e x) = star (g x)) :
    c₁ * (∑' x : ι, f x) = star (c₂ * ∑' x : ι, g x) := by
  rw [hc, tsum_conj_eq e h, star_mul', mul_comm]

private theorem mul_tsum_neg_conj_eq {ι : Type*} (e : ι ≃ ι) {c₁ c₂ : ℂ} {f g : ι → ℂ}
    (hc : -c₁ = star c₂) (h : ∀ x : ι, -(f (e x)) = star (g x)) :
    c₁ * (∑' x : ι, f x) = star (c₂ * ∑' x : ι, g x) := by
  have heq : c₁ * (∑' x : ι, f x) = (-c₁) * ∑' x : ι, (-f x) := by
    rw [tsum_neg, neg_mul, mul_neg, neg_neg]
  rw [heq]
  exact mul_tsum_conj_eq e hc h

private def negPairEquiv : ℤ × ℤ ≃ ℤ × ℤ :=
  Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ)

private def negTripleEquiv : ℤ × ℤ × ℤ ≃ ℤ × ℤ × ℤ :=
  Equiv.prodCongr (Equiv.neg ℤ) (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ))

private theorem star_intCast (k : ℤ) : star (k : ℂ) = (k : ℂ) := by
  simp

private theorem ite_zero_star {P Q : Prop} [Decidable P] [Decidable Q]
    (hPQ : P ↔ Q) {x y : ℂ} (hxy : P → x = star y) :
    (if P then x else 0) = star (if Q then y else 0) := by
  by_cases hP : P
  · have hQ : Q := hPQ.1 hP
    simp [hP, hQ, hxy hP]
  · have hQ : ¬ Q := fun h ↦ hP (hPQ.2 h)
    simp [hP, hQ]

private theorem neg_ite_zero_star {P Q : Prop} [Decidable P] [Decidable Q]
    (hPQ : P ↔ Q) {x y : ℂ} (hxy : P → -x = star y) :
    -(if P then x else 0) = star (if Q then y else 0) := by
  by_cases hP : P
  · have hQ : Q := hPQ.1 hP
    simp [hP, hQ, hxy hP]
  · have hQ : ¬ Q := fun h ↦ hP (hPQ.2 h)
    simp [hP, hQ]

theorem opN1Coeff_neg (M : Option ℕ) (t : ℝ) {a b : ℤ → ℂ}
    (ha : ∀ k, a (-k) = star (a k)) (hb : ∀ k, b (-k) = star (b k)) (n : ℤ) :
    opN1Coeff M t a b (-n) = star (opN1Coeff M t a b n) := by
  rw [opN1Coeff_def, opN1Coeff_def]
  by_cases hn : inMode M n
  · have hnn : inMode M (-n) := (inMode_neg M n).2 hn
    simp only [hn, hnn, ↓reduceIte]
    refine mul_tsum_conj_eq (Equiv.neg ℤ) (by simp) fun n₁ ↦ ?_
    simp only [Equiv.neg_apply]
    have hsub : -n - -n₁ = -(n - n₁) := by ring
    rw [hsub, modulation_neg, oscPhase_neg_freq, ha n₁, hb (n - n₁)]
    simp only [star_mul', mul_left_comm, mul_comm]
  · have hnn : ¬ inMode M (-n) := fun h ↦ hn ((inMode_neg M n).1 h)
    simp [hn, hnn]

theorem opN11Coeff_neg (K : ℝ) (M : Option ℕ) (t : ℝ) {a b : ℤ → ℂ}
    (ha : ∀ k, a (-k) = star (a k)) (hb : ∀ k, b (-k) = star (b k)) (n : ℤ) :
    opN11Coeff K M t a b (-n) = star (opN11Coeff K M t a b n) := by
  rw [opN11Coeff_def, opN11Coeff_def]
  refine mul_tsum_conj_eq (Equiv.neg ℤ) (by simp) fun n₁ ↦ ?_
  simp only [Equiv.neg_apply]
  have hsub : -n - -n₁ = -(n - n₁) := by ring
  rw [hsub]
  refine ite_zero_star memA1_neg fun _ ↦ ?_
  rw [modulation_neg, oscPhase_neg_freq, ha n₁, hb (n - n₁)]
  simp only [star_mul', mul_left_comm, mul_comm]

theorem opN12Coeff_neg (K : ℝ) (M : Option ℕ) (t : ℝ) {a b : ℤ → ℂ}
    (ha : ∀ k, a (-k) = star (a k)) (hb : ∀ k, b (-k) = star (b k)) (n : ℤ) :
    opN12Coeff K M t a b (-n) = star (opN12Coeff K M t a b n) := by
  rw [opN12Coeff_def, opN12Coeff_def]
  refine mul_tsum_conj_eq (Equiv.neg ℤ) (by simp) fun n₁ ↦ ?_
  simp only [Equiv.neg_apply]
  have hsub : -n - -n₁ = -(n - n₁) := by ring
  rw [hsub]
  refine ite_zero_star memA1c_neg fun _ ↦ ?_
  rw [modulation_neg, oscPhase_neg_freq, ha n₁, hb (n - n₁)]
  simp only [star_mul', mul_left_comm, mul_comm]

theorem opB2Coeff_neg (K : ℝ) (M : Option ℕ) (t : ℝ) {a b : ℤ → ℂ}
    (ha : ∀ k, a (-k) = star (a k)) (hb : ∀ k, b (-k) = star (b k)) (n : ℤ) :
    opB2Coeff K M t a b (-n) = star (opB2Coeff K M t a b n) := by
  rw [opB2Coeff_def, opB2Coeff_def]
  refine tsum_conj_eq (Equiv.neg ℤ) fun n₁ ↦ ?_
  simp only [Equiv.neg_apply]
  have hsub : -n - -n₁ = -(n - n₁) := by ring
  rw [hsub]
  refine ite_zero_star memA1c_neg fun _ ↦ ?_
  rw [modulation_neg, oscPhase_neg_freq, ha n₁, hb (n - n₁)]
  simp only [Complex.star_def, map_mul, map_div₀, map_intCast, map_ofNat, Int.cast_neg, neg_mul,
    mul_neg, neg_neg]

theorem opN2Coeff_neg (K : ℝ) (M : Option ℕ) (t : ℝ) {a b c : ℤ → ℂ}
    (ha : ∀ k, a (-k) = star (a k)) (hb : ∀ k, b (-k) = star (b k))
    (hc : ∀ k, c (-k) = star (c k)) (n : ℤ) :
    opN2Coeff K M t a b c (-n) = star (opN2Coeff K M t a b c n) := by
  rw [opN2Coeff_def, opN2Coeff_def]
  refine mul_tsum_neg_conj_eq negPairEquiv (by simp; ring) fun p ↦ ?_
  simp only [negPairEquiv, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.neg_apply]
  have h1 : -n - -p.1 - -p.2 = -(n - p.1 - p.2) := by ring
  have h2 : -3 * (-p.1 + -p.2) * (-n - -p.1) * (-n - -p.2) =
      -(-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) := by ring
  rw [h1]
  refine neg_ite_zero_star memN2_neg fun _ ↦ ?_
  rw [h2, oscPhase_neg_freq, ha p.1, hb p.2, hc (n - p.1 - p.2)]
  simp only [Complex.star_def, map_mul, map_div₀, map_intCast, Int.cast_neg, div_neg, neg_mul,
    neg_neg]

theorem opN21Coeff_neg (K : ℝ) (M : Option ℕ) (t : ℝ) {a b c : ℤ → ℂ}
    (ha : ∀ k, a (-k) = star (a k)) (hb : ∀ k, b (-k) = star (b k))
    (hc : ∀ k, c (-k) = star (c k)) (n : ℤ) :
    opN21Coeff K M t a b c (-n) = star (opN21Coeff K M t a b c n) := by
  rw [opN21Coeff_def, opN21Coeff_def]
  refine mul_tsum_neg_conj_eq negPairEquiv (by simp; ring) fun p ↦ ?_
  simp only [negPairEquiv, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.neg_apply]
  have h1 : -n - -p.1 - -p.2 = -(n - p.1 - p.2) := by ring
  have h2 : -3 * (-p.1 + -p.2) * (-n - -p.1) * (-n - -p.2) =
      -(-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) := by ring
  rw [h1]
  refine neg_ite_zero_star memA2_neg fun _ ↦ ?_
  rw [h2, oscPhase_neg_freq, ha p.1, hb p.2, hc (n - p.1 - p.2)]
  simp only [Complex.star_def, map_mul, map_div₀, map_intCast, Int.cast_neg, div_neg, neg_mul,
    neg_neg]

theorem opN22Coeff_neg (K : ℝ) (M : Option ℕ) (t : ℝ) {a b c : ℤ → ℂ}
    (ha : ∀ k, a (-k) = star (a k)) (hb : ∀ k, b (-k) = star (b k))
    (hc : ∀ k, c (-k) = star (c k)) (n : ℤ) :
    opN22Coeff K M t a b c (-n) = star (opN22Coeff K M t a b c n) := by
  rw [opN22Coeff_def, opN22Coeff_def]
  refine mul_tsum_neg_conj_eq negPairEquiv (by simp; ring) fun p ↦ ?_
  simp only [negPairEquiv, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.neg_apply]
  have h1 : -n - -p.1 - -p.2 = -(n - p.1 - p.2) := by ring
  have h2 : -3 * (-p.1 + -p.2) * (-n - -p.1) * (-n - -p.2) =
      -(-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) := by ring
  rw [h1]
  refine neg_ite_zero_star memA2c_neg fun _ ↦ ?_
  rw [h2, oscPhase_neg_freq, ha p.1, hb p.2, hc (n - p.1 - p.2)]
  simp only [Complex.star_def, map_mul, map_div₀, map_intCast, Int.cast_neg, div_neg, neg_mul,
    neg_neg]

theorem opB3Coeff_neg (K : ℝ) (M : Option ℕ) (t : ℝ) {a b c : ℤ → ℂ}
    (ha : ∀ k, a (-k) = star (a k)) (hb : ∀ k, b (-k) = star (b k))
    (hc : ∀ k, c (-k) = star (c k)) (n : ℤ) :
    opB3Coeff K M t a b c (-n) = star (opB3Coeff K M t a b c n) := by
  rw [opB3Coeff_def, opB3Coeff_def]
  refine mul_tsum_conj_eq negPairEquiv (by simp) fun p ↦ ?_
  simp only [negPairEquiv, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.neg_apply]
  have h1 : -n - -p.1 - -p.2 = -(n - p.1 - p.2) := by ring
  have h2 : -3 * (-p.1 + -p.2) * (-n - -p.1) * (-n - -p.2) =
      -(-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) := by ring
  have h3 : -p.1 + -p.2 = -(p.1 + p.2) := by ring
  have h4 : -n - -p.1 = -(n - p.1) := by ring
  have h5 : -n - -p.2 = -(n - p.2) := by ring
  rw [h1]
  refine ite_zero_star memA2c_neg fun _ ↦ ?_
  rw [h2, h3, h4, h5, oscPhase_neg_freq, ha p.1, hb p.2, hc (n - p.1 - p.2)]
  simp only [Complex.star_def, map_mul, map_div₀, map_intCast, Int.cast_neg, neg_mul, mul_neg,
    neg_neg]

theorem opN31Coeff_neg (K : ℝ) (M : Option ℕ) (t : ℝ) {a₁ a₂ a₃ a₄ : ℤ → ℂ}
    (ha₁ : ∀ k, a₁ (-k) = star (a₁ k)) (ha₂ : ∀ k, a₂ (-k) = star (a₂ k))
    (ha₃ : ∀ k, a₃ (-k) = star (a₃ k)) (ha₄ : ∀ k, a₄ (-k) = star (a₄ k)) (n : ℤ) :
    opN31Coeff K M t a₁ a₂ a₃ a₄ (-n) = star (opN31Coeff K M t a₁ a₂ a₃ a₄ n) := by
  rw [opN31Coeff_def, opN31Coeff_def]
  refine mul_tsum_neg_conj_eq negTripleEquiv (by simp; ring) fun p ↦ ?_
  simp only [negTripleEquiv, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.neg_apply]
  have h1 : -n - -p.1 - -p.2.1 - -p.2.2 = -(n - p.1 - p.2.1 - p.2.2) := by ring
  have h2 : -p.1 + -p.2.1 = -(p.1 + p.2.1) := by ring
  have h3 : -p.1 + -p.2.1 + -p.2.2 = -(p.1 + p.2.1 + p.2.2) := by ring
  have h4 : -n - -p.1 - -p.2.1 = -(n - p.1 - p.2.1) := by ring
  have h5 : -n - -p.2.2 = -(n - p.2.2) := by ring
  have hph : -3 * ((-p.1 + -p.2.1 + -p.2.2) * (-n - -p.1 - -p.2.1) * (-n - -p.2.2) +
      (-p.1 + -p.2.1) * -p.1 * -p.2.1) =
      -(-3 * ((p.1 + p.2.1 + p.2.2) * (n - p.1 - p.2.1) * (n - p.2.2) +
        (p.1 + p.2.1) * p.1 * p.2.1)) := by ring
  rw [h1]
  refine neg_ite_zero_star memA31_neg fun _ ↦ ?_
  rw [hph, h3, h2, h4, h5, oscPhase_neg_freq, ha₁ p.1, ha₂ p.2.1, ha₃ p.2.2,
    ha₄ (n - p.1 - p.2.1 - p.2.2)]
  simp only [Complex.star_def, map_mul, map_div₀, map_intCast, Int.cast_neg, neg_mul, mul_neg,
    neg_neg]
  ring

theorem opN32Coeff_neg (K : ℝ) (M : Option ℕ) (t : ℝ) {a₁ a₂ a₃ a₄ : ℤ → ℂ}
    (ha₁ : ∀ k, a₁ (-k) = star (a₁ k)) (ha₂ : ∀ k, a₂ (-k) = star (a₂ k))
    (ha₃ : ∀ k, a₃ (-k) = star (a₃ k)) (ha₄ : ∀ k, a₄ (-k) = star (a₄ k)) (n : ℤ) :
    opN32Coeff K M t a₁ a₂ a₃ a₄ (-n) = star (opN32Coeff K M t a₁ a₂ a₃ a₄ n) := by
  rw [opN32Coeff_def, opN32Coeff_def]
  refine mul_tsum_neg_conj_eq negTripleEquiv (by simp; ring) fun p ↦ ?_
  simp only [negTripleEquiv, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.neg_apply]
  have h1 : -n - -p.1 - -p.2.1 - -p.2.2 = -(n - p.1 - p.2.1 - p.2.2) := by ring
  have h2 : -p.1 + -p.2.1 = -(p.1 + p.2.1) := by ring
  have h3 : -n - -p.1 = -(n - p.1) := by ring
  have h4 : -n - -p.2.1 = -(n - p.2.1) := by ring
  have hph : -3 * ((-p.1 + -p.2.1) * (-n - -p.1) * (-n - -p.2.1) +
      (-n - -p.1 - -p.2.1) * -p.2.2 * -(n - p.1 - p.2.1 - p.2.2)) =
      -(-3 * ((p.1 + p.2.1) * (n - p.1) * (n - p.2.1) +
        (n - p.1 - p.2.1) * p.2.2 * (n - p.1 - p.2.1 - p.2.2))) := by ring
  rw [h1]
  refine neg_ite_zero_star memA32_neg fun _ ↦ ?_
  rw [hph, h2, h3, h4, oscPhase_neg_freq, ha₁ p.1, ha₂ p.2.1, ha₃ p.2.2,
    ha₄ (n - p.1 - p.2.1 - p.2.2)]
  simp only [Complex.star_def, map_mul, map_div₀, map_intCast, Int.cast_neg, neg_mul, mul_neg,
    div_neg, neg_neg]

theorem opQ2Coeff_neg {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n : ℤ) :
    opQ2Coeff K M t Φ (-n) = star (opQ2Coeff K M t Φ n) := by
  rw [opQ2Coeff_def, opQ2Coeff_def]
  refine mul_tsum_conj_eq (Equiv.neg ℤ) (by simp) fun n₁ ↦ ?_
  simp only [Equiv.neg_apply]
  have hsub : -n - -n₁ = -(n - n₁) := by ring
  have hph : -((-n) ^ 3) = -(-(n ^ 3)) := by ring
  rw [hsub]
  refine ite_zero_star memA1c_neg fun _ ↦ ?_
  rw [hph, oscPhase_neg_freq, ← phiPhiStar_conj Φ n₁ (n - n₁)]
  simp only [Complex.star_def, map_mul, map_div₀, map_intCast, Int.cast_neg, neg_mul, mul_neg,
    neg_neg]

theorem opQ31Coeff_neg {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ) {a : ℤ → ℂ}
    (ha : ∀ k, a (-k) = star (a k)) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n : ℤ) :
    opQ31Coeff K M t a Φ (-n) = star (opQ31Coeff K M t a Φ n) := by
  rw [opQ31Coeff_def, opQ31Coeff_def]
  refine mul_tsum_conj_eq negPairEquiv (by simp) fun p ↦ ?_
  simp only [negPairEquiv, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.neg_apply]
  have h1 : -n - -p.1 - -p.2 = -(n - p.1 - p.2) := by ring
  have h2 : -p.1 + -p.2 = -(p.1 + p.2) := by ring
  have h3 : -n - -p.1 = -(n - p.1) := by ring
  have h4 : -n - -p.2 = -(n - p.2) := by ring
  have hph : -(3 * (-p.1 + -p.2) * (-n - -p.1) * (-n - -p.2) + (-p.1) ^ 3 +
      (-(n - p.1 - p.2)) ^ 3) =
      -(-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + (n - p.1 - p.2) ^ 3)) := by ring
  rw [h1]
  refine ite_zero_star memA2c_neg fun _ ↦ ?_
  rw [hph, h2, h3, h4, oscPhase_neg_freq, ← phiPhiStar_conj Φ p.1 (n - p.1 - p.2), ha p.2]
  simp only [Complex.star_def, map_mul, map_div₀, map_intCast, Int.cast_neg, neg_mul, mul_neg,
    neg_neg]

theorem opQ32Coeff_neg {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ) {a : ℤ → ℂ}
    (ha : ∀ k, a (-k) = star (a k)) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n : ℤ) :
    opQ32Coeff K M t a Φ (-n) = star (opQ32Coeff K M t a Φ n) := by
  rw [opQ32Coeff_def, opQ32Coeff_def]
  refine mul_tsum_conj_eq negPairEquiv (by simp) fun p ↦ ?_
  simp only [negPairEquiv, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.neg_apply]
  have h1 : -n - -p.1 - -p.2 = -(n - p.1 - p.2) := by ring
  have h2 : -p.1 + -p.2 = -(p.1 + p.2) := by ring
  have h3 : -n - -p.1 = -(n - p.1) := by ring
  have h4 : -n - -p.2 = -(n - p.2) := by ring
  have hph : -(3 * (-p.1 + -p.2) * (-n - -p.1) * (-n - -p.2) + (-p.1) ^ 3 + (-p.2) ^ 3) =
      -(-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + p.2 ^ 3)) := by ring
  rw [h1]
  refine ite_zero_star memA2c_neg fun _ ↦ ?_
  rw [hph, h2, h3, h4, oscPhase_neg_freq, ← phiPhiStar_conj Φ p.1 p.2, ha (n - p.1 - p.2)]
  simp only [Complex.star_def, map_mul, map_div₀, map_intCast, Int.cast_neg, neg_mul, mul_neg,
    neg_neg]

theorem opGamma2Coeff_neg (K : ℝ) (M : Option ℕ) (t : ℝ) {a b : ℤ → ℂ}
    (ha : ∀ k, a (-k) = star (a k)) (hb : ∀ k, b (-k) = star (b k)) (n : ℤ) :
    opGamma2Coeff K M t a b (-n) = star (opGamma2Coeff K M t a b n) := by
  rw [opGamma2Coeff_def, opGamma2Coeff_def]
  refine mul_tsum_conj_eq (Equiv.neg ℤ) (by simp) fun n₁ ↦ ?_
  simp only [Equiv.neg_apply]
  have hsub : -n - -n₁ = -(n - n₁) := by ring
  rw [hsub]
  refine ite_zero_star memA1c_neg fun _ ↦ ?_
  have hph : modulation (-n) (-n₁) (-(n - n₁)) - (-(n - n₁)) ^ 3 =
      -(modulation n n₁ (n - n₁) - (n - n₁) ^ 3) := by
    rw [modulation_neg]; ring
  rw [hph, oscPhase_neg_freq, ha n₁, hb (n - n₁)]
  simp only [Complex.star_def, map_mul, map_div₀, map_intCast, Int.cast_neg, neg_mul, mul_neg,
    neg_neg]

theorem opGamma31Coeff_neg (K : ℝ) (M : Option ℕ) (t : ℝ) {a c b : ℤ → ℂ}
    (ha : ∀ k, a (-k) = star (a k)) (hc : ∀ k, c (-k) = star (c k))
    (hb : ∀ k, b (-k) = star (b k)) (n : ℤ) :
    opGamma31Coeff K M t a c b (-n) = star (opGamma31Coeff K M t a c b n) := by
  rw [opGamma31Coeff_def, opGamma31Coeff_def]
  refine mul_tsum_conj_eq negPairEquiv (by simp) fun p ↦ ?_
  simp only [negPairEquiv, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.neg_apply]
  have h1 : -n - -p.1 - -p.2 = -(n - p.1 - p.2) := by ring
  have h2 : -p.1 + -p.2 = -(p.1 + p.2) := by ring
  have h3 : -n - -p.1 = -(n - p.1) := by ring
  have h4 : -n - -p.2 = -(n - p.2) := by ring
  have hph : -(3 * (-p.1 + -p.2) * (-n - -p.1) * (-n - -p.2) + (-p.2) ^ 3) =
      -(-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.2 ^ 3)) := by ring
  rw [h1]
  refine ite_zero_star memA2c_neg fun _ ↦ ?_
  rw [hph, h2, h3, h4, oscPhase_neg_freq, ha p.1, hc (n - p.1 - p.2), hb p.2]
  simp only [Complex.star_def, map_mul, map_div₀, map_intCast, Int.cast_neg, neg_mul, mul_neg,
    neg_neg]

theorem opGamma32Coeff_neg (K : ℝ) (M : Option ℕ) (t : ℝ) {a c b : ℤ → ℂ}
    (ha : ∀ k, a (-k) = star (a k)) (hc : ∀ k, c (-k) = star (c k))
    (hb : ∀ k, b (-k) = star (b k)) (n : ℤ) :
    opGamma32Coeff K M t a c b (-n) = star (opGamma32Coeff K M t a c b n) := by
  rw [opGamma32Coeff_def, opGamma32Coeff_def]
  refine mul_tsum_conj_eq negPairEquiv (by simp) fun p ↦ ?_
  simp only [negPairEquiv, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.neg_apply]
  have h1 : -n - -p.1 - -p.2 = -(n - p.1 - p.2) := by ring
  have h2 : -p.1 + -p.2 = -(p.1 + p.2) := by ring
  have h3 : -n - -p.1 = -(n - p.1) := by ring
  have h4 : -n - -p.2 = -(n - p.2) := by ring
  have hph : -(3 * (-p.1 + -p.2) * (-n - -p.1) * (-n - -p.2) + (-(n - p.1 - p.2)) ^ 3) =
      -(-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + (n - p.1 - p.2) ^ 3)) := by ring
  rw [h1]
  refine ite_zero_star memA2c_neg fun _ ↦ ?_
  rw [hph, h2, h3, h4, oscPhase_neg_freq, ha p.1, hc p.2, hb (n - p.1 - p.2)]
  simp only [Complex.star_def, map_mul, map_div₀, map_intCast, Int.cast_neg, neg_mul, mul_neg,
    neg_neg]

/-! ### Modewise Summability and Operator Splittings -/

private theorem summable_norm_conv {a b : ℤ → ℂ}
    (ha : Summable (fun k ↦ ‖a k‖ ^ 2)) (hb : Summable (fun k ↦ ‖b k‖ ^ 2)) (n : ℤ) :
    Summable (fun n₁ : ℤ ↦ ‖a n₁‖ * ‖b (n - n₁)‖) :=
  (cauchy_schwarz_tsum_sq (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) ha
    ((Equiv.subLeft n).summable_iff.2 hb)).1

theorem summable_opN1Coeff_terms (t : ℝ) {a b : ℤ → ℂ}
    (ha : Summable (fun k ↦ ‖a k‖ ^ 2)) (hb : Summable (fun k ↦ ‖b k‖ ^ 2)) (n : ℤ) :
    Summable (fun n₁ : ℤ ↦ oscPhase t (modulation n n₁ (n - n₁)) * a n₁ * b (n - n₁)) := by
  refine Summable.of_norm ((summable_norm_conv ha hb n).congr fun n₁ ↦ ?_)
  rw [norm_mul, norm_mul, norm_oscPhase, one_mul]

theorem opN1Coeff_eq_add (K : ℝ) (M : Option ℕ) (t : ℝ) {a b : ℤ → ℂ}
    (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha : Summable (fun k ↦ ‖a k‖ ^ 2)) (hb : Summable (fun k ↦ ‖b k‖ ^ 2)) (n : ℤ) :
    opN1Coeff M t a b n = opN11Coeff K M t a b n + opN12Coeff K M t a b n := by
  by_cases hn : inMode M n
  · simp only [opN1Coeff_def, hn, ↓reduceIte, opN11Coeff_def, opN12Coeff_def, ← mul_add]
    congr 1
    have hsum := summable_opN1Coeff_terms t ha hb n
    have hsum1 : Summable (fun n₁ : ℤ ↦ if memA1 K M n n₁ (n - n₁) then
        oscPhase t (modulation n n₁ (n - n₁)) * a n₁ * b (n - n₁) else 0) :=
      Summable.of_norm_bounded hsum.norm fun n₁ ↦ by
        split_ifs
        · exact le_rfl
        · simp only [norm_zero]; exact norm_nonneg _
    have hsum2 : Summable (fun n₁ : ℤ ↦ if memA1c K M n n₁ (n - n₁) then
        oscPhase t (modulation n n₁ (n - n₁)) * a n₁ * b (n - n₁) else 0) :=
      Summable.of_norm_bounded hsum.norm fun n₁ ↦ by
        split_ifs
        · exact le_rfl
        · simp only [norm_zero]; exact norm_nonneg _
    rw [← hsum1.tsum_add hsum2]
    refine tsum_congr fun n₁ ↦ ?_
    by_cases h1 : n₁ = 0
    · have hna : ¬ memA1 K M n n₁ (n - n₁) := fun h ↦ ((memA1_iff _ _ _ _ _).1 h).1 h1
      have hnc : ¬ memA1c K M n n₁ (n - n₁) := fun h ↦ ((memA1c_iff _ _ _ _ _).1 h).1 h1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hna, ite_eq_right_iff.mpr fun h ↦ absurd h hnc,
        h1, ha0, mul_zero, zero_mul, add_zero]
    · by_cases h2 : n - n₁ = 0
      · have hna : ¬ memA1 K M n n₁ (n - n₁) := fun h ↦ ((memA1_iff _ _ _ _ _).1 h).2.1 h2
        have hnc : ¬ memA1c K M n n₁ (n - n₁) := fun h ↦ ((memA1c_iff _ _ _ _ _).1 h).2.1 h2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hna, ite_eq_right_iff.mpr fun h ↦ absurd h hnc,
          h2, hb0, mul_zero, add_zero]
      · by_cases hmod : |(modulation n n₁ (n - n₁) : ℝ)| ≤ K
        · have ha' : memA1 K M n n₁ (n - n₁) :=
            (memA1_iff _ _ _ _ _).2 ⟨h1, h2, by omega, hmod, hn⟩
          have hc' : ¬ memA1c K M n n₁ (n - n₁) :=
            fun h ↦ not_lt.2 hmod ((memA1c_iff _ _ _ _ _).1 h).2.2.2.1
          simp [ha', hc']
        · have hc' : memA1c K M n n₁ (n - n₁) :=
            (memA1c_iff _ _ _ _ _).2 ⟨h1, h2, by omega, lt_of_not_ge hmod, hn⟩
          have ha' : ¬ memA1 K M n n₁ (n - n₁) :=
            fun h ↦ hmod ((memA1_iff _ _ _ _ _).1 h).2.2.2.1
          simp [ha', hc']
  · rw [opN1Coeff_eq_zero_of_not_inMode hn, opN11Coeff_eq_zero_of_not_inMode K hn,
      opN12Coeff_eq_zero_of_not_inMode K hn, add_zero]

private theorem summable_inv_abs_mul_norm_l1 {c : ℤ → ℂ} (hc : Summable (fun k ↦ ‖c k‖ ^ 2)) :
    Summable (fun k : ℤ ↦ (if k = 0 then (0 : ℝ) else |(k : ℝ)|⁻¹) * ‖c k‖) := by
  have hinv2 : Summable (fun k : ℤ ↦ (if k = 0 then (0 : ℝ) else |(k : ℝ)|⁻¹) ^ 2) := by
    refine (summable_abs_rpow_neg (by norm_num : (1 : ℝ) < 2)).congr fun k ↦ ?_
    split_ifs
    · simp
    · rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg _),
        Real.rpow_natCast, inv_pow]
  exact (cauchy_schwarz_tsum_sq (fun k ↦ by split_ifs <;> positivity)
    (fun _ ↦ norm_nonneg _) hinv2 hc).1

private theorem summable_prod_inv_abs_l2_l2_l2 {a b c : ℤ → ℂ}
    (ha : Summable (fun k ↦ ‖a k‖ ^ 2)) (hb : Summable (fun k ↦ ‖b k‖ ^ 2))
    (hc : Summable (fun k ↦ ‖c k‖ ^ 2)) (n : ℤ) :
    Summable (fun p : ℤ × ℤ ↦
      (if n - p.1 - p.2 = 0 then (0 : ℝ) else |(n - p.1 - p.2 : ℝ)|⁻¹) *
        ‖a p.1‖ * ‖b p.2‖ * ‖c (n - p.1 - p.2)‖) := by
  let d : ℤ → ℝ := fun k ↦ (if k = 0 then (0 : ℝ) else |(k : ℝ)|⁻¹) * ‖c k‖
  have hd_nn : ∀ k, 0 ≤ d k := fun k ↦ mul_nonneg (by split_ifs <;> positivity) (norm_nonneg _)
  have hd_sum : Summable d := summable_inv_abs_mul_norm_l1 hc
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (n - p.1 - p.2, p.1)
      invFun := fun q ↦ (q.2, n - q.1 - q.2)
      left_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext rfl (by ring)
      right_inv := fun ⟨k, p₁⟩ ↦ Prod.ext (by ring) rfl }
  let g : ℤ × ℤ → ℝ := fun q ↦ d q.1 * (‖a q.2‖ * ‖b (n - q.1 - q.2)‖)
  have hg_nn : 0 ≤ g := fun q ↦ mul_nonneg (hd_nn q.1) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  set Cab : ℝ := Real.sqrt ((∑' k : ℤ, ‖a k‖ ^ 2) * (∑' k : ℤ, ‖b k‖ ^ 2))
  have hg_sum : Summable g := by
    rw [summable_prod_of_nonneg hg_nn]
    refine ⟨fun k ↦ (summable_norm_conv ha hb (n - k)).congr (fun p₁ ↦ ?_) |>.mul_left (d k),
      (hd_sum.mul_right Cab).of_nonneg_of_le (fun k ↦ tsum_nonneg fun p₁ ↦ hg_nn (k, p₁))
        fun k ↦ ?_⟩
    · simp only [sub_sub]
    · change ∑' p₁ : ℤ, d k * (‖a p₁‖ * ‖b (n - k - p₁)‖) ≤ d k * Cab
      rw [tsum_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (hd_nn k)
      have hcs := cauchy_schwarz_tsum_sq (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) ha
        ((Equiv.subLeft (n - k)).summable_iff.2 hb)
      simp only [Equiv.subLeft_apply] at hcs
      have heq : (∑' i : ℤ, ‖b (n - k - i)‖ ^ 2) = ∑' m : ℤ, ‖b m‖ ^ 2 :=
        (Equiv.subLeft (n - k)).tsum_eq (fun m ↦ ‖b m‖ ^ 2)
      rw [heq] at hcs
      exact Real.le_sqrt_of_sq_le hcs.2
  refine (e.summable_iff.2 hg_sum).congr fun p ↦ ?_
  simp only [Function.comp_apply, e, g, d, Equiv.coe_fn_mk]
  rw [show n - (n - p.1 - p.2) - p.1 = p.2 by ring]
  push_cast
  ring

theorem summable_opN2Coeff_terms (K : ℝ) (M : Option ℕ) (t : ℝ) {a b c : ℤ → ℂ}
    (ha : Summable (fun k ↦ ‖a k‖ ^ 2)) (hb : Summable (fun k ↦ ‖b k‖ ^ 2))
    (hc : Summable (fun k ↦ ‖c k‖ ^ 2)) (n : ℤ) :
    Summable (fun p : ℤ × ℤ ↦ if memN2 K M n p.1 p.2 (n - p.1 - p.2) then
      oscPhase t (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) / ((n - p.1 - p.2 : ℤ) : ℂ) *
        a p.1 * b p.2 * c (n - p.1 - p.2) else 0) := by
  refine Summable.of_norm_bounded (summable_prod_inv_abs_l2_l2_l2 ha hb hc n) fun p ↦ ?_
  by_cases hmem : memN2 K M n p.1 p.2 (n - p.1 - p.2)
  · have h3 : n - p.1 - p.2 ≠ 0 := ((memN2_iff _ _ _ _ _ _).1 hmem).2.2.1
    simp only [hmem, ↓reduceIte, h3, norm_mul, norm_div, norm_oscPhase, one_div,
      Complex.norm_intCast]
    push_cast; exact le_rfl
  · simp only [hmem, ↓reduceIte, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by split_ifs <;> positivity) (norm_nonneg _))
      (norm_nonneg _)) (norm_nonneg _)

theorem opN2Coeff_eq_add (K : ℝ) (M : Option ℕ) (t : ℝ) {a b c : ℤ → ℂ}
    (ha : Summable (fun k ↦ ‖a k‖ ^ 2)) (hb : Summable (fun k ↦ ‖b k‖ ^ 2))
    (hc : Summable (fun k ↦ ‖c k‖ ^ 2)) (n : ℤ) :
    opN2Coeff K M t a b c n = opN21Coeff K M t a b c n + opN22Coeff K M t a b c n := by
  rw [opN2Coeff_def, opN21Coeff_def, opN22Coeff_def, ← mul_add]
  congr 1
  have hdom := summable_prod_inv_abs_l2_l2_l2 ha hb hc n
  have hsum1 : Summable (fun p : ℤ × ℤ ↦ if memA2 K M n p.1 p.2 (n - p.1 - p.2) then
      oscPhase t (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) / ((n - p.1 - p.2 : ℤ) : ℂ) *
        a p.1 * b p.2 * c (n - p.1 - p.2) else 0) := by
    refine Summable.of_norm_bounded hdom fun p ↦ ?_
    by_cases hmem : memA2 K M n p.1 p.2 (n - p.1 - p.2)
    · have h3 : n - p.1 - p.2 ≠ 0 := ((memA2_iff _ _ _ _ _ _).1 hmem).2.2.1
      simp only [hmem, ↓reduceIte, h3, norm_mul, norm_div, norm_oscPhase, one_div,
        Complex.norm_intCast]
      push_cast; exact le_rfl
    · simp only [hmem, ↓reduceIte, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by split_ifs <;> positivity) (norm_nonneg _))
        (norm_nonneg _)) (norm_nonneg _)
  have hsum2 : Summable (fun p : ℤ × ℤ ↦ if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
      oscPhase t (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) / ((n - p.1 - p.2 : ℤ) : ℂ) *
        a p.1 * b p.2 * c (n - p.1 - p.2) else 0) := by
    refine Summable.of_norm_bounded hdom fun p ↦ ?_
    by_cases hmem : memA2c K M n p.1 p.2 (n - p.1 - p.2)
    · have h3 : n - p.1 - p.2 ≠ 0 := ((memA2c_iff _ _ _ _ _ _).1 hmem).2.2.1
      simp only [hmem, ↓reduceIte, h3, norm_mul, norm_div, norm_oscPhase, one_div,
        Complex.norm_intCast]
      push_cast; exact le_rfl
    · simp only [hmem, ↓reduceIte, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by split_ifs <;> positivity) (norm_nonneg _))
        (norm_nonneg _)) (norm_nonneg _)
  rw [← hsum1.tsum_add hsum2]
  refine tsum_congr fun p ↦ ?_
  by_cases hmem : memN2 K M n p.1 p.2 (n - p.1 - p.2)
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (memN2_iff _ _ _ _ _ _).1 hmem
    by_cases hle : (3 : ℝ) * |(((p.1 + p.2) * (p.2 + (n - p.1 - p.2)) *
        (p.1 + (n - p.1 - p.2)) : ℤ) : ℝ)| ≤ K
    · have ha2 : memA2 K M n p.1 p.2 (n - p.1 - p.2) :=
        (memA2_iff _ _ _ _ _ _).2 ⟨h1, h2, h3, h4, h5, hle, h6, h7⟩
      have ha2c : ¬ memA2c K M n p.1 p.2 (n - p.1 - p.2) :=
        fun h ↦ not_lt.2 hle ((memA2c_iff _ _ _ _ _ _).1 h).2.2.2.2.2.1
      simp [hmem, ha2, ha2c]
    · have ha2c : memA2c K M n p.1 p.2 (n - p.1 - p.2) :=
        (memA2c_iff _ _ _ _ _ _).2 ⟨h1, h2, h3, h4, h5, lt_of_not_ge hle, h6, h7⟩
      have ha2 : ¬ memA2 K M n p.1 p.2 (n - p.1 - p.2) :=
        fun h ↦ hle ((memA2_iff _ _ _ _ _ _).1 h).2.2.2.2.2.1
      simp [hmem, ha2, ha2c]
  · have ha2 : ¬ memA2 K M n p.1 p.2 (n - p.1 - p.2) := fun h ↦ by
      obtain ⟨h1, h2, h3, h4, h5, _, h6, h7⟩ := (memA2_iff _ _ _ _ _ _).1 h
      exact hmem ((memN2_iff _ _ _ _ _ _).2 ⟨h1, h2, h3, h4, h5, h6, h7⟩)
    have ha2c : ¬ memA2c K M n p.1 p.2 (n - p.1 - p.2) := fun h ↦ by
      obtain ⟨h1, h2, h3, h4, h5, _, h6, h7⟩ := (memA2c_iff _ _ _ _ _ _).1 h
      exact hmem ((memN2_iff _ _ _ _ _ _).2 ⟨h1, h2, h3, h4, h5, h6, h7⟩)
    simp [hmem, ha2, ha2c]

/-! ### Reusable $\ell^2_s$, Denominator, and Majorant Helpers -/

private theorem summable_weighted_sq_norm (s : ℝ) {a : ℤ → ℂ}
    (ha : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2)) :
    Summable (fun n : ℤ ↦ (TauCeti.CircleSobolev.weight s n * ‖a n‖) ^ 2) ∧
      (∑' n : ℤ, (TauCeti.CircleSobolev.weight s n * ‖a n‖) ^ 2) = l2sNorm s a ^ 2 := by
  have heq : ∀ n : ℤ, (TauCeti.CircleSobolev.weight s n * ‖a n‖) ^ 2 =
      TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2 := fun n ↦ by
    rw [mul_pow, sq (TauCeti.CircleSobolev.weight s n), ← TauCeti.CircleSobolev.weight_add,
      ← two_mul]
  refine ⟨ha.congr fun n ↦ (heq n).symm, ?_⟩
  rw [l2sNorm_sq]
  exact tsum_congr heq

theorem weight_tsum_pos {r : ℝ} (hr : r < -1) :
    0 < ∑' k : ℤ, TauCeti.CircleSobolev.weight r k := by
  have hsum := TauCeti.CircleSobolev.summable_weight hr
  exact lt_of_lt_of_le (TauCeti.CircleSobolev.weight_pos r 0)
    (hsum.le_tsum 0 fun k _ ↦ TauCeti.CircleSobolev.weight_nonneg r k)

theorem l2s_of_pointwise_sq_bound {s C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    {F : ℤ → ℂ} {G : ℤ → ℝ}
    (hF_le : ∀ n : ℤ, TauCeti.CircleSobolev.weight s n * ‖F n‖ ≤ C * G n)
    (hG_sum : Summable (fun n : ℤ ↦ G n ^ 2))
    (hG_tsum : (∑' n : ℤ, G n ^ 2) ≤ D ^ 2) :
    Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖F n‖ ^ 2) ∧
      l2sNorm s F ≤ C * D := by
  have hpt : ∀ n : ℤ,
      TauCeti.CircleSobolev.weight (2 * s) n * ‖F n‖ ^ 2 ≤ C ^ 2 * G n ^ 2 := fun n ↦ by
    rw [two_mul, TauCeti.CircleSobolev.weight_add, ← sq, ← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀
      (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)) (hF_le n) 2
  have hsum : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖F n‖ ^ 2) :=
    (hG_sum.mul_left (C ^ 2)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (sq_nonneg _)) hpt
  refine ⟨hsum, l2sNorm_le_of_tsum_sq_le (mul_nonneg hC hD) ?_⟩
  calc ∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n * ‖F n‖ ^ 2
      ≤ ∑' n : ℤ, C ^ 2 * G n ^ 2 := hsum.tsum_le_tsum hpt (hG_sum.mul_left (C ^ 2))
    _ = C ^ 2 * ∑' n : ℤ, G n ^ 2 := tsum_mul_left
    _ ≤ C ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_left hG_tsum (sq_nonneg C)
    _ = (C * D) ^ 2 := by ring

theorem l2s_of_majorant_sq_bound {s C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    {F : ℤ → ℂ} {G : ℤ → ℝ}
    (hF_le : ∀ n : ℤ, ‖F n‖ ≤ C * G n)
    (hG_sum : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * G n ^ 2))
    (hG_tsum : (∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n * G n ^ 2) ≤ D ^ 2) :
    Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖F n‖ ^ 2) ∧
      l2sNorm s F ≤ C * D := by
  have hpt : ∀ n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n * ‖F n‖ ^ 2 ≤
      C ^ 2 * (TauCeti.CircleSobolev.weight (2 * s) n * G n ^ 2) := fun n ↦ by
    have hsq : ‖F n‖ ^ 2 ≤ C ^ 2 * G n ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hF_le n) 2
    have hle := mul_le_mul_of_nonneg_left hsq (TauCeti.CircleSobolev.weight_nonneg (2 * s) n)
    linarith
  have hsum : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖F n‖ ^ 2) :=
    (hG_sum.mul_left (C ^ 2)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (sq_nonneg _)) hpt
  refine ⟨hsum, l2sNorm_le_of_tsum_sq_le (mul_nonneg hC hD) ?_⟩
  calc ∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n * ‖F n‖ ^ 2
      ≤ ∑' n : ℤ, C ^ 2 * (TauCeti.CircleSobolev.weight (2 * s) n * G n ^ 2) :=
        hsum.tsum_le_tsum hpt (hG_sum.mul_left (C ^ 2))
    _ = C ^ 2 * ∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n * G n ^ 2 := tsum_mul_left
    _ ≤ C ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_left hG_tsum (sq_nonneg C)
    _ = (C * D) ^ 2 := by ring

theorem memA1c_inv_denom_le {K : ℝ} {M : Option ℕ} {n n₁ : ℤ}
    (h : memA1c K M n n₁ (n - n₁)) :
    (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ ≤ 2 * TauCeti.CircleSobolev.weight (-1) n₁ := by
  obtain ⟨h1, h2, _, _, _⟩ := (memA1c_iff _ _ _ _ _).1 h
  have hn1 : (1 : ℝ) ≤ |(n₁ : ℝ)| := one_le_abs_int h1
  have hn2 : (1 : ℝ) ≤ |(n - n₁ : ℝ)| := by rw [← Int.cast_sub]; exact one_le_abs_int h2
  have hn1_pos : 0 < |(n₁ : ℝ)| := by linarith
  have hle : (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ ≤ |(n₁ : ℝ)|⁻¹ := by
    rw [inv_le_inv₀ (mul_pos hn1_pos (by linarith)) hn1_pos]
    exact le_mul_of_one_le_right hn1_pos.le hn2
  exact hle.trans (inv_abs_int_le_weight h1)

theorem memA1c_inv_denom_le_K {K : ℝ} (hK : 0 < K) {M : Option ℕ} {n n₁ : ℤ}
    (h : memA1c K M n n₁ (n - n₁)) :
    (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ ≤
      (6 : ℝ) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) * K ^ (-(1 / 8 : ℝ)) *
        TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) n₁ := by
  obtain ⟨h1, h2, hsum, hmod, _⟩ := (memA1c_iff _ _ _ _ _).1 h
  have hx : (1 : ℝ) ≤ |(n₁ : ℝ)| := one_le_abs_int h1
  have hy : (1 : ℝ) ≤ |(n - n₁ : ℝ)| := by rw [← Int.cast_sub]; exact one_le_abs_int h2
  have hxy_pos : 0 < |(n₁ : ℝ)| * |(n - n₁ : ℝ)| := mul_pos (by linarith) (by linarith)
  rw [modulation_eq_neg_three_mul hsum] at hmod
  have hmod' : K < 3 * |(n : ℝ)| * |(n₁ : ℝ)| * |(n - n₁ : ℝ)| := by
    have heq : |((-3 * n * n₁ * (n - n₁) : ℤ) : ℝ)| =
        3 * |(n : ℝ)| * |(n₁ : ℝ)| * |(n - n₁ : ℝ)| := by
      push_cast; simp only [abs_mul, abs_neg]; norm_num
    linarith
  have hn_le : |(n : ℝ)| ≤ 2 * |(n₁ : ℝ)| * |(n - n₁ : ℝ)| := by
    have htri : |(n : ℝ)| ≤ |(n₁ : ℝ)| + |(n - n₁ : ℝ)| := by
      conv_lhs => rw [show (n : ℝ) = (n₁ : ℝ) + ((n : ℝ) - (n₁ : ℝ)) by ring]
      exact abs_add_le _ _
    nlinarith
  have hK_le : K ≤ 6 * (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|) ^ 2 := by nlinarith
  have hrpow : K ^ (1 / 8 : ℝ) ≤
      (6 : ℝ) ^ (1 / 8 : ℝ) * (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|) ^ (1 / 4 : ℝ) := by
    calc K ^ (1 / 8 : ℝ)
        ≤ (6 * (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|) ^ 2) ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow hK.le hK_le (by norm_num)
      _ = (6 : ℝ) ^ (1 / 8 : ℝ) *
            ((|(n₁ : ℝ)| * |(n - n₁ : ℝ)|) ^ (2 : ℝ)) ^ (1 / 8 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (sq_nonneg _), Real.rpow_two]
      _ = (6 : ℝ) ^ (1 / 8 : ℝ) * (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul hxy_pos.le]; norm_num
  have h1_le : 1 ≤ (6 : ℝ) ^ (1 / 8 : ℝ) * K ^ (-(1 / 8 : ℝ)) *
      (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|) ^ (1 / 4 : ℝ) := by
    have hKp : 0 < K ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hK _
    rw [Real.rpow_neg hK.le]
    calc (1 : ℝ) = (K ^ (1 / 8 : ℝ))⁻¹ * K ^ (1 / 8 : ℝ) := (inv_mul_cancel₀ hKp.ne').symm
      _ ≤ (K ^ (1 / 8 : ℝ))⁻¹ *
            ((6 : ℝ) ^ (1 / 8 : ℝ) * (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = (6 : ℝ) ^ (1 / 8 : ℝ) * (K ^ (1 / 8 : ℝ))⁻¹ *
            (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|) ^ (1 / 4 : ℝ) := by ring
  have hxy_inv : (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|) ^ (1 / 4 : ℝ) *
      (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ =
      |(n₁ : ℝ)| ^ (-(3 / 4 : ℝ)) * |(n - n₁ : ℝ)| ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hxy_pos,
      show (1 / 4 : ℝ) + -1 = -(3 / 4 : ℝ) by norm_num,
      Real.mul_rpow (by positivity) (by positivity)]
  have hy_le : |(n - n₁ : ℝ)| ^ (-(3 / 4 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (abs_nonneg _)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hy (by norm_num))
  have hx_le := abs_rpow_neg_le_weight (by norm_num : (0 : ℝ) ≤ 3 / 4) h1
  calc (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹
      = 1 * (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ := (one_mul _).symm
    _ ≤ ((6 : ℝ) ^ (1 / 8 : ℝ) * K ^ (-(1 / 8 : ℝ)) *
          (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|) ^ (1 / 4 : ℝ)) * (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ :=
        mul_le_mul_of_nonneg_right h1_le (by positivity)
    _ = (6 : ℝ) ^ (1 / 8 : ℝ) * K ^ (-(1 / 8 : ℝ)) *
          (|(n₁ : ℝ)| ^ (-(3 / 4 : ℝ)) * |(n - n₁ : ℝ)| ^ (-(3 / 4 : ℝ))) := by
        rw [mul_assoc, hxy_inv]
    _ ≤ (6 : ℝ) ^ (1 / 8 : ℝ) * K ^ (-(1 / 8 : ℝ)) *
          ((2 : ℝ) ^ (3 / 4 : ℝ) * TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) n₁ * 1) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hx_le hy_le (by positivity)
          (mul_nonneg (by positivity) (TauCeti.CircleSobolev.weight_nonneg _ _))) (by positivity)
    _ = (6 : ℝ) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) * K ^ (-(1 / 8 : ℝ)) *
          TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) n₁ := by ring

theorem memA2c_inv_denom_le {K : ℝ} (hK : 0 ≤ K) {M : Option ℕ} {n p₁ p₂ : ℤ}
    (h : memA2c K M n p₁ p₂ (n - p₁ - p₂)) :
    (|(n - p₁ - p₂ : ℝ)| * |(p₁ + p₂ : ℝ)| * |(n - p₁ : ℝ)| * |(n - p₂ : ℝ)|)⁻¹ ≤
      4 * TauCeti.CircleSobolev.weight (-1) (n - p₁) *
        TauCeti.CircleSobolev.weight (-1) (n - p₂) := by
  obtain ⟨_, h12, h23, h13, h3⟩ := memA2c_denoms_ne_zero hK h
  have hn1 : n - p₁ ≠ 0 := by simpa [show p₂ + (n - p₁ - p₂) = n - p₁ by ring] using h23
  have hn2 : n - p₂ ≠ 0 := by simpa [show p₁ + (n - p₁ - p₂) = n - p₂ by ring] using h13
  have hd3 : (1 : ℝ) ≤ |(n - p₁ - p₂ : ℝ)| := by
    rw [← Int.cast_sub, ← Int.cast_sub]; exact one_le_abs_int h3
  have hd12 : (1 : ℝ) ≤ |(p₁ + p₂ : ℝ)| := by
    rw [← Int.cast_add]; exact one_le_abs_int h12
  have hn1_ge : (1 : ℝ) ≤ |(n - p₁ : ℝ)| := by rw [← Int.cast_sub]; exact one_le_abs_int hn1
  have hn2_ge : (1 : ℝ) ≤ |(n - p₂ : ℝ)| := by rw [← Int.cast_sub]; exact one_le_abs_int hn2
  have h12_pos : 0 < |(n - p₁ : ℝ)| * |(n - p₂ : ℝ)| := mul_pos (by linarith) (by linarith)
  have hle : (|(n - p₁ - p₂ : ℝ)| * |(p₁ + p₂ : ℝ)| * |(n - p₁ : ℝ)| * |(n - p₂ : ℝ)|)⁻¹ ≤
      |(n - p₁ : ℝ)|⁻¹ * |(n - p₂ : ℝ)|⁻¹ := by
    rw [← mul_inv, inv_le_inv₀ (mul_pos (mul_pos (mul_pos (by linarith) (by linarith))
      (by linarith)) (by linarith)) h12_pos]
    have hmul : (1 : ℝ) ≤ |(n - p₁ - p₂ : ℝ)| * |(p₁ + p₂ : ℝ)| := by nlinarith
    calc |(n - p₁ : ℝ)| * |(n - p₂ : ℝ)|
        = 1 * (|(n - p₁ : ℝ)| * |(n - p₂ : ℝ)|) := (one_mul _).symm
      _ ≤ (|(n - p₁ - p₂ : ℝ)| * |(p₁ + p₂ : ℝ)|) * (|(n - p₁ : ℝ)| * |(n - p₂ : ℝ)|) :=
          mul_le_mul_of_nonneg_right hmul h12_pos.le
      _ = |(n - p₁ - p₂ : ℝ)| * |(p₁ + p₂ : ℝ)| * |(n - p₁ : ℝ)| * |(n - p₂ : ℝ)| := by ring
  have hw1 : |(n - p₁ : ℝ)|⁻¹ ≤ 2 * TauCeti.CircleSobolev.weight (-1) (n - p₁) := by
    rw [← Int.cast_sub]; exact inv_abs_int_le_weight hn1
  have hw2 : |(n - p₂ : ℝ)|⁻¹ ≤ 2 * TauCeti.CircleSobolev.weight (-1) (n - p₂) := by
    rw [← Int.cast_sub]; exact inv_abs_int_le_weight hn2
  calc (|(n - p₁ - p₂ : ℝ)| * |(p₁ + p₂ : ℝ)| * |(n - p₁ : ℝ)| * |(n - p₂ : ℝ)|)⁻¹
      ≤ |(n - p₁ : ℝ)|⁻¹ * |(n - p₂ : ℝ)|⁻¹ := hle
    _ ≤ (2 * TauCeti.CircleSobolev.weight (-1) (n - p₁)) *
          (2 * TauCeti.CircleSobolev.weight (-1) (n - p₂)) :=
        mul_le_mul hw1 hw2 (by positivity)
          (mul_nonneg zero_le_two (TauCeti.CircleSobolev.weight_nonneg _ _))
    _ = 4 * TauCeti.CircleSobolev.weight (-1) (n - p₁) *
          TauCeti.CircleSobolev.weight (-1) (n - p₂) := by ring

theorem memA2c_inv_denom_le_K {K : ℝ} (hK : 0 < K) {M : Option ℕ} {n p₁ p₂ : ℤ}
    (h : memA2c K M n p₁ p₂ (n - p₁ - p₂)) :
    (|(n - p₁ - p₂ : ℝ)| * |(p₁ + p₂ : ℝ)| * |(n - p₁ : ℝ)| * |(n - p₂ : ℝ)|)⁻¹ ≤
      (3 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) * K ^ (-(1 / 4 : ℝ)) *
        TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) (n - p₁) *
        TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) (n - p₂) := by
  obtain ⟨_, h12, h23, h13, h3⟩ := memA2c_denoms_ne_zero hK.le h
  have hn1 : n - p₁ ≠ 0 := by simpa [show p₂ + (n - p₁ - p₂) = n - p₁ by ring] using h23
  have hn2 : n - p₂ ≠ 0 := by simpa [show p₁ + (n - p₁ - p₂) = n - p₂ by ring] using h13
  have hd3 : (1 : ℝ) ≤ |(n - p₁ - p₂ : ℝ)| := by
    rw [← Int.cast_sub, ← Int.cast_sub]; exact one_le_abs_int h3
  have h12_ge : (1 : ℝ) ≤ |(p₁ + p₂ : ℝ)| := by
    rw [← Int.cast_add]; exact one_le_abs_int h12
  have hn1_ge : (1 : ℝ) ≤ |(n - p₁ : ℝ)| := by rw [← Int.cast_sub]; exact one_le_abs_int hn1
  have hn2_ge : (1 : ℝ) ≤ |(n - p₂ : ℝ)| := by rw [← Int.cast_sub]; exact one_le_abs_int hn2
  have hlt := (memA2c_iff _ _ _ _ _ _).1 h |>.2.2.2.2.2.1
  have hK_le : K ≤ 3 * (|(p₁ + p₂ : ℝ)| * |(n - p₁ : ℝ)| * |(n - p₂ : ℝ)|) := by
    have heq : |(((p₁ + p₂) * (p₂ + (n - p₁ - p₂)) * (p₁ + (n - p₁ - p₂)) : ℤ) : ℝ)| =
        |(p₁ + p₂ : ℝ)| * |(n - p₁ : ℝ)| * |(n - p₂ : ℝ)| := by
      rw [show p₂ + (n - p₁ - p₂) = n - p₁ by ring, show p₁ + (n - p₁ - p₂) = n - p₂ by ring]
      push_cast; simp only [abs_mul]
    linarith
  set P : ℝ := |(p₁ + p₂ : ℝ)| * |(n - p₁ : ℝ)| * |(n - p₂ : ℝ)|
  have hP_pos : 0 < P := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hrpow : K ^ (1 / 4 : ℝ) ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ) := by
    calc K ^ (1 / 4 : ℝ) ≤ (3 * P) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hK.le hK_le (by norm_num)
      _ = (3 : ℝ) ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hP_pos.le
  have h1_le : 1 ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * K ^ (-(1 / 4 : ℝ)) * P ^ (1 / 4 : ℝ) := by
    have hKp : 0 < K ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hK _
    rw [Real.rpow_neg hK.le]
    calc (1 : ℝ) = (K ^ (1 / 4 : ℝ))⁻¹ * K ^ (1 / 4 : ℝ) := (inv_mul_cancel₀ hKp.ne').symm
      _ ≤ (K ^ (1 / 4 : ℝ))⁻¹ * ((3 : ℝ) ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = (3 : ℝ) ^ (1 / 4 : ℝ) * (K ^ (1 / 4 : ℝ))⁻¹ * P ^ (1 / 4 : ℝ) := by ring
  have hP_inv : P ^ (1 / 4 : ℝ) * P⁻¹ =
      |(p₁ + p₂ : ℝ)| ^ (-(3 / 4 : ℝ)) * |(n - p₁ : ℝ)| ^ (-(3 / 4 : ℝ)) *
        |(n - p₂ : ℝ)| ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hP_pos,
      show (1 / 4 : ℝ) + -1 = -(3 / 4 : ℝ) by norm_num,
      show P = (|(p₁ + p₂ : ℝ)| * |(n - p₁ : ℝ)|) * |(n - p₂ : ℝ)| by rfl,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
  have h12_le : |(p₁ + p₂ : ℝ)| ^ (-(3 / 4 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (abs_nonneg _)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow h12_ge (by norm_num))
  have hx1 : |(n - p₁ : ℝ)| ^ (-(3 / 4 : ℝ)) ≤
      (2 : ℝ) ^ (3 / 4 : ℝ) * TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) (n - p₁) := by
    rw [← Int.cast_sub]; exact abs_rpow_neg_le_weight (by norm_num) hn1
  have hx2 : |(n - p₂ : ℝ)| ^ (-(3 / 4 : ℝ)) ≤
      (2 : ℝ) ^ (3 / 4 : ℝ) * TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) (n - p₂) := by
    rw [← Int.cast_sub]; exact abs_rpow_neg_le_weight (by norm_num) hn2
  have h2pow : (2 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hd_le : (|(n - p₁ - p₂ : ℝ)| * P)⁻¹ ≤ P⁻¹ := by
    rw [inv_le_inv₀ (mul_pos (by linarith) hP_pos) hP_pos]
    exact le_mul_of_one_le_left hP_pos.le hd3
  calc (|(n - p₁ - p₂ : ℝ)| * |(p₁ + p₂ : ℝ)| * |(n - p₁ : ℝ)| * |(n - p₂ : ℝ)|)⁻¹
      = (|(n - p₁ - p₂ : ℝ)| * P)⁻¹ := by congr 1; dsimp only [P]; ring
    _ ≤ P⁻¹ := hd_le
    _ = 1 * P⁻¹ := (one_mul _).symm
    _ ≤ ((3 : ℝ) ^ (1 / 4 : ℝ) * K ^ (-(1 / 4 : ℝ)) * P ^ (1 / 4 : ℝ)) * P⁻¹ :=
        mul_le_mul_of_nonneg_right h1_le (by positivity)
    _ = (3 : ℝ) ^ (1 / 4 : ℝ) * K ^ (-(1 / 4 : ℝ)) * (|(p₁ + p₂ : ℝ)| ^ (-(3 / 4 : ℝ)) *
          |(n - p₁ : ℝ)| ^ (-(3 / 4 : ℝ)) * |(n - p₂ : ℝ)| ^ (-(3 / 4 : ℝ))) := by
        rw [mul_assoc, hP_inv]
    _ ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * K ^ (-(1 / 4 : ℝ)) * (1 *
          ((2 : ℝ) ^ (3 / 4 : ℝ) * TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) (n - p₁)) *
          ((2 : ℝ) ^ (3 / 4 : ℝ) * TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) (n - p₂))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul h12_le hx1 (by positivity)
          zero_le_one) hx2 (by positivity) (mul_nonneg zero_le_one (mul_nonneg (by positivity)
          (TauCeti.CircleSobolev.weight_nonneg _ _)))) (by positivity)
    _ = (3 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) * K ^ (-(1 / 4 : ℝ)) *
          TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) (n - p₁) *
          TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) (n - p₂) := by
        calc (3 : ℝ) ^ (1 / 4 : ℝ) * K ^ (-(1 / 4 : ℝ)) * (1 *
              ((2 : ℝ) ^ (3 / 4 : ℝ) * TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) (n - p₁)) *
              ((2 : ℝ) ^ (3 / 4 : ℝ) * TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) (n - p₂)))
            = (3 : ℝ) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ)) *
                K ^ (-(1 / 4 : ℝ)) * TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) (n - p₁) *
                TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) (n - p₂) := by ring
          _ = _ := by rw [h2pow]

theorem l2_add_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {G₁ G₂ : ℤ → ℝ}
    (h1_nn : ∀ n, 0 ≤ G₁ n) (h2_nn : ∀ n, 0 ≤ G₂ n)
    (h1_sum : Summable (fun n : ℤ ↦ G₁ n ^ 2)) (h2_sum : Summable (fun n : ℤ ↦ G₂ n ^ 2))
    (h1_le : (∑' n : ℤ, G₁ n ^ 2) ≤ A ^ 2) (h2_le : (∑' n : ℤ, G₂ n ^ 2) ≤ B ^ 2) :
    Summable (fun n : ℤ ↦ (G₁ n + G₂ n) ^ 2) ∧
      (∑' n : ℤ, (G₁ n + G₂ n) ^ 2) ≤ (A + B) ^ 2 := by
  obtain ⟨h12_sum, h12_sq⟩ := cauchy_schwarz_tsum_sq h1_nn h2_nn h1_sum h2_sum
  have h12_nn : 0 ≤ ∑' n : ℤ, G₁ n * G₂ n :=
    tsum_nonneg fun n ↦ mul_nonneg (h1_nn n) (h2_nn n)
  have h12_le : ∑' n : ℤ, G₁ n * G₂ n ≤ A * B := by
    refine (pow_le_pow_iff_left₀ h12_nn (mul_nonneg hA hB) two_ne_zero).1 (h12_sq.trans ?_)
    rw [mul_pow]
    exact mul_le_mul h1_le h2_le (tsum_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg A)
  have hexp : ∀ n : ℤ, (G₁ n + G₂ n) ^ 2 = G₁ n ^ 2 + 2 * (G₁ n * G₂ n) + G₂ n ^ 2 :=
    fun n ↦ by ring
  have hsum : Summable (fun n : ℤ ↦ (G₁ n + G₂ n) ^ 2) :=
    ((h1_sum.add (h12_sum.mul_left 2)).add h2_sum).congr fun n ↦ (hexp n).symm
  refine ⟨hsum, ?_⟩
  calc ∑' n : ℤ, (G₁ n + G₂ n) ^ 2
      = ∑' n : ℤ, (G₁ n ^ 2 + 2 * (G₁ n * G₂ n) + G₂ n ^ 2) := tsum_congr hexp
    _ = (∑' n : ℤ, G₁ n ^ 2) + 2 * (∑' n : ℤ, G₁ n * G₂ n) + (∑' n : ℤ, G₂ n ^ 2) := by
        rw [(h1_sum.add (h12_sum.mul_left 2)).tsum_add h2_sum,
          h1_sum.tsum_add (h12_sum.mul_left 2), tsum_mul_left]
    _ ≤ A ^ 2 + 2 * (A * B) + B ^ 2 := by linarith
    _ = (A + B) ^ 2 := by ring

private theorem memA1c_bilinear_majorant_of {s r D U V : ℝ} (hs : 0 ≤ s) (hr : r < -1 / 2)
    (hD : 0 ≤ D) (hU : 0 ≤ U) (hV : 0 ≤ V) {K : ℝ} (M : Option ℕ)
    (hker : ∀ {n n₁ : ℤ}, memA1c K M n n₁ (n - n₁) →
      (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ ≤ D * TauCeti.CircleSobolev.weight r n₁)
    {u v : ℤ → ℝ} (hu_nn : ∀ k, 0 ≤ u k) (hv_nn : ∀ k, 0 ≤ v k)
    (hu : Summable (fun k ↦ (TauCeti.CircleSobolev.weight s k * u k) ^ 2))
    (hv : Summable (fun k ↦ (TauCeti.CircleSobolev.weight s k * v k) ^ 2))
    (hU_le : (∑' k : ℤ, (TauCeti.CircleSobolev.weight s k * u k) ^ 2) ≤ U ^ 2)
    (hV_le : (∑' k : ℤ, (TauCeti.CircleSobolev.weight s k * v k) ^ 2) ≤ V ^ 2) :
    (∀ n : ℤ, Summable (fun n₁ : ℤ ↦ if memA1c K M n n₁ (n - n₁) then
        (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * u n₁ * v (n - n₁) else 0)) ∧
      Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n *
        (∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
          (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * u n₁ * v (n - n₁) else 0) ^ 2) ∧
      (∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n *
        (∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
          (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * u n₁ * v (n - n₁) else 0) ^ 2) ≤
        (D * Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k) * U * V) ^ 2 := by
  let u' : ℤ → ℝ := fun k ↦ TauCeti.CircleSobolev.weight s k * u k
  let v' : ℤ → ℝ := fun k ↦ TauCeti.CircleSobolev.weight s k * v k
  have hu'_nn : ∀ k, 0 ≤ u' k := fun k ↦
    mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (hu_nn k)
  have hv'_nn : ∀ k, 0 ≤ v' k := fun k ↦
    mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (hv_nn k)
  obtain ⟨hb_mode, hb_sum, hb_le⟩ := bilinear_weight_kernel_l2 hr hu'_nn hv'_nn hu hv
  have hpt : ∀ n n₁ : ℤ,
      TauCeti.CircleSobolev.weight s n * (if memA1c K M n n₁ (n - n₁) then
        (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * u n₁ * v (n - n₁) else 0) ≤
      D * (TauCeti.CircleSobolev.weight r n₁ * u' n₁ * v' (n - n₁)) := by
    intro n n₁
    by_cases hmem : memA1c K M n n₁ (n - n₁)
    · simp only [hmem, ↓reduceIte]
      have hsum : n = n₁ + (n - n₁) := ((memA1c_iff _ _ _ _ _).1 hmem).2.2.1
      have hws : TauCeti.CircleSobolev.weight s n ≤
          TauCeti.CircleSobolev.weight s n₁ * TauCeti.CircleSobolev.weight s (n - n₁) := by
        conv_lhs => rw [hsum]
        exact weight_add_mul_le hs n₁ (n - n₁)
      have huv_nn : 0 ≤ u n₁ * v (n - n₁) := mul_nonneg (hu_nn n₁) (hv_nn (n - n₁))
      have h1 : (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * u n₁ * v (n - n₁) ≤
          D * TauCeti.CircleSobolev.weight r n₁ * (u n₁ * v (n - n₁)) := by
        rw [mul_assoc (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹]
        exact mul_le_mul_of_nonneg_right (hker hmem) huv_nn
      calc TauCeti.CircleSobolev.weight s n *
            ((|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * u n₁ * v (n - n₁))
          ≤ (TauCeti.CircleSobolev.weight s n₁ * TauCeti.CircleSobolev.weight s (n - n₁)) *
              (D * TauCeti.CircleSobolev.weight r n₁ * (u n₁ * v (n - n₁))) :=
            mul_le_mul hws h1
              (mul_nonneg (mul_nonneg (by positivity) (hu_nn n₁)) (hv_nn (n - n₁)))
              (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _)
                (TauCeti.CircleSobolev.weight_nonneg _ _))
        _ = D * (TauCeti.CircleSobolev.weight r n₁ * u' n₁ * v' (n - n₁)) := by
            dsimp only [u', v']; ring
    · simp only [hmem, ↓reduceIte, mul_zero]
      exact mul_nonneg hD (mul_nonneg (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _)
        (hu'_nn _)) (hv'_nn _))
  have hsum_w : ∀ n : ℤ, Summable (fun n₁ : ℤ ↦ TauCeti.CircleSobolev.weight s n *
      (if memA1c K M n n₁ (n - n₁) then
        (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * u n₁ * v (n - n₁) else 0)) := fun n ↦ by
    refine ((hb_mode n).mul_left D).of_nonneg_of_le (fun n₁ ↦ ?_) (hpt n)
    refine mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) ?_
    split_ifs
    · exact mul_nonneg (mul_nonneg (by positivity) (hu_nn _)) (hv_nn _)
    · exact le_rfl
  have hsum : ∀ n : ℤ, Summable (fun n₁ : ℤ ↦ if memA1c K M n n₁ (n - n₁) then
      (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * u n₁ * v (n - n₁) else 0) := fun n ↦ by
    have hwpos : 0 < TauCeti.CircleSobolev.weight s n := TauCeti.CircleSobolev.weight_pos s n
    exact ((hsum_w n).mul_left (TauCeti.CircleSobolev.weight s n)⁻¹).congr fun n₁ ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hwpos.ne', one_mul]
  let G : ℤ → ℝ := fun n ↦ ∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
    (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * u n₁ * v (n - n₁) else 0
  have hG_le : ∀ n : ℤ, TauCeti.CircleSobolev.weight s n * G n ≤
      D * (∑' n₁ : ℤ, TauCeti.CircleSobolev.weight r n₁ * u' n₁ * v' (n - n₁)) := by
    intro n; dsimp only [G]; rw [← tsum_mul_left, ← tsum_mul_left]
    exact (hsum_w n).tsum_le_tsum (hpt n) ((hb_mode n).mul_left D)
  have hG_nn : ∀ n : ℤ, 0 ≤ G n := fun n ↦ tsum_nonneg fun n₁ ↦ by
    split_ifs
    · exact mul_nonneg (mul_nonneg (by positivity) (hu_nn _)) (hv_nn _)
    · exact le_rfl
  have hW_nn : 0 ≤ ∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k :=
    tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _
  have hB_le : (∑' n : ℤ, (∑' n₁ : ℤ,
      TauCeti.CircleSobolev.weight r n₁ * u' n₁ * v' (n - n₁)) ^ 2) ≤
      (Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k) * U * V) ^ 2 := by
    refine hb_le.trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hW_nn]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hU_le hW_nn) hV_le
      (tsum_nonneg fun _ ↦ sq_nonneg _) (mul_nonneg hW_nn (sq_nonneg U))
  have hmain := l2s_of_pointwise_sq_bound hD (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hU) hV)
    (F := fun n ↦ (G n : ℂ)) (G := fun n ↦ ∑' n₁ : ℤ,
      TauCeti.CircleSobolev.weight r n₁ * u' n₁ * v' (n - n₁))
    (fun n ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hG_nn n)]; exact hG_le n)
    hb_sum hB_le
  have heq : (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖(G n : ℂ)‖ ^ 2) =
      fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * G n ^ 2 := by
    funext n; rw [Complex.norm_real, Real.norm_of_nonneg (hG_nn n)]
  refine ⟨hsum, heq ▸ hmain.1, ?_⟩
  rw [← heq, ← l2sNorm_sq]
  calc l2sNorm s (fun n ↦ (G n : ℂ)) ^ 2
      ≤ (D * (Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k) * U * V)) ^ 2 :=
        pow_le_pow_left₀ (l2sNorm_nonneg _ _) hmain.2 2
    _ = (D * Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k) * U * V) ^ 2 := by ring

theorem memA1c_bilinear_majorant {s U V : ℝ} (hs : 0 ≤ s) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (K : ℝ) (M : Option ℕ) {u v : ℤ → ℝ} (hu_nn : ∀ k, 0 ≤ u k) (hv_nn : ∀ k, 0 ≤ v k)
    (hu : Summable (fun k ↦ (TauCeti.CircleSobolev.weight s k * u k) ^ 2))
    (hv : Summable (fun k ↦ (TauCeti.CircleSobolev.weight s k * v k) ^ 2))
    (hU_le : (∑' k : ℤ, (TauCeti.CircleSobolev.weight s k * u k) ^ 2) ≤ U ^ 2)
    (hV_le : (∑' k : ℤ, (TauCeti.CircleSobolev.weight s k * v k) ^ 2) ≤ V ^ 2) :
    (∀ n : ℤ, Summable (fun n₁ : ℤ ↦ if memA1c K M n n₁ (n - n₁) then
        (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * u n₁ * v (n - n₁) else 0)) ∧
      Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n *
        (∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
          (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * u n₁ * v (n - n₁) else 0) ^ 2) ∧
      (∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n *
        (∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
          (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * u n₁ * v (n - n₁) else 0) ^ 2) ≤
        (2 * Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) * U * V) ^ 2 := by
  simpa only [show (2 : ℝ) * (-1 : ℝ) = -2 by norm_num] using
    memA1c_bilinear_majorant_of hs (by norm_num : (-1 : ℝ) < -1 / 2) zero_le_two hU hV M
      (fun h ↦ memA1c_inv_denom_le h) hu_nn hv_nn hu hv hU_le hV_le

theorem memA1c_bilinear_majorant_K {s K U V : ℝ} (hs : 0 ≤ s) (hK : 0 < K)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (M : Option ℕ) {u v : ℤ → ℝ}
    (hu_nn : ∀ k, 0 ≤ u k) (hv_nn : ∀ k, 0 ≤ v k)
    (hu : Summable (fun k ↦ (TauCeti.CircleSobolev.weight s k * u k) ^ 2))
    (hv : Summable (fun k ↦ (TauCeti.CircleSobolev.weight s k * v k) ^ 2))
    (hU_le : (∑' k : ℤ, (TauCeti.CircleSobolev.weight s k * u k) ^ 2) ≤ U ^ 2)
    (hV_le : (∑' k : ℤ, (TauCeti.CircleSobolev.weight s k * v k) ^ 2) ≤ V ^ 2) :
    (∀ n : ℤ, Summable (fun n₁ : ℤ ↦ if memA1c K M n n₁ (n - n₁) then
        (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * u n₁ * v (n - n₁) else 0)) ∧
      Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n *
        (∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
          (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * u n₁ * v (n - n₁) else 0) ^ 2) ∧
      (∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n *
        (∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
          (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * u n₁ * v (n - n₁) else 0) ^ 2) ≤
        ((6 : ℝ) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) * K ^ (-(1 / 8 : ℝ)) *
          Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ)) k) * U * V) ^ 2 := by
  simpa only [show (2 : ℝ) * (-(3 / 4 : ℝ)) = -(3 / 2 : ℝ) by norm_num] using
    memA1c_bilinear_majorant_of hs (by norm_num : -(3 / 4 : ℝ) < -1 / 2)
      (by positivity) hU hV M (fun h ↦ memA1c_inv_denom_le_K hK h)
      hu_nn hv_nn hu hv hU_le hV_le

private theorem memA2c_trilinear_majorant_of {s r D U V W : ℝ} (hs : 0 ≤ s) (hr : r < -1 / 2)
    (hD : 0 ≤ D) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) {K : ℝ} (M : Option ℕ)
    (hker : ∀ {n p₁ p₂ : ℤ}, memA2c K M n p₁ p₂ (n - p₁ - p₂) →
      (|(n - p₁ - p₂ : ℝ)| * |(p₁ + p₂ : ℝ)| * |(n - p₁ : ℝ)| * |(n - p₂ : ℝ)|)⁻¹ ≤
        D * TauCeti.CircleSobolev.weight r (n - p₁) * TauCeti.CircleSobolev.weight r (n - p₂))
    {u v w : ℤ → ℝ} (hu_nn : ∀ k, 0 ≤ u k) (hv_nn : ∀ k, 0 ≤ v k) (hw_nn : ∀ k, 0 ≤ w k)
    (hu : Summable (fun k ↦ (TauCeti.CircleSobolev.weight s k * u k) ^ 2))
    (hv : Summable (fun k ↦ (TauCeti.CircleSobolev.weight s k * v k) ^ 2))
    (hw : Summable (fun k ↦ (TauCeti.CircleSobolev.weight s k * w k) ^ 2))
    (hU_le : (∑' k : ℤ, (TauCeti.CircleSobolev.weight s k * u k) ^ 2) ≤ U ^ 2)
    (hV_le : (∑' k : ℤ, (TauCeti.CircleSobolev.weight s k * v k) ^ 2) ≤ V ^ 2)
    (hW_le : (∑' k : ℤ, (TauCeti.CircleSobolev.weight s k * w k) ^ 2) ≤ W ^ 2) :
    (∀ n : ℤ, Summable (fun p : ℤ × ℤ ↦ if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
          (u p.1 * v p.2 * w (n - p.1 - p.2)) else 0)) ∧
      Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n *
        (∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
          (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
            (u p.1 * v p.2 * w (n - p.1 - p.2)) else 0) ^ 2) ∧
      (∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n *
        (∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
          (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
            (u p.1 * v p.2 * w (n - p.1 - p.2)) else 0) ^ 2) ≤
        (D * (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k) * U * V * W) ^ 2 := by
  let u' : ℤ → ℝ := fun k ↦ TauCeti.CircleSobolev.weight s k * u k
  let v' : ℤ → ℝ := fun k ↦ TauCeti.CircleSobolev.weight s k * v k
  let w' : ℤ → ℝ := fun k ↦ TauCeti.CircleSobolev.weight s k * w k
  have hu'_nn : ∀ k, 0 ≤ u' k := fun k ↦
    mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (hu_nn k)
  have hv'_nn : ∀ k, 0 ≤ v' k := fun k ↦
    mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (hv_nn k)
  have hw'_nn : ∀ k, 0 ≤ w' k := fun k ↦
    mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (hw_nn k)
  obtain ⟨ht_mode, ht_sum, ht_le⟩ :=
    trilinear_decoupled_kernel_l2 hr hu'_nn hv'_nn hw'_nn hu hv hw
  have hpt : ∀ (n : ℤ) (p : ℤ × ℤ),
      TauCeti.CircleSobolev.weight s n * (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
          (u p.1 * v p.2 * w (n - p.1 - p.2)) else 0) ≤
      D * (TauCeti.CircleSobolev.weight r (n - p.1) * TauCeti.CircleSobolev.weight r (n - p.2) *
        (u' p.1 * v' p.2 * w' (n - p.1 - p.2))) := by
    intro n p
    by_cases hmem : memA2c K M n p.1 p.2 (n - p.1 - p.2)
    · simp only [hmem, ↓reduceIte]
      have hsum : n = p.1 + p.2 + (n - p.1 - p.2) := ((memA2c_iff _ _ _ _ _ _).1 hmem).2.2.2.1
      have hws : TauCeti.CircleSobolev.weight s n ≤ TauCeti.CircleSobolev.weight s p.1 *
          TauCeti.CircleSobolev.weight s p.2 *
          TauCeti.CircleSobolev.weight s (n - p.1 - p.2) := by
        conv_lhs => rw [hsum]
        exact weight_add3_mul_le hs p.1 p.2 (n - p.1 - p.2)
      have huvw_nn : 0 ≤ u p.1 * v p.2 * w (n - p.1 - p.2) :=
        mul_nonneg (mul_nonneg (hu_nn p.1) (hv_nn p.2)) (hw_nn (n - p.1 - p.2))
      have h1 := mul_le_mul_of_nonneg_right (hker hmem) huvw_nn
      calc TauCeti.CircleSobolev.weight s n *
            ((|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| *
              |(n - p.2 : ℝ)|)⁻¹ * (u p.1 * v p.2 * w (n - p.1 - p.2)))
          ≤ (TauCeti.CircleSobolev.weight s p.1 * TauCeti.CircleSobolev.weight s p.2 *
              TauCeti.CircleSobolev.weight s (n - p.1 - p.2)) *
              ((D * TauCeti.CircleSobolev.weight r (n - p.1) *
                TauCeti.CircleSobolev.weight r (n - p.2)) *
                (u p.1 * v p.2 * w (n - p.1 - p.2))) :=
            mul_le_mul hws h1 (mul_nonneg (by positivity) huvw_nn)
              (mul_nonneg (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _)
                (TauCeti.CircleSobolev.weight_nonneg _ _))
                (TauCeti.CircleSobolev.weight_nonneg _ _))
        _ = D * (TauCeti.CircleSobolev.weight r (n - p.1) *
              TauCeti.CircleSobolev.weight r (n - p.2) *
              (u' p.1 * v' p.2 * w' (n - p.1 - p.2))) := by
            dsimp only [u', v', w']; ring
    · simp only [hmem, ↓reduceIte, mul_zero]
      exact mul_nonneg hD (mul_nonneg (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _)
        (TauCeti.CircleSobolev.weight_nonneg _ _))
        (mul_nonneg (mul_nonneg (hu'_nn _) (hv'_nn _)) (hw'_nn _)))
  have hsum_w : ∀ n : ℤ, Summable (fun p : ℤ × ℤ ↦ TauCeti.CircleSobolev.weight s n *
      (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
          (u p.1 * v p.2 * w (n - p.1 - p.2)) else 0)) := fun n ↦ by
    refine ((ht_mode n).mul_left D).of_nonneg_of_le (fun p ↦ ?_) (hpt n)
    refine mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) ?_
    split_ifs
    · exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (hu_nn _) (hv_nn _)) (hw_nn _))
    · exact le_rfl
  have hsum : ∀ n : ℤ, Summable (fun p : ℤ × ℤ ↦ if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
      (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
        (u p.1 * v p.2 * w (n - p.1 - p.2)) else 0) := fun n ↦ by
    have hwpos : 0 < TauCeti.CircleSobolev.weight s n := TauCeti.CircleSobolev.weight_pos s n
    exact ((hsum_w n).mul_left (TauCeti.CircleSobolev.weight s n)⁻¹).congr fun p ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hwpos.ne', one_mul]
  let G : ℤ → ℝ := fun n ↦ ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
    (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
      (u p.1 * v p.2 * w (n - p.1 - p.2)) else 0
  have hG_le : ∀ n : ℤ, TauCeti.CircleSobolev.weight s n * G n ≤
      D * (∑' p : ℤ × ℤ, TauCeti.CircleSobolev.weight r (n - p.1) *
        TauCeti.CircleSobolev.weight r (n - p.2) * (u' p.1 * v' p.2 * w' (n - p.1 - p.2))) := by
    intro n; dsimp only [G]; rw [← tsum_mul_left, ← tsum_mul_left]
    exact (hsum_w n).tsum_le_tsum (hpt n) ((ht_mode n).mul_left D)
  have hG_nn : ∀ n : ℤ, 0 ≤ G n := fun n ↦ tsum_nonneg fun p ↦ by
    split_ifs
    · exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (hu_nn _) (hv_nn _)) (hw_nn _))
    · exact le_rfl
  have hW_nn : 0 ≤ ∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k :=
    tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _
  have hB_le : (∑' n : ℤ, (∑' p : ℤ × ℤ,
      TauCeti.CircleSobolev.weight r (n - p.1) * TauCeti.CircleSobolev.weight r (n - p.2) *
        (u' p.1 * v' p.2 * w' (n - p.1 - p.2))) ^ 2) ≤
      ((∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k) * U * V * W) ^ 2 := by
    refine ht_le.trans ?_
    rw [mul_pow, mul_pow, mul_pow]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hU_le (sq_nonneg _)) hV_le
      (tsum_nonneg fun _ ↦ sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg U)))
      hW_le (tsum_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg U)) (sq_nonneg V))
  have hmain := l2s_of_pointwise_sq_bound hD (mul_nonneg (mul_nonneg (mul_nonneg hW_nn hU) hV) hW)
    (F := fun n ↦ (G n : ℂ)) (G := fun n ↦ ∑' p : ℤ × ℤ,
      TauCeti.CircleSobolev.weight r (n - p.1) * TauCeti.CircleSobolev.weight r (n - p.2) *
        (u' p.1 * v' p.2 * w' (n - p.1 - p.2)))
    (fun n ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hG_nn n)]; exact hG_le n)
    ht_sum hB_le
  have heq : (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖(G n : ℂ)‖ ^ 2) =
      fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * G n ^ 2 := by
    funext n; rw [Complex.norm_real, Real.norm_of_nonneg (hG_nn n)]
  refine ⟨hsum, heq ▸ hmain.1, ?_⟩
  rw [← heq, ← l2sNorm_sq]
  calc l2sNorm s (fun n ↦ (G n : ℂ)) ^ 2
      ≤ (D * ((∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k) * U * V * W)) ^ 2 :=
        pow_le_pow_left₀ (l2sNorm_nonneg _ _) hmain.2 2
    _ = (D * (∑' k : ℤ, TauCeti.CircleSobolev.weight (2 * r) k) * U * V * W) ^ 2 := by ring

theorem memA2c_trilinear_majorant {s K U V W : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (M : Option ℕ) {u v w : ℤ → ℝ}
    (hu_nn : ∀ k, 0 ≤ u k) (hv_nn : ∀ k, 0 ≤ v k) (hw_nn : ∀ k, 0 ≤ w k)
    (hu : Summable (fun k ↦ (TauCeti.CircleSobolev.weight s k * u k) ^ 2))
    (hv : Summable (fun k ↦ (TauCeti.CircleSobolev.weight s k * v k) ^ 2))
    (hw : Summable (fun k ↦ (TauCeti.CircleSobolev.weight s k * w k) ^ 2))
    (hU_le : (∑' k : ℤ, (TauCeti.CircleSobolev.weight s k * u k) ^ 2) ≤ U ^ 2)
    (hV_le : (∑' k : ℤ, (TauCeti.CircleSobolev.weight s k * v k) ^ 2) ≤ V ^ 2)
    (hW_le : (∑' k : ℤ, (TauCeti.CircleSobolev.weight s k * w k) ^ 2) ≤ W ^ 2) :
    (∀ n : ℤ, Summable (fun p : ℤ × ℤ ↦ if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
          (u p.1 * v p.2 * w (n - p.1 - p.2)) else 0)) ∧
      Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n *
        (∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
          (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
            (u p.1 * v p.2 * w (n - p.1 - p.2)) else 0) ^ 2) ∧
      (∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n *
        (∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
          (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
            (u p.1 * v p.2 * w (n - p.1 - p.2)) else 0) ^ 2) ≤
        (4 * (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) * U * V * W) ^ 2 := by
  simpa only [show (2 : ℝ) * (-1 : ℝ) = -2 by norm_num] using
    memA2c_trilinear_majorant_of hs (by norm_num : (-1 : ℝ) < -1 / 2) (by norm_num) hU hV hW M
      (fun h ↦ memA2c_inv_denom_le hK h) hu_nn hv_nn hw_nn hu hv hw hU_le hV_le hW_le

theorem memA2c_trilinear_majorant_K {s K U V W : ℝ} (hs : 0 ≤ s) (hK : 0 < K)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (M : Option ℕ) {u v w : ℤ → ℝ}
    (hu_nn : ∀ k, 0 ≤ u k) (hv_nn : ∀ k, 0 ≤ v k) (hw_nn : ∀ k, 0 ≤ w k)
    (hu : Summable (fun k ↦ (TauCeti.CircleSobolev.weight s k * u k) ^ 2))
    (hv : Summable (fun k ↦ (TauCeti.CircleSobolev.weight s k * v k) ^ 2))
    (hw : Summable (fun k ↦ (TauCeti.CircleSobolev.weight s k * w k) ^ 2))
    (hU_le : (∑' k : ℤ, (TauCeti.CircleSobolev.weight s k * u k) ^ 2) ≤ U ^ 2)
    (hV_le : (∑' k : ℤ, (TauCeti.CircleSobolev.weight s k * v k) ^ 2) ≤ V ^ 2)
    (hW_le : (∑' k : ℤ, (TauCeti.CircleSobolev.weight s k * w k) ^ 2) ≤ W ^ 2) :
    (∀ n : ℤ, Summable (fun p : ℤ × ℤ ↦ if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
          (u p.1 * v p.2 * w (n - p.1 - p.2)) else 0)) ∧
      Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n *
        (∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
          (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
            (u p.1 * v p.2 * w (n - p.1 - p.2)) else 0) ^ 2) ∧
      (∑' n : ℤ, TauCeti.CircleSobolev.weight (2 * s) n *
        (∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
          (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
            (u p.1 * v p.2 * w (n - p.1 - p.2)) else 0) ^ 2) ≤
        ((3 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) * K ^ (-(1 / 4 : ℝ)) *
          (∑' k : ℤ, TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ)) k) * U * V * W) ^ 2 := by
  simpa only [show (2 : ℝ) * (-(3 / 4 : ℝ)) = -(3 / 2 : ℝ) by norm_num] using
    memA2c_trilinear_majorant_of hs (by norm_num : -(3 / 4 : ℝ) < -1 / 2)
      (by positivity) hU hV hW M (fun h ↦ memA2c_inv_denom_le_K hK h)
      hu_nn hv_nn hw_nn hu hv hw hU_le hV_le hW_le

end Papers.arxiv_2610_29935

