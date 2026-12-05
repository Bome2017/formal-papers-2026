module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Ding, Wolfgang Steiner, Yun Sun,
   "Open dynamical systems in topologically expansive decreasing Lorenz maps", arXiv:2610.03327,
   https://arxiv.org/abs/2610.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_03327/README.md.
-/

public import Papers.arxiv_2610_03327.KneadingEntropy
public import Papers.arxiv_2610_03327.Plateaux
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Kneading Determinant, Largest Negative Root, and Symbolic Entropy Continuity

This module formalizes, in Lean with standard axioms, the analytic and combinatorial theory of the
kneading determinant for alternating-order shift spaces $\Omega(\mathbf{a}, \mathbf{b})$, the
largest-negative-root entropy formula, continuity of symbolic entropy on weak-admissible boundary
pairs, and the concrete entropy-plateau versus survivor-plateau example:

1. **Kneading determinant (`kneadingDet`, `kneadingDetComplex`)**: real and complex power series
   $K(z) = \sum_{n=0}^{\infty} (b_n - a_n) z^n$, analyticity on the open unit disk $\|z\| < 1$,
   real-complex compatibility, and continuity on $(-1, 1)$.
2. **Word-complexity recursion and largest negative root**: for any weak-admissible pair
   $(\mathbf{a}, \mathbf{b})$ with $a_0 = 1$ and $b_0 = 2$, exact alternating rank recursion on
   $\Omega(\mathbf{a}, \mathbf{b})|_n$, the complex generating-function identity
   $\left(\sum_{n=0}^{\infty} (c_{n+1} - c_n)(-z)^n\right) K(z) = (1 + z)^{-1}$ on
   $\|z\| < e^{-h_{\mathrm{top}}(\Omega(\mathbf{a}, \mathbf{b}))}$, zero-freeness inside that disk,
   and when $h_{\mathrm{top}}(\Omega(\mathbf{a}, \mathbf{b})) > 0$ identification of
   $-e^{-h_{\mathrm{top}}(\Omega(\mathbf{a}, \mathbf{b}))}$ as the largest negative root of $K(z)$.
3. **Continuity of symbolic entropy on weak-admissible pairs**: openness of `altLt`, closedness of
   `IsWeakAdmissible`, global upper semicontinuity of $(\mathbf{a}, \mathbf{b}) \mapsto
   h_{\mathrm{top}}(\Omega(\mathbf{a}, \mathbf{b}))$, and Hurwitz continuity on weak-admissible
   pairs.
4. **Entropy plateau strictly containing a survivor plateau**: for $\mathbf{a} = (112)^\infty$,
   $\mathbf{b} = (221)^\infty$, $\mathbf{b}_h^- = 221(221112)^\infty$, and
   $\mathbf{b}_h^+ = (221112)^\infty$, every $\varepsilon \in [\mathbf{b}_h^-, \mathbf{b}_h^+]$ has
   $h_{\mathrm{top}}(\Omega(\mathbf{a}, \varepsilon)) = \log\frac{1 + \sqrt{5}}{2}$, strictly
   extending the survivor plateau $P(\mathbf{b})$.

## Main declarations

* `Papers.arxiv_2610_03327.kneadingDet`, `kneadingDetComplex`,
  `hasFPowerSeriesOnBall_kneadingDetComplex`, `analyticOnNhd_kneadingDetComplex`,
  `continuousOn_kneadingDet`.
* `Papers.arxiv_2610_03327.kneadingDetComplex_mul_complexityDiff_eq`,
  `kneadingDetComplex_ne_zero_of_norm_lt`, `kneadingDet_pos_of_mem_Ioo`,
  `kneadingDet_largest_neg_root`, `symEntropy_eq_log_of_largest_neg_root`.
* `Papers.arxiv_2610_03327.isOpen_altLt`, `isClosed_isWeakAdmissible`,
  `upperSemicontinuous_symEntropy_omegaSpace`, `continuousOn_symEntropy_isWeakAdmissible`.
* `Papers.arxiv_2610_03327.exEntropyPlateauLeft`, `exEntropyPlateauBaseRight`,
  `exEntropyPlateauRightMinus`, `exEntropyPlateauRightPlus`,
  `exEntropyPlateau_strictly_contains_symPlateau`.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`):
  - Section 2.2: `kneadingDet`, `kneadingDetComplex`,
    `kneadingDet_largest_neg_root`, `symEntropy_eq_log_of_largest_neg_root`.
  - Section 5.1: `exEntropyPlateauLeft`, `exEntropyPlateauBaseRight`,
    `exEntropyPlateauRightMinus`, `exEntropyPlateauRightPlus`,
    `exEntropyPlateau_strictly_contains_symPlateau`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Filter Function Metric Set SymbolicDynamics.FullShift
open scoped ENNReal NNReal Topology

/-! ### 1. Real and complex kneading determinants -/

/-- Real kneading determinant $K(z) = \sum_{n=0}^{\infty} (b_n - a_n) z^n$ for sequences
`a b : ℕ → Sym`. -/
noncomputable def kneadingDet (a b : ℕ → Sym) (z : ℝ) : ℝ :=
  ∑' n : ℕ, ((b n).toReal - (a n).toReal) * z ^ n

theorem kneadingDet_def (a b : ℕ → Sym) (z : ℝ) :
    kneadingDet a b z = ∑' n : ℕ, ((b n).toReal - (a n).toReal) * z ^ n := rfl

/-- Complex kneading determinant $K(z) = \sum_{n=0}^{\infty} (b_n - a_n) z^n$ for sequences
`a b : ℕ → Sym`. -/
noncomputable def kneadingDetComplex (a b : ℕ → Sym) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (((b n).toReal - (a n).toReal : ℝ) : ℂ) * z ^ n

theorem kneadingDetComplex_def (a b : ℕ → Sym) (z : ℂ) :
    kneadingDetComplex a b z = ∑' n : ℕ, (((b n).toReal - (a n).toReal : ℝ) : ℂ) * z ^ n := rfl

private theorem norm_coeff_le_one (a b : ℕ → Sym) (n : ℕ) :
    ‖(((b n).toReal - (a n).toReal : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]; exact Sym.abs_toReal_sub_le_one (a n) (b n)

/-- Absolute summability of the complex kneading determinant series on `‖z‖ < 1`. -/
theorem summable_norm_kneadingDetComplex (a b : ℕ → Sym) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ ‖(((b n).toReal - (a n).toReal : ℝ) : ℂ) * z ^ n‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n) (norm_coeff_le_one a b n))
    (summable_geometric_of_lt_one (norm_nonneg z) hz)

/-- Summability of the real kneading determinant series on `|x| < 1`. -/
theorem summable_kneadingDet (a b : ℕ → Sym) {x : ℝ} (hx : |x| < 1) :
    Summable fun n : ℕ ↦ ((b n).toReal - (a n).toReal) * x ^ n :=
  Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg x) n)
        (Sym.abs_toReal_sub_le_one (a n) (b n)))
    (summable_geometric_of_lt_one (abs_nonneg x) hx)

/-- Compatibility between the real and complex kneading determinants. -/
@[simp] theorem ofReal_kneadingDet (a b : ℕ → Sym) (x : ℝ) :
    (kneadingDet a b x : ℂ) = kneadingDetComplex a b (x : ℂ) := by
  rw [kneadingDet_def, kneadingDetComplex_def, Complex.ofReal_tsum]
  congr 1; ext n; push_cast; rfl

/-- At `z = 0`, `kneadingDet a b 0 = 1` whenever `a 0 = .one` and `b 0 = .two`. -/
theorem kneadingDet_zero {a b : ℕ → Sym} (ha0 : a 0 = .one) (hb0 : b 0 = .two) :
    kneadingDet a b 0 = 1 := by
  rw [kneadingDet_def, tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]
  simp [ha0, hb0]; norm_num

/-- At `z = 0`, `kneadingDetComplex a b 0 = 1` whenever `a 0 = .one` and `b 0 = .two`. -/
theorem kneadingDetComplex_zero {a b : ℕ → Sym} (ha0 : a 0 = .one) (hb0 : b 0 = .two) :
    kneadingDetComplex a b 0 = 1 := by
  simpa using congr_arg Complex.ofReal (kneadingDet_zero ha0 hb0)

/-- Power-series expansion of `kneadingDetComplex a b` on the unit ball of radius `1`. -/
theorem hasFPowerSeriesOnBall_kneadingDetComplex (a b : ℕ → Sym) :
    HasFPowerSeriesOnBall (kneadingDetComplex a b)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (((b n).toReal - (a n).toReal : ℝ) : ℂ))
      0 1 := by
  set p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ (((b n).toReal - (a n).toReal : ℝ) : ℂ)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    have h1 : ((1 : ℝ≥0) : ℝ≥0∞) ≤ p.radius :=
      p.le_radius_of_bound 1 fun n ↦ by
        rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
        exact norm_coeff_le_one a b n
    simpa using h1
  refine ((p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad).congr
    fun z _ ↦ ?_
  change FormalMultilinearSeries.ofScalarsSum _ z = kneadingDetComplex a b z
  rw [FormalMultilinearSeries.ofScalars_sum_eq, kneadingDetComplex_def]
  exact tsum_congr fun n ↦ smul_eq_mul _ _

/-- `kneadingDetComplex a b` is analytic on the open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_kneadingDetComplex (a b : ℕ → Sym) :
    AnalyticOnNhd ℂ (kneadingDetComplex a b) (Metric.ball 0 1) := by
  have h := (hasFPowerSeriesOnBall_kneadingDetComplex a b).analyticOnNhd
  rwa [show Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 by
    simpa using Metric.eball_coe (x := (0 : ℂ)) (ε := (1 : ℝ≥0))] at h

/-- `kneadingDetComplex a b` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_kneadingDetComplex (a b : ℕ → Sym) :
    DifferentiableOn ℂ (kneadingDetComplex a b) (Metric.ball 0 1) :=
  fun z hz ↦ (analyticOnNhd_kneadingDetComplex a b z hz).differentiableWithinAt

/-- `kneadingDetComplex a b` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn_kneadingDetComplex (a b : ℕ → Sym) :
    ContinuousOn (kneadingDetComplex a b) (Metric.ball 0 1) :=
  (analyticOnNhd_kneadingDetComplex a b).continuousOn

/-- `kneadingDet a b` is continuous on `Ioo (-1) 1`. -/
theorem continuousOn_kneadingDet (a b : ℕ → Sym) :
    ContinuousOn (kneadingDet a b) (Ioo (-1) 1) := by
  have hmaps : MapsTo Complex.ofReal (Ioo (-1 : ℝ) 1) (Metric.ball (0 : ℂ) 1) := fun x hx ↦ by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr hx
  refine (Complex.continuous_re.comp_continuousOn <|
    (continuousOn_kneadingDetComplex a b).comp Complex.continuous_ofReal.continuousOn hmaps).congr
    fun x _ ↦ ?_
  change kneadingDet a b x = (kneadingDetComplex a b (x : ℂ)).re
  rw [← ofReal_kneadingDet, Complex.ofReal_re]

/-! ### 2. Combinatorial rank recursion and largest negative root of `kneadingDet` -/

private noncomputable def wordFinset (a b : ℕ → Sym) (n : ℕ) : Finset (Fin n → Sym) := by
  classical exact Finset.univ.filter fun w ↦ w ∈ Dynamics.oneSidedWordSet (omegaSpace a b) n

private theorem mem_wordFinset_iff {a b : ℕ → Sym} {n : ℕ} {w : Fin n → Sym} :
    w ∈ wordFinset a b n ↔ ∃ x ∈ omegaSpace a b, prefixWord x n = w := by
  classical
  simp only [wordFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    Dynamics.mem_oneSidedWordSet_iff, prefixWord_def, funext_iff]

private theorem card_wordFinset_eq_ncard (a b : ℕ → Sym) (n : ℕ) :
    (wordFinset a b n).card = (Dynamics.oneSidedWordSet (omegaSpace a b) n).ncard := by
  classical rw [← Set.ncard_coe_finset]; congr 1; ext w; simp [wordFinset]

private theorem prefixWord_consSym (s : Sym) (x : ℕ → Sym) (n : ℕ) :
    prefixWord (consSym s x) (n + 1) = Fin.cons s (prefixWord x n) := by
  ext i; exact Fin.cases rfl (fun _ ↦ rfl) i

private theorem prefixWord_succ_eq_cons (u : ℕ → Sym) (n : ℕ) :
    prefixWord u (n + 1) = Fin.cons (u 0) (prefixWord (shift 1 u) n) := by
  conv_lhs => rw [← consSym_head_shift_one u]
  exact prefixWord_consSym (u 0) (shift 1 u) n

private theorem prependWord_finCons {n : ℕ} (s : Sym) (w : Fin n → Sym) (z : ℕ → Sym) :
    prependWord (Fin.cons s w) z = consSym s (prependWord w z) := by
  rw [prependWord_succ_consSym, Fin.cons_zero]; congr 2

private theorem altWordLt_finCons_same {n : ℕ} (s : Sym) (w₁ w₂ : Fin n → Sym) :
    altWordLt (Fin.cons s w₁) (Fin.cons s w₂) ↔ altWordLt w₂ w₁ := by
  rw [altWordLt_iff_altLt_prependWord _ _ eZero, altWordLt_iff_altLt_prependWord _ _ eZero,
    prependWord_finCons, prependWord_finCons, altLt_consSym_iff]

private theorem altWordLt_finCons_one_two {n : ℕ} (w₁ w₂ : Fin n → Sym) :
    altWordLt (Fin.cons Sym.one w₁) (Fin.cons Sym.two w₂) := by
  rw [altWordLt_iff_altLt_prependWord _ _ eZero, prependWord_finCons, prependWord_finCons]
  exact altLt_of_head_one_two (consSym_zero _ _) (consSym_zero _ _)

private noncomputable def consFinSym {n : ℕ} (s : Sym) :
    (Fin n → Sym) → (Fin (n + 1) → Sym) :=
  fun w ↦ Fin.cons s w

private theorem consFinSym_injective {n : ℕ} (s : Sym) :
    Function.Injective (consFinSym (n := n) s) :=
  fun _ _ h ↦ funext fun i ↦ by simpa [consFinSym] using congr_fun h i.succ

private theorem finCons_one_mem_wordFinset_iff {a b : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hab : IsWeakAdmissible a b) {n : ℕ} (w : Fin n → Sym) :
    Fin.cons Sym.one w ∈ wordFinset a b (n + 1) ↔
      w ∈ wordFinset a b n ∧ altWordLe (prefixWord (shift 1 a) n) w := by
  rw [mem_wordFinset_iff, mem_wordFinset_iff]
  refine ⟨fun ⟨y, hy, hpy⟩ ↦ ?_, fun ⟨⟨x, hx, hpx⟩, hle⟩ ↦ ?_⟩
  · have hy0 : y 0 = .one := by simpa using congr_fun hpy 0
    obtain ⟨hsy, hale⟩ := (consSym_one_mem_omegaSpace_iff ha0 hb0 (shift 1 y)).mp
      (by rwa [← hy0, consSym_head_shift_one])
    have hpw : prefixWord (shift 1 y) n = w := funext fun j ↦ by
      have h := congr_fun hpy j.succ
      simpa [prefixWord_succ_eq_cons, Nat.add_comm] using h
    exact ⟨⟨shift 1 y, hsy, hpw⟩, hpw ▸ altWordLe_prefixWord_of_altLe hale n⟩
  · rcases hle with rfl | hlt
    · exact ⟨a, hab.1, by rw [prefixWord_succ_eq_cons, ha0]⟩
    · exact ⟨consSym .one x, (consSym_one_mem_omegaSpace_iff ha0 hb0 x).mpr
        ⟨hx, altLe_of_altLt (altLt_of_altWordLt_prefixWord (hpx.symm ▸ hlt))⟩,
        by rw [prefixWord_consSym, hpx]⟩

private theorem finCons_two_mem_wordFinset_iff {a b : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hab : IsWeakAdmissible a b) {n : ℕ} (w : Fin n → Sym) :
    Fin.cons Sym.two w ∈ wordFinset a b (n + 1) ↔
      w ∈ wordFinset a b n ∧ altWordLe w (prefixWord (shift 1 b) n) := by
  rw [mem_wordFinset_iff, mem_wordFinset_iff]
  refine ⟨fun ⟨y, hy, hpy⟩ ↦ ?_, fun ⟨⟨x, hx, hpx⟩, hle⟩ ↦ ?_⟩
  · have hy0 : y 0 = .two := by simpa using congr_fun hpy 0
    obtain ⟨hsy, hble⟩ := (consSym_two_mem_omegaSpace_iff ha0 hb0 (shift 1 y)).mp
      (by rwa [← hy0, consSym_head_shift_one])
    have hpw : prefixWord (shift 1 y) n = w := funext fun j ↦ by
      have h := congr_fun hpy j.succ
      simpa [prefixWord_succ_eq_cons, Nat.add_comm] using h
    exact ⟨⟨shift 1 y, hsy, hpw⟩, hpw ▸ altWordLe_prefixWord_of_altLe hble n⟩
  · rcases hle with rfl | hlt
    · exact ⟨b, hab.2, by rw [prefixWord_succ_eq_cons, hb0]⟩
    · exact ⟨consSym .two x, (consSym_two_mem_omegaSpace_iff ha0 hb0 x).mpr
        ⟨hx, altLe_of_altLt (altLt_of_altWordLt_prefixWord (hpx.symm ▸ hlt))⟩,
        by rw [prefixWord_consSym, hpx]⟩

private noncomputable def rankLt (a b : ℕ → Sym) (n : ℕ) (u : ℕ → Sym) : ℕ :=
  ((wordFinset a b n).filter fun w ↦ altWordLt w (prefixWord u n)).card

private theorem rankLt_zero (a b u : ℕ → Sym) : rankLt a b 0 u = 0 := by
  rw [rankLt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro w _ ⟨i, _⟩; exact Fin.elim0 i

private theorem card_split_altWordLt {n : ℕ} (S : Finset (Fin n → Sym)) {u₀ : Fin n → Sym}
    (hu₀ : u₀ ∈ S) :
    (S.filter fun w ↦ altWordLt w u₀).card + 1 + (S.filter fun w ↦ altWordLt u₀ w).card =
      S.card := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun w ↦ altWordLt w u₀)
  have h2 : S.filter (fun w ↦ ¬ altWordLt w u₀) =
      insert u₀ (S.filter fun w ↦ altWordLt u₀ w) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_insert]
    rcases altWordLt_trichotomous w u₀ with rfl | hlt | hgt
    · simp [hu₀, altWordLt_irrefl]
    · simp [hlt, altWordLt_asymm hlt, (altWordLt_iff_altWordLe_and_ne.mp hlt).2]
    · simp [hgt, altWordLt_asymm hgt, (altWordLt_iff_altWordLe_and_ne.mp hgt).2.symm]
  rw [h2, Finset.card_insert_of_notMem (by simp [altWordLt_irrefl])] at h1; omega

private theorem wordFinset_succ_disjUnion {a b : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hab : IsWeakAdmissible a b) (n : ℕ) :
    let W₁ := (wordFinset a b n).filter fun w ↦ altWordLe (prefixWord (shift 1 a) n) w
    let W₂ := (wordFinset a b n).filter fun w ↦ altWordLe w (prefixWord (shift 1 b) n)
    (wordFinset a b (n + 1)).card = W₁.card + W₂.card ∧
      wordFinset a b (n + 1) = W₁.image (consFinSym Sym.one) ∪ W₂.image (consFinSym Sym.two) := by
  classical
  intro W₁ W₂
  have hunion : wordFinset a b (n + 1) =
      W₁.image (consFinSym Sym.one) ∪ W₂.image (consFinSym Sym.two) := by
    ext v; rw [(Fin.cons_self_tail v).symm]
    simp only [Finset.mem_union, Finset.mem_image, consFinSym, W₁, W₂, Finset.mem_filter]
    rcases Sym.eq_one_or_eq_two (v 0) with hv0 | hv0
    · rw [hv0, finCons_one_mem_wordFinset_iff ha0 hb0 hab]
      refine ⟨fun h ↦ Or.inl ⟨Fin.tail v, h, rfl⟩, ?_⟩
      rintro (⟨w, hw, heq⟩ | ⟨w, _, heq⟩)
      · exact consFinSym_injective Sym.one heq ▸ hw
      · have h0 := congr_fun heq 0; simp at h0
    · rw [hv0, finCons_two_mem_wordFinset_iff ha0 hb0 hab]
      refine ⟨fun h ↦ Or.inr ⟨Fin.tail v, h, rfl⟩, ?_⟩
      rintro (⟨w, _, heq⟩ | ⟨w, hw, heq⟩)
      · have h0 := congr_fun heq 0; simp at h0
      · exact consFinSym_injective Sym.two heq ▸ hw
  have hdisj : Disjoint (W₁.image (consFinSym Sym.one)) (W₂.image (consFinSym Sym.two)) := by
    rw [Finset.disjoint_left]; intro _ h1 h2
    obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨w₂, _, heq⟩ := Finset.mem_image.mp h2
    have h0 := congr_fun heq 0; simp [consFinSym] at h0
  exact ⟨by rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (consFinSym_injective Sym.one),
    Finset.card_image_of_injective _ (consFinSym_injective Sym.two)], hunion⟩

private theorem rankLt_succ_add_rankLt_shift {a b u : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hab : IsWeakAdmissible a b)
    (hu : u ∈ omegaSpace a b) (n : ℕ) :
    (rankLt a b (n + 1) u : ℤ) + (rankLt a b n (shift 1 u) : ℤ) =
      ((wordFinset a b n).card : ℤ) - 1 +
        ((u 0).toInt - 1) * (((wordFinset a b (n + 1)).card : ℤ) -
          ((wordFinset a b n).card : ℤ)) := by
  classical
  set W₁ := (wordFinset a b n).filter fun w ↦ altWordLe (prefixWord (shift 1 a) n) w
  set W₂ := (wordFinset a b n).filter fun w ↦ altWordLe w (prefixWord (shift 1 b) n)
  obtain ⟨hcard_succ, hunion⟩ := wordFinset_succ_disjUnion ha0 hb0 hab n
  set u' := prefixWord (shift 1 u) n
  have hu'_mem : u' ∈ wordFinset a b n :=
    mem_wordFinset_iff.mpr ⟨shift 1 u, mapsTo_shift_omegaSpace a b 1 hu, rfl⟩
  rcases Sym.eq_one_or_eq_two (u 0) with hu0 | hu0
  · have hale : altWordLe (prefixWord (shift 1 a) n) u' := altWordLe_prefixWord_of_altLe
      ((consSym_one_mem_omegaSpace_iff ha0 hb0 _).mp (by rwa [← hu0, consSym_head_shift_one])).2 n
    have hfilt : (wordFinset a b (n + 1)).filter (fun v ↦ altWordLt v (prefixWord u (n + 1))) =
        ((wordFinset a b n).filter fun w ↦ altWordLt u' w).image (consFinSym Sym.one) := by
      ext v; rw [prefixWord_succ_eq_cons, hu0, Finset.mem_filter, hunion, Finset.mem_union,
        Finset.mem_image, Finset.mem_image, Finset.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨w, hwW₁, rfl⟩ | ⟨w, _, rfl⟩, hlt⟩
        · simp only [consFinSym] at hlt
          rw [altWordLt_finCons_same] at hlt
          exact ⟨w, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hwW₁).1, hlt⟩, rfl⟩
        · exact (altWordLt_asymm (altWordLt_finCons_one_two u' w) hlt).elim
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨hwW, hlt⟩ := Finset.mem_filter.mp hw
        exact ⟨Or.inl ⟨w, Finset.mem_filter.mpr ⟨hwW, altWordLe_of_altWordLt
          (altWordLt_of_altWordLe_of_altWordLt hale hlt)⟩, rfl⟩,
          (altWordLt_finCons_same Sym.one w u').mpr hlt⟩
    have hrk : rankLt a b (n + 1) u = ((wordFinset a b n).filter fun w ↦ altWordLt u' w).card := by
      rw [rankLt, hfilt, Finset.card_image_of_injective _ (consFinSym_injective Sym.one)]
    have hsplit := card_split_altWordLt (wordFinset a b n) hu'_mem
    rw [hu0, Sym.toInt_one, sub_self, zero_mul, add_zero, hrk, rankLt]
    change (_ : ℤ) + ↑((wordFinset a b n).filter fun w ↦ altWordLt w u').card = _
    omega
  · have hble : altWordLe u' (prefixWord (shift 1 b) n) := altWordLe_prefixWord_of_altLe
      ((consSym_two_mem_omegaSpace_iff ha0 hb0 _).mp (by rwa [← hu0, consSym_head_shift_one])).2 n
    have hfilt : (wordFinset a b (n + 1)).filter (fun v ↦ altWordLt v (prefixWord u (n + 1))) =
        W₁.image (consFinSym Sym.one) ∪
          (W₂.filter fun w ↦ altWordLt u' w).image (consFinSym Sym.two) := by
      ext v; rw [prefixWord_succ_eq_cons, hu0, Finset.mem_filter, hunion, Finset.mem_union,
        Finset.mem_union, Finset.mem_image, Finset.mem_image, Finset.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨w, hwW₁, rfl⟩ | ⟨w, hwW₂, rfl⟩, hlt⟩
        · exact Or.inl ⟨w, hwW₁, rfl⟩
        · simp only [consFinSym] at hlt; rw [altWordLt_finCons_same] at hlt
          exact Or.inr ⟨w, Finset.mem_filter.mpr ⟨hwW₂, hlt⟩, rfl⟩
      · rintro (⟨w, hwW₁, rfl⟩ | ⟨w, hw, rfl⟩)
        · exact ⟨Or.inl ⟨w, hwW₁, rfl⟩, altWordLt_finCons_one_two w u'⟩
        · obtain ⟨hwW₂, hlt⟩ := Finset.mem_filter.mp hw
          exact ⟨Or.inr ⟨w, hwW₂, rfl⟩, (altWordLt_finCons_same Sym.two w u').mpr hlt⟩
    have hdisj : Disjoint (W₁.image (consFinSym Sym.one))
        ((W₂.filter fun w ↦ altWordLt u' w).image (consFinSym Sym.two)) := by
      rw [Finset.disjoint_left]; intro _ h1 h2
      obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨w₂, _, heq⟩ := Finset.mem_image.mp h2
      have h0 := congr_fun heq 0; simp [consFinSym] at h0
    have hrk1 : rankLt a b (n + 1) u = W₁.card + (W₂.filter fun w ↦ altWordLt u' w).card := by
      rw [rankLt, hfilt, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (consFinSym_injective Sym.one),
        Finset.card_image_of_injective _ (consFinSym_injective Sym.two)]
    have hrk0_eq : W₂.filter (fun w ↦ altWordLt w u') =
        (wordFinset a b n).filter (fun w ↦ altWordLt w u') := by
      ext w; simp only [W₂, Finset.mem_filter]
      exact ⟨fun ⟨⟨hw, _⟩, hlt⟩ ↦ ⟨hw, hlt⟩, fun ⟨hw, hlt⟩ ↦
        ⟨⟨hw, altWordLe_of_altWordLt (altWordLt_of_altWordLt_of_altWordLe hlt hble)⟩, hlt⟩⟩
    have hsplit := card_split_altWordLt W₂ (Finset.mem_filter.mpr ⟨hu'_mem, hble⟩)
    rw [hrk0_eq] at hsplit
    have hrk0 : rankLt a b n (shift 1 u) =
        ((wordFinset a b n).filter fun w ↦ altWordLt w u').card :=
      rfl
    rw [hu0, Sym.toInt_two, show (2 : ℤ) - 1 = 1 by norm_num, one_mul, hrk1, hrk0, hcard_succ]
    change ((W₁.card + (W₂.filter fun w ↦ altWordLt u' w).card : ℕ) : ℤ) +
        (((wordFinset a b n).filter fun w ↦ altWordLt w u').card : ℤ) =
      ((wordFinset a b n).card : ℤ) - 1 + (((W₁.card + W₂.card : ℕ) : ℤ) -
        ((wordFinset a b n).card : ℤ))
    omega

private theorem rankLt_succ_sub_eq_one {a b : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hab : IsWeakAdmissible a b) (m : ℕ) :
    (rankLt a b (m + 1) b : ℤ) - (rankLt a b (m + 1) a : ℤ) = 1 := by
  classical
  have hab_lt : altWordLt (prefixWord a (m + 1)) (prefixWord b (m + 1)) := by
    rw [prefixWord_succ_eq_cons a, prefixWord_succ_eq_cons b, ha0, hb0]
    exact altWordLt_finCons_one_two _ _
  have hfilt : (wordFinset a b (m + 1)).filter (fun w ↦ altWordLt w (prefixWord b (m + 1))) =
      insert (prefixWord a (m + 1))
        ((wordFinset a b (m + 1)).filter fun w ↦ altWordLt w (prefixWord a (m + 1))) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_insert]
    refine ⟨fun ⟨hw, hwb⟩ ↦ ?_, ?_⟩
    · rcases altWordLt_trichotomous w (prefixWord a (m + 1)) with rfl | hwa | haw
      · exact Or.inl rfl
      · exact Or.inr ⟨hw, hwa⟩
      · obtain ⟨x, hx, rfl⟩ := mem_wordFinset_iff.mp hw
        exact (hx 0 ⟨by simpa using altLt_of_altWordLt_prefixWord haw,
          by simpa using altLt_of_altWordLt_prefixWord hwb⟩).elim
    · rintro (rfl | ⟨hw, hwa⟩)
      · exact ⟨mem_wordFinset_iff.mpr ⟨a, hab.1, rfl⟩, hab_lt⟩
      · exact ⟨hw, altWordLt_trans hwa hab_lt⟩
  have hcard : rankLt a b (m + 1) b = rankLt a b (m + 1) a + 1 := by
    rw [rankLt, hfilt, Finset.card_insert_of_notMem (by simp [altWordLt_irrefl]), rankLt, add_comm]
  omega

/-- Exact finite-horizon convolution identity relating `(b j - a j)` and word-complexity
differences `c (m - j + 1) - c (m - j)` for weak-admissible `(a, b)` with `a 0 = .one`,
`b 0 = .two`. -/
theorem sum_kneadingCoeff_mul_complexityDiff_eq_one {a b : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hab : IsWeakAdmissible a b) (m : ℕ) :
    let c := fun k ↦ (Dynamics.oneSidedWordSet (omegaSpace a b) k).ncard
    ∑ j ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ j * ((b j).toInt - (a j).toInt) * ((c (m - j + 1) : ℤ) - (c (m - j) : ℤ)) = 1 := by
  intro c
  have hc : ∀ k, c k = (wordFinset a b k).card := fun k ↦ (card_wordFinset_eq_ncard a b k).symm
  let d : ℕ → ℤ := fun j ↦
    (rankLt a b (m + 1 - j) (shift j b) : ℤ) - (rankLt a b (m + 1 - j) (shift j a) : ℤ)
  have hstep : ∀ j ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ j * ((b j).toInt - (a j).toInt) * ((c (m - j + 1) : ℤ) - (c (m - j) : ℤ)) =
        (-1 : ℤ) ^ j * d j - (-1 : ℤ) ^ (j + 1) * d (j + 1) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hb_rec := rankLt_succ_add_rankLt_shift ha0 hb0 hab
      (mapsTo_shift_omegaSpace a b j hab.2) (m - j)
    have ha_rec := rankLt_succ_add_rankLt_shift ha0 hb0 hab
      (mapsTo_shift_omegaSpace a b j hab.1) (m - j)
    rw [shift_apply_zero, ← shift_add] at hb_rec ha_rec
    have hd_sum : d j + d (j + 1) =
        ((b j).toInt - (a j).toInt) * ((c (m - j + 1) : ℤ) - (c (m - j) : ℤ)) := by
      dsimp only [d]
      rw [show m + 1 - j = m - j + 1 by omega, show m + 1 - (j + 1) = m - j by omega,
        hc (m - j + 1), hc (m - j)]
      linarith [hb_rec, ha_rec]
    calc (-1 : ℤ) ^ j * ((b j).toInt - (a j).toInt) * ((c (m - j + 1) : ℤ) - (c (m - j) : ℤ))
        = (-1 : ℤ) ^ j * (((b j).toInt - (a j).toInt) *
            ((c (m - j + 1) : ℤ) - (c (m - j) : ℤ))) := mul_assoc _ _ _
      _ = (-1 : ℤ) ^ j * (d j + d (j + 1)) := by rw [hd_sum]
      _ = (-1 : ℤ) ^ j * d j - (-1 : ℤ) ^ (j + 1) * d (j + 1) := by rw [pow_succ]; ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub' fun j ↦ (-1 : ℤ) ^ j * d j]
  have hd0 : d 0 = 1 := by
    change (rankLt a b (m + 1) (shift 0 b) : ℤ) - (rankLt a b (m + 1) (shift 0 a) : ℤ) = 1
    rw [shift_zero, shift_zero]; exact rankLt_succ_sub_eq_one ha0 hb0 hab m
  have hdm : d (m + 1) = 0 := by
    dsimp [d]; rw [Nat.sub_self, rankLt_zero, rankLt_zero, sub_self]
  rw [pow_zero, one_mul, hd0, hdm, mul_zero, sub_zero]

private theorem summable_norm_complexity_pow (a b : ℕ → Sym) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < Real.exp (-symEntropy (omegaSpace a b))) :
    Summable fun n : ℕ ↦
      ((Dynamics.oneSidedWordSet (omegaSpace a b) (n + 1)).ncard : ℝ) * r ^ n := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      rw [zero_pow (Finset.notMem_singleton.mp hn), mul_zero]
  · set h := symEntropy (omegaSpace a b)
    have hmul : r * Real.exp h < 1 := by
      calc r * Real.exp h < Real.exp (-h) * Real.exp h :=
            mul_lt_mul_of_pos_right hr (Real.exp_pos h)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hcont : Continuous fun δ : ℝ ↦ r * Real.exp (h + δ) := by fun_prop
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      (hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hmul : r * Real.exp (h + 0) < 1)))
    set δ := ε / 2
    have hδ_pos : 0 < δ := half_pos hε
    have hδ_lt : r * Real.exp (h + δ) < 1 := hball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact half_lt_self hε)
    set q := r * Real.exp (h + δ)
    have hX_ne := omegaSpace_nonempty a b
    have hX_inv : MapsTo Dynamics.oneSidedShift (omegaSpace a b) (omegaSpace a b) := by
      rw [Dynamics.oneSidedShift_eq_fullShift]; exact mapsTo_shift_omegaSpace a b 1
    have htend := Dynamics.tendsto_oneSidedLogWordSeq_div hX_ne hX_inv
    rw [← symEntropy_eq_sInf hX_ne (mapsTo_shift_omegaSpace a b 1)] at htend
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((htend.comp (tendsto_add_atTop_nat 1)).eventually
      (gt_mem_nhds (by linarith : h < h + δ)))
    refine (summable_nat_add_iff N).mp <| Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ ?_) ((summable_geometric_of_lt_one (by positivity) hδ_lt).mul_left
        (Real.exp (h + δ) * q ^ N))
    have hlog_lt : Dynamics.oneSidedLogWordSeq (omegaSpace a b) (k + N + 1) <
        (k + N + 1 : ℕ) * (h + δ) := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (k + N + 1 : ℕ))).mp
        (hN (k + N) (Nat.le_add_left N k))
      linarith
    obtain ⟨_, hexp_eq⟩ := Dynamics.oneSidedLogWordSeq_eq_log_of_nonempty hX_ne (k + N + 1)
    have hcard_le : ((Dynamics.oneSidedWordSet (omegaSpace a b) (k + N + 1)).ncard : ℝ) ≤
        (Real.exp (h + δ)) ^ (k + N + 1) := by
      rw [← hexp_eq, ← Real.exp_nat_mul]; exact (Real.exp_lt_exp.mpr hlog_lt).le
    calc ((Dynamics.oneSidedWordSet (omegaSpace a b) (k + N + 1)).ncard : ℝ) * r ^ (k + N)
        ≤ (Real.exp (h + δ)) ^ (k + N + 1) * r ^ (k + N) :=
          mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hr0 _)
      _ = Real.exp (h + δ) * q ^ N * q ^ k := by dsimp [q]; rw [pow_succ]; ring

/-- Complex generating-function identity on `‖z‖ < Real.exp (-symEntropy (omegaSpace a b))`:
`(∑' n, (c (n + 1) - c n) * (-z) ^ n) * kneadingDetComplex a b z = (1 + z)⁻¹`. -/
theorem kneadingDetComplex_mul_complexityDiff_eq {a b : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hab : IsWeakAdmissible a b) {z : ℂ}
    (hz : ‖z‖ < Real.exp (-symEntropy (omegaSpace a b))) :
    let c := fun n ↦ (Dynamics.oneSidedWordSet (omegaSpace a b) n).ncard
    (∑' n : ℕ, (((c (n + 1) : ℝ) - (c n : ℝ) : ℂ)) * (-z) ^ n) *
      kneadingDetComplex a b z = (1 + z)⁻¹ := by
  intro c
  have hz1 : ‖z‖ < 1 := hz.trans_le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (symEntropy_nonneg (omegaSpace_nonempty a b))))
  have hsum_c : Summable fun n : ℕ ↦ ‖(((c (n + 1) : ℝ) - (c n : ℝ) : ℂ)) * (-z) ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_norm_complexity_pow a b (norm_nonneg z) hz)
    have hdiff_nn : (0 : ℝ) ≤ (c (n + 1) : ℝ) - (c n : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr
      (Dynamics.ncard_oneSidedWordSet_monotone (omegaSpace a b) (Nat.le_succ n)))
    rw [norm_mul, norm_pow, norm_neg, show (((c (n + 1) : ℝ) - (c n : ℝ) : ℂ)) =
      (((c (n + 1) : ℝ) - (c n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _))
      (pow_nonneg (norm_nonneg z) n)
  rw [mul_comm, kneadingDetComplex_def,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (summable_norm_kneadingDetComplex a b hz1)
      hsum_c]
  have hterm : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1),
      ((((b j).toReal - (a j).toReal : ℝ) : ℂ) * z ^ j) *
        ((((c (m - j + 1) : ℝ) - (c (m - j) : ℝ) : ℂ)) * (-z) ^ (m - j))) = (-z) ^ m := fun m ↦ by
    have hcomb := congr_arg (Int.cast (R := ℂ))
      (sum_kneadingCoeff_mul_complexityDiff_eq_one ha0 hb0 hab m)
    have hcoe : ∀ s : Sym, ((s.toInt : ℂ)) = ((s.toReal : ℝ) : ℂ) := fun s ↦ by
      cases s <;> simp
    push_cast at hcomb
    simp only [hcoe] at hcomb
    have hrew : ∀ j ∈ Finset.range (m + 1),
        ((((b j).toReal - (a j).toReal : ℝ) : ℂ) * z ^ j) *
          ((((c (m - j + 1) : ℝ) - (c (m - j) : ℝ) : ℂ)) * (-z) ^ (m - j)) =
          (-z) ^ m * ((-1 : ℂ) ^ j * (((b j).toReal - (a j).toReal : ℝ) : ℂ) *
            (((c (m - j + 1) : ℝ) - (c (m - j) : ℝ) : ℂ))) := fun j hj ↦ by
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow_z : z ^ j * (-z) ^ (m - j) = (-z) ^ m * (-1 : ℂ) ^ j := by
        conv_rhs => rw [(Nat.add_sub_of_le hjm).symm]
        rw [pow_add (-z : ℂ), neg_pow z j]
        have h1 : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by rw [← mul_pow]; norm_num
        calc z ^ j * (-z) ^ (m - j)
            = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * (z ^ j * (-z) ^ (m - j)) := by rw [h1, one_mul]
          _ = ((-1 : ℂ) ^ j * z ^ j * (-z) ^ (m - j)) * (-1 : ℂ) ^ j := by ring
      calc ((((b j).toReal - (a j).toReal : ℝ) : ℂ) * z ^ j) *
            ((((c (m - j + 1) : ℝ) - (c (m - j) : ℝ) : ℂ)) * (-z) ^ (m - j))
          = (z ^ j * (-z) ^ (m - j)) * (((b j).toReal - (a j).toReal : ℝ) : ℂ) *
              (((c (m - j + 1) : ℝ) - (c (m - j) : ℝ) : ℂ)) := by ring
        _ = (-z) ^ m * ((-1 : ℂ) ^ j * (((b j).toReal - (a j).toReal : ℝ) : ℂ) *
              (((c (m - j + 1) : ℝ) - (c (m - j) : ℝ) : ℂ))) := by rw [hpow_z]; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    simpa using congr_arg ((-z) ^ m * ·) hcomb
  simp_rw [hterm]
  rw [tsum_geometric_of_norm_lt_one (by simpa using hz1), sub_neg_eq_add]

/-- Zero-free disk theorem: for weak-admissible `(a, b)` with `a 0 = .one` and `b 0 = .two`,
`kneadingDetComplex a b` has no zeros in `‖z‖ < Real.exp (-symEntropy (omegaSpace a b))`. -/
theorem kneadingDetComplex_ne_zero_of_norm_lt {a b : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hab : IsWeakAdmissible a b) {z : ℂ}
    (hz : ‖z‖ < Real.exp (-symEntropy (omegaSpace a b))) :
    kneadingDetComplex a b z ≠ 0 := fun h0 ↦ by
  have hid := kneadingDetComplex_mul_complexityDiff_eq ha0 hb0 hab hz
  dsimp only at hid; rw [h0, mul_zero] at hid
  have hz1 : ‖z‖ < 1 := hz.trans_le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (symEntropy_nonneg (omegaSpace_nonempty a b))))
  exact inv_ne_zero (fun h ↦ lt_irrefl (1 : ℝ) (by
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hz1; exact hz1)) hid.symm

private theorem real_kneadingDet_mul_complexityDiff_eq {a b : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hab : IsWeakAdmissible a b) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < Real.exp (-symEntropy (omegaSpace a b))) :
    let c := fun n ↦ (Dynamics.oneSidedWordSet (omegaSpace a b) n).ncard
    (∑' n : ℕ, ((c (n + 1) : ℝ) - (c n : ℝ)) * r ^ n) * kneadingDet a b (-r) = (1 - r)⁻¹ := by
  intro c
  have hz : ‖((-r : ℝ) : ℂ)‖ < Real.exp (-symEntropy (omegaSpace a b)) := by
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hr0]
  have hid := congr_arg Complex.re (kneadingDetComplex_mul_complexityDiff_eq ha0 hb0 hab hz)
  dsimp only at hid
  have h1 : (∑' n : ℕ, (((c (n + 1) : ℝ) - (c n : ℝ) : ℂ)) * (-((-r : ℝ) : ℂ)) ^ n) =
      (((∑' n : ℕ, ((c (n + 1) : ℝ) - (c n : ℝ)) * r ^ n : ℝ) : ℂ)) := by
    rw [Complex.ofReal_tsum]; congr 1; ext n; push_cast; ring
  have h3 : ((1 + ((-r : ℝ) : ℂ))⁻¹).re = (1 - r)⁻¹ := by
    rw [show (1 + ((-r : ℝ) : ℂ))⁻¹ = (((1 - r)⁻¹ : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rwa [h1, ← ofReal_kneadingDet, ← Complex.ofReal_mul, Complex.ofReal_re, h3] at hid

/-- On `(-Real.exp (-symEntropy (omegaSpace a b)), 0]`, `kneadingDet a b` is strictly positive. -/
theorem kneadingDet_pos_of_mem_Ioc {a b : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hab : IsWeakAdmissible a b) {x : ℝ}
    (hx : x ∈ Ioc (-Real.exp (-symEntropy (omegaSpace a b))) 0) :
    0 < kneadingDet a b x := by
  have hr0 : 0 ≤ -x := by linarith [hx.2]
  have hr : -x < Real.exp (-symEntropy (omegaSpace a b)) := by linarith [hx.1]
  have hid := real_kneadingDet_mul_complexityDiff_eq ha0 hb0 hab hr0 hr
  dsimp only at hid; rw [neg_neg] at hid
  have hr1 : -x < 1 := hr.trans_le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (symEntropy_nonneg (omegaSpace_nonempty a b))))
  have hpos_rhs : 0 < (1 - -x)⁻¹ := inv_pos.mpr (by linarith)
  have hnn : 0 ≤ ∑' n : ℕ, (((Dynamics.oneSidedWordSet (omegaSpace a b) (n + 1)).ncard : ℝ) -
      ((Dynamics.oneSidedWordSet (omegaSpace a b) n).ncard : ℝ)) * (-x) ^ n :=
    tsum_nonneg fun n ↦ mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr
      (Dynamics.ncard_oneSidedWordSet_monotone (omegaSpace a b) (Nat.le_succ n))))
      (pow_nonneg hr0 n)
  by_contra hnot
  linarith [mul_nonpos_of_nonneg_of_nonpos hnn (not_lt.mp hnot)]

/-- On `(-Real.exp (-symEntropy (omegaSpace a b)), 0)`, `kneadingDet a b` is strictly positive. -/
theorem kneadingDet_pos_of_mem_Ioo {a b : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hab : IsWeakAdmissible a b) {x : ℝ}
    (hx : x ∈ Ioo (-Real.exp (-symEntropy (omegaSpace a b))) 0) :
    0 < kneadingDet a b x :=
  kneadingDet_pos_of_mem_Ioc ha0 hb0 hab ⟨hx.1, hx.2.le⟩

/-- When `0 < symEntropy (omegaSpace a b)`, `-Real.exp (-symEntropy (omegaSpace a b))` is a root of
`kneadingDet a b` in `(-1, 0)`. -/
theorem kneadingDet_neg_exp_neg_symEntropy_eq_zero {a b : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hab : IsWeakAdmissible a b)
    (hpos : 0 < symEntropy (omegaSpace a b)) :
    let r₀ := Real.exp (-symEntropy (omegaSpace a b));
    -r₀ ∈ Ioo (-1 : ℝ) 0 ∧ kneadingDet a b (-r₀) = 0 := by
  intro r₀
  set h := symEntropy (omegaSpace a b)
  have hr₀_pos : 0 < r₀ := Real.exp_pos _
  have hr₀_lt : r₀ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
  have hmem : -r₀ ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
  refine ⟨hmem, ?_⟩
  set c := fun n ↦ (Dynamics.oneSidedWordSet (omegaSpace a b) n).ncard
  have hc_lb : ∀ n : ℕ, (r₀⁻¹) ^ n ≤ (c n : ℝ) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [c, Dynamics.ncard_oneSidedWordSet_zero (omegaSpace_nonempty a b)]
    · have hX_ne := omegaSpace_nonempty a b
      have hle_inf : h ≤ Dynamics.oneSidedLogWordSeq (omegaSpace a b) n / (n : ℝ) := by
        dsimp [h]
        rw [symEntropy_eq_sInf hX_ne (mapsTo_shift_omegaSpace a b 1)]
        exact csInf_le ⟨0, by
          rintro _ ⟨k, _, rfl⟩
          exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr
            ((Dynamics.oneSidedLogWordSeq_eq_log_of_nonempty hX_ne k).1))) (Nat.cast_nonneg k)⟩
          ⟨n, mem_Ici.mpr hn, rfl⟩
      have hmul : (n : ℝ) * h ≤ Dynamics.oneSidedLogWordSeq (omegaSpace a b) n := by
        linarith [(le_div_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mp hle_inf]
      calc (r₀⁻¹) ^ n = Real.exp ((n : ℝ) * h) := by
            dsimp [r₀]; rw [← Real.exp_neg, neg_neg, Real.exp_nat_mul]
        _ ≤ Real.exp (Dynamics.oneSidedLogWordSeq (omegaSpace a b) n) := Real.exp_le_exp.mpr hmul
        _ = (c n : ℝ) := (Dynamics.oneSidedLogWordSeq_eq_log_of_nonempty hX_ne n).2
  by_contra hne0
  set ε := |kneadingDet a b (-r₀)|
  have hε : 0 < ε := abs_pos.mpr hne0
  have h1mr₀ : 0 < 1 - r₀ := sub_pos.mpr hr₀_lt
  obtain ⟨N, hN⟩ := exists_nat_gt (((2 / ε + 1) / (1 - r₀) + 1) / (1 - r₀))
  have hpoly_val : 2 / ε < (1 - r₀) * ((1 - r₀) * (N : ℝ) - 1) := by
    have h1 := (div_lt_iff₀ h1mr₀).mp hN
    have h2 := (div_lt_iff₀ h1mr₀).mp (by linarith : (2 / ε + 1) / (1 - r₀) < (1 - r₀) * N - 1)
    linarith
  let P : ℝ → ℝ := fun r ↦ (1 - r₀) * ((1 - r) * (∑ n ∈ Finset.range N, (r / r₀) ^ n) - 1)
  have hP_cont : Continuous P := by fun_prop
  have hPr₀ : P r₀ = (1 - r₀) * ((1 - r₀) * (N : ℝ) - 1) := by simp [P, div_self hr₀_pos.ne']
  have hevP : ∀ᶠ r in 𝓝[<] r₀, 2 / ε < P r :=
    (hP_cont.continuousAt.eventually (lt_mem_nhds (hPr₀ ▸ hpoly_val))).filter_mono
      nhdsWithin_le_nhds
  have hK_cont : ContinuousAt (fun r : ℝ ↦ kneadingDet a b (-r)) r₀ :=
    ((continuousOn_kneadingDet a b).continuousAt
      (Ioo_mem_nhds hmem.1 (by linarith : -r₀ < 1))).comp continuous_neg.continuousAt
  have hevK : ∀ᶠ r in 𝓝[<] r₀, |kneadingDet a b (-r) - kneadingDet a b (-r₀)| < ε / 2 :=
    (hK_cont.eventually (Metric.ball_mem_nhds _ (half_pos hε))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, ⟨hrP, hrK⟩, hrIoo⟩ := ((hevP.and hevK).and (Ioo_mem_nhdsLT hr₀_pos)).exists
  have hr1 : r < 1 := hrIoo.2.trans hr₀_lt
  have hsum1 := summable_norm_complexity_pow a b hrIoo.1.le hrIoo.2
  have hsum0 : Summable fun n : ℕ ↦ (c n : ℝ) * r ^ n := by
    rw [← summable_nat_add_iff 1]
    exact (hsum1.mul_right r).congr fun n ↦ by dsimp [c]; rw [pow_succ]; ring
  have htsum0_eq : (∑' n : ℕ, (c n : ℝ) * r ^ n) = 1 + r * ∑' n : ℕ, (c (n + 1) : ℝ) * r ^ n := by
    rw [hsum0.tsum_eq_zero_add, show (c 0 : ℝ) = 1 by
      simp [c, Dynamics.ncard_oneSidedWordSet_zero (omegaSpace_nonempty a b)],
      pow_zero, mul_one, ← tsum_mul_left]
    congr 2; ext n; rw [pow_succ]; ring
  set D := ∑' n : ℕ, ((c (n + 1) : ℝ) - (c n : ℝ)) * r ^ n
  have hrD : r * D = (1 - r) * (∑' n : ℕ, (c n : ℝ) * r ^ n) - 1 := by
    have hD_eq : D = (∑' n : ℕ, (c (n + 1) : ℝ) * r ^ n) - ∑' n : ℕ, (c n : ℝ) * r ^ n := by
      dsimp [D]; simp_rw [sub_mul]; exact hsum1.tsum_sub hsum0
    rw [hD_eq]; linarith [htsum0_eq]
  have hD_nn : 0 ≤ D := tsum_nonneg fun n ↦ mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr
    (Dynamics.ncard_oneSidedWordSet_monotone (omegaSpace a b) (Nat.le_succ n))))
    (pow_nonneg hrIoo.1.le n)
  have hS_lb : (∑ n ∈ Finset.range N, (r / r₀) ^ n) ≤ ∑' n : ℕ, (c n : ℝ) * r ^ n :=
    (Finset.sum_le_sum fun n _ ↦ by
      rw [div_eq_mul_inv, mul_pow, mul_comm (r ^ n)]
      exact mul_le_mul_of_nonneg_right (hc_lb n) (pow_nonneg hrIoo.1.le n)).trans
      (hsum0.sum_le_tsum (Finset.range N) fun n _ ↦
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hrIoo.1.le n))
  have h1rD_gt : 2 / ε < (1 - r) * D := by
    have hs1 : P r ≤ (1 - r₀) * (r * D) := by
      dsimp [P]; rw [hrD]
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_right (mul_le_mul_of_nonneg_left hS_lb (by linarith)) 1) h1mr₀.le
    have hs2 : (1 - r₀) * (r * D) ≤ (1 - r) * D :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr1.le hD_nn) h1mr₀.le).trans
        (by rw [one_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hD_nn)
    exact hrP.trans_le (hs1.trans hs2)
  have hid := real_kneadingDet_mul_complexityDiff_eq ha0 hb0 hab hrIoo.1.le hrIoo.2
  dsimp only at hid
  have hKr_pos : 0 < kneadingDet a b (-r) :=
    kneadingDet_pos_of_mem_Ioo ha0 hb0 hab ⟨by linarith [hrIoo.2], by linarith [hrIoo.1]⟩
  have hprod_eq : ((1 - r) * D) * kneadingDet a b (-r) = 1 := by
    rw [mul_assoc, hid, mul_inv_cancel₀ (by linarith : 1 - r ≠ 0)]
  have hmul_gt : (2 / ε) * kneadingDet a b (-r) < 1 := by
    rw [← hprod_eq]; exact mul_lt_mul_of_pos_right h1rD_gt hKr_pos
  have hKr_lt : kneadingDet a b (-r) < ε / 2 := by
    have hmul' : 2 * kneadingDet a b (-r) < ε := by
      have h1 : (2 * kneadingDet a b (-r)) / ε < 1 := by rwa [← div_mul_eq_mul_div]
      simpa using (div_lt_iff₀ hε).mp h1
    linarith
  have htri := abs_sub_abs_le_abs_sub (kneadingDet a b (-r₀)) (kneadingDet a b (-r))
  rw [abs_sub_comm, abs_of_pos hKr_pos] at htri; dsimp [ε] at hrK hKr_lt; linarith

/-- Largest-negative-root entropy theorem (`\label{entropy}`, forward form). -/
theorem kneadingDet_largest_neg_root {a b : ℕ → Sym}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hab : IsWeakAdmissible a b)
    (hpos : 0 < symEntropy (omegaSpace a b)) :
    let t' := Real.exp (symEntropy (omegaSpace a b))
    1 < t' ∧ -1 / t' ∈ Ioo (-1 : ℝ) 0 ∧ kneadingDet a b (-1 / t') = 0 ∧
      (∀ z ∈ Ioo (-1 / t') 0, 0 < kneadingDet a b z) ∧
      symEntropy (omegaSpace a b) = Real.log t' := by
  intro t'
  have ht'_eq : -1 / t' = -Real.exp (-symEntropy (omegaSpace a b)) := by
    dsimp [t']; rw [Real.exp_neg, neg_div, one_div]
  obtain ⟨hmem, hroot⟩ := kneadingDet_neg_exp_neg_symEntropy_eq_zero ha0 hb0 hab hpos
  exact ⟨Real.one_lt_exp_iff.mpr hpos, ht'_eq ▸ hmem, ht'_eq ▸ hroot,
    fun z hz ↦ kneadingDet_pos_of_mem_Ioo ha0 hb0 hab (ht'_eq ▸ hz), (Real.log_exp _).symm⟩

/-- Largest-negative-root entropy theorem (`\label{entropy}`, converse characterization). -/
theorem symEntropy_eq_log_of_largest_neg_root {a b : ℕ → Sym} {t' : ℝ}
    (ha0 : a 0 = .one) (hb0 : b 0 = .two) (hab : IsWeakAdmissible a b)
    (ht' : 1 < t') (hroot : kneadingDet a b (-1 / t') = 0)
    (hno : ∀ z ∈ Ioo (-1 / t') 0, kneadingDet a b z ≠ 0) :
    symEntropy (omegaSpace a b) = Real.log t' := by
  set h := symEntropy (omegaSpace a b); set r₀ := Real.exp (-h)
  have ht'_pos : 0 < t' := zero_lt_one.trans ht'
  have h1t_lt : 1 / t' < 1 := (div_lt_one ht'_pos).mpr ht'
  have hr₀_le : r₀ ≤ 1 / t' := by
    by_contra hgt
    have hlt : ‖((-1 / t' : ℝ) : ℂ)‖ < r₀ := by
      rw [Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
        abs_of_pos (one_div_pos.mpr ht'_pos)]
      exact not_le.mp hgt
    exact kneadingDetComplex_ne_zero_of_norm_lt ha0 hb0 hab hlt
      (by rw [← ofReal_kneadingDet, hroot, Complex.ofReal_zero])
  have hpos : 0 < h := by
    by_contra hle
    have hh0 : h = 0 := le_antisymm (not_lt.mp hle) (symEntropy_nonneg (omegaSpace_nonempty a b))
    have hr₀1 : r₀ = 1 := by simp [r₀, hh0]
    linarith
  have h1t_le : 1 / t' ≤ r₀ := by
    by_contra hgt
    have hmem : -r₀ ∈ Ioo (-1 / t') 0 := by
      rw [neg_div]; exact ⟨by linarith [not_le.mp hgt], by linarith [Real.exp_pos (-h)]⟩
    exact hno (-r₀) hmem (kneadingDet_neg_exp_neg_symEntropy_eq_zero ha0 hb0 hab hpos).2
  have hlog := congr_arg Real.log (show Real.exp (-h) = t'⁻¹ by
    rw [← one_div]; exact le_antisymm hr₀_le h1t_le)
  rw [Real.log_exp, Real.log_inv] at hlog; linarith

/-! ### 3. Continuity of `symEntropy` on weak-admissible pairs -/

/-- `altLt` is an open relation on `(ℕ → Sym) × (ℕ → Sym)`. -/
theorem isOpen_altLt : IsOpen {p : (ℕ → Sym) × (ℕ → Sym) | altLt p.1 p.2} := by
  rw [isOpen_iff_forall_mem_open]; rintro ⟨u, v⟩ huv
  obtain ⟨M, hM⟩ := exists_prefix_of_altLt huv
  refine ⟨(fun p : (ℕ → Sym) × (ℕ → Sym) ↦ (prefixWord p.1 M, prefixWord p.2 M)) ⁻¹'
    {(prefixWord u M, prefixWord v M)}, fun p hp ↦ ?_, ?_, rfl⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (mem_singleton_iff.mp hp); exact hM p.1 p.2 h1 h2
  · exact (isOpen_discrete _).preimage (((continuous_prefixWord M).comp continuous_fst).prodMk
      ((continuous_prefixWord M).comp continuous_snd))

/-- `IsWeakAdmissible` defines a closed subset of `(ℕ → Sym) × (ℕ → Sym)`. -/
theorem isClosed_isWeakAdmissible :
    IsClosed {p : (ℕ → Sym) × (ℕ → Sym) | IsWeakAdmissible p.1 p.2} := by
  have heq : {p : (ℕ → Sym) × (ℕ → Sym) | IsWeakAdmissible p.1 p.2} =
      (⋂ n : ℕ, ((fun p : (ℕ → Sym) × (ℕ → Sym) ↦ (p.1, shift n p.1)) ⁻¹' {q | altLt q.1 q.2} ∩
        (fun p : (ℕ → Sym) × (ℕ → Sym) ↦ (shift n p.1, p.2)) ⁻¹' {q | altLt q.1 q.2})ᶜ) ∩
      (⋂ n : ℕ, ((fun p : (ℕ → Sym) × (ℕ → Sym) ↦ (p.1, shift n p.2)) ⁻¹' {q | altLt q.1 q.2} ∩
        (fun p : (ℕ → Sym) × (ℕ → Sym) ↦ (shift n p.2, p.2)) ⁻¹' {q | altLt q.1 q.2})ᶜ) := by
    ext ⟨u, v⟩
    simp only [mem_ofPred_eq, isWeakAdmissible_def, mem_omegaSpace_iff, mem_inter_iff, mem_iInter,
      mem_compl_iff, mem_preimage, not_and]
  rw [heq]
  exact (isClosed_iInter fun n ↦ ((isOpen_altLt.preimage
    (continuous_fst.prodMk ((continuous_shift n).comp continuous_fst))).inter
    (isOpen_altLt.preimage
      (((continuous_shift n).comp continuous_fst).prodMk continuous_snd))).isClosed_compl).inter
    (isClosed_iInter fun n ↦ ((isOpen_altLt.preimage
      (continuous_fst.prodMk ((continuous_shift n).comp continuous_snd))).inter
      (isOpen_altLt.preimage
        (((continuous_shift n).comp continuous_snd).prodMk continuous_snd))).isClosed_compl)

private theorem eventually_oneSidedWordSet_subset (u₀ w₀ : ℕ → Sym) (n : ℕ) :
    ∀ᶠ p : (ℕ → Sym) × (ℕ → Sym) in 𝓝 (u₀, w₀),
      Dynamics.oneSidedWordSet (omegaSpace p.1 p.2) n ⊆
        Dynamics.oneSidedWordSet (omegaSpace u₀ w₀) n := by
  classical
  have hsingle : ∀ v : Fin n → Sym, v ∉ Dynamics.oneSidedWordSet (omegaSpace u₀ w₀) n →
      ∀ᶠ p : (ℕ → Sym) × (ℕ → Sym) in 𝓝 (u₀, w₀),
        v ∉ Dynamics.oneSidedWordSet (omegaSpace p.1 p.2) n := fun v hv ↦ by
    let K : Set (ℕ → Sym) := {x | prefixWord x n = v}
    have hK_comp : IsCompact K :=
      ((isClosed_discrete ({v} : Set (Fin n → Sym))).preimage (continuous_prefixWord n)).isCompact
    have hex : ∀ x : K, ∃ m M : ℕ, ∀ (y u w : ℕ → Sym),
        prefixWord y (m + M) = prefixWord x.1 (m + M) →
        prefixWord u M = prefixWord u₀ M → prefixWord w M = prefixWord w₀ M →
        altLt u (shift m y) ∧ altLt (shift m y) w := fun ⟨x, hxK⟩ ↦ by
      have hx_not : x ∉ omegaSpace u₀ w₀ := fun hx ↦ hv ⟨x, hx, fun k ↦ congr_fun hxK k⟩
      rw [mem_omegaSpace_iff] at hx_not; push Not at hx_not
      obtain ⟨m, hm1, hm2⟩ := hx_not
      obtain ⟨M₁, hM₁⟩ := exists_prefix_of_altLt hm1
      obtain ⟨M₂, hM₂⟩ := exists_prefix_of_altLt hm2
      exact ⟨m, max M₁ M₂, fun y u w hy hu hw ↦
        ⟨hM₁ u (shift m y)
          (prefixWord_eq_iff.mpr fun j hj ↦
            prefixWord_eq_iff.mp hu j (hj.trans_le (le_max_left _ _)))
          (prefixWord_eq_iff.mpr fun j hj ↦ prefixWord_eq_iff.mp hy (m + j) (by omega)),
         hM₂ (shift m y) w
          (prefixWord_eq_iff.mpr fun j hj ↦ prefixWord_eq_iff.mp hy (m + j) (by omega))
          (prefixWord_eq_iff.mpr fun j hj ↦
            prefixWord_eq_iff.mp hw j (hj.trans_le (le_max_right _ _)))⟩⟩
    choose m_of M_of hspec using hex
    let U : K → Set (ℕ → Sym) := fun x ↦
      (fun y ↦ prefixWord y (m_of x + M_of x)) ⁻¹' {prefixWord x.1 (m_of x + M_of x)}
    have hU_open : ∀ x : K, IsOpen (U x) := fun x ↦
      (isOpen_discrete _).preimage (continuous_prefixWord _)
    obtain ⟨t, ht_cov⟩ := hK_comp.elim_finite_subcover U hU_open
      (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, rfl⟩)
    let L := t.sup M_of
    have hnhds : ((fun p : (ℕ → Sym) × (ℕ → Sym) ↦ (prefixWord p.1 L, prefixWord p.2 L)) ⁻¹'
        {(prefixWord u₀ L, prefixWord w₀ L)}) ∈ 𝓝 (u₀, w₀) :=
      ((isOpen_discrete _).preimage (((continuous_prefixWord L).comp continuous_fst).prodMk
        ((continuous_prefixWord L).comp continuous_snd))).mem_nhds
        (mem_singleton_iff.mpr rfl)
    filter_upwards [hnhds] with p hp ⟨y, hy_om, hy_v⟩
    obtain ⟨huL, hwL⟩ := Prod.mk.inj (mem_singleton_iff.mp hp)
    obtain ⟨x, hxt, hyU⟩ := mem_iUnion₂.mp (ht_cov (funext hy_v : y ∈ K))
    have hMx : M_of x ≤ L := Finset.le_sup hxt
    exact hy_om (m_of x) (hspec x y p.1 p.2 hyU
      (prefixWord_eq_iff.mpr fun j hj ↦ prefixWord_eq_iff.mp huL j (hj.trans_le hMx))
      (prefixWord_eq_iff.mpr fun j hj ↦ prefixWord_eq_iff.mp hwL j (hj.trans_le hMx)))
  have hall := (eventually_all_finset ((Finset.univ : Finset (Fin n → Sym)).filter
    fun v ↦ v ∉ Dynamics.oneSidedWordSet (omegaSpace u₀ w₀) n)).mpr
    fun v hv ↦ hsingle v (Finset.mem_filter.mp hv).2
  filter_upwards [hall] with p hp v hv
  by_contra hv0; exact hp v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0⟩) hv

/-- `p ↦ symEntropy (omegaSpace p.1 p.2)` is upper semicontinuous everywhere on
`(ℕ → Sym) × (ℕ → Sym)`. -/
theorem upperSemicontinuous_symEntropy_omegaSpace :
    UpperSemicontinuous fun p : (ℕ → Sym) × (ℕ → Sym) ↦ symEntropy (omegaSpace p.1 p.2) := by
  rintro ⟨u₀, w₀⟩ y hy
  change symEntropy (omegaSpace u₀ w₀) < y at hy
  rw [symEntropy_eq_sInf (omegaSpace_nonempty u₀ w₀) (mapsTo_shift_omegaSpace u₀ w₀ 1)] at hy
  have hne_sInf : ((fun n : ℕ ↦ Dynamics.oneSidedLogWordSeq (omegaSpace u₀ w₀) n / (n : ℝ)) ''
      Ici 1).Nonempty := ⟨_, 1, mem_Ici.mpr le_rfl, rfl⟩
  obtain ⟨_, ⟨n, hn1, rfl⟩, hn_lt⟩ := exists_lt_of_csInf_lt hne_sInf hy
  filter_upwards [eventually_oneSidedWordSet_subset u₀ w₀ n] with p hsub
  have hu_ne := omegaSpace_nonempty p.1 p.2
  have hle_inf : symEntropy (omegaSpace p.1 p.2) ≤
      Dynamics.oneSidedLogWordSeq (omegaSpace p.1 p.2) n / (n : ℝ) := by
    rw [symEntropy_eq_sInf hu_ne (mapsTo_shift_omegaSpace p.1 p.2 1)]
    exact csInf_le ⟨0, by
      rintro _ ⟨k, _, rfl⟩
      exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr
        ((Dynamics.oneSidedLogWordSeq_eq_log_of_nonempty hu_ne k).1))) (Nat.cast_nonneg k)⟩
      ⟨n, hn1, rfl⟩
  have hcard_le := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hcard_pos : (0 : ℝ) < (Dynamics.oneSidedWordSet (omegaSpace p.1 p.2) n).ncard :=
    Nat.cast_pos.mpr (Dynamics.oneSidedLogWordSeq_eq_log_of_nonempty hu_ne n).1
  exact (hle_inf.trans (div_le_div_of_nonneg_right
    (Real.log_le_log hcard_pos (Nat.cast_le.mpr hcard_le)) (Nat.cast_nonneg n))).trans_lt hn_lt

private theorem norm_kneadingDetComplex_sub_le_of_prefix_eq {u w u₀ w₀ : ℕ → Sym} {L : ℕ}
    (hu : prefixWord u L = prefixWord u₀ L) (hw : prefixWord w L = prefixWord w₀ L)
    {z : ℂ} {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (hzR : ‖z‖ ≤ R) :
    ‖kneadingDetComplex u w z - kneadingDetComplex u₀ w₀ z‖ ≤ 2 * R ^ L / (1 - R) := by
  have hz1 : ‖z‖ < 1 := hzR.trans_lt hR1
  have hs1 := (summable_norm_kneadingDetComplex u w hz1).of_norm
  have hs0 := (summable_norm_kneadingDetComplex u₀ w₀ hz1).of_norm
  rw [kneadingDetComplex_def, kneadingDetComplex_def, ← hs1.tsum_sub hs0,
    ← (hs1.sub hs0).sum_add_tsum_nat_add L, Finset.sum_eq_zero (fun i hi ↦ by
      rw [prefixWord_eq_iff.mp hw i (Finset.mem_range.mp hi),
        prefixWord_eq_iff.mp hu i (Finset.mem_range.mp hi), sub_self]), zero_add]
  have hsn := ((hs1.sub hs0).comp_injective (add_left_injective L)).norm
  refine (norm_tsum_le_tsum_norm hsn).trans ((Summable.tsum_le_tsum (fun k ↦ ?_) hsn
    ((summable_geometric_of_lt_one hR0 hR1).mul_left (2 * R ^ L))).trans ?_)
  · simp only [Function.comp_def]
    rw [← sub_mul, norm_mul, norm_pow]
    have hcoeff : ‖(((w (k + L)).toReal - (u (k + L)).toReal : ℝ) : ℂ) -
        (((w₀ (k + L)).toReal - (u₀ (k + L)).toReal : ℝ) : ℂ)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        linarith [norm_coeff_le_one u w (k + L), norm_coeff_le_one u₀ w₀ (k + L)])
    calc _ ≤ 2 * R ^ (k + L) := mul_le_mul hcoeff (pow_le_pow_left₀ (norm_nonneg z) hzR _)
          (pow_nonneg (norm_nonneg z) _) zero_le_two
      _ = 2 * R ^ L * R ^ k := by rw [pow_add]; ring
  · rw [tsum_mul_left, tsum_geometric_of_lt_one hR0 hR1, div_eq_mul_inv]

/-- `p ↦ symEntropy (omegaSpace p.1 p.2)` is continuous on the space of weak-admissible pairs
`{p | p.1 0 = .one ∧ p.2 0 = .two ∧ IsWeakAdmissible p.1 p.2}`. -/
theorem continuousOn_symEntropy_isWeakAdmissible :
    ContinuousOn (fun p : (ℕ → Sym) × (ℕ → Sym) ↦ symEntropy (omegaSpace p.1 p.2))
      {p | p.1 0 = .one ∧ p.2 0 = .two ∧ IsWeakAdmissible p.1 p.2} := by
  set S : Set ((ℕ → Sym) × (ℕ → Sym)) :=
    {p | p.1 0 = .one ∧ p.2 0 = .two ∧ IsWeakAdmissible p.1 p.2}
  intro ⟨u₀, w₀⟩ ⟨hu₀0, hw₀0, hab₀⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  set h₀ := symEntropy (omegaSpace u₀ w₀)
  have hev_upper : ∀ᶠ p in 𝓝[S] (u₀, w₀), symEntropy (omegaSpace p.1 p.2) < h₀ + ε :=
    (upperSemicontinuous_symEntropy_omegaSpace (u₀, w₀) (h₀ + ε) (by linarith)).filter_mono
      nhdsWithin_le_nhds
  have hev_lower : ∀ᶠ p in 𝓝[S] (u₀, w₀), h₀ - ε < symEntropy (omegaSpace p.1 p.2) := by
    rcases lt_or_ge (h₀ - ε) 0 with hlt0 | hge0
    · exact Eventually.of_forall fun p ↦ hlt0.trans_le (symEntropy_nonneg (omegaSpace_nonempty _ _))
    · have hh₀_pos : 0 < h₀ := by linarith
      set y' := h₀ - ε / 2
      set r₀ := Real.exp (-h₀)
      have hr₀_pos : 0 < r₀ := Real.exp_pos _
      have hr₀_lt1 : r₀ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh₀_pos)
      have hr₀_lty : r₀ < Real.exp (-y') := Real.exp_lt_exp.mpr (by dsimp [y']; linarith)
      set z₀ : ℂ := ((-r₀ : ℝ) : ℂ)
      have hz₀_norm : ‖z₀‖ = r₀ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr₀_pos]
      have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, hz₀_norm]; exact hr₀_lt1
      set F₀ := kneadingDetComplex u₀ w₀
      have hF₀_an := analyticOnNhd_kneadingDetComplex u₀ w₀
      have hF₀_z₀ : F₀ z₀ = 0 := by
        dsimp [F₀, z₀]
        rw [← ofReal_kneadingDet,
          (kneadingDet_neg_exp_neg_symEntropy_eq_zero hu₀0 hw₀0 hab₀ hh₀_pos).2,
          Complex.ofReal_zero]
      have hnot_ev0 : ¬ ∀ᶠ z in 𝓝 z₀, F₀ z = 0 := fun hev0 ↦ one_ne_zero <| by
        have hzero := hF₀_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball 0 1).isPreconnected hz₀_ball hev0 (mem_ball_self zero_lt_one)
        rwa [kneadingDetComplex_zero hu₀0 hw₀0] at hzero
      have hpunc := (hF₀_an z₀ hz₀_ball).eventually_eq_zero_or_eventually_ne_zero.resolve_left
        hnot_ev0
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpunc
      obtain ⟨δ₁, hδ₁_pos, hδ₁_ne⟩ := hpunc
      set δ := min (δ₁ / 2) (min ((1 - r₀) / 2) ((Real.exp (-y') - r₀) / 2))
      have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (lt_min (by linarith) (by linarith))
      have hδ_lt_δ₁ : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
      have hδ_le_r : δ ≤ (1 - r₀) / 2 :=
        (min_le_right (δ₁ / 2) _).trans (min_le_left ((1 - r₀) / 2) _)
      have hδ_le_y : δ ≤ (Real.exp (-y') - r₀) / 2 :=
        (min_le_right (δ₁ / 2) _).trans (min_le_right ((1 - r₀) / 2) _)
      have hR_lt1 : r₀ + δ < 1 := by linarith
      have hR_lty : r₀ + δ < Real.exp (-y') := by linarith
      have hcb_sub : Metric.closedBall z₀ δ ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
        rw [mem_closedBall, dist_eq_norm] at hz; rw [mem_ball_zero_iff]
        calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
          _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
          _ ≤ r₀ + δ := by linarith [hz₀_norm]
          _ < 1 := hR_lt1
      obtain ⟨ζ₀, hζ₀_sph, hζ₀_min⟩ := (isCompact_sphere z₀ δ).exists_isMinOn
        ⟨z₀ + (δ : ℂ), by simp [abs_of_pos hδ_pos]⟩
        (((continuousOn_kneadingDetComplex u₀ w₀).mono
          (sphere_subset_closedBall.trans hcb_sub)).norm)
      set m := ‖F₀ ζ₀‖
      have hm_pos : 0 < m := by
        have hdist : dist ζ₀ z₀ = δ := mem_sphere.mp hζ₀_sph
        exact norm_pos_iff.mpr (hδ₁_ne (hdist.trans_lt hδ_lt_δ₁) fun heq ↦ by
          rw [heq, dist_self] at hdist; linarith)
      set R := r₀ + δ
      have hR_pos : 0 < R := by positivity
      have h1R : 0 < 1 - R := sub_pos.mpr hR_lt1
      obtain ⟨L, hRL⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < m / 4 * (1 - R) / 2) hR_lt1
      have htail_lt : 2 * R ^ L / (1 - R) < m / 2 := by
        have h2 : 2 * R ^ L / (1 - R) < m / 4 := (div_lt_iff₀ h1R).mpr (by linarith)
        linarith
      have hnhds_L : ((fun p : (ℕ → Sym) × (ℕ → Sym) ↦ (prefixWord p.1 L, prefixWord p.2 L)) ⁻¹'
          {(prefixWord u₀ L, prefixWord w₀ L)}) ∈ 𝓝[S] (u₀, w₀) :=
        nhdsWithin_le_nhds (((isOpen_discrete _).preimage
          (((continuous_prefixWord L).comp continuous_fst).prodMk
            ((continuous_prefixWord L).comp continuous_snd))).mem_nhds
          (mem_singleton_iff.mpr rfl))
      filter_upwards [self_mem_nhdsWithin, hnhds_L] with p hpS hpL
      obtain ⟨hu0, hw0, hab⟩ := hpS
      obtain ⟨huL, hwL⟩ := Prod.mk.inj (mem_singleton_iff.mp hpL)
      set F := kneadingDetComplex p.1 p.2
      have hdiff_lt : ∀ z ∈ Metric.closedBall z₀ δ, ‖F z - F₀ z‖ < m / 2 := fun z hz ↦ by
        rw [mem_closedBall, dist_eq_norm] at hz
        have hzR : ‖z‖ ≤ R := by
          calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
            _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
            _ ≤ R := by dsimp [R]; linarith [hz₀_norm]
        exact (norm_kneadingDetComplex_sub_le_of_prefix_eq huL hwL hR_pos.le hR_lt1 hzR).trans_lt
          htail_lt
      have hex_zero : ∃ z₁ ∈ Metric.closedBall z₀ δ, F z₁ = 0 := by
        by_contra hno_zero; push Not at hno_zero
        let G : ℂ → ℂ := fun z ↦ (F z)⁻¹
        have hG_diff : DifferentiableOn ℂ G (Metric.closedBall z₀ δ) := fun z hz ↦
          (((differentiableOn_kneadingDetComplex p.1 p.2).mono hcb_sub) z hz).inv (hno_zero z hz)
        have hG_dc : DiffContOnCl ℂ G (Metric.ball z₀ δ) :=
          ⟨hG_diff.mono ball_subset_closedBall,
            (closure_ball z₀ hδ_pos.ne').symm ▸ hG_diff.continuousOn⟩
        have hG_fr : ∀ z ∈ frontier (Metric.ball z₀ δ), ‖G z‖ ≤ (m / 2)⁻¹ := by
          rw [frontier_ball z₀ hδ_pos.ne']; intro z hz
          have hm_z : m ≤ ‖F₀ z‖ := hζ₀_min hz
          have hd_z := hdiff_lt z (sphere_subset_closedBall hz)
          have htri := norm_sub_norm_le (F₀ z) (F₀ z - F z)
          rw [sub_sub_cancel, norm_sub_rev] at htri
          dsimp [G]; rw [norm_inv]
          have hFz_pos : 0 < ‖F z‖ := by linarith
          exact (inv_le_inv₀ hFz_pos (by positivity)).mpr (by linarith)
        have hGz₀_le := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hG_dc hG_fr
          (by rw [closure_ball z₀ hδ_pos.ne']; exact mem_closedBall_self hδ_pos.le)
        have hFz₀_lt : ‖F z₀‖ < m / 2 := by
          simpa [hF₀_z₀] using hdiff_lt z₀ (mem_closedBall_self hδ_pos.le)
        have hFz₀_pos : 0 < ‖F z₀‖ := norm_pos_iff.mpr (hno_zero z₀ (mem_closedBall_self hδ_pos.le))
        have hGz₀_gt : (m / 2)⁻¹ < ‖G z₀‖ := by
          dsimp [G]; rw [norm_inv]; exact (inv_lt_inv₀ (by positivity) hFz₀_pos).mpr hFz₀_lt
        linarith
      obtain ⟨z₁, hz₁_cb, hFz₁⟩ := hex_zero
      have hnorm_ge : Real.exp (-symEntropy (omegaSpace p.1 p.2)) ≤ ‖z₁‖ := by
        by_contra hlt
        exact kneadingDetComplex_ne_zero_of_norm_lt hu0 hw0 hab (not_le.mp hlt) hFz₁
      have hnorm_le : ‖z₁‖ ≤ r₀ + δ := by
        rw [mem_closedBall, dist_eq_norm] at hz₁_cb
        calc ‖z₁‖ = ‖z₀ + (z₁ - z₀)‖ := by ring_nf
          _ ≤ ‖z₀‖ + ‖z₁ - z₀‖ := norm_add_le _ _
          _ ≤ r₀ + δ := by linarith [hz₀_norm]
      have hexp_lt := (hnorm_ge.trans hnorm_le).trans_lt hR_lty
      have hy'_lt_ent := Real.exp_lt_exp.mp hexp_lt
      dsimp [y'] at hy'_lt_ent; linarith
  filter_upwards [hev_upper, hev_lower] with p hup hlo
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-! ### 4. Entropy plateau strictly containing a survivor plateau -/

/-- Periodic left boundary `a = (112)^∞` of the entropy plateau example. -/
def exEntropyPlateauLeft : ℕ → Sym :=
  periodicWord (by decide : 1 ≤ 3) ![.one, .one, .two]

theorem exEntropyPlateauLeft_def :
    exEntropyPlateauLeft = periodicWord (by decide : 1 ≤ 3) ![.one, .one, .two] := rfl

/-- Periodic right boundary `b = (221)^∞` of the survivor plateau inside the entropy plateau. -/
def exEntropyPlateauBaseRight : ℕ → Sym :=
  periodicWord (by decide : 1 ≤ 3) ![.two, .two, .one]

theorem exEntropyPlateauBaseRight_def :
    exEntropyPlateauBaseRight = periodicWord (by decide : 1 ≤ 3) ![.two, .two, .one] := rfl

/-- Periodic upper endpoint `b_h^+ = (221112)^∞` of the entropy plateau example. -/
def exEntropyPlateauRightPlus : ℕ → Sym :=
  periodicWord (by decide : 1 ≤ 6) ![.two, .two, .one, .one, .one, .two]

theorem exEntropyPlateauRightPlus_def :
    exEntropyPlateauRightPlus =
      periodicWord (by decide : 1 ≤ 6) ![.two, .two, .one, .one, .one, .two] := rfl

/-- Preperiodic lower endpoint `b_h^- = 221(221112)^∞` of the entropy plateau example. -/
def exEntropyPlateauRightMinus : ℕ → Sym :=
  prependWord ![.two, .two, .one] exEntropyPlateauRightPlus

theorem exEntropyPlateauRightMinus_def :
    exEntropyPlateauRightMinus =
      prependWord ![.two, .two, .one] exEntropyPlateauRightPlus := rfl

private theorem altLt_by_index {u v : ℕ → Sym} (k : ℕ) (heq : ∀ j < k, u j = v j)
    (hstep : (Even k ∧ u k < v k) ∨ (Odd k ∧ v k < u k)) : altLt u v :=
  ⟨k, heq, hstep⟩

private theorem exEntropyPlateauLeft_mem_of_two_two {b : ℕ → Sym}
    (hb0 : b 0 = .two) (hb1 : b 1 = .two) :
    exEntropyPlateauLeft ∈ omegaSpace exEntropyPlateauLeft b := by
  have hper : shift 3 exEntropyPlateauLeft = exEntropyPlateauLeft := shift_periodicWord_self _ _
  intro m ⟨h1, h2⟩; rw [shift_mod_of_shift_eq hper m] at h1 h2
  have hm := Nat.mod_lt m (by omega : 0 < 3); interval_cases m % 3
  · exact altLt_irrefl _ (by simpa using h1)
  · exact altLt_asymm h1 (altLt_by_index 1 (fun j hj ↦ by interval_cases j; decide)
      (Or.inr ⟨⟨0, rfl⟩, by decide⟩))
  · exact altLt_asymm h2 (altLt_by_index 1 (fun j hj ↦ by interval_cases j; exact hb0)
      (Or.inr ⟨⟨0, rfl⟩, by rw [hb1]; decide⟩))

private theorem symPlateau_exEntropyPlateauBase :
    IsWeakAdmissible exEntropyPlateauLeft exEntropyPlateauBaseRight ∧
      symPlateau exEntropyPlateauLeft exEntropyPlateauBaseRight =
        {ε | altLt (prependWord ![.two, .two, .one, .two, .two, .one] exEntropyPlateauLeft) ε ∧
          altLe ε exEntropyPlateauBaseRight} := by
  have hperR : shift 3 exEntropyPlateauBaseRight = exEntropyPlateauBaseRight :=
    shift_periodicWord_self _ _
  have hw : IsWeakAdmissible exEntropyPlateauLeft exEntropyPlateauBaseRight :=
    ⟨exEntropyPlateauLeft_mem_of_two_two (by decide) (by decide), fun m ⟨h1, h2⟩ ↦ by
      rw [shift_mod_of_shift_eq hperR m] at h1 h2
      have hm := Nat.mod_lt m (by omega : 0 < 3); interval_cases m % 3
      · exact altLt_irrefl _ (by simpa using h2)
      · exact altLt_asymm h2 (altLt_by_index 1 (fun j hj ↦ by interval_cases j; decide)
          (Or.inr ⟨⟨0, rfl⟩, by decide⟩))
      · exact altLt_asymm h1 (altLt_by_index 1 (fun j hj ↦ by interval_cases j; decide)
          (Or.inr ⟨⟨0, rfl⟩, by decide⟩))⟩
  have hev : evenSelfReturn exEntropyPlateauBaseRight = ((6 : ℕ) : ℕ∞) :=
    evenSelfReturn_eq_natCast_iff.mpr ⟨by omega, ⟨3, rfl⟩,
      by rw [show (6 : ℕ) = 3 + 3 by rfl, shift_add, hperR, hperR],
      fun r hr1 hr6 ⟨j, hrj⟩ hp ↦ by
        rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl <;> subst hrj <;>
          [have := congr_fun hp 0; have := congr_fun hp 1] <;> revert this <;> decide⟩
  have hod : oddLeftArrival exEntropyPlateauLeft exEntropyPlateauBaseRight = ⊤ :=
    oddLeftArrival_eq_top_iff.mpr fun r _ hsh ↦ by
      rw [shift_mod_of_shift_eq hperR r] at hsh
      have hr := Nat.mod_lt r (by omega : 0 < 3)
      interval_cases r % 3 <;>
        [have := congr_fun hsh 0; have := congr_fun hsh 0; have := congr_fun hsh 1] <;>
        revert this <;> decide
  have hret :
      plateauReturnTime exEntropyPlateauLeft exEntropyPlateauBaseRight = ((6 : ℕ) : ℕ∞) := by
    rw [plateauReturnTime_def, hev, hod]; rfl
  have hp := (symPlateau_of_plateauReturnTime_eq_natCast (by decide) (by decide) hw hret).2.2.2.2.2
  have hL : plateauLeftEndpoint exEntropyPlateauLeft exEntropyPlateauBaseRight 6 =
      prependWord ![.two, .two, .one, .two, .two, .one] exEntropyPlateauLeft := by
    rw [plateauLeftEndpoint_of_even _ _ ⟨3, rfl⟩]; congr 1; ext i; fin_cases i <;> decide
  exact ⟨hw, hL ▸ hp⟩

private theorem isWeakAdmissible_exEntropyPlateauRightPlus :
    IsWeakAdmissible exEntropyPlateauLeft exEntropyPlateauRightPlus := by
  refine ⟨exEntropyPlateauLeft_mem_of_two_two (by decide) (by decide), fun m ⟨h1, h2⟩ ↦ ?_⟩
  have hper : shift 6 exEntropyPlateauRightPlus = exEntropyPlateauRightPlus :=
    shift_periodicWord_self _ _
  rw [shift_mod_of_shift_eq hper m] at h1 h2
  have hm := Nat.mod_lt m (by omega : 0 < 6); interval_cases m % 6
  · exact altLt_irrefl _ (by simpa using h2)
  · exact altLt_asymm h2 (altLt_by_index 1 (fun j hj ↦ by interval_cases j; decide)
      (Or.inr ⟨⟨0, rfl⟩, by decide⟩))
  · exact altLt_asymm h1 (altLt_by_index 2 (fun j hj ↦ by interval_cases j <;> decide)
      (Or.inl ⟨⟨1, rfl⟩, by decide⟩))
  · exact altLt_asymm h1 (altLt_by_index 3 (fun j hj ↦ by interval_cases j <;> decide)
      (Or.inr ⟨⟨1, rfl⟩, by decide⟩))
  · exact altLt_asymm h1 (altLt_by_index 1 (fun j hj ↦ by interval_cases j; decide)
      (Or.inr ⟨⟨0, rfl⟩, by decide⟩))
  · exact altLt_asymm h2 (altLt_by_index 2 (fun j hj ↦ by interval_cases j <;> decide)
      (Or.inl ⟨⟨1, rfl⟩, by decide⟩))

private theorem exEntropyPlateau_order_chain :
    altLt exEntropyPlateauRightMinus
      (prependWord ![.two, .two, .one, .two, .two, .one] exEntropyPlateauLeft) ∧
    altLt (prependWord ![.two, .two, .one, .two, .two, .one] exEntropyPlateauLeft)
      exEntropyPlateauBaseRight ∧
    altLt exEntropyPlateauBaseRight (prependWord ![.two, .two, .one] exEntropyPlateauLeft) ∧
    altLt (prependWord ![.two, .two, .one] exEntropyPlateauLeft) exEntropyPlateauRightPlus :=
  ⟨altLt_by_index 9 (fun j hj ↦ by interval_cases j <;> decide) (Or.inr ⟨⟨4, rfl⟩, by decide⟩),
   altLt_by_index 6 (fun j hj ↦ by interval_cases j <;> decide) (Or.inl ⟨⟨3, rfl⟩, by decide⟩),
   altLt_by_index 3 (fun j hj ↦ by interval_cases j <;> decide) (Or.inr ⟨⟨1, rfl⟩, by decide⟩),
   altLt_by_index 6 (fun j hj ↦ by interval_cases j <;> decide) (Or.inl ⟨⟨3, rfl⟩, by decide⟩)⟩

private theorem isWeakAdmissible_exEntropyPlateauRightMinus :
    IsWeakAdmissible exEntropyPlateauLeft exEntropyPlateauRightMinus := by
  obtain ⟨c1, c2, c3, c4⟩ := exEntropyPlateau_order_chain
  have hlt := altLt_trans c1 (altLt_trans c2 (altLt_trans c3 c4))
  refine ⟨exEntropyPlateauLeft_mem_of_two_two (by decide) (by decide), fun m ⟨h1, h2⟩ ↦ ?_⟩
  by_cases hm3 : m < 3
  · interval_cases m
    · exact altLt_irrefl _ (by simpa using h2)
    · exact altLt_asymm h2 (altLt_by_index 1 (fun j hj ↦ by interval_cases j; decide)
        (Or.inr ⟨⟨0, rfl⟩, by decide⟩))
    · exact altLt_asymm h1 (altLt_by_index 1 (fun j hj ↦ by interval_cases j; decide)
        (Or.inr ⟨⟨0, rfl⟩, by decide⟩))
  · have hsh : shift m exEntropyPlateauRightMinus = shift (m - 3) exEntropyPlateauRightPlus := by
      rw [exEntropyPlateauRightMinus_def]
      conv_lhs => rw [show m = 3 + (m - 3) by omega, shift_add, shift_prependWord]
    exact omegaSpace_anti_left_mono_right (altLe_refl _) (altLe_of_altLt hlt)
      isWeakAdmissible_exEntropyPlateauRightPlus.2 (m - 3) (by rwa [← hsh])

private theorem blockTwoSeq_mem_omegaSpace (s : ℕ → Bool) :
    (fun k : ℕ ↦ if s (k / 2) then Sym.two else Sym.one) ∈
      omegaSpace exEntropyPlateauLeft exEntropyPlateauRightPlus := by
  set x : ℕ → Sym := fun k ↦ if s (k / 2) then Sym.two else Sym.one
  have hpair : ∀ q : ℕ, x (2 * q) = x (2 * q + 1) := fun q ↦ by
    dsimp [x]; rw [show (2 * q) / 2 = q by omega, show (2 * q + 1) / 2 = q by omega]
  intro m ⟨h1, h2⟩; set y := shift m x
  rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hy01 : y 0 = y 1 := by simpa [y, shift_apply, two_mul] using hpair q
    have hy23 : y 2 = y 3 := by
      simpa [y, shift_apply, show q + q + 2 = 2 * (q + 1) by omega,
        show q + q + 3 = 2 * (q + 1) + 1 by omega] using hpair (q + 1)
    have hy45 : y 4 = y 5 := by
      simpa [y, shift_apply, show q + q + 4 = 2 * (q + 2) by omega,
        show q + q + 5 = 2 * (q + 2) + 1 by omega] using hpair (q + 2)
    rcases Sym.eq_one_or_eq_two (y 0) with hy0 | hy0
    · have hy1 := hy01.symm.trans hy0
      rcases Sym.eq_one_or_eq_two (y 2) with hy2 | hy2
      · exact altLt_asymm h1 (altLt_by_index 2
          (fun j hj ↦ by interval_cases j <;> [exact hy0; exact hy1])
          (Or.inl ⟨⟨1, rfl⟩, by rw [hy2]; decide⟩))
      · exact altLt_asymm h1 (altLt_by_index 3
          (fun j hj ↦ by interval_cases j <;> [exact hy0; exact hy1; exact hy2])
          (Or.inr ⟨⟨1, rfl⟩, by rw [hy23.symm.trans hy2]; decide⟩))
    · have hy1 := hy01.symm.trans hy0
      rcases Sym.eq_one_or_eq_two (y 2) with hy2 | hy2
      · have hy3 := hy23.symm.trans hy2
        rcases Sym.eq_one_or_eq_two (y 4) with hy4 | hy4
        · exact altLt_asymm h2 (altLt_by_index 5 (fun j hj ↦ by
            interval_cases j <;>
              [exact hy0.symm; exact hy1.symm; exact hy2.symm; exact hy3.symm; exact hy4.symm])
            (Or.inr ⟨⟨2, rfl⟩, by rw [hy45.symm.trans hy4]; decide⟩))
        · exact altLt_asymm h2 (altLt_by_index 4 (fun j hj ↦ by
            interval_cases j <;> [exact hy0.symm; exact hy1.symm; exact hy2.symm; exact hy3.symm])
            (Or.inl ⟨⟨2, rfl⟩, by rw [hy4]; decide⟩))
      · exact altLt_asymm h2 (altLt_by_index 2
          (fun j hj ↦ by interval_cases j <;> [exact hy0.symm; exact hy1.symm])
          (Or.inl ⟨⟨1, rfl⟩, by rw [hy2]; decide⟩))
  · have hy12 : y 1 = y 2 := by
      simpa [y, shift_apply, show 2 * q + 1 + 1 = 2 * (q + 1) by omega,
        show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by omega] using hpair (q + 1)
    rcases Sym.eq_one_or_eq_two (y 0) with hy0 | hy0 <;>
      rcases Sym.eq_one_or_eq_two (y 1) with hy1 | hy1
    · exact altLt_asymm h1 (altLt_by_index 2
        (fun j hj ↦ by interval_cases j <;> [exact hy0; exact hy1])
        (Or.inl ⟨⟨1, rfl⟩, by rw [hy12.symm.trans hy1]; decide⟩))
    · exact altLt_asymm h1 (altLt_by_index 1 (fun j hj ↦ by interval_cases j; exact hy0)
        (Or.inr ⟨⟨0, rfl⟩, by rw [hy1]; decide⟩))
    · exact altLt_asymm h2 (altLt_by_index 1 (fun j hj ↦ by interval_cases j; exact hy0.symm)
        (Or.inr ⟨⟨0, rfl⟩, by rw [hy1]; decide⟩))
    · exact altLt_asymm h2 (altLt_by_index 2
        (fun j hj ↦ by interval_cases j <;> [exact hy0.symm; exact hy1.symm])
        (Or.inl ⟨⟨1, rfl⟩, by rw [hy12.symm.trans hy1]; decide⟩))

private theorem half_log_two_le_symEntropy_exEntropyPlateauRightPlus :
    Real.log 2 / 2 ≤ symEntropy (omegaSpace exEntropyPlateauLeft exEntropyPlateauRightPlus) := by
  set Y := omegaSpace exEntropyPlateauLeft exEntropyPlateauRightPlus
  have hY_ne := omegaSpace_nonempty exEntropyPlateauLeft exEntropyPlateauRightPlus
  have hY_inv : MapsTo Dynamics.oneSidedShift Y Y := by
    rw [Dynamics.oneSidedShift_eq_fullShift]; exact mapsTo_shift_omegaSpace _ _ 1
  have hcard : ∀ n : ℕ, 2 ^ n ≤ (Dynamics.oneSidedWordSet Y (2 * n)).ncard := fun n ↦ by
    let enc : (Fin n → Bool) → Fin (2 * n) → Sym := fun u k ↦
      if u ⟨k.1 / 2, by omega⟩ then .two else .one
    have hinj : Function.Injective enc := fun u₁ u₂ heq ↦ funext fun i ↦ by
      have hi : enc u₁ ⟨2 * i.1, by omega⟩ = enc u₂ ⟨2 * i.1, by omega⟩ := congr_fun heq _
      have hidx : (⟨(2 * i.1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by simp)
      dsimp [enc] at hi
      rw [hidx] at hi
      cases h1 : u₁ i <;> cases h2 : u₂ i <;> rw [h1, h2] at hi <;> simp at hi ⊢
    have hsub : Set.range enc ⊆ Dynamics.oneSidedWordSet Y (2 * n) := by
      rintro _ ⟨u, rfl⟩
      let seq : ℕ → Sym := fun k ↦ if (if h : k / 2 < n then u ⟨k / 2, h⟩ else false) then .two
        else .one
      refine ⟨seq, ?_, fun k ↦ by
        dsimp [seq, enc]; rw [dite_eq_left (by omega : k.1 / 2 < n)]⟩
      exact blockTwoSeq_mem_omegaSpace fun q ↦ if h : q < n then u ⟨q, h⟩ else false
    calc 2 ^ n = (Set.univ : Set (Fin n → Bool)).ncard := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card]; simp
      _ = (Set.range enc).ncard := by rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj]
      _ ≤ (Dynamics.oneSidedWordSet Y (2 * n)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  have htend := (Dynamics.tendsto_oneSidedLogWordSeq_div hY_ne hY_inv).comp
    (Filter.tendsto_atTop_mono (fun n : ℕ ↦ by omega : ∀ n, n ≤ 2 * (n + 1)) tendsto_id)
  rw [← symEntropy_eq_sInf hY_ne (mapsTo_shift_omegaSpace _ _ 1)] at htend
  refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_def, Dynamics.oneSidedLogWordSeq_apply]
  have hlog_le := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ (n + 1) : ℕ) : ℝ))
    (Nat.cast_le.mpr (hcard (n + 1)))
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog_le
  calc Real.log 2 / 2 = ((n + 1 : ℕ) * Real.log 2) / (2 * (n + 1) : ℕ) := by push_cast; field_simp
    _ ≤ Real.log ((Dynamics.oneSidedWordSet Y (2 * (n + 1))).ncard : ℝ) / (2 * (n + 1) : ℕ) :=
        div_le_div_of_nonneg_right hlog_le (by positivity)

/-- Rational formulas on `(-1, 1)` for `kneadingDet` at `exEntropyPlateauBaseRight`,
`exEntropyPlateauRightPlus`, and `exEntropyPlateauRightMinus`. -/
theorem kneadingDet_exEntropyPlateau_formulas {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    kneadingDet exEntropyPlateauLeft exEntropyPlateauBaseRight z = (1 + z - z ^ 2) / (1 - z ^ 3) ∧
    kneadingDet exEntropyPlateauLeft exEntropyPlateauRightPlus z = (1 + z - z ^ 2) / (1 - z ^ 6) ∧
    kneadingDet exEntropyPlateauLeft exEntropyPlateauRightMinus z =
      (1 + z - z ^ 2) * (1 + z ^ 3 - z ^ 6) / (1 - z ^ 6) := by
  have hzca : |z| < 1 := abs_lt.mpr hz
  have hz3_lt : z ^ 3 < 1 := (le_or_gt 0 z).elim (fun h ↦ pow_lt_one₀ h hz.2 (by omega))
    fun h ↦ by
      have hn : z ^ 3 < 0 := Odd.pow_neg ⟨1, rfl⟩ h
      linarith
  have hz6_lt : z ^ 6 < 1 := by
    have h6 := pow_lt_one₀ (abs_nonneg z) hzca (by omega : 6 ≠ 0)
    rwa [← abs_pow, abs_of_nonneg (Even.pow_nonneg ⟨3, rfl⟩ z)] at h6
  have hperL : shift 3 exEntropyPlateauLeft = exEntropyPlateauLeft := shift_periodicWord_self _ _
  have h1 := (summable_kneadingDet exEntropyPlateauLeft exEntropyPlateauBaseRight
    hzca).sum_add_tsum_nat_add 3
  have hp1 : (∑ i ∈ Finset.range 3,
      ((exEntropyPlateauBaseRight i).toReal - (exEntropyPlateauLeft i).toReal) * z ^ i) =
      1 + z - z ^ 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [show exEntropyPlateauLeft 0 = .one by decide, show exEntropyPlateauBaseRight 0 = .two by
      decide, show exEntropyPlateauLeft 1 = .one by decide,
      show exEntropyPlateauBaseRight 1 = .two by decide,
      show exEntropyPlateauLeft 2 = .two by decide,
      show exEntropyPlateauBaseRight 2 = .one by decide]; simp; ring
  have ht1 : (∑' n : ℕ, ((exEntropyPlateauBaseRight (n + 3)).toReal -
      (exEntropyPlateauLeft (n + 3)).toReal) * z ^ (n + 3)) =
      z ^ 3 * kneadingDet exEntropyPlateauLeft exEntropyPlateauBaseRight z := by
    have hperR : shift 3 exEntropyPlateauBaseRight = exEntropyPlateauBaseRight :=
      shift_periodicWord_self _ _
    rw [kneadingDet_def, ← tsum_mul_left]; congr 1; ext n
    have ha_n : exEntropyPlateauLeft (n + 3) = exEntropyPlateauLeft n := by
      simpa [shift_apply, add_comm] using congr_fun hperL n
    have hb_n : exEntropyPlateauBaseRight (n + 3) = exEntropyPlateauBaseRight n := by
      simpa [shift_apply, add_comm] using congr_fun hperR n
    rw [ha_n, hb_n, pow_add]; ring
  rw [hp1, ht1, ← kneadingDet_def] at h1
  have hdet1 : kneadingDet exEntropyPlateauLeft exEntropyPlateauBaseRight z =
      (1 + z - z ^ 2) / (1 - z ^ 3) := (eq_div_iff (by linarith : 1 - z ^ 3 ≠ 0)).mpr (by linarith)
  have h2 := (summable_kneadingDet exEntropyPlateauLeft exEntropyPlateauRightPlus
    hzca).sum_add_tsum_nat_add 6
  have hp2 : (∑ i ∈ Finset.range 6,
      ((exEntropyPlateauRightPlus i).toReal - (exEntropyPlateauLeft i).toReal) * z ^ i) =
      1 + z - z ^ 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    have ha_v : exEntropyPlateauLeft 0 = .one ∧ exEntropyPlateauLeft 1 = .one ∧
        exEntropyPlateauLeft 2 = .two ∧ exEntropyPlateauLeft 3 = .one ∧
        exEntropyPlateauLeft 4 = .one ∧ exEntropyPlateauLeft 5 = .two := by decide
    have hb_v : exEntropyPlateauRightPlus 0 = .two ∧ exEntropyPlateauRightPlus 1 = .two ∧
        exEntropyPlateauRightPlus 2 = .one ∧ exEntropyPlateauRightPlus 3 = .one ∧
        exEntropyPlateauRightPlus 4 = .one ∧ exEntropyPlateauRightPlus 5 = .two := by decide
    rcases ha_v with ⟨a0, a1, a2, a3, a4, a5⟩; rcases hb_v with ⟨b0, b1, b2, b3, b4, b5⟩
    rw [a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5]; simp; ring
  have ht2 : (∑' n : ℕ, ((exEntropyPlateauRightPlus (n + 6)).toReal -
      (exEntropyPlateauLeft (n + 6)).toReal) * z ^ (n + 6)) =
      z ^ 6 * kneadingDet exEntropyPlateauLeft exEntropyPlateauRightPlus z := by
    have hperR : shift 6 exEntropyPlateauRightPlus = exEntropyPlateauRightPlus :=
      shift_periodicWord_self _ _
    have hperL6 : shift 6 exEntropyPlateauLeft = exEntropyPlateauLeft := by
      rw [show (6 : ℕ) = 3 + 3 by rfl, shift_add, hperL, hperL]
    rw [kneadingDet_def, ← tsum_mul_left]; congr 1; ext n
    have ha_n : exEntropyPlateauLeft (n + 6) = exEntropyPlateauLeft n := by
      simpa [shift_apply, add_comm] using congr_fun hperL6 n
    have hb_n : exEntropyPlateauRightPlus (n + 6) = exEntropyPlateauRightPlus n := by
      simpa [shift_apply, add_comm] using congr_fun hperR n
    rw [ha_n, hb_n, pow_add]; ring
  rw [hp2, ht2, ← kneadingDet_def] at h2
  have h1z6 : 1 - z ^ 6 ≠ 0 := by linarith
  have hdet2 : kneadingDet exEntropyPlateauLeft exEntropyPlateauRightPlus z =
      (1 + z - z ^ 2) / (1 - z ^ 6) := (eq_div_iff h1z6).mpr (by linarith)
  have h3 := (summable_kneadingDet exEntropyPlateauLeft exEntropyPlateauRightMinus
    hzca).sum_add_tsum_nat_add 3
  have hp3 : (∑ i ∈ Finset.range 3,
      ((exEntropyPlateauRightMinus i).toReal - (exEntropyPlateauLeft i).toReal) * z ^ i) =
      1 + z - z ^ 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [show exEntropyPlateauLeft 0 = .one by decide, show exEntropyPlateauRightMinus 0 = .two by
      decide, show exEntropyPlateauLeft 1 = .one by decide,
      show exEntropyPlateauRightMinus 1 = .two by decide,
      show exEntropyPlateauLeft 2 = .two by decide,
      show exEntropyPlateauRightMinus 2 = .one by decide]; simp; ring
  have ht3 : (∑' n : ℕ, ((exEntropyPlateauRightMinus (n + 3)).toReal -
      (exEntropyPlateauLeft (n + 3)).toReal) * z ^ (n + 3)) =
      z ^ 3 * kneadingDet exEntropyPlateauLeft exEntropyPlateauRightPlus z := by
    rw [kneadingDet_def, ← tsum_mul_left]; congr 1; ext n
    have ha_n : exEntropyPlateauLeft (n + 3) = exEntropyPlateauLeft n := by
      simpa [shift_apply, add_comm] using congr_fun hperL n
    have hb_n : exEntropyPlateauRightMinus (n + 3) = exEntropyPlateauRightPlus n := by
      rw [exEntropyPlateauRightMinus_def, add_comm, prependWord_add]
    rw [ha_n, hb_n, pow_add]; ring
  rw [hp3, ht3, ← kneadingDet_def, hdet2] at h3
  exact ⟨hdet1, hdet2, by rw [← h3]; field_simp [h1z6]; ring⟩

/-- Complete formalization of Example `\label{newplatex}`: weak-admissibility, positive entropy,
golden-ratio topological entropy `Real.log ((1 + Real.sqrt 5) / 2)` on
`[exEntropyPlateauRightMinus, exEntropyPlateauRightPlus]`, and strict containment of the survivor
plateau `symPlateau exEntropyPlateauLeft exEntropyPlateauBaseRight`. -/
theorem exEntropyPlateau_strictly_contains_symPlateau :
    IsWeakAdmissible exEntropyPlateauLeft exEntropyPlateauRightMinus ∧
      IsWeakAdmissible exEntropyPlateauLeft exEntropyPlateauRightPlus ∧
      0 < symEntropy (omegaSpace exEntropyPlateauLeft exEntropyPlateauRightPlus) ∧
      (∀ ε : ℕ → Sym, altLe exEntropyPlateauRightMinus ε → altLe ε exEntropyPlateauRightPlus →
        symEntropy (omegaSpace exEntropyPlateauLeft ε) = Real.log ((1 + Real.sqrt 5) / 2)) ∧
      symPlateau exEntropyPlateauLeft exEntropyPlateauBaseRight ⊂
        {ε | altLe exEntropyPlateauRightMinus ε ∧ altLe ε exEntropyPlateauRightPlus} := by
  have hw_minus := isWeakAdmissible_exEntropyPlateauRightMinus
  have hw_plus := isWeakAdmissible_exEntropyPlateauRightPlus
  have hent_pos : 0 < symEntropy (omegaSpace exEntropyPlateauLeft exEntropyPlateauRightPlus) :=
    (half_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))).trans_le
      half_log_two_le_symEntropy_exEntropyPlateauRightPlus
  set φ := (1 + Real.sqrt 5) / 2; set z₀ := (1 - Real.sqrt 5) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt2 : 2 < Real.sqrt 5 := by nlinarith [hsq5, Real.sqrt_nonneg 5]
  have hs5_lt3 : Real.sqrt 5 < 3 := by nlinarith [hsq5, Real.sqrt_nonneg 5]
  have hφ_gt1 : 1 < φ := by dsimp [φ]; linarith
  have hz₀_eq : -1 / φ = z₀ := by rw [div_eq_iff (by linarith)]; dsimp [φ, z₀]; nlinarith [hsq5]
  have hz₀_Ioo : z₀ ∈ Ioo (-1 : ℝ) 0 := ⟨by dsimp [z₀]; linarith, by dsimp [z₀]; linarith⟩
  have hquad_z₀ : 1 + z₀ - z₀ ^ 2 = 0 := by dsimp [z₀]; nlinarith [hsq5]
  have hquad_pos : ∀ u : ℝ, z₀ < u → u ≤ 0 → 0 < 1 + u - u ^ 2 := fun u hu1 hu0 ↦ by
    rw [show 1 + u - u ^ 2 = (u - z₀) * (φ - u) by dsimp [z₀, φ]; nlinarith [hsq5]]
    exact mul_pos (by linarith) (by linarith)
  obtain ⟨_, hform_plus_z₀, hform_minus_z₀⟩ := kneadingDet_exEntropyPlateau_formulas
    ⟨hz₀_Ioo.1, hz₀_Ioo.2.trans zero_lt_one⟩
  have hroot_plus : kneadingDet exEntropyPlateauLeft exEntropyPlateauRightPlus (-1 / φ) = 0 := by
    rw [hz₀_eq, hform_plus_z₀, hquad_z₀, zero_div]
  have hroot_minus : kneadingDet exEntropyPlateauLeft exEntropyPlateauRightMinus (-1 / φ) = 0 := by
    rw [hz₀_eq, hform_minus_z₀, hquad_z₀, zero_mul, zero_div]
  have hz6_lt1 : ∀ z ∈ Ioo (-1 : ℝ) 1, z ^ 6 < 1 := fun z hz ↦ by
    have h6 := pow_lt_one₀ (abs_nonneg z) (abs_lt.mpr hz) (by omega : 6 ≠ 0)
    rwa [← abs_pow, abs_of_nonneg (Even.pow_nonneg ⟨3, rfl⟩ z)] at h6
  have hno_plus : ∀ z ∈ Ioo (-1 / φ) 0,
      kneadingDet exEntropyPlateauLeft exEntropyPlateauRightPlus z ≠ 0 := by
    rw [hz₀_eq]; intro z hz
    have hzIoo : z ∈ Ioo (-1 : ℝ) 1 := ⟨hz₀_Ioo.1.trans hz.1, hz.2.trans zero_lt_one⟩
    rw [(kneadingDet_exEntropyPlateau_formulas hzIoo).2.1]
    exact (div_pos (hquad_pos z hz.1 hz.2.le) (by linarith [hz6_lt1 z hzIoo])).ne'
  have hno_minus : ∀ z ∈ Ioo (-1 / φ) 0,
      kneadingDet exEntropyPlateauLeft exEntropyPlateauRightMinus z ≠ 0 := by
    rw [hz₀_eq]; intro z hz
    have hzIoo : z ∈ Ioo (-1 : ℝ) 1 := ⟨hz₀_Ioo.1.trans hz.1, hz.2.trans zero_lt_one⟩
    rw [(kneadingDet_exEntropyPlateau_formulas hzIoo).2.2]
    have hz₀_lt_z3 : z₀ < z ^ 3 :=
      (by rw [show z₀ ^ 3 = z₀ * (1 + z₀) by nlinarith [hquad_z₀]]; nlinarith [hz₀_Ioo.1, hz₀_Ioo.2]
        : z₀ < z₀ ^ 3).trans (Odd.strictMono_pow ⟨1, rfl⟩ hz.1)
    have hfac2 : 0 < 1 + z ^ 3 - z ^ 6 := by
      simpa [(pow_mul z 3 2).symm] using hquad_pos (z ^ 3) hz₀_lt_z3 (Odd.pow_neg ⟨1, rfl⟩ hz.2).le
    exact (div_pos (mul_pos (hquad_pos z hz.1 hz.2.le) hfac2) (by linarith [hz6_lt1 z hzIoo])).ne'
  have hent_plus := symEntropy_eq_log_of_largest_neg_root (by decide) (by decide) hw_plus
    hφ_gt1 hroot_plus hno_plus
  have hent_minus := symEntropy_eq_log_of_largest_neg_root (by decide) (by decide) hw_minus
    hφ_gt1 hroot_minus hno_minus
  refine ⟨hw_minus, hw_plus, hent_pos, fun ε hε1 hε2 ↦ le_antisymm
    ((symEntropy_omegaSpace_anti_left_mono_right (altLe_refl _) hε1).trans_eq hent_minus)
    (hent_plus ▸ symEntropy_omegaSpace_anti_left_mono_right (altLe_refl _) hε2), ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := exEntropyPlateau_order_chain
  have hplat := symPlateau_exEntropyPlateauBase.2
  refine ssubset_iff_subset_not_subset.mpr ⟨fun ε hε ↦ ?_, fun hsub ↦ ?_⟩
  · rw [hplat] at hε
    exact ⟨altLe_of_altLt (altLt_trans c1 hε.1),
      altLe_trans hε.2 (altLe_of_altLt (altLt_trans c3 c4))⟩
  · have hin := hsub ⟨altLe_of_altLt (altLt_trans c1 (altLt_trans c2 (altLt_trans c3 c4))),
      altLe_refl _⟩
    rw [hplat] at hin
    exact not_altLt_iff_altLe.mpr hin.2 (altLt_trans c3 c4)

end Papers.arxiv_2610_03327
